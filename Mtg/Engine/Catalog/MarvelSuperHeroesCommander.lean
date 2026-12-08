import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Marvel Super Heroes Commander catalog

Oracle characteristics for every unique card in Magic: The Gathering | Marvel
Super Heroes Commander (MSC). Each card is defined by its official Gatherer
Oracle text, and every rules line is modeled: no card keeps a line as printed
text. Reprints already defined in earlier catalog modules are reused directly.

Source: Gatherer set `MSC` (https://gatherer.wizards.com/sets/MSC; 858 English
printings deduplicating to 616 unique Oracle cards). When Scryfall does not match
Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aimBot : CardDef :=
  fromOracle [
    "A.I.M. Bot",
    "{2}{U}",
    "Artifact Creature — Robot Villain",
    "2/3",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)"
  ]

def abominationIrradiatedBrute : CardDef :=
  fromOracle [
    "Abomination, Irradiated Brute",
    "{2}{G}{G}",
    "Legendary Creature — Gamma Villain",
    "4/4",
    "Trample",
    "Whenever a Gamma or Villain you control deals combat damage to a player, put that many +1/+1 counters on Abomination."
  ]

def abominationWorldRavager : CardDef :=
  fromOracle [
    "Abomination, World Ravager",
    "{7}{R}",
    "Legendary Creature — Gamma Berserker Villain",
    "10/10",
    "Menace, trample",
    "Mayhem {4}{R} (You may cast this card from your graveyard for {4}{R} if you discarded it this turn. Timing rules still apply.)"
  ]

def absorbingManAndTitania : CardDef :=
  fromOracle [
    "Absorbing Man and Titania",
    "{3}{R}{G}",
    "Legendary Creature — Human Villain",
    "4/5",
    "Double all damage that creature sources you control would deal."
  ]

def acceleratedEvolution : CardDef :=
  fromOracle [
    "Accelerated Evolution",
    "{2}{G}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature you control",
    "When this Aura enters, enchanted creature gains hexproof until end of turn. (It can't be the target of spells or abilities your opponents control.)",
    "Enchanted creature gets +2/+2."
  ]

def advancingTheSpirit : CardDef :=
  fromOracle [
    "Advancing the Spirit",
    "{2}{G}",
    "Enchantment",
    "When this enchantment enters, draw a card.",
    "You may pay {0} rather than pay the power-up cost of the first power-up ability you activate during each of your turns."
  ]

def ageOfUltron : CardDef :=
  fromOracle [
    "Age of Ultron",
    "{4}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — For each opponent, destroy up to one target nonartifact creature that player controls.",
    "II — For each opponent, you create a 2/2 colorless Robot Villain artifact creature token.",
    "III — Artifact creatures you control gain deathtouch until end of turn. Put a +1/+1 counter on each of them."
  ]

def alexWilderRunaway : CardDef :=
  fromOracle [
    "Alex Wilder, Runaway",
    "{1}{R}",
    "Legendary Creature — Human Hero Villain",
    "1/3",
    "Whenever Alex Wilder or another creature you control enters, if you cast it from anywhere other than your hand, it gets +2/+0 and gains haste until end of turn.",
    "Escape—{2}{R}, Exile three other cards from your graveyard. (You may cast this card from your graveyard for its escape cost.)"
  ]

def aliciaMastersSkilledSculptor : CardDef :=
  fromOracle [
    "Alicia Masters, Skilled Sculptor",
    "{1}{R}",
    "Legendary Creature — Human Artificer",
    "0/4",
    "At the beginning of combat on your turn, if you've cast a noncreature spell this turn, create a Treasure token.",
    "Sense the Good — At the beginning of your end step, each player gains control of all creatures they own."
  ]

def alienSymbiosis : CardDef :=
  fromOracle [
    "Alien Symbiosis",
    "{1}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1, has menace, and is a Symbiote in addition to its other types.",
    "You may cast this card from your graveyard by discarding a card in addition to paying its other costs."
  ]

def amazingSpiderGirl : CardDef :=
  fromOracle [
    "Amazing Spider-Girl",
    "{3}{W}{W}",
    "Legendary Creature — Spider Human Hero",
    "5/4",
    "Web-slinging {2}{W} (You may cast this spell for {2}{W} if you also return a tapped creature you control to its owner's hand.)",
    "Flying, vigilance"
  ]

def ancestralCommunion : CardDef :=
  fromOracle [
    "Ancestral Communion",
    "{1}{G}",
    "Sorcery",
    "When you cast this spell while you control your commander, copy this spell. You may choose a new target for the copy.",
    "Return target permanent card from your graveyard to your hand."
  ]

def annieJoinsUp : CardDef :=
  fromOracle [
    "Annie Joins Up",
    "{1}{R}{G}{W}",
    "Legendary Enchantment",
    "When Annie Joins Up enters, it deals 5 damage to target creature or planeswalker an opponent controls.",
    "If a triggered ability of a legendary creature you control triggers, that ability triggers an additional time."
  ]

def antMansAirForce : CardDef :=
  fromOracle [
    "Ant-Man's Air Force",
    "{1}{U}",
    "Creature — Insect",
    "2/1",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Whenever this creature attacks, up to one target creature gets -1/-0 until end of turn."
  ]

def antManElusiveAvenger : CardDef :=
  fromOracle [
    "Ant-Man, Elusive Avenger",
    "{1}{U}{R}",
    "Legendary Creature — Human Rogue Hero",
    "1/2",
    "Ant-Man can't be blocked by creatures with greater power.",
    "Whenever Ant-Man deals combat damage to a player, create that many Treasure tokens."
  ]

def antManReformedRogue : CardDef :=
  fromOracle [
    "Ant-Man, Reformed Rogue",
    "{2}{G/U}",
    "Legendary Creature — Human Rogue Hero",
    "2/3",
    "Whenever you cast a green spell, Ant-Man gets +1/+0 and gains trample until end of turn.",
    "Whenever you cast a blue spell, Ant-Man gets -1/-0 until end of turn and can't be blocked this turn.",
    "Whenever Ant-Man deals combat damage to a player, draw a card."
  ]

def antManScottLang : CardDef :=
  fromOracle [
    "Ant-Man, Scott Lang",
    "{1}{W}",
    "Legendary Creature — Human Hero",
    "2/2",
    "{4}: Put a +1/+1 counter on Ant-Man."
  ]

def arcaneDenial : CardDef :=
  fromOracle [
    "Arcane Denial",
    "{1}{U}",
    "Instant",
    "Counter target spell. Its controller may draw up to two cards at the beginning of the next turn's upkeep.",
    "You draw a card at the beginning of the next turn's upkeep."
  ]

def archnemesis : CardDef :=
  fromOracle [
    "Archnemesis",
    "{1}{U}{B}",
    "Enchantment — Aura",
    "Enchant opponent",
    "Whenever you attack enchanted player, that player loses 2 life. You draw a card and gain 2 life.",
    "Whenever a player attacks you, you may attach this Aura to that player."
  ]

def armedAssailant : CardDef :=
  fromOracle [
    "Armed Assailant",
    "{2}{B}",
    "Creature — Human Villain",
    "1/3",
    "Deathtouch",
    "As long as this creature is equipped, it gets +2/+0 and has menace. (It can't be blocked except by two or more creatures.)"
  ]

def asgardianInspiration : CardDef :=
  fromOracle [
    "Asgardian Inspiration",
    "{R}",
    "Sorcery",
    "Exile the top card of your library. You may play it this turn.",
    "Whenever a source you control deals noncombat damage to an opponent, you may pay {2}. If you do, return this card from your graveyard to your hand."
  ]

def astonishingSpiderMan : CardDef :=
  fromOracle [
    "Astonishing Spider-Man",
    "{2}{U/R}{U/R}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Reach",
    "Whenever Astonishing Spider-Man attacks, you may discard your hand. If you do, draw a card for each card you've discarded this turn."
  ]

def atlanteanSkirmisher : CardDef :=
  fromOracle [
    "Atlantean Skirmisher",
    "{1}{U}",
    "Creature — Merfolk Rogue",
    "1/2",
    "Whenever this creature attacks, it connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on this creature.)"
  ]

def atlasSizableStooge : CardDef :=
  fromOracle [
    "Atlas, Sizable Stooge",
    "{2}{B/G}{B/G}",
    "Legendary Creature — Human Villain",
    "5/4",
    "Reach (This creature can block creatures with flying.)",
    "Whenever Atlas attacks or blocks, you gain 1 life for each creature you control with power 4 or greater."
  ]

def auntMay : CardDef :=
  fromOracle [
    "Aunt May",
    "{W}",
    "Legendary Creature — Human Citizen",
    "0/2",
    "Whenever another creature you control enters, you gain 1 life. If it's a Spider, put a +1/+1 counter on it."
  ]

def avenge : CardDef :=
  fromOracle [
    "Avenge",
    "{4}{W}{W}",
    "Sorcery",
    "This spell costs {2} less to cast if a player attacked you during their last turn.",
    "Destroy all creatures. You gain 1 life for each creature destroyed this way."
  ]

def avengersQuinjet : CardDef :=
  fromOracle [
    "Avengers Quinjet",
    "{5}",
    "Artifact — Vehicle",
    "4/4",
    "Flying",
    "Whenever this Vehicle enters or attacks, choose one —",
    "• You may put a Hero creature card from your hand onto the battlefield.",
    "• Return target Hero creature card from your graveyard to your hand.",
    "Crew 3"
  ]

def bastPantherGoddess : CardDef :=
  fromOracle [
    "Bast, Panther Goddess",
    "{2}{G}{W}",
    "Legendary Creature — Cat God",
    "4/4",
    "Reach, trample, indestructible",
    "Bast can't attack or block unless you control three or more creatures.",
    "Whenever you attack, target attacking creature gets +X/+X until end of turn, where X is the number of creatures you control."
  ]

def bastionProtector : CardDef :=
  fromOracle [
    "Bastion Protector",
    "{2}{W}",
    "Creature — Human Soldier",
    "3/3",
    "Commander creatures you control get +2/+2 and have indestructible."
  ]

def batrocTheLeaper : CardDef :=
  fromOracle [
    "Batroc the Leaper",
    "{1}{R}",
    "Legendary Creature — Human Villain",
    "2/2",
    "Multikicker {2} (You may pay an additional {2} any number of times as you cast this spell.)",
    "Batroc enters with a +1/+1 counter on him for each time he was kicked.",
    "When Batroc enters, he deals damage equal to his power to each of up to X targets, where X is the number of times he was kicked."
  ]

def beastMode : CardDef :=
  fromOracle [
    "Beast Mode",
    "{1}{G}",
    "Instant",
    "Teamwork 1 (As an additional cost to cast this spell, you may tap any number of creatures you control with total power 1 or more.)",
    "Target creature gets +2/+2 and gains trample until end of turn. Also put a +1/+1 counter on that creature if this spell was cast using teamwork."
  ]

def bedevil : CardDef :=
  fromOracle [
    "Bedevil",
    "{B}{B}{R}",
    "Instant",
    "Destroy target artifact, creature, or planeswalker."
  ]

def bigBertha : CardDef :=
  fromOracle [
    "Big Bertha",
    "{X}{G}",
    "Legendary Creature — Mutant Hero",
    "1/1",
    "Vigilance",
    "Big Bertha enters with X +1/+1 counters on her.",
    "{1}{G}, {T}: Put a +1/+1 counter on Big Bertha."
  ]

def bigScore : CardDef :=
  fromOracle [
    "Big Score",
    "{3}{R}",
    "Instant",
    "As an additional cost to cast this spell, discard a card.",
    "Draw two cards and create two Treasure tokens. (They're artifacts with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def bigWheel : CardDef :=
  fromOracle [
    "Big Wheel",
    "{2}{R}",
    "Artifact — Vehicle",
    "4/4",
    "Trample",
    "When this Vehicle enters, you may discard a card. If you do, draw a card.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def bionicBlow : CardDef :=
  fromOracle [
    "Bionic Blow",
    "{X}{R}{R}",
    "Sorcery",
    "Target creature you control gets +X/+0 until end of turn. Then it deals damage equal to its power to up to one other target creature."
  ]

def blackBoltInhumanKing : CardDef :=
  fromOracle [
    "Black Bolt, Inhuman King",
    "{2}{W}{U}",
    "Legendary Creature — Inhuman Noble Hero",
    "3/3",
    "Flying",
    "Whenever you cast a noncreature spell, Black Bolt gets +2/+2 until end of turn.",
    "Lethal Voice — Whenever Black Bolt becomes the target of a spell or ability an opponent controls, destroy target nonland permanent that player controls."
  ]

def blackMarketConnections : CardDef :=
  fromOracle [
    "Black Market Connections",
    "{2}{B}",
    "Enchantment",
    "At the beginning of your first main phase, choose one or more —",
    "• Sell Contraband — Create a Treasure token. You lose 1 life.",
    "• Buy Information — Draw a card. You lose 2 life.",
    "• Hire a Mercenary — Create a 3/2 colorless Shapeshifter creature token with changeling. You lose 3 life. (It is every creature type.)"
  ]

def blackPantherClawsOfBast : CardDef :=
  fromOracle [
    "Black Panther, Claws of Bast",
    "{2}{W}",
    "Legendary Creature — Human Warrior Hero",
    "3/3",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "Whenever a creature you control attacks alone, put a +1/+1 counter on it."
  ]

def blackPantherMostDangerous : CardDef :=
  fromOracle [
    "Black Panther, Most Dangerous",
    "{2}{W}",
    "Legendary Creature — Human Warrior Hero",
    "3/3",
    "Whenever Black Panther is dealt damage, he deals that much damage to any other target.",
    "Power-up — {5}{W}{W}: Put two +1/+1 counters on Black Panther. Other creatures you control get +2/+2 until end of turn. (Activate each power-up ability only once. Reduce the cost by his mana cost if he entered this turn.)"
  ]

def blackTomCassidy : CardDef :=
  fromOracle [
    "Black Tom Cassidy",
    "{1}{G}",
    "Legendary Creature — Mutant Villain",
    "1/3",
    "{T}: Add {G}. If you control another Mutant, you gain 1 life."
  ]

def blackWidowAgileAvenger : CardDef :=
  fromOracle [
    "Black Widow, Agile Avenger",
    "{1}{R}{W}",
    "Legendary Creature — Human Spy Hero",
    "2/2",
    "Menace",
    "Whenever an opponent draws their second card each turn, put a +1/+1 counter on Black Widow and you draw a card."
  ]

def blackWidowDaringOperative : CardDef :=
  fromOracle [
    "Black Widow, Daring Operative",
    "{4}{B}",
    "Legendary Creature — Human Spy Hero",
    "3/4",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When Black Widow enters, mill three cards. (Put the top three cards of your library into your graveyard.)",
    "Whenever Black Widow deals combat damage to a player, each opponent loses life equal to the number of creature cards in your graveyard."
  ]

def blackWidowDeadlyHunter : CardDef :=
  fromOracle [
    "Black Widow, Deadly Hunter",
    "{2}{B}",
    "Legendary Creature — Human Assassin Hero",
    "3/3",
    "Deathtouch",
    "Whenever a creature you control with deathtouch deals combat damage to a player, you draw a card and lose 1 life."
  ]

def blackWidowIntelExpert : CardDef :=
  fromOracle [
    "Black Widow, Intel Expert",
    "{2}{W}",
    "Legendary Creature — Human Spy Hero",
    "3/3",
    "First strike",
    "Whenever Black Widow deals combat damage to an opponent, you and that player each draw two cards."
  ]

def blackWidowNatashaRomanoff : CardDef :=
  fromOracle [
    "Black Widow, Natasha Romanoff",
    "{1}{R}",
    "Legendary Creature — Human Assassin Hero",
    "2/2"
  ]

def blasphemousAct : CardDef :=
  fromOracle [
    "Blasphemous Act",
    "{8}{R}",
    "Sorcery",
    "This spell costs {1} less to cast for each creature on the battlefield.",
    "Blasphemous Act deals 13 damage to each creature."
  ]

def blueMarvelAdamBrashear : CardDef :=
  fromOracle [
    "Blue Marvel, Adam Brashear",
    "{3}{U}{U}",
    "Legendary Creature — Human Scientist Hero",
    "3/5",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "Whenever you draw your second card each turn, put a +1/+1 counter on Blue Marvel."
  ]

def blurOfHeroism : CardDef :=
  fromOracle [
    "Blur of Heroism",
    "{2}{W}",
    "Enchantment",
    "When this enchantment enters, draw a card.",
    "You may cast Hero spells as though they had flash."
  ]

def bobReluctantHYDRAAgent : CardDef :=
  fromOracle [
    "Bob, Reluctant HYDRA Agent",
    "{1}{B}",
    "Legendary Creature — Human Coward Villain",
    "2/2",
    "Whenever Bob attacks alone, return him to his owner's hand. If you do, each opponent loses 2 life and you gain 2 life."
  ]

def boomerangBladeFlinger : CardDef :=
  fromOracle [
    "Boomerang, Blade Flinger",
    "{1}{B}",
    "Legendary Creature — Human Villain",
    "1/3",
    "Whenever Boomerang attacks, he deals 1 damage to each opponent and you gain 1 life."
  ]

def bountifulPromenade : CardDef :=
  fromOracle [
    "Bountiful Promenade",
    "Land",
    "This land enters tapped unless you have two or more opponents.",
    "{T}: Add {G} or {W}."
  ]

def bovineIntervention : CardDef :=
  fromOracle [
    "Bovine Intervention",
    "{1}{W}",
    "Instant",
    "Destroy target artifact or creature. Its controller creates a 2/2 white Ox creature token."
  ]

def brawnAmadeusCho : CardDef :=
  fromOracle [
    "Brawn, Amadeus Cho",
    "{1}{G/U}",
    "Legendary Creature — Gamma Scientist Hero",
    "1/1",
    "When Brawn enters, draw a card.",
    "Power-up — {4}{G/U}: Put a +1/+1 counter on Brawn for each card in your hand. (Activate each power-up ability only once. Reduce the cost by his mana cost if he entered this turn.)"
  ]

def buckyBarnesEagerAlly : CardDef :=
  fromOracle [
    "Bucky Barnes, Eager Ally",
    "{1}{W}",
    "Legendary Creature — Human Soldier Hero",
    "2/2",
    "Vigilance",
    "When Bucky Barnes dies, look at the top four cards of your library. You may reveal an Equipment, Hero, or Soldier card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def bushmasterCoiledHenchman : CardDef :=
  fromOracle [
    "Bushmaster, Coiled Henchman",
    "{1}{G}",
    "Legendary Creature — Snake Human Villain",
    "2/1",
    "Deathtouch",
    "Each other creature you control with a +1/+1 counter on it has deathtouch."
  ]

def captainAmericasMotorcycle : CardDef :=
  fromOracle [
    "Captain America's Motorcycle",
    "{1}{R}",
    "Artifact — Vehicle",
    "3/1",
    "Flash",
    "When this Vehicle enters, target creature or Vehicle gets +2/+0 until end of turn.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def captainAmericaLiberator : CardDef :=
  fromOracle [
    "Captain America, Liberator",
    "{3}{W}{W}",
    "Legendary Creature — Human Soldier Hero",
    "5/5",
    "When Captain America enters, you may search your library for an Equipment card with mana value 3 or less, put it onto the battlefield, then shuffle.",
    "Whenever Captain America attacks, for each Equipment attached to him, create a 1/1 white Soldier creature token."
  ]

def captainAmericaSkybound : CardDef :=
  fromOracle [
    "Captain America, Skybound",
    "{3}{W}{W}",
    "Legendary Creature — Human Soldier Hero",
    "3/5",
    "Flying, vigilance",
    "Battalion — Whenever Captain America and at least two other creatures attack, put a +1/+1 counter on each attacking creature. They gain indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy them.)"
  ]

def captainAmericaSteveRogers : CardDef :=
  fromOracle [
    "Captain America, Steve Rogers",
    "{3}{W}{W}",
    "Legendary Creature — Human Soldier Hero",
    "4/4",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "Whenever Captain America attacks, put a +1/+1 counter on another target creature you control. That creature gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def captainAmericaTeamLeader : CardDef :=
  fromOracle [
    "Captain America, Team Leader",
    "{R}{W}{U}",
    "Legendary Creature — Human Soldier Hero",
    "3/3",
    "Whenever another Hero you control enters, it gains vigilance and haste until end of turn. Put a +1/+1 counter on that Hero and a +1/+1 counter on Captain America."
  ]

def captainAmericaUnbowed : CardDef :=
  fromOracle [
    "Captain America, Unbowed",
    "{3}{W}",
    "Legendary Creature — Human Soldier Hero",
    "3/4",
    "Flash",
    "When Captain America enters, Soldiers and Heroes you control gain indestructible until end of turn."
  ]

def captainMarvelApexAvenger : CardDef :=
  fromOracle [
    "Captain Marvel, Apex Avenger",
    "{5}{R}{W}",
    "Legendary Creature — Human Kree Hero",
    "4/4",
    "Flying, double strike, indestructible",
    "Whenever you put one or more counters on another creature, if it's not a Kree, you may put the same number and kind of counters on Captain Marvel."
  ]

def captainMarvelShootingStar : CardDef :=
  fromOracle [
    "Captain Marvel, Shooting Star",
    "{5}{W}{W}",
    "Legendary Creature — Human Kree Hero",
    "6/6",
    "Flying",
    "Whenever Captain Marvel enters or attacks, exile up to one target creature. That creature's controller gains life equal to its power.",
    "Whenever a creature other than Captain Marvel is exiled from the battlefield, you gain life equal to its power."
  ]

def captainsDefense : CardDef :=
  fromOracle [
    "Captain's Defense",
    "{W}",
    "Instant",
    "Target blocking creature gets +2/+2 until end of turn.",
    "Draw a card."
  ]

def chameleonMasterOfDisguise : CardDef :=
  fromOracle [
    "Chameleon, Master of Disguise",
    "{3}{U}",
    "Legendary Creature — Human Shapeshifter Villain",
    "2/3",
    "You may have Chameleon enter as a copy of a creature you control, except his name is Chameleon, Master of Disguise.",
    "Mayhem {2}{U} (You may cast this card from your graveyard for {2}{U} if you discarded it this turn. Timing rules still apply.)"
  ]

def chaseSteinRunaway : CardDef :=
  fromOracle [
    "Chase Stein, Runaway",
    "{1}{R}",
    "Legendary Creature — Human Hero",
    "2/2",
    "{T}, Discard a card: Exile the top card of your library. Until the end of your next turn, you may play that card."
  ]

def cinderGlade : CardDef :=
  fromOracle [
    "Cinder Glade",
    "Land — Mountain Forest",
    "({T}: Add {R} or {G}.)",
    "This land enters tapped unless you control two or more basic lands."
  ]

def citizenVHelmutZemo : CardDef :=
  fromOracle [
    "Citizen V, Helmut Zemo",
    "{2}{B}",
    "Legendary Creature — Human Noble Villain",
    "2/2",
    "Lifelink",
    "Whenever you gain life, put a +1/+1 counter on each Villain you control."
  ]

def cityPigeon : CardDef :=
  fromOracle [
    "City Pigeon",
    "{W}",
    "Creature — Bird",
    "1/1",
    "Flying",
    "When this creature leaves the battlefield, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def cleansingNova : CardDef :=
  fromOracle [
    "Cleansing Nova",
    "{3}{W}{W}",
    "Sorcery",
    "Choose one —",
    "• Destroy all creatures.",
    "• Destroy all artifacts and enchantments."
  ]

def cleverConcealment : CardDef :=
  fromOracle [
    "Clever Concealment",
    "{2}{W}{W}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Any number of target nonland permanents you control phase out. (Treat them and anything attached to them as though they don't exist until your next turn.)"
  ]

def collectiveEffort : CardDef :=
  fromOracle [
    "Collective Effort",
    "{1}{W}{W}",
    "Sorcery",
    "Escalate—Tap an untapped creature you control. (Pay this cost for each mode chosen beyond the first.)",
    "Choose one or more —",
    "• Destroy target creature with power 4 or greater.",
    "• Destroy target enchantment.",
    "• Put a +1/+1 counter on each creature target player controls."
  ]

def collectorsCase : CardDef :=
  fromOracle [
    "Collector's Case",
    "{1}{U}",
    "Artifact",
    "When this artifact enters, tap up to one target creature and put two stun counters on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "{3}{U}, {T}: Tap target creature."
  ]

def colossalCollision : CardDef :=
  fromOracle [
    "Colossal Collision",
    "{3}{G}",
    "Sorcery",
    "Put a +1/+1 counter on target creature you control. Then that creature deals damage equal to its power to target creature an opponent controls.",
    "Basic landcycling {2} ({2}, Discard this card: Search your library for a basic land card, reveal it, put it into your hand, then shuffle.)"
  ]

def colossusSteelStalwart : CardDef :=
  fromOracle [
    "Colossus, Steel Stalwart",
    "{4}{G}",
    "Legendary Creature — Mutant Hero",
    "4/5",
    "During your turn, Colossus has indestructible. (Damage and effects that say \"destroy\" don't destroy him.)",
    "Other Mutants you control get +1/+1."
  ]

def commonCrook : CardDef :=
  fromOracle [
    "Common Crook",
    "{1}{B}",
    "Creature — Human Rogue Villain",
    "2/2",
    "When this creature dies, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def communeWithDinosaurs : CardDef :=
  fromOracle [
    "Commune with Dinosaurs",
    "{G}",
    "Sorcery",
    "Look at the top five cards of your library. You may reveal a Dinosaur or land card from among them and put it into your hand. Put the rest on the bottom of your library in any order."
  ]

def concentratedFire : CardDef :=
  fromOracle [
    "Concentrated Fire",
    "{3}{R}",
    "Instant",
    "Concentrated Fire deals 5 damage to target creature."
  ]

def conduitOfWorlds : CardDef :=
  fromOracle [
    "Conduit of Worlds",
    "{2}{G}{G}",
    "Artifact",
    "You may play lands from your graveyard.",
    "{T}: Choose target nonland permanent card in your graveyard. If you haven't cast a spell this turn, you may cast that card. If you do, you can't cast additional spells this turn. Activate only as a sorcery."
  ]

def containmentConstruct : CardDef :=
  fromOracle [
    "Containment Construct",
    "{2}",
    "Artifact Creature — Construct",
    "2/1",
    "Whenever you discard a card, you may exile that card from your graveyard. If you do, you may play that card this turn."
  ]

def contractHero : CardDef :=
  fromOracle [
    "Contract Hero",
    "{2}{R}",
    "Creature — Human Mercenary Hero",
    "2/3",
    "When this creature enters, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Whenever this creature attacks, you may sacrifice an artifact or discard a card. If you do, this creature gets +2/+0 until end of turn."
  ]

def cosmicCrucible : CardDef :=
  fromOracle [
    "Cosmic Crucible",
    "{4}{G}{U}",
    "Enchantment",
    "At the beginning of your first main phase, add four mana in any combination of colors.",
    "Whenever you cast a noncreature spell, you may copy it. You may choose new targets for the copy. Do this only once each turn. (A copy of a permanent spell becomes a token.)"
  ]

def costumeCloset : CardDef :=
  fromOracle [
    "Costume Closet",
    "{1}{W}",
    "Artifact",
    "This artifact enters with two +1/+1 counters on it.",
    "{T}: Move a +1/+1 counter from this artifact onto target creature you control. Activate only as a sorcery.",
    "Whenever a modified creature you control leaves the battlefield, put a +1/+1 counter on this artifact. (Equipment, Auras you control, and counters are modifications.)"
  ]

def councilOfReeds : CardDef :=
  fromOracle [
    "Council of Reeds",
    "{2}{U}",
    "Legendary Creature — Human Scientist Hero",
    "2/2",
    "The \"legend rule\" doesn't apply to creatures you control.",
    "At the beginning of combat on your turn, if you've cast a noncreature spell this turn, create a token that's a copy of Council of Reeds."
  ]

def countNefaria : CardDef :=
  fromOracle [
    "Count Nefaria",
    "{6}{B}",
    "Legendary Creature — Human Villain",
    "6/6",
    "This spell costs {3} less to cast if you've sacrificed a permanent this turn.",
    "Flying"
  ]

def covetedJewel : CardDef :=
  fromOracle [
    "Coveted Jewel",
    "{6}",
    "Artifact",
    "When this artifact enters, draw three cards.",
    "{T}: Add three mana of any one color.",
    "Whenever one or more creatures an opponent controls attack you and aren't blocked, that player draws three cards and gains control of this artifact. Untap it."
  ]

def criminalEnterprise : CardDef :=
  fromOracle [
    "Criminal Enterprise",
    "{2}{B}",
    "Enchantment",
    "When this enchantment enters, create a 2/1 black Villain creature token with menace. (It can't be blocked except by two or more creatures.)",
    "Whenever a Villain you control dies, this enchantment deals 1 damage to each opponent and you gain 1 life."
  ]

def crimsonCowlMasterOfEvil : CardDef :=
  fromOracle [
    "Crimson Cowl, Master of Evil",
    "{2}{B}",
    "Legendary Creature — Human Villain",
    "1/3",
    "Whenever one or more nontoken Villains you control attack a player, you create a 2/1 black Villain creature token with menace. (It can't be blocked except by two or more creatures.)"
  ]

def crossoverCollaboration : CardDef :=
  fromOracle [
    "Crossover Collaboration",
    "{2}{R}",
    "Instant",
    "Teamwork 2 (As an additional cost to cast this spell, you may tap any number of creatures you control with total power 2 or more.)",
    "Exile the top two cards of your library. Until the end of your next turn, you may play those cards. If this spell was cast using teamwork, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def crumblingNecropolis : CardDef :=
  fromOracle [
    "Crumbling Necropolis",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U}, {B}, or {R}."
  ]

def crystalInhumanPrincess : CardDef :=
  fromOracle [
    "Crystal, Inhuman Princess",
    "{1}{R}{G}",
    "Legendary Creature — Inhuman Noble Hero",
    "2/3",
    "Flying",
    "Whenever you cast a noncreature spell, Crystal deals X damage to each opponent, where X is the number of colors that spell is.",
    "{T}: Add {R}, {G}, {W}, or {U}."
  ]

def cutADeal : CardDef :=
  fromOracle [
    "Cut a Deal",
    "{2}{W}",
    "Sorcery",
    "Each opponent draws a card, then you draw a card for each opponent who drew a card this way."
  ]

def dailyBugleNewspaper : CardDef :=
  fromOracle [
    "Daily Bugle Newspaper",
    "{2}",
    "Artifact",
    "{2}, {T}: Draw a card, then discard a card. Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def dailyBugleReporters : CardDef :=
  fromOracle [
    "Daily Bugle Reporters",
    "{3}{W}",
    "Creature — Human Citizen",
    "2/3",
    "When this creature enters, choose one —",
    "• Puff Piece — Put a +1/+1 counter on each of up to two target creatures.",
    "• Investigative Journalism — Return target creature card with mana value 2 or less from your graveyard to your hand."
  ]

def damoclesBaseSwordOfKang : CardDef :=
  fromOracle [
    "Damocles Base, Sword of Kang",
    "{4}{B}",
    "Legendary Artifact — Vehicle",
    "5/5",
    "Flying, deathtouch",
    "Whenever Damocles Base deals combat damage to a player, that player faces a villainous choice — They sacrifice a nontoken creature of their choice, or they lose 2 life and you draw two cards.",
    "Crew 3"
  ]

def daredevilsBillyClub : CardDef :=
  fromOracle [
    "Daredevil's Billy Club",
    "{1}{R}",
    "Artifact — Equipment",
    "When this Equipment enters, it deals 2 damage to any target and 1 damage to you.",
    "Equipped creature gets +1/+0 and has menace. (It can't be blocked except by two or more creatures.)",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def daredevilFearlessFighter : CardDef :=
  fromOracle [
    "Daredevil, Fearless Fighter",
    "{2}{R}",
    "Legendary Creature — Human Hero",
    "3/3",
    "Whenever a source you control deals damage to you, Daredevil deals that much damage to target opponent.",
    "Whenever Daredevil attacks, exile the top card of your library. Daredevil deals damage to you equal to that card's mana value. You may play it this turn."
  ]

def darwinAdaptiveMutant : CardDef :=
  fromOracle [
    "Darwin, Adaptive Mutant",
    "{1}{G}",
    "Legendary Creature — Mutant Hero",
    "2/1",
    "Evolve (Whenever a creature you control enters, if that creature has greater power or toughness than this creature, put a +1/+1 counter on this creature.)",
    "Remove two +1/+1 counters from Darwin: He gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy him.)"
  ]

def daughterOfTheDeep : CardDef :=
  fromOracle [
    "Daughter of the Deep",
    "{1}{U}",
    "Creature — Merfolk Noble",
    "2/1",
    "Whenever you draw your second card each turn, create a 1/1 blue Merfolk creature token.",
    "{U}, {T}: Target Merfolk can't be blocked this turn."
  ]

def deadlyDispute : CardDef :=
  fromOracle [
    "Deadly Dispute",
    "{1}{B}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice an artifact or creature.",
    "Draw two cards and create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def deepAnalysis : CardDef :=
  fromOracle [
    "Deep Analysis",
    "{3}{U}",
    "Sorcery",
    "Target player draws two cards.",
    "Flashback—{1}{U}, Pay 3 life. (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def destroyEvil : CardDef :=
  fromOracle [
    "Destroy Evil",
    "{1}{W}",
    "Instant",
    "Choose one —",
    "• Destroy target creature with toughness 4 or greater.",
    "• Destroy target enchantment."
  ]

def devilDinosaur : CardDef :=
  fromOracle [
    "Devil Dinosaur",
    "{2}{G}{G}",
    "Legendary Creature — Dinosaur",
    "5/5",
    "Trample",
    "Other Dinosaurs you control get +1/+1 and have hexproof. (They can't be the targets of spells or abilities your opponents control.)"
  ]

def directorNickFury : CardDef :=
  fromOracle [
    "Director Nick Fury",
    "{U}{R}{W}",
    "Legendary Creature — Human Spy Hero",
    "2/4",
    "Hero spells you cast cost {1} less to cast.",
    "Whenever you attack, look at the top four cards of your library. You may reveal a Hero card from among them and put that card into your hand. Put the rest on the bottom of your library in a random order."
  ]

def dismantlingWave : CardDef :=
  fromOracle [
    "Dismantling Wave",
    "{2}{W}",
    "Sorcery",
    "For each opponent, destroy up to one target artifact or enchantment that player controls.",
    "Cycling {6}{W}{W} ({6}{W}{W}, Discard this card: Draw a card.)",
    "When you cycle this card, destroy all artifacts and enchantments."
  ]

def dismissiveDenial : CardDef :=
  fromOracle [
    "Dismissive Denial",
    "{2}{U}{U}",
    "Instant",
    "Counter target spell.",
    "Basic landcycling {2} ({2}, Discard this card: Search your library for a basic land card, reveal it, put it into your hand, then shuffle.)"
  ]

def divineVisitation : CardDef :=
  fromOracle [
    "Divine Visitation",
    "{3}{W}{W}",
    "Enchantment",
    "If one or more creature tokens would be created under your control, that many 4/4 white Angel creature tokens with flying and vigilance are created instead."
  ]

def docOcksHenchmen : CardDef :=
  fromOracle [
    "Doc Ock's Henchmen",
    "{2}{U}",
    "Creature — Human Villain",
    "2/1",
    "Flash",
    "Whenever this creature attacks, it connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on this creature.)"
  ]

def docOckSinisterScientist : CardDef :=
  fromOracle [
    "Doc Ock, Sinister Scientist",
    "{4}{U}",
    "Legendary Creature — Human Scientist Villain",
    "4/5",
    "As long as there are eight or more cards in your graveyard, Doc Ock has base power and toughness 8/8.",
    "As long as you control another Villain, Doc Ock has hexproof. (He can't be the target of spells or abilities your opponents control.)"
  ]

def doctorDoomKingOfLatveria : CardDef :=
  fromOracle [
    "Doctor Doom, King of Latveria",
    "{1}{U}{B}{R}",
    "Legendary Creature — Human Noble Villain",
    "3/3",
    "Whenever you discard one or more land cards, each opponent loses 2 life.",
    "At the beginning of combat on your turn, target Villain you control gains menace until end of turn. It connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on that creature.)"
  ]

def doctorDoomUnrivaled : CardDef :=
  fromOracle [
    "Doctor Doom, Unrivaled",
    "{2}{B}{B}",
    "Legendary Creature — Human Sorcerer Villain",
    "4/4",
    "Lifelink",
    "{T}: You draw a card and lose 1 life. Then if your library has no cards in it, you win the game. (You win even if you have 0 life or didn't draw a card.)"
  ]

def doctorJaneFoster : CardDef :=
  fromOracle [
    "Doctor Jane Foster",
    "{3}{W}",
    "Legendary Creature — Human Doctor",
    "2/3",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "When Doctor Jane Foster enters, return target creature card with mana value 3 or less from your graveyard to your hand. If you gained life this turn, return that card to the battlefield instead."
  ]

def doctorSpectrum : CardDef :=
  fromOracle [
    "Doctor Spectrum",
    "{3}{W}{W}",
    "Legendary Creature — Human Hero",
    "3/3",
    "Flying",
    "When Doctor Spectrum enters, choose one —",
    "• Create a 0/4 colorless Wall creature token with defender.",
    "• Put a +1/+1 counter on each other Hero you control.",
    "• Destroy target enchantment."
  ]

def doctorStrangeSurgeon : CardDef :=
  fromOracle [
    "Doctor Strange, Surgeon",
    "{4}{W}",
    "Legendary Creature — Human Doctor Hero",
    "2/5",
    "Lifelink",
    "If you would gain life, you gain twice that much life instead.",
    "At the beginning of each combat, if you have at least 10 life more than your starting life total, creatures you control get +2/+2 and gain vigilance until end of turn."
  ]

def donaldBlakeGuiseOfThor : CardDef :=
  fromOracle [
    "Donald Blake, Guise of Thor",
    "{1}{W}",
    "Legendary Creature — Human Doctor",
    "1/3",
    "Lifelink",
    "Power-up — {4}{W}{W}: Put two +1/+1 counters and a flying counter on Donald Blake. He becomes a God Warrior Hero. (He loses all other creature types. Activate each power-up ability only once. Reduce the cost by his mana cost if he entered this turn.)"
  ]

def doomBlade : CardDef :=
  fromOracle [
    "Doom Blade",
    "{1}{B}",
    "Instant",
    "Destroy target nonblack creature."
  ]

def doomsServoGuards : CardDef :=
  fromOracle [
    "Doom's Servo-Guards",
    "{1}{B}",
    "Artifact Creature — Robot Villain",
    "2/2",
    "When this creature enters, you gain 2 life and mill two cards. (Put the top two cards of your library into your graveyard.)"
  ]

def doomsTimePlatform : CardDef :=
  fromOracle [
    "Doom's Time Platform",
    "{4}",
    "Artifact",
    "Whenever you attack, exile target nonland card from your graveyard with two time counters on it. If it doesn't have suspend, it gains suspend. (At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost. If it's a creature, it has haste.)"
  ]

def doombotHarbinger : CardDef :=
  fromOracle [
    "Doombot Harbinger",
    "{2}{B}",
    "Artifact Creature — Robot Villain",
    "2/1",
    "Flying",
    "When this creature enters, you may mill four cards. (You may put the top four cards of your library into your graveyard.)",
    "When this creature dies, you may exile this card. When you do, return target creature card from your graveyard to your hand."
  ]

def doomfall : CardDef :=
  fromOracle [
    "Doomfall",
    "{2}{B}",
    "Sorcery",
    "Choose one —",
    "• Target opponent exiles a creature they control.",
    "• Target opponent reveals their hand. You choose a nonland card from it. Exile that card."
  ]

def doorman : CardDef :=
  fromOracle [
    "Doorman",
    "{1}{G}",
    "Legendary Creature — Mutant Hero",
    "2/3",
    "{T}: Until end of turn, target creature can't be blocked by creatures with power 2 or less and/or Walls."
  ]

def doraMilajeElite : CardDef :=
  fromOracle [
    "Dora Milaje Elite",
    "{1}{W}",
    "Creature — Human Warrior",
    "2/2",
    "First strike",
    "When this creature enters, if an opponent controls more lands than you, create a tapped Vibranium token. (It's an artifact with indestructible and \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")",
    "Sacrifice this creature: Legendary permanents you control gain indestructible until end of turn."
  ]

def dragonManReformedRobot : CardDef :=
  fromOracle [
    "Dragon Man, Reformed Robot",
    "{2}{W}{U}",
    "Legendary Artifact Creature — Dragon Robot",
    "*/5",
    "Flying",
    "Dragon Man's power is equal to the greatest mana value among noncreature permanents you control and noncreature cards in your graveyard.",
    "You may cast this card from your graveyard by discarding a card in addition to paying its other costs."
  ]

def eerieGravestone : CardDef :=
  fromOracle [
    "Eerie Gravestone",
    "{2}",
    "Artifact",
    "When this artifact enters, draw a card.",
    "{1}{B}, Sacrifice this artifact: Mill four cards. You may put a creature card from among them into your hand. (To mill four cards, put the top four cards of your library into your graveyard.)"
  ]

def elektraFemmeFatale : CardDef :=
  fromOracle [
    "Elektra, Femme Fatale",
    "{3}{R}",
    "Legendary Creature — Human Assassin Hero",
    "3/2",
    "When Elektra enters, you may have her deal 2 damage to you. When you do, she deals 4 damage to target creature."
  ]

def endlessRanksOfHYDRA : CardDef :=
  fromOracle [
    "Endless Ranks of HYDRA",
    "{3}{B}",
    "Sorcery",
    "For each opponent, you create a 2/1 black Villain creature token with menace.",
    "Whenever your commander enters or attacks, you may pay {1}{B}. If you do, return this card from your graveyard to your hand."
  ]

def everettKRossHaplessAttache : CardDef :=
  fromOracle [
    "Everett K. Ross, Hapless Attaché",
    "{2}{W}",
    "Legendary Creature — Human Advisor",
    "1/3",
    "Commander creatures you control get +1/+1 and have lifelink.",
    "Whenever an opponent attacks you with two or more creatures, draw a card."
  ]

def experimentalArmor : CardDef :=
  fromOracle [
    "Experimental Armor",
    "{2}{R}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 and has flying and haste. (It can't be blocked except by creatures with flying or reach. It can attack and {T} as soon as it comes under your control.)",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def extractPower : CardDef :=
  fromOracle [
    "Extract Power",
    "{5}{U}",
    "Sorcery",
    "Look at the top card of each player's library, then exile those cards face down. You may play them without paying their mana costs for as long as they remain exiled."
  ]

def extremisElite : CardDef :=
  fromOracle [
    "Extremis Elite",
    "{1}{R}",
    "Creature — Human Mercenary Villain",
    "2/2",
    "Power-up — {4}{R}: Put two +1/+1 counters on this creature. It deals 1 damage to any target. (Activate each power-up ability only once. Reduce the cost by its mana cost if it entered this turn.)"
  ]

def falconAndRedwing : CardDef :=
  fromOracle [
    "Falcon and Redwing",
    "{2}{W}",
    "Legendary Creature — Human Bird Hero",
    "1/2",
    "Flying",
    "Whenever Falcon and Redwing deal combat damage to a player, create that many 1/1 white Bird creature tokens with flying, then put a +1/+1 counter on Falcon and Redwing."
  ]

def falconJoaquinTorres : CardDef :=
  fromOracle [
    "Falcon, Joaquin Torres",
    "{2}{W}",
    "Legendary Creature — Bird Human Hero",
    "2/2",
    "Flying, lifelink",
    "Battalion — Whenever Falcon and at least two other creatures attack, put a +1/+1 counter on him and scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def fallToEarth : CardDef :=
  fromOracle [
    "Fall to Earth",
    "{4}{W}",
    "Instant",
    "Exile target creature. Each player gains 3 life.",
    "Basic landcycling {2} ({2}, Discard this card: Search your library for a basic land card, reveal it, put it into your hand, then shuffle.)"
  ]

def fantasticBounce : CardDef :=
  fromOracle [
    "Fantastic Bounce",
    "{3}{U}",
    "Sorcery",
    "This spell costs {2} less to cast if it targets a tapped creature.",
    "Return target nonland permanent to its owner's hand.",
    "Draw a card."
  ]

def fantasticElasticity : CardDef :=
  fromOracle [
    "Fantastic Elasticity",
    "{2}{U}",
    "Sorcery",
    "Choose one —",
    "• Return target nonland permanent to its owner's hand.",
    "• Return target instant or sorcery card from your graveyard to your hand.",
    "Rebound (If you cast this spell from your hand, exile it as it resolves. At the beginning of your next upkeep, you may cast this card from exile without paying its mana cost.)"
  ]

def feralFerocity : CardDef :=
  fromOracle [
    "Feral Ferocity",
    "{1}{G}",
    "Instant",
    "Target creature gets +4/+4 until end of turn."
  ]

def fightForTheThrone : CardDef :=
  fromOracle [
    "Fight for the Throne",
    "{1}{G}",
    "Instant",
    "Put a +1/+1 counter on target creature you control. Then it fights target creature an opponent controls. When the creature an opponent controls dies this turn, if you control your commander, you become the monarch."
  ]

def firebirdBlazingRanger : CardDef :=
  fromOracle [
    "Firebird, Blazing Ranger",
    "{2}{R}",
    "Legendary Creature — Human Ranger Hero",
    "1/3",
    "Flying",
    "Whenever Firebird attacks, other attacking creatures get +X/+0 until end of turn, where X is Firebird's power."
  ]

def firstFamily : CardDef :=
  fromOracle [
    "First Family",
    "{2}{G}{U}",
    "Instant",
    "You draw X cards and gain X life, where X is the number of colors among permanents you control and spells you've cast this turn."
  ]

def fixerTechnoTerror : CardDef :=
  fromOracle [
    "Fixer, Techno Terror",
    "{1}{B}",
    "Legendary Creature — Human Artificer Villain",
    "2/1",
    "{T}, Pay 2 life: Draw a card. Activate only if an artifact entered the battlefield under your control this turn."
  ]

def flameOn : CardDef :=
  fromOracle [
    "Flame On!",
    "{4}{R}",
    "Sorcery",
    "Put X +1/+1 counters on target creature, where X is the number of noncreature, nonland cards in your graveyard. It gains flying until end of turn.",
    "Rebound (If you cast this spell from your hand, exile it as it resolves. At the beginning of your next upkeep, you may cast this card from exile without paying its mana cost.)"
  ]

def flashThompsonSpiderFan : CardDef :=
  fromOracle [
    "Flash Thompson, Spider-Fan",
    "{1}{W}",
    "Legendary Creature — Human Citizen",
    "2/2",
    "Flash",
    "When Flash Thompson enters, choose one or both —",
    "• Heckle — Tap target creature.",
    "• Hero Worship — Untap target creature."
  ]

def flatman : CardDef :=
  fromOracle [
    "Flatman",
    "{3}{G}",
    "Legendary Creature — Mutant Hero",
    "1/10",
    "Origami-Fu — {2}{G}: Switch Flatman's power and toughness until end of turn."
  ]

def fleecemaneLion : CardDef :=
  fromOracle [
    "Fleecemane Lion",
    "{G}{W}",
    "Creature — Cat",
    "3/3",
    "{3}{G}{W}: Monstrosity 1. (If this creature isn't monstrous, put a +1/+1 counter on it and it becomes monstrous.)",
    "As long as this creature is monstrous, it has hexproof and indestructible."
  ]

def floraColossus : CardDef :=
  fromOracle [
    "Flora Colossus",
    "{5}{G}{G}",
    "Creature — Treefolk",
    "*/*",
    "Hexproof (This creature can't be the target of spells or abilities your opponents control.)",
    "Flora Colossus's power and toughness are each equal to the number of lands you control."
  ]

def flyingDrone : CardDef :=
  fromOracle [
    "Flying Drone",
    "{1}{U}",
    "Artifact Creature — Robot Scout",
    "1/2",
    "Flying, vigilance",
    "{1}{U}, {T}: Draw a card, then discard a card. This ability costs {1}{U} less to activate if another creature with flying entered the battlefield under your control this turn."
  ]

def flyingOctobot : CardDef :=
  fromOracle [
    "Flying Octobot",
    "{1}{U}",
    "Artifact Creature — Robot Villain",
    "1/1",
    "Flying",
    "Whenever another Villain you control enters, put a +1/+1 counter on this creature. This ability triggers only once each turn."
  ]

def foggyNelsonOnRetainer : CardDef :=
  fromOracle [
    "Foggy Nelson, On Retainer",
    "{2}{W}",
    "Legendary Creature — Human Advisor",
    "1/3",
    "Flash",
    "When Foggy Nelson enters, put a +1/+1 counter on another target creature you control. It gains hexproof until end of turn. (It can't be the target of spells or abilities your opponents control.)"
  ]

def fogwellsGym : CardDef :=
  fromOracle [
    "Fogwell's Gym",
    "Land",
    "{T}: Add {R}. This land deals 1 damage to you.",
    "{2}{R}, {T}, Discard a card: Draw a card."
  ]

def folkHero : CardDef :=
  fromOracle [
    "Folk Hero",
    "{1}{W}",
    "Legendary Enchantment — Background",
    "Commander creatures you own have \"Whenever you cast a spell that shares a creature type with this creature, draw a card. This ability triggers only once each turn.\""
  ]

def franklinRichardsAscendant : CardDef :=
  fromOracle [
    "Franklin Richards, Ascendant",
    "{5}{R}",
    "Legendary Creature — Mutant Hero",
    "6/6",
    "At the beginning of combat on your turn, if you've cast a noncreature spell this turn, discover 6. (Exile cards from the top of your library until you exile a nonland card with mana value 6 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def furiousStrength : CardDef :=
  fromOracle [
    "Furious Strength",
    "{2}{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and has menace. (It can't be blocked except by two or more creatures.)"
  ]

def galactusDevourerOfWorlds : CardDef :=
  fromOracle [
    "Galactus, Devourer of Worlds",
    "{10}",
    "Legendary Creature — Elder Alien",
    "12/12",
    "Flying, trample, indestructible",
    "When Galactus enters, exile target permanent.",
    "Insatiable Hunger — Galactus attacks an opponent with the most life among your opponents each combat if able unless you control a creature named Silver Surfer, Galactus's Herald."
  ]

def gallantCitizen : CardDef :=
  fromOracle [
    "Gallant Citizen",
    "{G/W}{G/W}",
    "Creature — Human Citizen",
    "1/1",
    "When this creature enters, draw a card."
  ]

def galvanicIteration : CardDef :=
  fromOracle [
    "Galvanic Iteration",
    "{U}{R}",
    "Instant",
    "When you next cast an instant or sorcery spell this turn, copy that spell. You may choose new targets for the copy.",
    "Flashback {1}{U}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def gammaGrotesque : CardDef :=
  fromOracle [
    "Gamma Grotesque",
    "{2}{G}",
    "Creature — Gamma Horror Villain",
    "3/3",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Power-up — {4}{G}{G}: Put three +1/+1 counters on this creature. Then draw a card for each creature you control with a counter on it. (Activate each power-up ability only once. Reduce the cost by its mana cost if it entered this turn.)"
  ]

def generalThunderboltRoss : CardDef :=
  fromOracle [
    "General Thunderbolt Ross",
    "{W}",
    "Legendary Creature — Human Soldier",
    "1/1",
    "First strike",
    "Battalion — Whenever General Thunderbolt Ross and at least two other creatures attack, attacking creatures get +1/+0 until end of turn."
  ]

def gertAndOldLaceRunaways : CardDef :=
  fromOracle [
    "Gert and Old Lace, Runaways",
    "{2}{R/G}",
    "Legendary Creature — Human Dinosaur Hero",
    "4/3",
    "Trample (This creature can deal excess combat damage to the player they're attacking.)",
    "When Gert and Old Lace enter, you may discard a card. If you do, search your library for a basic land card, reveal it, put it into your hand, then shuffle."
  ]

def giantManGargantuanGenius : CardDef :=
  fromOracle [
    "Giant-Man, Gargantuan Genius",
    "{3}{G}{G}",
    "Legendary Creature — Human Scientist Hero",
    "6/6",
    "Reach",
    "At the beginning of your first main phase, add {G} for each creature you control with power 4 or greater."
  ]

def giftOfImmortality : CardDef :=
  fromOracle [
    "Gift of Immortality",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "When enchanted creature dies, return that card to the battlefield under its owner's control. Return this card to the battlefield attached to that creature at the beginning of the next end step."
  ]

def gildedLotus : CardDef :=
  fromOracle [
    "Gilded Lotus",
    "{5}",
    "Artifact",
    "{T}: Add three mana of any one color."
  ]

def glamorousGrapplers : CardDef :=
  fromOracle [
    "Glamorous Grapplers",
    "{3}{B}",
    "Creature — Human Performer Villain",
    "3/3",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def gloriousPurpose : CardDef :=
  fromOracle [
    "Glorious Purpose",
    "{1}{U}",
    "Enchantment — Plan",
    "Whenever a creature you control connives, put a +1/+1 counter on that creature and a plan counter on this enchantment.",
    "When the sixth plan counter is put on this enchantment, sacrifice it. If you do, exile the top four cards of your library. You may cast any number of spells from among them without paying their mana costs. Put the rest into your hand."
  ]

def goliathMassManipulator : CardDef :=
  fromOracle [
    "Goliath, Mass Manipulator",
    "{1}{G}",
    "Legendary Creature — Human Scientist Hero",
    "2/2",
    "Reach (This creature can block creatures with flying.)",
    "Power-up — {4}{G}: Put two +1/+1 counters on Goliath. Then draw a card for each creature you control with power 4 or greater. (Activate each power-up ability only once. Reduce the cost by his mana cost if he entered this turn.)"
  ]

def grapeshot : CardDef :=
  fromOracle [
    "Grapeshot",
    "{1}{R}",
    "Sorcery",
    "Grapeshot deals 1 damage to any target.",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn. You may choose new targets for the copies.)"
  ]

def gravitonFundamentalForce : CardDef :=
  fromOracle [
    "Graviton, Fundamental Force",
    "{2}{U}",
    "Legendary Creature — Human Villain",
    "3/3",
    "Whenever you draw your second card each turn, choose one —",
    "• Target creature gains flying until end of turn. (It can't be blocked except by creatures with flying or reach.)",
    "• Tap target creature."
  ]

def greaterGood : CardDef :=
  fromOracle [
    "Greater Good",
    "{2}{G}{G}",
    "Enchantment",
    "Sacrifice a creature: Draw cards equal to the sacrificed creature's power, then discard three cards."
  ]

def greenGoblinBackForMore : CardDef :=
  fromOracle [
    "Green Goblin, Back for More",
    "{3}{B}{B}",
    "Legendary Creature — Goblin Human Villain",
    "4/4",
    "Flying, menace",
    "At the beginning of combat on your turn, you may discard a card. If you do, each opponent discards a card.",
    "Mayhem {3}{B}{B} (You may cast this card from your graveyard for {3}{B}{B} if you discarded it this turn. Timing rules still apply.)"
  ]

def grimReapersScythe : CardDef :=
  fromOracle [
    "Grim Reaper's Scythe",
    "{2}{B}",
    "Legendary Artifact",
    "Whenever one or more creature cards leave your graveyard, create a 2/2 black Zombie creature token.",
    "{3}{B}, {T}, Sacrifice two creatures: Return target creature card from your graveyard to the battlefield with a finality counter on it. Activate only as a sorcery. (If a creature with a finality counter on it would die, exile it instead.)"
  ]

def herbieLovableRobot : CardDef :=
  fromOracle [
    "H.E.R.B.I.E., Lovable Robot",
    "{2}",
    "Legendary Artifact Creature — Robot Scout",
    "1/1",
    "Flying",
    "At the beginning of combat on your turn, if you've cast a noncreature spell this turn, surveil 1.",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color."
  ]

def hydraDisintegrator : CardDef :=
  fromOracle [
    "HYDRA Disintegrator",
    "{4}{B}",
    "Artifact — Equipment",
    "When this Equipment enters, create a 2/1 black Villain creature token with menace, then attach this Equipment to it. (A creature with menace can't be blocked except by two or more creatures.)",
    "Equipped creature gets +3/+3.",
    "Equip {4} ({4}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def hammerOfNazahn : CardDef :=
  fromOracle [
    "Hammer of Nazahn",
    "{4}",
    "Legendary Artifact — Equipment",
    "Whenever Hammer of Nazahn or another Equipment you control enters, you may attach that Equipment to target creature you control.",
    "Equipped creature gets +2/+0 and has indestructible.",
    "Equip {4}"
  ]

def hammerheadMaggiaBoss : CardDef :=
  fromOracle [
    "Hammerhead, Maggia Boss",
    "{1}{B}",
    "Legendary Creature — Human Rogue Villain",
    "2/1",
    "Sacrifice another creature or artifact: Put a +1/+1 counter on Hammerhead."
  ]

def happyHoganBodyguard : CardDef :=
  fromOracle [
    "Happy Hogan, Bodyguard",
    "{5}{U}",
    "Legendary Creature — Human Advisor",
    "3/3",
    "Vigilance",
    "When Happy Hogan enters, the owner of target creature an opponent controls puts it into their library second from the top or on the bottom."
  ]

def happyHoganDauntlessDriver : CardDef :=
  fromOracle [
    "Happy Hogan, Dauntless Driver",
    "{R}",
    "Legendary Creature — Human Pilot",
    "2/1"
  ]

def hatutZerazeStrikeForce : CardDef :=
  fromOracle [
    "Hatut Zeraze Strike Force",
    "{3}{W}",
    "Creature — Human Spy Warrior",
    "2/2",
    "When you cast this spell, copy it for each time you've cast your commander from the command zone this game.",
    "When this creature enters, destroy up to one target artifact or enchantment."
  ]

def hawkeyesShot : CardDef :=
  fromOracle [
    "Hawkeye's Shot",
    "{4}{W}",
    "Sorcery",
    "This spell costs {2} less to cast if it targets a tapped creature.",
    "Exile target creature."
  ]

def hawkeyeAvengingArcher : CardDef :=
  fromOracle [
    "Hawkeye, Avenging Archer",
    "{2}{U}{R}",
    "Legendary Creature — Human Archer Hero",
    "3/4",
    "Reach",
    "Whenever a creature an opponent controls dies, if Hawkeye dealt damage to it this turn, draw a card.",
    "{T}: Hawkeye deals 1 damage to any target."
  ]

def hawkeyeBowslinger : CardDef :=
  fromOracle [
    "Hawkeye, Bowslinger",
    "{2}{W}",
    "Legendary Creature — Human Archer Hero",
    "3/3",
    "Reach, vigilance",
    "Whenever you cast a spell that targets a creature, put a +1/+1 counter on Hawkeye. Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def hawkeyeClintBarton : CardDef :=
  fromOracle [
    "Hawkeye, Clint Barton",
    "{3}{W}",
    "Legendary Creature — Human Archer Hero",
    "3/5",
    "Vigilance (Attacking doesn't cause this creature to tap.)"
  ]

def hawkeyeTrickShot : CardDef :=
  fromOracle [
    "Hawkeye, Trick Shot",
    "{3}{R}",
    "Legendary Creature — Human Archer Hero",
    "3/4",
    "Reach, first strike",
    "Whenever Hawkeye or another Hero you control enters, it deals damage equal to the number of Heroes you control to any target."
  ]

def heartShapedHerb : CardDef :=
  fromOracle [
    "Heart-Shaped Herb",
    "{4}",
    "Artifact",
    "If a source an opponent controls would deal damage to you, prevent 1 of that damage.",
    "{2}, {T}, Sacrifice this artifact: You may sacrifice a creature. If you do, return that card to the battlefield under its owner's control with three +1/+1 counters on it and you become the monarch."
  ]

def helmOfTheHost : CardDef :=
  fromOracle [
    "Helm of the Host",
    "{4}",
    "Legendary Artifact — Equipment",
    "At the beginning of combat on your turn, create a token that's a copy of equipped creature, except the token isn't legendary. That token gains haste.",
    "Equip {5}"
  ]

def helmutZemoMastermind : CardDef :=
  fromOracle [
    "Helmut Zemo, Mastermind",
    "{2}{U}",
    "Legendary Creature — Human Noble Villain",
    "2/2",
    "Whenever Helmut Zemo attacks, you may cast target instant or sorcery card with mana value less than or equal to his power from your graveyard. If that spell would be put into your graveyard, exile it instead. If you cast a spell this way, put a +1/+1 counter on Helmut Zemo."
  ]

def herculesOlympianHero : CardDef :=
  fromOracle [
    "Hercules, Olympian Hero",
    "{3}{W}{W}",
    "Legendary Creature — Demigod Warrior Hero",
    "3/3",
    "Whenever Hercules attacks, put a +1/+1 counter on him. He gains indestructible until end of turn.",
    "Whenever Hercules is dealt damage for the first time each turn, put that many +1/+1 counters on him. (He must survive the damage to get the counters.)"
  ]

def herosBlade : CardDef :=
  fromOracle [
    "Hero's Blade",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+2.",
    "Whenever a legendary creature you control enters, you may attach this Equipment to it.",
    "Equip {4} ({4}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def heroesForHire : CardDef :=
  fromOracle [
    "Heroes for Hire",
    "{3}{R}{R}",
    "Enchantment",
    "When this enchantment enters, create three Treasure tokens. (They're artifacts with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Sacrifice a Treasure: Exile the top card of your library. You may play it this turn."
  ]

def heroesHangout : CardDef :=
  fromOracle [
    "Heroes' Hangout",
    "{R}",
    "Sorcery",
    "Choose one —",
    "• Date Night — Exile the top two cards of your library. Choose one of them. Until the end of your next turn, you may play that card.",
    "• Patrol Night — One or two target creatures each get +1/+0 and gain first strike until end of turn."
  ]

def heroicReturn : CardDef :=
  fromOracle [
    "Heroic Return",
    "{5}{W}",
    "Instant",
    "This spell costs {2} less to cast if a creature is attacking you.",
    "Return target creature card from your graveyard to the battlefield. If a Hero enters this way, it enters with two additional +1/+1 counters on it."
  ]

def heroicSacrifice : CardDef :=
  fromOracle [
    "Heroic Sacrifice",
    "{1}{W}",
    "Instant",
    "Choose target creature you control. Until end of turn, all damage that would be dealt to you and creatures you control is dealt to the chosen creature instead (if it's still on the battlefield). When that creature dies this turn, put its counters on up to one target creature you control and draw a card."
  ]

def heroicTeamwork : CardDef :=
  fromOracle [
    "Heroic Teamwork",
    "{2}{W}",
    "Instant",
    "Teamwork 3 (As an additional cost to cast this spell, you may tap any number of creatures you control with total power 3 or more.)",
    "One or two target creatures each get +2/+1 until end of turn. If this spell was cast using teamwork, draw a card."
  ]

def hitMonkey : CardDef :=
  fromOracle [
    "Hit-Monkey",
    "{3}{G}",
    "Legendary Creature — Monkey Assassin",
    "3/3",
    "This spell can't be countered.",
    "Reach, vigilance, deathtouch, hexproof, haste"
  ]

def hobgoblinMantledMarauder : CardDef :=
  fromOracle [
    "Hobgoblin, Mantled Marauder",
    "{1}{R}",
    "Legendary Creature — Goblin Human Villain",
    "1/2",
    "Flying, haste",
    "Whenever you discard a card, Hobgoblin gets +2/+0 until end of turn."
  ]

def hulksThunderclap : CardDef :=
  fromOracle [
    "Hulk's Thunderclap",
    "{1}{G}",
    "Sorcery",
    "As an additional cost to cast this spell, you may behold a Gamma creature. (You may choose a Gamma creature you control or reveal a Gamma creature card from your hand.)",
    "Target creature you control deals damage equal to its power to another target creature. If this spell's additional cost was paid, destroy target noncreature artifact or noncreature enchantment."
  ]

def hulkAlwaysAngry : CardDef :=
  fromOracle [
    "Hulk, Always Angry",
    "{5}{R}{R}",
    "Legendary Creature — Gamma Berserker Hero",
    "9/9",
    "Trample",
    "When Hulk enters, destroy all artifacts.",
    "Hulk attacks each combat if able."
  ]

def hulkBruceBanner : CardDef :=
  fromOracle [
    "Hulk, Bruce Banner",
    "{3}{R}{R}",
    "Legendary Creature — Gamma Berserker Hero",
    "7/4",
    "Trample (This creature can deal excess combat damage to the player he's attacking.)"
  ]

def hulkBrutalBrawler : CardDef :=
  fromOracle [
    "Hulk, Brutal Brawler",
    "{2}{G}{G}",
    "Legendary Creature — Gamma Berserker Hero",
    "4/4",
    "Hulk attacks each combat if able.",
    "Whenever Hulk attacks, put a +1/+1 counter on each other creature you control."
  ]

def hulkStrongestThereIs : CardDef :=
  fromOracle [
    "Hulk, Strongest There Is",
    "{2}{G}{G}",
    "Legendary Creature — Gamma Berserker Hero",
    "3/3",
    "Trample",
    "Hulk enters with a +1/+1 counter on him.",
    "At the beginning of your upkeep, double the number of +1/+1 counters on each Gamma creature you control."
  ]

def hulkbusterArmor : CardDef :=
  fromOracle [
    "Hulkbuster Armor",
    "{4}",
    "Legendary Artifact — Equipment",
    "Equipped creature has base power and toughness 9/9 and has flying.",
    "Equip Hero {3}",
    "Equip {6}"
  ]

def hulklingYoungAvenger : CardDef :=
  fromOracle [
    "Hulkling, Young Avenger",
    "{2}{R}{R}",
    "Legendary Creature — Kree Skrull Hero",
    "4/4",
    "Flying",
    "Whenever you cast a noncreature spell, Hulkling becomes a copy of up to one other target creature until end of turn, except his name is Hulkling, Young Avenger, he's 4/4, and he has flying and this ability."
  ]

def humanTorch : CardDef :=
  fromOracle [
    "Human Torch",
    "{3}{R}",
    "Legendary Creature — Human Hero",
    "3/2",
    "At the beginning of combat on your turn, if you've cast a noncreature spell this turn, Human Torch gains flying, double strike, and haste until end of turn.",
    "Whenever Human Torch attacks, you may pay {R}{G}{W}{U}. If you do, until end of turn, whenever he deals combat damage to an opponent, he deals that much damage to each other opponent."
  ]

def hyperionsAtomicVision : CardDef :=
  fromOracle [
    "Hyperion's Atomic Vision",
    "{1}{W}",
    "Instant",
    "As an additional cost to cast this spell, you may behold a Hero. (You may choose a Hero you control or reveal a Hero card from your hand.)",
    "Destroy target tapped creature. If a Hero was beheld, scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def hyperionSupremeHero : CardDef :=
  fromOracle [
    "Hyperion, Supreme Hero",
    "{4}{W}{W}{W}",
    "Legendary Creature — Eternal Hero",
    "7/7",
    "Flash",
    "Flying",
    "If a source would deal damage to you or a Hero you control, prevent all but 1 of that damage."
  ]

def icemanAndFirestar : CardDef :=
  fromOracle [
    "Iceman and Firestar",
    "{2}{U/R}{U/R}",
    "Legendary Creature — Mutant Hero",
    "3/3",
    "Flying",
    "Whenever you cast a blue spell, tap up to one target creature.",
    "Whenever you cast a red spell, you may discard a card. If you do, draw a card."
  ]

def iconicShield : CardDef :=
  fromOracle [
    "Iconic Shield",
    "{W}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+2 and has \"Whenever this creature attacks, another target attacking creature gains indestructible until end of turn.\" (Damage and effects that say \"destroy\" don't destroy it.)",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def immortusMasterOfEternity : CardDef :=
  fromOracle [
    "Immortus, Master of Eternity",
    "{2}{U}{U}",
    "Legendary Creature — Human Hero Villain",
    "2/2",
    "{T}: Add {U} for each card you've drawn this turn. Spend this mana only to cast noncreature spells.",
    "Power-up — {5}{U}{U}: Each player shuffles their hand and graveyard into their library, then draws seven cards. Put a +1/+1 counter on Immortus. (Activate each power-up ability only once. Reduce the cost by his mana cost if he entered this turn.)"
  ]

def imperialCosmographer : CardDef :=
  fromOracle [
    "Imperial Cosmographer",
    "{2}{U}",
    "Creature — Kree Scientist",
    "2/3",
    "Vigilance",
    "Whenever another creature you control leaves the battlefield without dying, put two +1/+1 counters on this creature."
  ]

def impossibleMan : CardDef :=
  fromOracle [
    "Impossible Man",
    "{2}{U}",
    "Legendary Creature — Alien Shapeshifter",
    "1/4",
    "Flying",
    "{2}{U}: Impossible Man becomes a copy of another target permanent until end of turn, except his name is Impossible Man."
  ]

def infernalRebirth : CardDef :=
  fromOracle [
    "Infernal Rebirth",
    "{3}{B}",
    "Instant",
    "Return one or two target creature cards from your graveyard to your hand.",
    "Basic landcycling {2} ({2}, Discard this card: Search your library for a basic land card, reveal it, put it into your hand, then shuffle.)"
  ]

def infinityFormula : CardDef :=
  fromOracle [
    "Infinity Formula",
    "{2}{W}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +1/+2 and has \"Whenever this creature attacks, you gain 2 life.\"",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def ingeniousSmith : CardDef :=
  fromOracle [
    "Ingenious Smith",
    "{1}{W}",
    "Creature — Human Artificer",
    "1/1",
    "When this creature enters, look at the top four cards of your library. You may reveal an artifact card from among them and put it into your hand. Put the rest on the bottom of your library in a random order.",
    "Whenever one or more artifacts you control enter, put a +1/+1 counter on this creature. This ability triggers only once each turn."
  ]

def innerDemonsGangsters : CardDef :=
  fromOracle [
    "Inner Demons Gangsters",
    "{3}{B}",
    "Creature — Human Rogue Villain",
    "3/4",
    "Discard a card: This creature gets +1/+0 and gains menace until end of turn. Activate only as a sorcery. (It can't be blocked except by two or more creatures.)"
  ]

def inspiredFire : CardDef :=
  fromOracle [
    "Inspired Fire",
    "{3}{R}",
    "Instant",
    "This spell costs {1} less to cast for each card you've drawn this turn.",
    "Inspired Fire deals 4 damage to target creature."
  ]

def intoTheTimeVortex : CardDef :=
  fromOracle [
    "Into the Time Vortex",
    "{4}{R}",
    "Sorcery",
    "Cascade (When you cast this spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)",
    "Rebound (If you cast this spell from your hand, exile it as it resolves. At the beginning of your next upkeep, you may cast this card from exile without paying its mana cost.)"
  ]

def intrepidAce : CardDef :=
  fromOracle [
    "Intrepid Ace",
    "{R}",
    "Creature — Human Pilot",
    "2/1",
    "This creature gets +2/+0 as long as it isn't attacking or blocking."
  ]

def invisibleForceField : CardDef :=
  fromOracle [
    "Invisible Force Field",
    "{1}{W}",
    "Instant",
    "Up to four target permanents you control gain indestructible until end of turn.",
    "Rebound (If you cast this spell from your hand, exile it as it resolves. At the beginning of your next upkeep, you may cast this card from exile without paying its mana cost.)"
  ]

def invisibleWoman : CardDef :=
  fromOracle [
    "Invisible Woman",
    "{2}{W}",
    "Legendary Creature — Human Hero",
    "3/3",
    "At the beginning of combat on your turn, if you've cast a noncreature spell this turn, create a 0/3 colorless Wall creature token with defender and reach.",
    "Whenever you attack, you may pay {R}{G}{W}{U}. When you do, target creature gets +1/+0 until end of turn for each creature you control and can't be blocked this turn."
  ]

def ironFistHeroForHire : CardDef :=
  fromOracle [
    "Iron Fist, Hero for Hire",
    "{1}{R}",
    "Legendary Creature — Human Mercenary Hero",
    "2/2",
    "Trample",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Power-up — {7}{R}: Iron Fist deals 5 damage divided as you choose among up to five targets. Put five +1/+1 counters on Iron Fist. (Activate each power-up ability only once. Reduce the cost by his mana cost if he entered this turn.)"
  ]

def ironLadYoungAvenger : CardDef :=
  fromOracle [
    "Iron Lad, Young Avenger",
    "{2}{U/R}",
    "Legendary Artifact Creature — Human Hero",
    "2/2",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Noncreature spells you cast cost {1} less to cast."
  ]

def ironManArmoredAvenger : CardDef :=
  fromOracle [
    "Iron Man, Armored Avenger",
    "{3}{U}",
    "Legendary Artifact Creature — Human Hero",
    "2/2",
    "Flying",
    "Whenever you draw a card, put a +1/+1 counter on target creature.",
    "Whenever Iron Man attacks, other attacking modified creatures gain flying until end of turn. (Equipment, Auras you control, and counters are modifications.)"
  ]

def ironManBleedingEdge : CardDef :=
  fromOracle [
    "Iron Man, Bleeding Edge",
    "{3}{U}{U}",
    "Legendary Artifact Creature — Human Hero",
    "3/5",
    "Flying",
    "Whenever you cast an artifact spell, you may copy it, except the copy isn't legendary. Do this only once each turn. (The copy becomes a token.)"
  ]

def ironManFuturistParagon : CardDef :=
  fromOracle [
    "Iron Man, Futurist Paragon",
    "{4}{U}{U}",
    "Legendary Artifact Creature — Human Hero",
    "5/5",
    "Flying",
    "At the beginning of combat on your turn, target artifact or creature becomes an artifact creature with base power and toughness 5/5 and gains flying."
  ]

def ironManModernMarvel : CardDef :=
  fromOracle [
    "Iron Man, Modern Marvel",
    "{2}{U}{U}",
    "Legendary Artifact Creature — Human Hero",
    "3/3",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Other artifact creatures you control get +1/+1.",
    "Whenever Iron Man attacks, if you control another artifact creature, draw a card."
  ]

def ironManTonyStark : CardDef :=
  fromOracle [
    "Iron Man, Tony Stark",
    "{3}{R}{R}",
    "Legendary Artifact Creature — Human Hero",
    "3/3",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Attacking creatures you control get +1/+0.",
    "Whenever you cast a red spell, create a 2/1 colorless Robot Hero artifact creature token with flying."
  ]

def ironMongerSadisticTycoon : CardDef :=
  fromOracle [
    "Iron Monger, Sadistic Tycoon",
    "{2}{B}",
    "Legendary Artifact Creature — Human Villain",
    "2/2",
    "Flying",
    "Whenever a creature you control connives, put a +1/+1 counter on each Villain you control."
  ]

def ironSuitcase : CardDef :=
  fromOracle [
    "Iron Suitcase",
    "{1}",
    "Artifact",
    "When this artifact enters, scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)",
    "{3}: This artifact becomes a 3/3 Construct artifact creature with flying until end of turn."
  ]

def itsClobberinTime : CardDef :=
  fromOracle [
    "It's Clobberin' Time!",
    "{2}{G}",
    "Sorcery",
    "Choose one —",
    "• Target creature you control deals damage equal to its power to target creature an opponent controls.",
    "• Destroy target artifact or enchantment.",
    "Rebound"
  ]

def jackOfHeartsVolatileHero : CardDef :=
  fromOracle [
    "Jack of Hearts, Volatile Hero",
    "{1}{R}{R}",
    "Legendary Creature — Alien Human Hero",
    "2/2",
    "Flying, haste",
    "When Jack of Hearts dies, he deals damage equal to his power to each creature.",
    "Power-up — {4}{R}{R}: Discard your hand, then draw three cards. Put two +1/+1 counters on Jack of Hearts. (Activate each power-up ability only once. Reduce the cost by his mana cost if he entered this turn.)"
  ]

def jarvisEarthsMightiestButler : CardDef :=
  fromOracle [
    "Jarvis, Earth's Mightiest Butler",
    "{2}{U}",
    "Legendary Creature — Human Advisor",
    "1/4",
    "Whenever you cast a Hero spell, draw a card."
  ]

def jocastaAutomatonAvenger : CardDef :=
  fromOracle [
    "Jocasta, Automaton Avenger",
    "{3}",
    "Legendary Artifact Creature — Robot Hero",
    "2/2",
    "Flying",
    "Whenever your commander deals combat damage to a player, put a +1/+1 counter on Jocasta.",
    "Whenever you attack with your commander, if this card is in your graveyard, you may return it to the battlefield tapped and attacking."
  ]

def kangDynasty : CardDef :=
  fromOracle [
    "Kang Dynasty",
    "{3}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — For each opponent, tap up to one target creature that player controls. Goad those creatures. Until your next turn, whenever any of those creatures deals combat damage to a player, draw a card.",
    "III — Target creature you control gets +1/+1 until end of turn for each card in your hand and can't be blocked this turn."
  ]

def kangPrime : CardDef :=
  fromOracle [
    "Kang Prime",
    "{3}{U}{B}",
    "Legendary Creature — Human Villain",
    "3/5",
    "Flying",
    "Whenever Kang Prime enters or attacks, exile cards from the top of your library until you exile a nonland card. Put two time counters on that card. If it doesn't have suspend, it gains suspend. (At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost. If it's a creature, it has haste.)"
  ]

def karolinaDeanRunaway : CardDef :=
  fromOracle [
    "Karolina Dean, Runaway",
    "{3}{R}",
    "Legendary Creature — Alien Hero",
    "3/3",
    "Flying",
    "At the beginning of your first main phase, add {W}{U}{B}{R}{G}. This mana can't be spent to cast spells from your hand."
  ]

def killmongerRuthlessUsurper : CardDef :=
  fromOracle [
    "Killmonger, Ruthless Usurper",
    "{2}{R}",
    "Legendary Creature — Human Villain",
    "3/3",
    "Trample",
    "Whenever Killmonger attacks, he gets +1/+0 until end of turn for each artifact defending player controls.",
    "Whenever Killmonger deals combat damage to a player, that player sacrifices an artifact of their choice and you create a Treasure token."
  ]

def kimoyoBeads : CardDef :=
  fromOracle [
    "Kimoyo Beads",
    "{4}",
    "Artifact",
    "At the beginning of your end step, choose one that hasn't been chosen —",
    "• AV Bead — Draw a card.",
    "• Communication Bead — Create two 1/1 white Soldier creature tokens.",
    "• Prime Bead — You gain 3 life. Exile this artifact, then return it to the battlefield under its owner's control."
  ]

def kindredDiscovery : CardDef :=
  fromOracle [
    "Kindred Discovery",
    "{3}{U}{U}",
    "Enchantment",
    "As this enchantment enters, choose a creature type.",
    "Whenever a creature you control of the chosen type enters or attacks, draw a card."
  ]

def kindredDominance : CardDef :=
  fromOracle [
    "Kindred Dominance",
    "{5}{B}{B}",
    "Sorcery",
    "Choose a creature type. Destroy all creatures that aren't of the chosen type."
  ]

def kingSolomonsFrogs : CardDef :=
  fromOracle [
    "King Solomon's Frogs",
    "{3}{W}",
    "Legendary Artifact",
    "Flash",
    "When King Solomon's Frogs enters, if you cast it, for each opponent, exile up to one target permanent that player controls with mana value 3 or greater. For each permanent exiled this way, its controller draws a card.",
    "{3}, {T}, Exile King Solomon's Frogs: You become the monarch."
  ]

def kingpinWilsonFisk : CardDef :=
  fromOracle [
    "Kingpin, Wilson Fisk",
    "{3}{B}",
    "Legendary Creature — Human Villain",
    "3/6",
    "Menace",
    "Whenever you sacrifice Kingpin or another creature, create two Treasure tokens. This ability triggers only once each turn. (They're artifacts with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def klawMasterOfSound : CardDef :=
  fromOracle [
    "Klaw, Master of Sound",
    "{2}{B}",
    "Legendary Creature — Elemental Rogue Villain",
    "3/3",
    "Deathtouch",
    "Whenever you play a card from exile, Klaw gains indestructible until end of turn.",
    "Whenever Klaw deals combat damage to a player, look at the top card of that player's library, then exile it face down. You may play it for as long as it remains exiled. Mana of any type can be spent to cast a spell this way."
  ]

def ladyLokiAgentOfChaos : CardDef :=
  fromOracle [
    "Lady Loki, Agent of Chaos",
    "{5}{R}",
    "Legendary Creature — God Sorcerer Villain",
    "5/5",
    "Whenever you cast your first instant, sorcery, or Villain spell each turn, exile it, then exile cards from the top of your library until you exile a nonland card. Lady Loki deals damage to each opponent equal to the difference between that spell's mana value and that nonland card's mana value. You may cast that card without paying its mana cost."
  ]

def ladySpiderMaybelleReilly : CardDef :=
  fromOracle [
    "Lady Spider, Maybelle Reilly",
    "{1}{R}",
    "Legendary Creature — Spider Human Hero",
    "1/3",
    "Reach",
    "Whenever you discard a card, put a +1/+1 counter on target Spider you control."
  ]

def lethalScheme : CardDef :=
  fromOracle [
    "Lethal Scheme",
    "{2}{B}{B}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Destroy target creature or planeswalker. Each creature that convoked this spell connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on that creature.)"
  ]

def livingLaser : CardDef :=
  fromOracle [
    "Living Laser",
    "{4}{R}",
    "Legendary Creature — Elemental Villain",
    "4/4",
    "Haste",
    "Whenever Living Laser attacks, for each card you've discarded this turn, create a token that's a copy of Living Laser, except the token isn't legendary. The tokens enter tapped and attacking. Exile the tokens at the beginning of the next end step."
  ]

def livingLiesOfLoki : CardDef :=
  fromOracle [
    "Living Lies of Loki",
    "{1}{U}",
    "Creature — Illusion Villain",
    "1/3",
    "This creature gets +1/+0 for each other Illusion you control.",
    "When this creature dies, draw a card."
  ]

def livingLightningChargedUp : CardDef :=
  fromOracle [
    "Living Lightning, Charged Up",
    "{4}{R}",
    "Legendary Creature — Elemental Hero",
    "3/3",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Haste (This creature can attack and {T} as soon as he comes under your control.)",
    "At the beginning of combat on your turn, another target creature you control gets +1/+0 and gains haste until end of turn."
  ]

def lockjawSlobberingTeleporter : CardDef :=
  fromOracle [
    "Lockjaw, Slobbering Teleporter",
    "{1}{U}",
    "Legendary Creature — Inhuman Dog Hero",
    "1/1",
    "Vigilance",
    "At the beginning of combat on your turn, if you've cast a noncreature spell this turn, put a +1/+1 counter on Lockjaw. When you do, Lockjaw and up to one other target creature you control can't be blocked this turn."
  ]

def lokisScepter : CardDef :=
  fromOracle [
    "Loki's Scepter",
    "{2}{R}",
    "Legendary Artifact",
    "When Loki's Scepter enters, gain control of target creature until end of turn. Untap that creature. Until end of turn, it becomes a Villain in addition to its other types and gains haste.",
    "{T}: Add one mana of any color."
  ]

def lokiGodOfLies : CardDef :=
  fromOracle [
    "Loki, God of Lies",
    "{1}{R}{R}",
    "Legendary Creature — God Sorcerer Villain",
    "3/3",
    "Whenever you cast a spell that targets only a single creature, gain control of that creature until end of turn. If it's your turn, untap that creature and it gains haste until end of turn."
  ]

def lokiLordOfMisrule : CardDef :=
  fromOracle [
    "Loki, Lord of Misrule",
    "{3}{U}",
    "Legendary Creature — God Sorcerer Villain",
    "3/4",
    "{U}, {T}: Choose target creature you control. Each creature you control other than the chosen creature becomes a copy of that creature until end of turn, except it isn't legendary. Activate only as a sorcery."
  ]

def lokiTheDeceiver : CardDef :=
  fromOracle [
    "Loki, the Deceiver",
    "{1}{U}{B}{R}",
    "Legendary Creature — God Sorcerer Villain",
    "4/4",
    "Whenever Loki attacks, create a tapped and attacking token that's a copy of another target Villain you control, except it isn't legendary and it's an Illusion in addition to its other types. Sacrifice that token at the beginning of the next end step.",
    "Whenever one or more Villains you control deal combat damage to a player, draw a card."
  ]

def loveOnTheBattlefield : CardDef :=
  fromOracle [
    "Love on the Battlefield",
    "{1}{U}{R}",
    "Enchantment",
    "Whenever you attack with exactly two creatures, those creatures gain first strike until end of turn, then draw a card. Whenever either of those creatures deals combat damage to a player this combat, put a +1/+1 counter on it."
  ]

def loyalGuardian : CardDef :=
  fromOracle [
    "Loyal Guardian",
    "{4}{G}",
    "Creature — Rhino",
    "4/4",
    "Trample",
    "Lieutenant — At the beginning of combat on your turn, if you control your commander, put a +1/+1 counter on each creature you control."
  ]

def loyalRetainers : CardDef :=
  fromOracle [
    "Loyal Retainers",
    "{2}{W}",
    "Creature — Human Advisor",
    "1/1",
    "Sacrifice this creature: Return target legendary creature card from your graveyard to the battlefield. Activate only during your turn, before attackers are declared."
  ]

def luckyThePizzaDog : CardDef :=
  fromOracle [
    "Lucky the Pizza Dog",
    "{1}{G}",
    "Legendary Creature — Dog",
    "2/2",
    "Whenever you cast a Cat, Dog, or Hero spell, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "At the beginning of each end step, if you gained life this turn, put a +1/+1 counter on Lucky."
  ]

def lukeCageHeroForHire : CardDef :=
  fromOracle [
    "Luke Cage, Hero for Hire",
    "{2}{R}{R}",
    "Legendary Creature — Human Mercenary Hero",
    "4/4",
    "Trample",
    "At the beginning of combat on your turn, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def lurkingLizards : CardDef :=
  fromOracle [
    "Lurking Lizards",
    "{1}{G}",
    "Creature — Lizard Villain",
    "1/3",
    "Trample",
    "Whenever you cast a spell with mana value 4 or greater, put a +1/+1 counter on this creature."
  ]

def luxurySuite : CardDef :=
  fromOracle [
    "Luxury Suite",
    "Land",
    "This land enters tapped unless you have two or more opponents.",
    "{T}: Add {B} or {R}."
  ]

def mbakuJabariChieftain : CardDef :=
  fromOracle [
    "M'Baku, Jabari Chieftain",
    "{1}{G}{G}",
    "Legendary Creature — Human Noble Warrior",
    "4/3",
    "At the beginning of your end step, if there is no monarch, target opponent becomes the monarch.",
    "Whenever a creature attacks one of your opponents, if that player is the monarch, that creature gets +1/+1 and gains trample until end of turn."
  ]

def modokEvilIntellect : CardDef :=
  fromOracle [
    "M.O.D.O.K., Evil Intellect",
    "{3}{B}{B}",
    "Legendary Artifact Creature — Villain",
    "3/5",
    "Flying",
    "Whenever you draw your second card each turn, target opponent sacrifices a nontoken creature of their choice."
  ]

def mach1SwoopingScoundrel : CardDef :=
  fromOracle [
    "MACH-1, Swooping Scoundrel",
    "{1}{B}",
    "Legendary Artifact Creature — Human Villain",
    "1/3",
    "Flying",
    "When MACH-1 enters and whenever you gain life, surveil 1. This ability triggers only once each turn. (To surveil 1, look at the top card of your library. You may put it into your graveyard.)"
  ]

def mjRisingStar : CardDef :=
  fromOracle [
    "MJ, Rising Star",
    "{2}{W}",
    "Legendary Creature — Human Performer",
    "2/3",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Whenever you gain life, put a +1/+1 counter on MJ."
  ]

def machineManModelX51 : CardDef :=
  fromOracle [
    "Machine Man, Model X-51",
    "{4}",
    "Legendary Artifact Creature — Robot Hero",
    "2/3",
    "Whenever you cast a noncreature spell, put a +1/+1 counter on Machine Man and he gains flying until end of turn."
  ]

def madameHydraReanimated : CardDef :=
  fromOracle [
    "Madame Hydra, Reanimated",
    "{3}{B}",
    "Legendary Creature — Human Horror Villain",
    "2/2",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Madame Hydra gets +1/+1 for each creature card in your graveyard.",
    "Whenever Madame Hydra enters or attacks, mill two cards. (Put the top two cards of your library into your graveyard.)"
  ]

def makeYourMove : CardDef :=
  fromOracle [
    "Make Your Move",
    "{2}{W}",
    "Instant",
    "Destroy target artifact, enchantment, or creature with power 4 or greater."
  ]

def mandroidSquadron : CardDef :=
  fromOracle [
    "Mandroid Squadron",
    "{1}{W}",
    "Artifact Creature — Human Soldier",
    "0/4",
    "When this creature enters, you gain 2 life."
  ]

def marvelBoyNohVarr : CardDef :=
  fromOracle [
    "Marvel Boy, Noh-Varr",
    "{1}{R/W}",
    "Legendary Creature — Kree Soldier Hero",
    "1/1",
    "Whenever another creature you control enters and whenever you activate a power-up ability, put a +1/+1 counter on Marvel Boy."
  ]

def marvelousMelee : CardDef :=
  fromOracle [
    "Marvelous Melee",
    "{4}{R}",
    "Instant",
    "Marvelous Melee deals 6 damage to target creature.",
    "Basic landcycling {2} ({2}, Discard this card: Search your library for a basic land card, reveal it, put it into your hand, then shuffle.)"
  ]

def maskedMeower : CardDef :=
  fromOracle [
    "Masked Meower",
    "{R}",
    "Creature — Spider Cat Hero",
    "1/1",
    "Haste",
    "Discard a card, Sacrifice this creature: Draw a card."
  ]

def mattMurdockJusticeSeeker : CardDef :=
  fromOracle [
    "Matt Murdock, Justice Seeker",
    "{1}{W}",
    "Legendary Creature — Human Advisor Hero",
    "2/2",
    "At the beginning of combat on your turn, you may pay {1}. When you do, put a +1/+1 counter on target creature you control.",
    "Each creature you control with a counter on it has ward {1}. (Whenever it becomes the target of a spell or ability an opponent controls, counter it unless that player pays {1}.)"
  ]

def medusaInhumanQueen : CardDef :=
  fromOracle [
    "Medusa, Inhuman Queen",
    "{2}{G}",
    "Legendary Creature — Inhuman Noble Hero",
    "2/2",
    "Reach, vigilance",
    "Whenever a player casts a noncreature spell, put a +1/+1 counter on Medusa."
  ]

def metallicMimic : CardDef :=
  fromOracle [
    "Metallic Mimic",
    "{2}",
    "Artifact Creature — Shapeshifter",
    "2/1",
    "As this creature enters, choose a creature type.",
    "This creature is the chosen type in addition to its other types.",
    "Each other creature you control of the chosen type enters with an additional +1/+1 counter on it."
  ]

def metalworkColossus : CardDef :=
  fromOracle [
    "Metalwork Colossus",
    "{11}",
    "Artifact Creature — Construct",
    "10/10",
    "This spell costs {X} less to cast, where X is the total mana value of noncreature artifacts you control.",
    "Sacrifice two artifacts: Return this card from your graveyard to your hand."
  ]

def meteorGolem : CardDef :=
  fromOracle [
    "Meteor Golem",
    "{7}",
    "Artifact Creature — Golem",
    "3/3",
    "When this creature enters, destroy target nonland permanent an opponent controls."
  ]

def methodsOfTheMighty : CardDef :=
  fromOracle [
    "Methods of the Mighty",
    "{3}{W}",
    "Instant",
    "Choose one or more —",
    "• Destroy target artifact.",
    "• Destroy target tapped creature.",
    "• Put a +1/+1 counter on each creature you control."
  ]

def midnightAngelArmor : CardDef :=
  fromOracle [
    "Midnight Angel Armor",
    "{3}{W}{W}",
    "Artifact — Equipment",
    "When this Equipment enters, create a 1/1 white Soldier creature token, then attach this Equipment to it.",
    "Equipped creature gets +3/+3 and has flying and vigilance.",
    "Equip {3}"
  ]

def mindsDilation : CardDef :=
  fromOracle [
    "Mind's Dilation",
    "{5}{U}{U}",
    "Enchantment",
    "Whenever an opponent casts their first spell each turn, that player exiles the top card of their library. If it's a nonland card, you may cast it without paying its mana cost."
  ]

def mindsEye : CardDef :=
  fromOracle [
    "Mind's Eye",
    "{5}",
    "Artifact",
    "Whenever an opponent draws a card, you may pay {1}. If you do, draw a card."
  ]

def minionMissile : CardDef :=
  fromOracle [
    "Minion Missile",
    "{1}{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature or discard a card.",
    "Destroy target creature. Minion Missile deals 2 damage to that creature's controller."
  ]

def minotaurRoxxonCEO : CardDef :=
  fromOracle [
    "Minotaur, Roxxon CEO",
    "{4}{B}{B}",
    "Legendary Creature — Minotaur Villain",
    "4/4",
    "Whenever Minotaur, Roxxon CEO or another nontoken creature dies, you create a 2/1 black Villain creature token with menace. (It can't be blocked except by two or more creatures.)"
  ]

def mirageMirror : CardDef :=
  fromOracle [
    "Mirage Mirror",
    "{3}",
    "Artifact",
    "{2}: This artifact becomes a copy of target artifact, creature, enchantment, or land until end of turn."
  ]

def mistCloakedHerald : CardDef :=
  fromOracle [
    "Mist-Cloaked Herald",
    "{U}",
    "Creature — Merfolk Warrior",
    "1/1",
    "This creature can't be blocked."
  ]

def misterFantastic : CardDef :=
  fromOracle [
    "Mister Fantastic",
    "{2}{U}",
    "Legendary Creature — Human Scientist Hero",
    "2/4",
    "Reach, vigilance",
    "At the beginning of combat on your turn, if you've cast a noncreature spell this turn, draw a card.",
    "{R}{G}{W}{U}, {T}: Copy target triggered ability you control twice. You may choose new targets for the copies."
  ]

def misterImmortal : CardDef :=
  fromOracle [
    "Mister Immortal",
    "{1}{G}",
    "Legendary Creature — Mutant Hero",
    "2/1",
    "{2}{G}: Return this card from your graveyard or from exile to the battlefield tapped."
  ]

def mjolnirsMight : CardDef :=
  fromOracle [
    "Mjölnir's Might",
    "{3}{R}",
    "Sorcery",
    "Mjölnir's Might deals 4 damage to target player.",
    "Exile the top card of your library. Until the end of your next turn, you may play that card."
  ]

def mobLookout : CardDef :=
  fromOracle [
    "Mob Lookout",
    "{1}{U/B}",
    "Creature — Human Rogue Villain",
    "0/3",
    "When this creature enters, target creature you control connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on that creature.)"
  ]

def mockingbirdBobbiMorse : CardDef :=
  fromOracle [
    "Mockingbird, Bobbi Morse",
    "{3}{W}",
    "Legendary Creature — Human Hero",
    "3/3",
    "Whenever Mockingbird is dealt damage, put a +1/+1 counter on her. (She must survive the damage to get the counter.)"
  ]

def moleculeMan : CardDef :=
  fromOracle [
    "Molecule Man",
    "{6}",
    "Legendary Creature — Human Villain",
    "5/5",
    "Nonland cards in your hand have miracle {0}. (You may cast a card for its miracle cost when you draw it if it's the first card you drew this turn.)"
  ]

def mollyHayesRunaway : CardDef :=
  fromOracle [
    "Molly Hayes, Runaway",
    "{2}{R}",
    "Legendary Creature — Mutant Hero",
    "3/3",
    "Power-up — {5}{R}: Put two +1/+1 counters on Molly Hayes. Exile the top card of your library. Until the end of your next turn, you may play that card. (Activate each power-up ability only once. Reduce the cost by her mana cost if she entered this turn.)"
  ]

def moltenLavamancer : CardDef :=
  fromOracle [
    "Molten Lavamancer",
    "{2}{R}",
    "Creature — Elemental Warlock Villain",
    "2/3",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Whenever a source you control deals noncombat damage to one or more of your opponents during your turn, you create a 1/1 red Elemental creature token. This ability triggers only once each turn."
  ]

def monologueTax : CardDef :=
  fromOracle [
    "Monologue Tax",
    "{2}{W}",
    "Enchantment",
    "Whenever an opponent casts their second spell each turn, you create a Treasure token."
  ]

def moonBoyDinoRider : CardDef :=
  fromOracle [
    "Moon-Boy, Dino Rider",
    "{1}{G}",
    "Legendary Creature — Ape Human",
    "2/2",
    "Dinosaur spells you cast cost {1} less to cast.",
    "Whenever Moon-Boy attacks while you control a Dinosaur, Moon-Boy gets +1/+1 until end of turn."
  ]

def msMarvelElasticAlly : CardDef :=
  fromOracle [
    "Ms. Marvel, Elastic Ally",
    "{2}{G/W}",
    "Legendary Creature — Mutant Inhuman Hero",
    "2/2",
    "Reach",
    "When Ms. Marvel enters, target creature gets +2/+0 until end of turn.",
    "Whenever a creature you control with power greater than its base power deals combat damage to a player, draw a card. This ability triggers only once each turn."
  ]

def multiversalRecruitment : CardDef :=
  fromOracle [
    "Multiversal Recruitment",
    "{3}{U}",
    "Sorcery",
    "Create a token that's a copy of target creature you control, except it isn't legendary.",
    "Flashback {5}{U}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def mysteriosMirage : CardDef :=
  fromOracle [
    "Mysterio's Mirage",
    "{2}{U}",
    "Enchantment",
    "At the beginning of your end step, if you discarded a card this turn, create a 3/3 blue Illusion Villain creature token."
  ]

def nyamiClassMotherShip : CardDef :=
  fromOracle [
    "N'Yami-Class Mother Ship",
    "{6}",
    "Artifact — Vehicle",
    "5/7",
    "Flying, vigilance, haste",
    "Whenever this Vehicle deals combat damage to a player, look at the top card of your library. If it's a permanent card, you may put it onto the battlefield. If you don't put it onto the battlefield, put it into your hand.",
    "Crew 3"
  ]

def nakiaWakandanOperative : CardDef :=
  fromOracle [
    "Nakia, Wakandan Operative",
    "{2}{G}",
    "Legendary Creature — Human Warrior Hero",
    "3/3",
    "Reach",
    "Whenever your commander enters, you become the monarch.",
    "{2}, {T}: Put two +1/+1 counters on target creature or Vehicle. Activate only as a sorcery."
  ]

def namorAtlanteanKing : CardDef :=
  fromOracle [
    "Namor, Atlantean King",
    "{1}{W}{U}",
    "Legendary Creature — Mutant Merfolk Noble",
    "2/2",
    "Flying",
    "Whenever you cast a noncreature spell, create a 1/1 blue Merfolk creature token.",
    "Whenever Namor attacks a player who has more life than you, other creatures you control attacking that player get +2/+0 until end of turn."
  ]

def namorScourgeOfTheSeas : CardDef :=
  fromOracle [
    "Namor, Scourge of the Seas",
    "{3}{U}{U}",
    "Legendary Creature — Mutant Merfolk Villain",
    "4/4",
    "Flying",
    "Each other Merfolk you control with a +1/+1 counter on it has flying.",
    "At the beginning of combat on your turn, target creature you control connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on that creature.)"
  ]

def namoraTheSeaQueen : CardDef :=
  fromOracle [
    "Namora, the Sea Queen",
    "{2}{U}",
    "Legendary Creature — Mutant Merfolk Hero",
    "2/3",
    "Flying",
    "Power-up — {5}{U}: Put a +1/+1 counter on Namora. Create two 1/1 blue Merfolk creature tokens. (Activate each power-up ability only once. Reduce the cost by her mana cost if she entered this turn.)"
  ]

def negativeZonePortal : CardDef :=
  fromOracle [
    "Negative Zone Portal",
    "{2}",
    "Artifact",
    "{2}, {T}: Exile target card from an opponent's graveyard. If it's a creature card, draw a card.",
    "At the beginning of your upkeep, if there are four or more creature cards exiled with this artifact, flip a coin. If you lose the flip, sacrifice this artifact and return a card exiled with it at random to its owner's hand."
  ]

def nickFurySpymaster : CardDef :=
  fromOracle [
    "Nick Fury, Spymaster",
    "{4}{W}",
    "Legendary Creature — Human Spy Hero",
    "4/4",
    "First strike",
    "Whenever a creature you control attacks alone, draw a card. Then you may put a creature card with mana value 3 or less from your hand onto the battlefield. It enters tapped and attacking and gains indestructible until end of turn."
  ]

def nicoMinoruRunaway : CardDef :=
  fromOracle [
    "Nico Minoru, Runaway",
    "{3}{R}",
    "Legendary Creature — Human Warlock Hero",
    "2/4",
    "Whenever you cast a spell from anywhere other than your hand, Nico Minoru deals 2 damage to each opponent.",
    "{2}{R}, {T}, Discard a card: Exile cards from the top of your library until you exile a nonland card. You may cast that card without paying its mana cost."
  ]

def nighthawkDarkDefender : CardDef :=
  fromOracle [
    "Nighthawk, Dark Defender",
    "{1}{W}",
    "Legendary Creature — Human Hero",
    "2/1",
    "Flying",
    "Whenever Nighthawk or another Hero you control enters, target creature gets +1/+1 until end of turn."
  ]

def novaFlame : CardDef :=
  fromOracle [
    "Nova Flame",
    "{X}{2}{R}{R}",
    "Sorcery",
    "Put X +1/+1 counters on target creature you control. It deals damage equal to its power to each other creature."
  ]

def okoyeMightyAndAdored : CardDef :=
  fromOracle [
    "Okoye, Mighty and Adored",
    "{2}{G}{W}",
    "Legendary Creature — Human Warrior Hero",
    "3/3",
    "When Okoye enters, you become the monarch.",
    "At the beginning of combat on your turn, put a +1/+1 counter on target creature. Whenever that creature attacks the monarch this turn, it gains double strike and trample until end of turn."
  ]

def originOfBlackWidow : CardDef :=
  fromOracle [
    "Origin of Black Widow",
    "{2}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Each opponent sacrifices a creature of their choice.",
    "II — Creatures you control gain deathtouch until end of turn.",
    "III — Each opponent loses 1 life for each creature card in their graveyard."
  ]

def originOfCaptainAmerica : CardDef :=
  fromOracle [
    "Origin of Captain America",
    "{2}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Put a +1/+1 counter on target creature you control. It gains first strike and vigilance until end of turn.",
    "II — Create a colorless Equipment artifact token named Sturdy Shield with \"Equipped creature gets +1/+2\" and equip {2}.",
    "III — Tap up to one target creature and put a stun counter on it."
  ]

def originOfIronMan : CardDef :=
  fromOracle [
    "Origin of Iron Man",
    "{4}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Tap up to one target creature. It doesn't untap during its controller's untap step for as long as this Saga remains on the battlefield.",
    "II — Draw two cards.",
    "III — You may put an artifact card with mana value 5 or less from your hand onto the battlefield."
  ]

def originOfThor : CardDef :=
  fromOracle [
    "Origin of Thor",
    "{2}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — You may discard a card. If you do, draw two cards.",
    "II — Whenever you cast a spell this turn, put a +1/+1 counter on target creature you control.",
    "III — Target creature you control deals damage equal to its power to each opponent."
  ]

def originOfTheHulk : CardDef :=
  fromOracle [
    "Origin of the Hulk",
    "{2}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Create a 1/1 green and white Citizen creature token.",
    "II — Put two +1/+1 counters on target creature you control.",
    "III — Target creature you control gets +3/+3 and gains trample until end of turn."
  ]

def overwhelmingStampede : CardDef :=
  fromOracle [
    "Overwhelming Stampede",
    "{3}{G}{G}",
    "Sorcery",
    "Until end of turn, creatures you control gain trample and get +X/+X, where X is the greatest power among creatures you control."
  ]

def pacifism : CardDef :=
  fromOracle [
    "Pacifism",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't attack or block."
  ]

def palaceJailer : CardDef :=
  fromOracle [
    "Palace Jailer",
    "{2}{W}{W}",
    "Creature — Human Soldier",
    "2/2",
    "When this creature enters, you become the monarch.",
    "When this creature enters, exile target creature an opponent controls until an opponent becomes the monarch."
  ]

def pantherHabit : CardDef :=
  fromOracle [
    "Panther Habit",
    "{4}",
    "Artifact — Equipment",
    "If equipped creature would be dealt damage, prevent that damage and put that many +1/+1 counters on it.",
    "Equip {2}"
  ]

def pantherRobot : CardDef :=
  fromOracle [
    "Panther Robot",
    "{10}",
    "Artifact Creature — Cat Robot",
    "8/8",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "Reach, trample"
  ]

def patchworkBanner : CardDef :=
  fromOracle [
    "Patchwork Banner",
    "{3}",
    "Artifact",
    "As this artifact enters, choose a creature type.",
    "Creatures you control of the chosen type get +1/+1.",
    "{T}: Add one mana of any color."
  ]

def pathOfDiscovery : CardDef :=
  fromOracle [
    "Path of Discovery",
    "{3}{G}",
    "Enchantment",
    "Whenever a creature you control enters, it explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on the creature, then put the card back or put it into your graveyard.)"
  ]

def patriotYoungAvenger : CardDef :=
  fromOracle [
    "Patriot, Young Avenger",
    "{2}{R/W}",
    "Legendary Creature — Human Hero",
    "3/2",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "As long as Patriot is equipped, other creatures you control get +1/+0."
  ]

def peggyCarterSecretAgent : CardDef :=
  fromOracle [
    "Peggy Carter, Secret Agent",
    "{1}{W}",
    "Legendary Creature — Human Spy Hero",
    "2/1",
    "Whenever a creature you control attacks alone, it gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def pharaohRamaTut : CardDef :=
  fromOracle [
    "Pharaoh Rama-Tut",
    "{4}{U}",
    "Legendary Creature — Human Noble Villain",
    "4/4",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "Whenever you cast a noncreature spell, Pharaoh Rama-Tut connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on this creature.)"
  ]

def photonLadyOfLight : CardDef :=
  fromOracle [
    "Photon, Lady of Light",
    "{3}{W}",
    "Legendary Creature — Human Hero",
    "3/3",
    "Flying",
    "Whenever Photon attacks, exile up to one other target creature you control, then return that card to the battlefield under its owner's control."
  ]

def photonMightyMarvel : CardDef :=
  fromOracle [
    "Photon, Mighty Marvel",
    "{3}{R}",
    "Legendary Creature — Human Hero",
    "2/4",
    "Flying",
    "Whenever Photon deals combat damage to a player, add that much mana of any one color. Until end of turn, you don't lose this mana as steps and phases end."
  ]

def pickUpThePace : CardDef :=
  fromOracle [
    "Pick Up the Pace",
    "{1}{R}",
    "Enchantment",
    "Whenever a creature you control that entered this turn attacks, exile the top card of your library.",
    "You may play cards exiled with this enchantment as long as you attacked this turn."
  ]

def plazaOfHeroes : CardDef :=
  fromOracle [
    "Plaza of Heroes",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. Spend this mana only to cast a legendary spell.",
    "{T}: Add one mana of any color among legendary permanents you control.",
    "{3}, {T}, Exile this land: Target legendary creature gains hexproof and indestructible until end of turn."
  ]

def powerBoost : CardDef :=
  fromOracle [
    "Power Boost",
    "{2}{R}",
    "Enchantment",
    "Creatures you control get +1/+0."
  ]

def powerPack : CardDef :=
  fromOracle [
    "Power Pack",
    "{1}{R}{G}{W}{U}",
    "Legendary Creature — Human Hero",
    "4/4",
    "Flying, vigilance, trample, haste",
    "Whenever Power Pack deals combat damage to a player, exile target instant or sorcery card from your graveyard chosen at random. At the beginning of your next upkeep, you may cast that card without paying its mana cost. If that spell would be put into your graveyard, exile it instead."
  ]

def professorHulk : CardDef :=
  fromOracle [
    "Professor Hulk",
    "{4}{U}{U}",
    "Legendary Creature — Gamma Scientist Hero",
    "6/6",
    "Trample",
    "Whenever Professor Hulk deals combat damage to a player, draw that many cards."
  ]

def progenitorsIcon : CardDef :=
  fromOracle [
    "Progenitor's Icon",
    "{3}",
    "Artifact",
    "As this artifact enters, choose a creature type.",
    "{T}: Add one mana of any color.",
    "{T}: The next spell of the chosen type you cast this turn can be cast as though it had flash."
  ]

def propaganda : CardDef :=
  fromOracle [
    "Propaganda",
    "{2}{U}",
    "Enchantment",
    "Creatures can't attack you unless their controller pays {2} for each creature they control that's attacking you."
  ]

def prowlerClawedThief : CardDef :=
  fromOracle [
    "Prowler, Clawed Thief",
    "{1}{U}{B}",
    "Legendary Creature — Human Rogue Villain",
    "2/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever another Villain you control enters, Prowler connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on this creature.)"
  ]

def pumpkinBombardment : CardDef :=
  fromOracle [
    "Pumpkin Bombardment",
    "{B/R}",
    "Sorcery",
    "As an additional cost to cast this spell, discard a card or pay {2}.",
    "Pumpkin Bombardment deals 3 damage to target creature."
  ]

def puppetMasterStringPuller : CardDef :=
  fromOracle [
    "Puppet Master, String Puller",
    "{2}{R}",
    "Legendary Creature — Human Artificer Villain",
    "2/4",
    "Whenever you attack, goad target creature an opponent controls. It can't block this turn. (Until your next turn, that creature attacks each combat if able and attacks a player other than you if able.)",
    "Whenever one or more goaded creatures deal combat damage to one of your opponents, create a Treasure token."
  ]

def quantumEntanglement : CardDef :=
  fromOracle [
    "Quantum Entanglement",
    "{1}{W}",
    "Enchantment",
    "Flash",
    "When this enchantment enters and at the beginning of your end step, you may pay {1}{W}. When you do, exile target creature you control, then return that card to the battlefield under its owner's control."
  ]

def quantumMisalignment : CardDef :=
  fromOracle [
    "Quantum Misalignment",
    "{4}{U}",
    "Sorcery",
    "Create a token that's a copy of target creature you control, except it isn't legendary.",
    "Rebound (If you cast this spell from your hand, exile it as it resolves. At the beginning of your next upkeep, you may cast this card from exile without paying its mana cost.)"
  ]

def quantumReduction : CardDef :=
  fromOracle [
    "Quantum Reduction",
    "{1}{U}",
    "Enchantment — Aura",
    "Teamwork 2 (As an additional cost to cast this spell, you may tap any number of creatures you control with total power 2 or more.)",
    "You may cast this spell as though it had flash if it's cast using teamwork.",
    "Enchant creature",
    "Enchanted creature gets -5/-0 and loses all abilities."
  ]

def queenMotherRamonda : CardDef :=
  fromOracle [
    "Queen Mother Ramonda",
    "{3}{W}{W}",
    "Legendary Creature — Human Noble",
    "3/5",
    "When Queen Mother Ramonda enters, you become the monarch.",
    "As long as you're the monarch, creatures with power 2 or less can't attack you."
  ]

def quicksilverPietroMaximoff : CardDef :=
  fromOracle [
    "Quicksilver, Pietro Maximoff",
    "{2}{R}",
    "Legendary Creature — Mutant Hero",
    "3/2",
    "Haste (This creature can attack and {T} as soon as he comes under your control.)"
  ]

def quicksilverSpeedster : CardDef :=
  fromOracle [
    "Quicksilver, Speedster",
    "{3}{U}{R}",
    "Legendary Creature — Mutant Hero",
    "3/4",
    "Flash",
    "Double strike, haste",
    "As long as Quicksilver is tapped, you may cast spells as though they had flash."
  ]

def quinjetTechnician : CardDef :=
  fromOracle [
    "Quinjet Technician",
    "{1}{R}",
    "Creature — Human Artificer",
    "2/1",
    "{T}: Add {R}.",
    "{T}: Add {R}{R}. Spend this mana only to activate power-up abilities."
  ]

def radioactiveMan : CardDef :=
  fromOracle [
    "Radioactive Man",
    "{4}{B}",
    "Legendary Creature — Human Scientist Villain",
    "3/5",
    "Deathtouch",
    "Whenever Radioactive Man deals combat damage to a player, that player loses half their life, rounded up."
  ]

def razorvergeThicket : CardDef :=
  fromOracle [
    "Razorverge Thicket",
    "Land",
    "This land enters tapped unless you control two or fewer other lands.",
    "{T}: Add {G} or {W}."
  ]

def reconnaissanceMission : CardDef :=
  fromOracle [
    "Reconnaissance Mission",
    "{2}{U}{U}",
    "Enchantment",
    "Whenever a creature you control deals combat damage to a player, you may draw a card.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def recurringInsight : CardDef :=
  fromOracle [
    "Recurring Insight",
    "{4}{U}{U}",
    "Sorcery",
    "Draw cards equal to the number of cards in target opponent's hand.",
    "Rebound (If you cast this spell from your hand, exile it as it resolves. At the beginning of your next upkeep, you may cast this card from exile without paying its mana cost.)"
  ]

def redGhostIntangibleGenius : CardDef :=
  fromOracle [
    "Red Ghost, Intangible Genius",
    "{2}{U}{R}",
    "Legendary Creature — Human Scientist Villain",
    "2/3",
    "Ward {2}",
    "Red Ghost can't be blocked.",
    "Whenever you draw your second card each turn, create a 3/3 red Ape Villain creature token with haste."
  ]

def reedRichardsSmartestMan : CardDef :=
  fromOracle [
    "Reed Richards, Smartest Man",
    "{5}{U}",
    "Legendary Creature — Human Scientist Hero",
    "2/4",
    "Reach",
    "You have no maximum hand size.",
    "The first time you would draw a card each turn except the first card you draw during each of your draw steps, you draw four cards instead."
  ]

def rejuvenatingSprings : CardDef :=
  fromOracle [
    "Rejuvenating Springs",
    "Land",
    "This land enters tapped unless you have two or more opponents.",
    "{T}: Add {G} or {U}."
  ]

def relicOfLegends : CardDef :=
  fromOracle [
    "Relic of Legends",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color.",
    "Tap an untapped legendary creature you control: Add one mana of any color."
  ]

def repulsorBots : CardDef :=
  fromOracle [
    "Repulsor Bots",
    "{4}{U}{U}",
    "Artifact Creature — Robot Hero",
    "4/4",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "When this creature enters, return up to two other target artifacts and/or creatures to their owners' hands."
  ]

def repulsorRays : CardDef :=
  fromOracle [
    "Repulsor Rays",
    "{R}",
    "Sorcery",
    "Repulsor Rays deals 3 damage to target creature."
  ]

def rescuePepperPotts : CardDef :=
  fromOracle [
    "Rescue, Pepper Potts",
    "{1}{U}",
    "Legendary Artifact Creature — Human Hero",
    "2/1",
    "Flash",
    "Flying",
    "When Rescue enters, return up to one other target artifact or creature you control to its owner's hand. If it was an artifact, put a +1/+1 counter on Rescue."
  ]

def returnOfTheMoleMan : CardDef :=
  fromOracle [
    "Return of the Mole Man",
    "{1}{G}",
    "Enchantment",
    "Landfall — Whenever a land you control enters, you may mill two cards.",
    "{5}{G}, Sacrifice this enchantment: Create X 1/1 green Minion creature tokens named Moloid, where X is the number of permanent cards in your graveyard. The tokens have \"Whenever this token attacks, you may mill a card.\" Activate only as a sorcery."
  ]

def rhinosRampage : CardDef :=
  fromOracle [
    "Rhino's Rampage",
    "{R/G}",
    "Sorcery",
    "Target creature you control gets +1/+0 until end of turn. It fights target creature an opponent controls. When excess damage is dealt to the creature an opponent controls this way, destroy up to one target noncreature artifact with mana value 3 or less."
  ]

def rhinoTerribleTrampler : CardDef :=
  fromOracle [
    "Rhino, Terrible Trampler",
    "{4}{G}{G}",
    "Legendary Creature — Human Villain",
    "7/6",
    "Trample",
    "When Rhino enters, destroy target artifact or land. Distribute three +1/+1 counters among up to three other target creatures. They gain trample until end of turn."
  ]

def ripApart : CardDef :=
  fromOracle [
    "Rip Apart",
    "{R}{W}",
    "Sorcery",
    "Choose one —",
    "• Rip Apart deals 3 damage to target creature or planeswalker.",
    "• Destroy target artifact or enchantment."
  ]

def roboticsMastery : CardDef :=
  fromOracle [
    "Robotics Mastery",
    "{4}{U}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "When this Aura enters, create two 1/1 colorless Robot artifact creature tokens with flying.",
    "Enchanted creature gets +2/+2."
  ]

def rocketPoweredGoblinGlider : CardDef :=
  fromOracle [
    "Rocket-Powered Goblin Glider",
    "{3}",
    "Artifact — Equipment",
    "When this Equipment enters, if it was cast from your graveyard, attach it to target creature you control.",
    "Equipped creature gets +2/+0 and has flying and haste.",
    "Equip {2}",
    "Mayhem {2}"
  ]

def romanticRendezvous : CardDef :=
  fromOracle [
    "Romantic Rendezvous",
    "{1}{R}",
    "Sorcery",
    "Discard a card, then draw two cards."
  ]

def rootboundCrag : CardDef :=
  fromOracle [
    "Rootbound Crag",
    "Land",
    "This land enters tapped unless you control a Mountain or a Forest.",
    "{T}: Add {R} or {G}."
  ]

def royalTalonFighterJet : CardDef :=
  fromOracle [
    "Royal Talon Fighter Jet",
    "{X}{W}{W}",
    "Artifact — Vehicle",
    "1/1",
    "Flying",
    "This Vehicle enters with X +1/+1 counters on it.",
    "Whenever this Vehicle enters or attacks, create a number of 1/1 white Soldier creature tokens equal to the number of +1/+1 counters on it.",
    "Crew 2"
  ]

def sadisticSlash : CardDef :=
  fromOracle [
    "Sadistic Slash",
    "{3}{B}",
    "Instant",
    "Target creature gets -5/-5 until end of turn.",
    "Mayhem {1}{B} (You may cast this card from your graveyard for {1}{B} if you discarded it this turn.)"
  ]

def sauronDinoDevotee : CardDef :=
  fromOracle [
    "Sauron, Dino Devotee",
    "{3}{G}{G}",
    "Legendary Creature — Dinosaur Vampire Villain",
    "4/4",
    "Flying",
    "Whenever Sauron enters or attacks, choose one —",
    "• Cure Cancer — You gain 3 life.",
    "• Turn People into Dinosaurs — Put a saurian counter on another target creature. It's a green Dinosaur with base power and toughness 5/5 for as long as it has a saurian counter on it."
  ]

def savageLands : CardDef :=
  fromOracle [
    "Savage Lands",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B}, {R}, or {G}."
  ]

def scarletWitchChaoticAvenger : CardDef :=
  fromOracle [
    "Scarlet Witch, Chaotic Avenger",
    "{2}{U}{R}",
    "Legendary Creature — Mutant Warlock Hero",
    "3/3",
    "Flying",
    "Whenever Scarlet Witch deals combat damage to a player, look at the top two cards of your library, then exile them face down. Then you may cast a Hero or noncreature spell from among cards exiled with Scarlet Witch without paying its mana cost."
  ]

def scarletWitchWandaMaximoff : CardDef :=
  fromOracle [
    "Scarlet Witch, Wanda Maximoff",
    "{2}{R}",
    "Legendary Creature — Mutant Warlock Hero",
    "2/3",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def scavengerGrounds : CardDef :=
  fromOracle [
    "Scavenger Grounds",
    "Land — Desert",
    "{T}: Add {C}.",
    "{2}, {T}, Sacrifice a Desert: Exile all graveyards."
  ]

def scourglass : CardDef :=
  fromOracle [
    "Scourglass",
    "{3}{W}{W}",
    "Artifact",
    "{T}, Sacrifice this artifact: Destroy all permanents except for artifacts and lands. Activate only during your upkeep."
  ]

def scoutTheCity : CardDef :=
  fromOracle [
    "Scout the City",
    "{1}{G}",
    "Sorcery",
    "Choose one —",
    "• Look Around — Mill three cards. You may put a permanent card from among them into your hand. You gain 3 life. (To mill three cards, put the top three cards of your library into your graveyard.)",
    "• Bring Down — Destroy target creature with flying."
  ]

def secureDetention : CardDef :=
  fromOracle [
    "Secure Detention",
    "{3}{W}",
    "Enchantment — Aura",
    "Enchant artifact or creature",
    "When this Aura enters, create a 1/1 white Soldier creature token.",
    "Enchanted permanent can't attack or block, and its activated abilities can't be activated."
  ]

def seizeTheDay : CardDef :=
  fromOracle [
    "Seize the Day",
    "{3}{R}",
    "Sorcery",
    "Untap target creature. After this main phase, there is an additional combat phase followed by an additional main phase.",
    "Flashback {2}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def selflessPoliceCaptain : CardDef :=
  fromOracle [
    "Selfless Police Captain",
    "{1}{W}",
    "Creature — Human Detective",
    "1/1",
    "This creature enters with a +1/+1 counter on it.",
    "When this creature leaves the battlefield, put its +1/+1 counters on target creature you control."
  ]

def shangChiAndTheTenRings : CardDef :=
  fromOracle [
    "Shang-Chi and the Ten Rings",
    "{1}{W}{U}",
    "Legendary Creature — Human Warrior Hero",
    "2/2",
    "First strike",
    "Whenever you draw a card, put a +1/+1 counter on Shang-Chi.",
    "When the tenth +1/+1 counter is put on Shang-Chi, you draw five cards and gain 5 life."
  ]

def shangChiMartialMentor : CardDef :=
  fromOracle [
    "Shang-Chi, Martial Mentor",
    "{3}{G}{G}",
    "Legendary Creature — Human Warrior Hero",
    "4/4",
    "If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on that creature instead.",
    "Power-up — {5}{G}{G}: Put three +1/+1 counters on Shang-Chi. (Activate each power-up ability only once. Reduce the cost by his mana cost if he entered this turn.)"
  ]

def sheHulkAttorneyAtLaw : CardDef :=
  fromOracle [
    "She-Hulk, Attorney-at-Law",
    "{2}{G/W}",
    "Legendary Creature — Gamma Advisor Hero",
    "3/3",
    "Vigilance",
    "Power-up — {6}{G/W}: Put a +1/+1 counter on She-Hulk. Then double the number of +1/+1 counters on each creature you control. (Activate each power-up ability only once. Reduce the cost by her mana cost if she entered this turn.)"
  ]

def sheHulkJenniferWalters : CardDef :=
  fromOracle [
    "She-Hulk, Jennifer Walters",
    "{3}{R}",
    "Legendary Creature — Gamma Berserker Hero",
    "4/4",
    "Trample (This creature can deal excess combat damage to the player she's attacking.)",
    "{2}{R}, Sacrifice a land: Draw a card and put a +1/+1 counter on She-Hulk."
  ]

def sheHulkWallbreaker : CardDef :=
  fromOracle [
    "She-Hulk, Wallbreaker",
    "{5}{R}",
    "Legendary Creature — Gamma Hero",
    "5/5",
    "Trample",
    "Other Heroes you control have trample.",
    "Whenever a Hero you control becomes blocked, put a +1/+1 counter on that Hero for each creature blocking it."
  ]

def shiarSoldier : CardDef :=
  fromOracle [
    "Shi'ar Soldier",
    "{1}{U}",
    "Creature — Shi'ar Soldier",
    "1/3",
    "Flying",
    "{U}, {T}: Return another target permanent you control to its owner's hand. Activate only during your turn."
  ]

def shipwreckPatrol : CardDef :=
  fromOracle [
    "Shipwreck Patrol",
    "{3}{U}",
    "Creature — Merfolk Warrior",
    "3/3",
    "When this creature enters, tap target creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def shurisFabricator : CardDef :=
  fromOracle [
    "Shuri's Fabricator",
    "{4}",
    "Artifact",
    "When this artifact enters, create two tapped Vibranium tokens. (They're artifacts with indestructible and \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")",
    "{6}, {T}: Return target artifact card from your graveyard to the battlefield with a finality counter on it. Activate only as a sorcery. (If a permanent with a finality counter on it would be put into a graveyard, exile it instead.)"
  ]

def shuriVibraniumTechnologist : CardDef :=
  fromOracle [
    "Shuri, Vibranium Technologist",
    "{2}{W/U}",
    "Legendary Creature — Human Artificer Hero",
    "2/2",
    "Vigilance",
    "When Shuri enters, choose one —",
    "• Create a 1/1 colorless Robot Hero artifact creature token with flying.",
    "• Draw a card."
  ]

def shuriTheBlackPanther : CardDef :=
  fromOracle [
    "Shuri, the Black Panther",
    "{G}{W}",
    "Legendary Creature — Human Noble Hero",
    "2/3",
    "Lifelink",
    "Whenever Shuri attacks, draw a card if you control three or more artifacts. Then if you control six or more artifacts, creatures you control get +2/+2 until end of turn."
  ]

def sifsSpearmaster : CardDef :=
  fromOracle [
    "Sif's Spearmaster",
    "{2}{R}",
    "Creature — God Warrior Hero",
    "1/4",
    "{T}: This creature deals damage equal to its power to target opponent."
  ]

def silverSurferCosmicVoyager : CardDef :=
  fromOracle [
    "Silver Surfer, Cosmic Voyager",
    "{4}{U}{U}",
    "Legendary Creature — Alien Hero",
    "5/5",
    "Flash",
    "Flying",
    "When Silver Surfer enters, exile any number of other target permanents you control. Return those cards to the battlefield under their owner's control at the beginning of the next end step. If a land enters this way, it enters tapped."
  ]

def silverSurferGalactussHerald : CardDef :=
  fromOracle [
    "Silver Surfer, Galactus's Herald",
    "{5}",
    "Legendary Creature — Alien Hero",
    "4/5",
    "Flying",
    "When Silver Surfer enters, you may search your library for a card named Galactus, Devourer of Worlds, reveal it, put it into your hand, then shuffle.",
    "Whenever Silver Surfer deals combat damage to a player, until the end of your next turn, target creature attacks that player each combat if able."
  ]

def skyCycle : CardDef :=
  fromOracle [
    "Sky Cycle",
    "{4}{R}",
    "Artifact — Vehicle",
    "4/3",
    "Flying",
    "When this Vehicle enters, it deals X damage to up to one target creature, where X is twice the number of Vehicles you control.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def smashingSpree : CardDef :=
  fromOracle [
    "Smashing Spree",
    "{1}{R}",
    "Instant",
    "Target attacking creature gets +3/+3 and gains trample until end of turn. (It can deal excess combat damage to the player it's attacking.)"
  ]

def soldierOn : CardDef :=
  fromOracle [
    "Soldier On",
    "{2}{W}",
    "Instant",
    "Put two +1/+1 counters on target creature. Untap it."
  ]

def solemnSimulacrum : CardDef :=
  fromOracle [
    "Solemn Simulacrum",
    "{4}",
    "Artifact Creature — Golem",
    "2/2",
    "When this creature enters, you may search your library for a basic land card, put that card onto the battlefield tapped, then shuffle.",
    "When this creature dies, you may draw a card."
  ]

def songbirdSonicScreamer : CardDef :=
  fromOracle [
    "Songbird, Sonic Screamer",
    "{1}{B}",
    "Legendary Creature — Human Villain",
    "2/1",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "Discard a card: Songbird gains flying until end of turn. (She can't be blocked except by creatures with flying or reach.)"
  ]

def spaceshift : CardDef :=
  fromOracle [
    "Spaceshift",
    "{1}{U}",
    "Instant",
    "Exile target artifact or creature, then return that card to the battlefield under its owner's control with a +1/+1 counter on it."
  ]

def sparkDouble : CardDef :=
  fromOracle [
    "Spark Double",
    "{3}{U}",
    "Creature — Illusion",
    "0/0",
    "You may have this creature enter as a copy of a creature or planeswalker you control, except it enters with an additional +1/+1 counter on it if it's a creature, it enters with an additional loyalty counter on it if it's a planeswalker, and it isn't legendary."
  ]

def spectacularTactics : CardDef :=
  fromOracle [
    "Spectacular Tactics",
    "{1}{W}",
    "Instant",
    "Choose one —",
    "• Put a +1/+1 counter on target creature you control. It gains hexproof until end of turn.",
    "• Destroy target creature with power 4 or greater."
  ]

def spectatorSeating : CardDef :=
  fromOracle [
    "Spectator Seating",
    "Land",
    "This land enters tapped unless you have two or more opponents.",
    "{T}: Add {R} or {W}."
  ]

def spiderGwenFreeSpirit : CardDef :=
  fromOracle [
    "Spider-Gwen, Free Spirit",
    "{2}{R}",
    "Legendary Creature — Spider Human Hero",
    "2/3",
    "Reach",
    "Whenever Spider-Gwen becomes tapped, you may discard a card. If you do, draw a card."
  ]

def spiderManHometownHero : CardDef :=
  fromOracle [
    "Spider-Man, Hometown Hero",
    "{4}{R}",
    "Legendary Creature — Spider Human Hero",
    "5/4",
    "Reach (This creature can block creatures with flying.)",
    "When Spider-Man enters, target creature with power 2 or less can't be blocked this turn."
  ]

def spiderManNewChampion : CardDef :=
  fromOracle [
    "Spider-Man, New Champion",
    "{2}{R}",
    "Legendary Creature — Spider Human Hero",
    "3/3",
    "Reach",
    "Whenever you discard one or more cards, Spider-Man deals that much damage to any target."
  ]

def spiderManWebSlinger : CardDef :=
  fromOracle [
    "Spider-Man, Web-Slinger",
    "{2}{W}",
    "Legendary Creature — Spider Human Hero",
    "3/3",
    "Web-slinging {W} (You may cast this spell for {W} if you also return a tapped creature you control to its owner's hand.)"
  ]

def spiderManWebSpinner : CardDef :=
  fromOracle [
    "Spider-Man, Web-Spinner",
    "{3}{R}",
    "Legendary Creature — Spider Human Hero",
    "2/3",
    "Double strike (This creature deals both first-strike and regular combat damage.)",
    "Haste (This creature can attack and {T} as soon as he comes under your control.)",
    "Whenever Spider-Man attacks, target creature can't block this turn."
  ]

def spiderMobile : CardDef :=
  fromOracle [
    "Spider-Mobile",
    "{3}",
    "Artifact — Vehicle",
    "3/3",
    "Trample",
    "Whenever this Vehicle attacks or blocks, it gets +1/+1 until end of turn for each Spider you control.",
    "Crew 2"
  ]

def spiderRexDaringDino : CardDef :=
  fromOracle [
    "Spider-Rex, Daring Dino",
    "{4}{G}{G}",
    "Legendary Creature — Spider Dinosaur Hero",
    "6/6",
    "Reach, trample",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)"
  ]

def spiderUK : CardDef :=
  fromOracle [
    "Spider-UK",
    "{3}{W}",
    "Legendary Creature — Spider Human Hero",
    "3/4",
    "Web-slinging {2}{W} (You may cast this spell for {2}{W} if you also return a tapped creature you control to its owner's hand.)",
    "At the beginning of your end step, if two or more creatures entered the battlefield under your control this turn, you draw a card and gain 2 life."
  ]

def starksIngenuity : CardDef :=
  fromOracle [
    "Stark's Ingenuity",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "When this Aura enters, you may pay {X}. If you do, draw X cards.",
    "Whenever you draw a card, put a +1/+1 counter on enchanted creature."
  ]

def starlingAerialAlly : CardDef :=
  fromOracle [
    "Starling, Aerial Ally",
    "{4}{W}",
    "Legendary Creature — Human Hero",
    "3/4",
    "Flying",
    "When Starling enters, another target creature you control gains flying until end of turn."
  ]

def statureYoungAvenger : CardDef :=
  fromOracle [
    "Stature, Young Avenger",
    "{1}{R/G}",
    "Legendary Creature — Human Hero",
    "2/2",
    "Reach (This creature can block creatures with flying.)",
    "Whenever you cast a noncreature spell, Stature has base power and toughness 4/4 until end of turn."
  ]

def stegronTheDinosaurMan : CardDef :=
  fromOracle [
    "Stegron the Dinosaur Man",
    "{4}{R}",
    "Legendary Creature — Dinosaur Villain",
    "5/4",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Dinosaur Formula — {1}{R}, Discard this card: Until end of turn, target creature you control gets +3/+1 and becomes a Dinosaur in addition to its other types."
  ]

def stickFearlessMentor : CardDef :=
  fromOracle [
    "Stick, Fearless Mentor",
    "{1}{R}",
    "Legendary Creature — Human Monk Hero",
    "2/1",
    "First strike",
    "Whenever a source you control deals damage to you, exile the top card of your library. You may play it until the end of your next turn. This ability triggers only once each turn."
  ]

def stiltManToweringTerror : CardDef :=
  fromOracle [
    "Stilt-Man, Towering Terror",
    "{2}{R}",
    "Legendary Creature — Human Rogue Villain",
    "4/2",
    "Reach",
    "Whenever one or more Villains you control deal combat damage to a player, gain control of target noncreature, nonland permanent that player controls until the end of your next turn. It gains \"This permanent can't be sacrificed\" until the end of your next turn."
  ]

def stormQueenOfWakanda : CardDef :=
  fromOracle [
    "Storm, Queen of Wakanda",
    "{3}{G}{W}",
    "Legendary Creature — Mutant Noble Hero",
    "4/5",
    "Flying",
    "Whenever Storm attacks, until end of turn, another target attacking creature gains flying and gets +X/+0, where X is Storm's power.",
    "Whenever a creature with flying attacks you, Storm deals damage equal to her power to that creature."
  ]

def stormShakerOfSkies : CardDef :=
  fromOracle [
    "Storm, Shaker of Skies",
    "{4}{G}{G}",
    "Legendary Creature — Mutant Hero",
    "4/3",
    "Flying",
    "When Storm enters, destroy up to one target artifact, enchantment, or creature with flying."
  ]

def strategicIntervention : CardDef :=
  fromOracle [
    "Strategic Intervention",
    "{1}{W}",
    "Enchantment",
    "Whenever a creature you control attacks alone, it gets +1/+1 until end of turn. Tap up to one target creature defending player controls."
  ]

def stunningShot : CardDef :=
  fromOracle [
    "Stunning Shot",
    "{1}{W}",
    "Sorcery",
    "Put two +1/+1 counters on up to one target creature you control. Tap up to one target creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def suddenStrike : CardDef :=
  fromOracle [
    "Sudden Strike",
    "{1}{W}",
    "Instant",
    "Destroy target attacking or blocking creature."
  ]

def sungrassPrairie : CardDef :=
  fromOracle [
    "Sungrass Prairie",
    "Land",
    "{1}, {T}: Add {G}{W}."
  ]

def superiorFoesOfSpiderMan : CardDef :=
  fromOracle [
    "Superior Foes of Spider-Man",
    "{2}{R}",
    "Creature — Human Rogue Villain",
    "3/3",
    "Trample",
    "Whenever you cast a spell with mana value 4 or greater, you may exile the top card of your library. If you do, you may play that card until you exile another card with this creature."
  ]

def swarmBeingOfBees : CardDef :=
  fromOracle [
    "Swarm, Being of Bees",
    "{2}{B}",
    "Legendary Creature — Insect Villain",
    "2/2",
    "Flash",
    "Flying",
    "Mayhem {B} (You may cast this card from your graveyard for {B} if you discarded it this turn. Timing rules still apply.)"
  ]

def swordOfTheAnimist : CardDef :=
  fromOracle [
    "Sword of the Animist",
    "{2}",
    "Legendary Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Whenever equipped creature attacks, you may search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "Equip {2}"
  ]

def swordsmansSteel : CardDef :=
  fromOracle [
    "Swordsman's Steel",
    "{4}",
    "Artifact — Equipment",
    "When this Equipment enters, draw a card for each Equipment you control.",
    "Equipped creature gets +2/+2 for each Equipment you control.",
    "Equip {3}"
  ]

def syphonMind : CardDef :=
  fromOracle [
    "Syphon Mind",
    "{3}{B}",
    "Sorcery",
    "Each other player discards a card. You draw a card for each card discarded this way."
  ]

def tchakaVenerableKing : CardDef :=
  fromOracle [
    "T'Chaka, Venerable King",
    "{G}{W}",
    "Legendary Creature — Human Noble Hero",
    "2/2",
    "When T'Chaka enters, mill three cards, then you may put an artifact or land card from among the milled cards into your hand.",
    "{3}, Exile this card from your graveyard: You become the monarch. Activate only if you control your commander."
  ]

def tchallaTheBlackPanther : CardDef :=
  fromOracle [
    "T'Challa, the Black Panther",
    "{1}{G}{W}",
    "Legendary Creature — Human Noble Hero",
    "2/2",
    "Whenever T'Challa enters or attacks, create a tapped Vibranium token. (It's an artifact with indestructible and \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")",
    "Whenever you cast an artifact spell with mana value 4 or greater, put two +1/+1 counters on T'Challa."
  ]

def tvaBureaucrat : CardDef :=
  fromOracle [
    "TVA Bureaucrat",
    "{1}{U}",
    "Creature — Human Advisor",
    "1/3",
    "Whenever you cast a noncreature spell, this creature gets +1/+0 until end of turn and can't be blocked this turn."
  ]

def tauntFromTheRampart : CardDef :=
  fromOracle [
    "Taunt from the Rampart",
    "{3}{R}{W}",
    "Sorcery",
    "Goad all creatures your opponents control. Until your next turn, those creatures can't block. (Until your next turn, those creatures attack each combat if able and attack a player other than you if able.)"
  ]

def taxiDriver : CardDef :=
  fromOracle [
    "Taxi Driver",
    "{1}{R}",
    "Creature — Human Pilot",
    "3/1",
    "{1}, {T}: Target creature gains haste until end of turn."
  ]

def teamTransmitter : CardDef :=
  fromOracle [
    "Team Transmitter",
    "{3}",
    "Artifact",
    "Whenever a Hero you control enters, you gain 1 life.",
    "{T}: Add one mana of any color."
  ]

def terramorph : CardDef :=
  fromOracle [
    "Terramorph",
    "{3}{G}",
    "Sorcery",
    "Search your library for a basic land card, put it onto the battlefield, then shuffle.",
    "Rebound (If you cast this spell from your hand, exile it as it resolves. At the beginning of your next upkeep, you may cast this card from exile without paying its mana cost.)"
  ]

def terrificTeamUp : CardDef :=
  fromOracle [
    "Terrific Team-Up",
    "{3}{G}",
    "Instant",
    "This spell costs {2} less to cast if you control a permanent with mana value 4 or greater.",
    "One or two target creatures you control each get +1/+0 until end of turn. They each deal damage equal to their power to target creature an opponent controls."
  ]

def thanosDeathsConsort : CardDef :=
  fromOracle [
    "Thanos, Death's Consort",
    "{2}{B}{B}",
    "Legendary Creature — Eternal Villain",
    "3/3",
    "Lifelink",
    "Whenever another creature dies, put a +1/+1 counter on Thanos."
  ]

def theCloneSaga : CardDef :=
  fromOracle [
    "The Clone Saga",
    "{3}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Surveil 3.",
    "II — When you next cast a creature spell this turn, copy it, except the copy isn't legendary.",
    "III — Choose a card name. Whenever a creature with the chosen name deals combat damage to a player this turn, draw a card."
  ]

def theFabulousFrogMan : CardDef :=
  fromOracle [
    "The Fabulous Frog-Man",
    "{2}{G}",
    "Legendary Creature — Human Hero",
    "3/3",
    "Reach (This creature can block creatures with flying.)"
  ]

def theFalconSamWilson : CardDef :=
  fromOracle [
    "The Falcon, Sam Wilson",
    "{4}{W}",
    "Legendary Creature — Human Hero",
    "3/3",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "When The Falcon enters, put a +1/+1 counter on each other creature you control."
  ]

def theFantasticFour : CardDef :=
  fromOracle [
    "The Fantastic Four",
    "{R}{G}{W}{U}",
    "Legendary Creature — Human Hero",
    "4/4",
    "When The Fantastic Four enter and whenever you cast a spell with power, toughness, or mana value 4, choose one that hasn't been chosen this turn.",
    "• Create a 0/4 colorless Wall creature token with defender.",
    "• The Fantastic Four deal 3 damage to each opponent.",
    "• Put two +1/+1 counters on target creature.",
    "• Draw a card."
  ]

def theFantasticar : CardDef :=
  fromOracle [
    "The Fantasticar",
    "{3}",
    "Legendary Artifact — Vehicle",
    "4/4",
    "Flying",
    "Whenever you cast a noncreature spell, you may have The Fantasticar become an artifact creature until end of turn.",
    "Whenever you cast your fourth noncreature spell each turn, you may sacrifice The Fantasticar. If you do, create four 4/4 colorless Construct artifact creature tokens with flying and haste."
  ]

def theFrightfulFour : CardDef :=
  fromOracle [
    "The Frightful Four",
    "{3}{B}",
    "Legendary Creature — Villain",
    "4/4",
    "Menace",
    "Whenever an opponent casts their first noncreature spell each turn, that player loses life equal to that spell's mana value."
  ]

def theGreatMound : CardDef :=
  fromOracle [
    "The Great Mound",
    "Land",
    "{T}: Add {C}.",
    "{3}, {T}: Create a tapped Vibranium token. (It's an artifact with indestructible and \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")",
    "{6}, {T}: Draw a card."
  ]

def theHowlingCommandos : CardDef :=
  fromOracle [
    "The Howling Commandos",
    "{1}{W}",
    "Legendary Creature — Human Soldier Hero",
    "3/1",
    "{5}: Creatures you control get +1/+1 until end of turn. Soldiers you control gain vigilance until end of turn."
  ]

def theImmortalWeapons : CardDef :=
  fromOracle [
    "The Immortal Weapons",
    "{4}{R}",
    "Legendary Creature — Human Warrior Hero",
    "4/4",
    "When The Immortal Weapons enter, return target instant or sorcery card from your graveyard to your hand.",
    "Whenever you cast a noncreature spell, target creature gets +2/+0 and gains menace until end of turn. (It can't be blocked except by two or more creatures.)"
  ]

def theSpearOfBashenga : CardDef :=
  fromOracle [
    "The Spear of Bashenga",
    "{4}{W}",
    "Legendary Artifact — Equipment",
    "When The Spear of Bashenga enters, if there is no monarch, you become the monarch.",
    "Equipped creature gets +2/+2 and has vigilance.",
    "Whenever equipped creature attacks the monarch, destroy target tapped nonland permanent that player controls.",
    "Equip {2}"
  ]

def theSpotsPortal : CardDef :=
  fromOracle [
    "The Spot's Portal",
    "{2}{B}",
    "Instant",
    "Put target creature on the bottom of its owner's library. You lose 2 life unless you control a Villain."
  ]

def theSquadronSinister : CardDef :=
  fromOracle [
    "The Squadron Sinister",
    "{5}{U}{R}",
    "Legendary Creature — Human Villain",
    "5/5",
    "Flying, haste",
    "Other Villains you control get +2/+2 and have flying and haste.",
    "Mayhem {3}{U}{R} (You may cast this card from your graveyard for {3}{U}{R} if you discarded it this turn. Timing rules still apply.)"
  ]

def theThanosCopter : CardDef :=
  fromOracle [
    "The Thanos-Copter",
    "{6}",
    "Legendary Artifact — Vehicle",
    "5/5",
    "Flying, haste",
    "When The Thanos-Copter enters, Vehicles you control become artifact creatures until end of turn.",
    "Whenever a Vehicle you control deals combat damage to a player, draw a card.",
    "Crew 2"
  ]

def theThing : CardDef :=
  fromOracle [
    "The Thing",
    "{5}{G}",
    "Legendary Creature — Human Hero",
    "5/5",
    "Trample",
    "At the beginning of combat on your turn, if you've cast a noncreature spell this turn, put four +1/+1 counters on The Thing.",
    "Whenever The Thing attacks, you may pay {R}{G}{W}{U}. When you do, double the number of each kind of counter on any number of target permanents you control."
  ]

def theVisionAndScarletWitch : CardDef :=
  fromOracle [
    "The Vision and Scarlet Witch",
    "{2}{R}{R}",
    "Legendary Artifact Creature — Mutant Hero",
    "3/3",
    "Flying",
    "Whenever you cast a spell, add {R} and put a +1/+1 counter on The Vision and Scarlet Witch."
  ]

def theWaspJanetVanDyne : CardDef :=
  fromOracle [
    "The Wasp, Janet Van Dyne",
    "{2}{W}",
    "Legendary Creature — Human Hero",
    "1/1",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "When The Wasp enters, she deals 4 damage to target tapped creature an opponent controls."
  ]

def theWaspWinsomeAvenger : CardDef :=
  fromOracle [
    "The Wasp, Winsome Avenger",
    "{1}{U}",
    "Legendary Creature — Human Hero",
    "2/1",
    "Flash",
    "Flying",
    "When The Wasp enters, target Hero gains hexproof until end of turn.",
    "Whenever The Wasp attacks, tap target creature defending player controls."
  ]

def theWhizzerClassicSpeedster : CardDef :=
  fromOracle [
    "The Whizzer, Classic Speedster",
    "{3}{R}",
    "Legendary Creature — Human Hero",
    "3/3",
    "First strike, haste"
  ]

def thingSwing : CardDef :=
  fromOracle [
    "Thing Swing",
    "{3}{G}",
    "Instant",
    "This spell costs {2} less to cast if it targets a Hero you control.",
    "Target creature you control deals damage equal to twice its power to target creature an opponent controls."
  ]

def thinkTwice : CardDef :=
  fromOracle [
    "Think Twice",
    "{1}{U}",
    "Instant",
    "Draw a card.",
    "Flashback {2}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def thorAsgardsAvenger : CardDef :=
  fromOracle [
    "Thor, Asgard's Avenger",
    "{2}{R}{R}",
    "Legendary Creature — God Warrior Hero",
    "4/4",
    "Flying",
    "If another source you control would deal damage to an opponent or a permanent an opponent controls, it deals that much damage plus 1 instead."
  ]

def thorGuardianOfMidgard : CardDef :=
  fromOracle [
    "Thor, Guardian of Midgard",
    "{3}{R}{R}",
    "Legendary Creature — God Warrior Hero",
    "5/5",
    "Flying",
    "Whenever a source you control deals noncombat damage to an opponent, you may exile that many cards from the top of your library. You may play those cards this turn."
  ]

def thranDynamo : CardDef :=
  fromOracle [
    "Thran Dynamo",
    "{4}",
    "Artifact",
    "{T}: Add {C}{C}{C}."
  ]

def threeVisits : CardDef :=
  fromOracle [
    "Three Visits",
    "{1}{G}",
    "Sorcery",
    "Search your library for a Forest card, put it onto the battlefield, then shuffle."
  ]

def thrivingBluff : CardDef :=
  fromOracle [
    "Thriving Bluff",
    "Land",
    "This land enters tapped. As it enters, choose a color other than red.",
    "{T}: Add {R} or one mana of the chosen color."
  ]

def thrivingGrove : CardDef :=
  fromOracle [
    "Thriving Grove",
    "Land",
    "This land enters tapped. As it enters, choose a color other than green.",
    "{T}: Add {G} or one mana of the chosen color."
  ]

def thrivingHeath : CardDef :=
  fromOracle [
    "Thriving Heath",
    "Land",
    "This land enters tapped. As it enters, choose a color other than white.",
    "{T}: Add {W} or one mana of the chosen color."
  ]

def thrivingIsle : CardDef :=
  fromOracle [
    "Thriving Isle",
    "Land",
    "This land enters tapped. As it enters, choose a color other than blue.",
    "{T}: Add {U} or one mana of the chosen color."
  ]

def thrivingMoor : CardDef :=
  fromOracle [
    "Thriving Moor",
    "Land",
    "This land enters tapped. As it enters, choose a color other than black.",
    "{T}: Add {B} or one mana of the chosen color."
  ]

def throneOfTheHighCity : CardDef :=
  fromOracle [
    "Throne of the High City",
    "Land",
    "{T}: Add {C}.",
    "{4}, {T}, Sacrifice this land: You become the monarch."
  ]

def thwip : CardDef :=
  fromOracle [
    "Thwip!",
    "{W}",
    "Instant",
    "Target creature gets +2/+2 and gains flying until end of turn. If it's a Spider, you gain 2 life."
  ]

def tigerSharkAbyssalHunter : CardDef :=
  fromOracle [
    "Tiger Shark, Abyssal Hunter",
    "{2}{U/B}{U/B}",
    "Legendary Creature — Shark Human Villain",
    "2/3",
    "Whenever Tiger Shark enters or attacks, he connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on this creature.)",
    "{4}{U/B}: Tiger Shark can't be blocked this turn."
  ]

def timeWarp : CardDef :=
  fromOracle [
    "Time Warp",
    "{3}{U}{U}",
    "Sorcery",
    "Target player takes an extra turn after this one."
  ]

def timelineInquiry : CardDef :=
  fromOracle [
    "Timeline Inquiry",
    "{3}{U}",
    "Instant",
    "Teamwork 2 (As an additional cost to cast this spell, you may tap any number of creatures you control with total power 2 or more.)",
    "Draw three cards. Then discard a card unless this spell was cast using teamwork."
  ]

def tippyToeTerrificPartner : CardDef :=
  fromOracle [
    "Tippy-Toe, Terrific Partner",
    "{3}{G}",
    "Legendary Creature — Squirrel Hero",
    "2/4",
    "If you would create one or more tokens, instead create those tokens plus an additional Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "At the beginning of your end step, if you gained life this turn, draw a card."
  ]

def titanOfLittjara : CardDef :=
  fromOracle [
    "Titan of Littjara",
    "{4}{U}{U}",
    "Creature — Illusion",
    "6/6",
    "As this creature enters, choose a creature type.",
    "This creature is the chosen type in addition to its other types.",
    "Whenever this creature enters or attacks, you may draw a card for each other creature you control that shares a creature type with it. If you do, discard a card."
  ]

def titaniaProudPummeler : CardDef :=
  fromOracle [
    "Titania, Proud Pummeler",
    "{3}{R}",
    "Legendary Creature — Human Villain",
    "3/3",
    "First strike",
    "Melee (Whenever this creature attacks, it gets +1/+1 until end of turn for each opponent you attacked this combat.)",
    "Other creatures you control have melee."
  ]

def titaniumMan : CardDef :=
  fromOracle [
    "Titanium Man",
    "{2}{B}{B}",
    "Legendary Artifact Creature — Human Villain",
    "3/4",
    "Whenever Titanium Man attacks, choose one —",
    "• Titanium Man gains flying until end of turn.",
    "• Titanium Man deals 1 damage to any target."
  ]

def tombstoneCareerCriminal : CardDef :=
  fromOracle [
    "Tombstone, Career Criminal",
    "{2}{B}",
    "Legendary Creature — Human Villain",
    "2/2",
    "When Tombstone enters, return target Villain card from your graveyard to your hand.",
    "Villain spells you cast cost {1} less to cast."
  ]

def tomeOfLegends : CardDef :=
  fromOracle [
    "Tome of Legends",
    "{2}",
    "Artifact — Book",
    "This artifact enters with a page counter on it.",
    "Whenever your commander enters or attacks, put a page counter on this artifact.",
    "{1}, {T}, Remove a page counter from this artifact: Draw a card."
  ]

def tradingPost : CardDef :=
  fromOracle [
    "Trading Post",
    "{4}",
    "Artifact",
    "{1}, {T}, Discard a card: You gain 4 life.",
    "{1}, {T}, Pay 1 life: Create a 0/1 white Goat creature token.",
    "{1}, {T}, Sacrifice a creature: Return target artifact card from your graveyard to your hand.",
    "{1}, {T}, Sacrifice an artifact: Draw a card."
  ]

def tragicArrogance : CardDef :=
  fromOracle [
    "Tragic Arrogance",
    "{3}{W}{W}",
    "Sorcery",
    "For each player, you choose from among the permanents that player controls an artifact, a creature, an enchantment, and a planeswalker. Then each player sacrifices all other nonland permanents they control."
  ]

def triSentinelActOfVengeance : CardDef :=
  fromOracle [
    "Tri-Sentinel, Act of Vengeance",
    "{7}",
    "Legendary Artifact Creature — Robot Villain",
    "7/7",
    "Flying, menace, trample",
    "When Tri-Sentinel enters, for each opponent, Tri-Sentinel deals 3 damage to up to one target creature that player controls.",
    "Unearth {7} ({7}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def typhoidMaryFractured : CardDef :=
  fromOracle [
    "Typhoid Mary, Fractured",
    "{1}{B}{R}",
    "Legendary Creature — Mutant Villain",
    "3/3",
    "Whenever Typhoid Mary attacks, choose one at random. If you discarded a card this turn, you choose one instead.",
    "• Mary — Create a Treasure token.",
    "• Typhoid Mary — Draw a card.",
    "• Bloody Mary — Each opponent loses 2 life and you gain 2 life."
  ]

def ultimateAlliance : CardDef :=
  fromOracle [
    "Ultimate Alliance",
    "{W}",
    "Instant",
    "Ultimate Alliance deals damage equal to the number of creatures you control to target creature."
  ]

def ultimateNullification : CardDef :=
  fromOracle [
    "Ultimate Nullification",
    "{4}{W}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a legendary creature.",
    "Exile all creatures and graveyards. Put Ultimate Nullification on the bottom of its owner's library."
  ]

def ultimoCivilizationsEnd : CardDef :=
  fromOracle [
    "Ultimo, Civilization's End",
    "{4}{B}{B}",
    "Legendary Artifact Creature — Robot Villain",
    "6/5",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When Ultimo enters, each opponent sacrifices a creature of their choice.",
    "{2}{B}, Discard this card: Each opponent sacrifices a creature of their choice."
  ]

def ultronTheAnnihilator : CardDef :=
  fromOracle [
    "Ultron the Annihilator",
    "{3}{B}{B}",
    "Legendary Artifact Creature — Robot Villain",
    "3/4",
    "Flying",
    "Whenever Ultron enters or attacks, create a 2/2 colorless Robot Villain artifact creature token.",
    "Whenever another artifact is put into your graveyard from the battlefield or an artifact card is put into your graveyard from anywhere other than the battlefield, each opponent loses 1 life."
  ]

def ultronsAuxiliary : CardDef :=
  fromOracle [
    "Ultron's Auxiliary",
    "{1}{B}",
    "Artifact Creature — Robot Villain",
    "1/1",
    "Menace",
    "Whenever another artifact is put into your graveyard from the battlefield or an artifact card is put into your graveyard from anywhere other than the battlefield, put a +1/+1 counter on this creature."
  ]

def ultronMachineOverlord : CardDef :=
  fromOracle [
    "Ultron, Machine Overlord",
    "{5}",
    "Legendary Artifact Creature — Robot Villain",
    "4/4",
    "Flying",
    "Other Robots and Constructs you control get +2/+2."
  ]

def ultronUnlimited : CardDef :=
  fromOracle [
    "Ultron, Unlimited",
    "{1}{U}{B}",
    "Legendary Artifact Creature — Robot Villain",
    "2/2",
    "Flying",
    "Whenever Ultron attacks, he connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on this creature.)",
    "Whenever a creature you control connives, you may pay {1}. If you do, create a 2/2 colorless Robot Villain artifact creature token."
  ]

def unclaimedTerritory : CardDef :=
  fromOracle [
    "Unclaimed Territory",
    "Land",
    "As this land enters, choose a creature type.",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. Spend this mana only to cast a creature spell of the chosen type."
  ]

def undeadHandNinja : CardDef :=
  fromOracle [
    "Undead Hand Ninja",
    "{1}{B}",
    "Creature — Zombie Ninja Villain",
    "2/1",
    "Deathtouch",
    "Whenever one or more creature cards leave your graveyard, each opponent loses 1 life and you gain 1 life."
  ]

def unluckyWitness : CardDef :=
  fromOracle [
    "Unlucky Witness",
    "{R}",
    "Creature — Human Citizen",
    "1/1",
    "When this creature dies, exile the top two cards of your library. Until your next end step, you may play one of those cards."
  ]

def unstableExperiment : CardDef :=
  fromOracle [
    "Unstable Experiment",
    "{1}{U}",
    "Instant",
    "Target player draws a card, then up to one target creature you control connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on that creature.)"
  ]

def unstableMoleculeSuit : CardDef :=
  fromOracle [
    "Unstable Molecule Suit",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and has indestructible.",
    "Equip commander {2}",
    "Equip {4}"
  ]

def valentinaAllegraDeFontaine : CardDef :=
  fromOracle [
    "Valentina Allegra de Fontaine",
    "{2}{B}",
    "Legendary Creature — Human Spy Villain",
    "2/3",
    "Other Villains you control are Heroes in addition to their other types.",
    "{T}: Target Hero you control connives. Activate only as a sorcery. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on that creature.)"
  ]

def valeriaRichardsPrecocious : CardDef :=
  fromOracle [
    "Valeria Richards, Precocious",
    "{3}{U}",
    "Legendary Creature — Human Scientist Hero",
    "3/3",
    "Noncreature spells you cast cost {1} less to cast.",
    "Whenever you cast your first noncreature spell each turn, draw a card."
  ]

def valkyriorSkyrider : CardDef :=
  fromOracle [
    "Valkyrior Skyrider",
    "{4}{W}",
    "Creature — God Warrior Hero",
    "3/4",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "When this creature enters, you gain 4 life."
  ]

def vaultGuardsman : CardDef :=
  fromOracle [
    "Vault Guardsman",
    "{5}{W}",
    "Artifact Creature — Human Advisor",
    "3/4",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "When this creature enters, exile target artifact or creature an opponent controls until this creature leaves the battlefield."
  ]

def venomEvilUnleashed : CardDef :=
  fromOracle [
    "Venom, Evil Unleashed",
    "{4}{B}",
    "Legendary Creature — Symbiote Villain",
    "4/5",
    "Deathtouch",
    "{2}{B}, Exile this card from your graveyard: Put two +1/+1 counters on target creature. It gains deathtouch until end of turn. Activate only as a sorcery."
  ]

def venomizedCat : CardDef :=
  fromOracle [
    "Venomized Cat",
    "{2}{B}",
    "Creature — Symbiote Cat Villain",
    "2/3",
    "Deathtouch",
    "When this creature enters, mill two cards. (Put the top two cards of your library into your graveyard.)"
  ]

def vibraniumMiningMech : CardDef :=
  fromOracle [
    "Vibranium Mining Mech",
    "{4}",
    "Artifact — Vehicle",
    "6/6",
    "Trample",
    "Whenever this Vehicle enters or attacks, create a tapped Vibranium token. (It's an artifact with indestructible and \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")",
    "{2}: This Vehicle gets +1/+0 until end of turn.",
    "Crew 2"
  ]

def vibraniumStrikeGauntlets : CardDef :=
  fromOracle [
    "Vibranium Strike Gauntlets",
    "{4}",
    "Artifact — Equipment",
    "Flash",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +3/+0 and has trample and \"Whenever this creature deals combat damage to a player, draw a card.\"",
    "Equip {3}"
  ]

def victorManchaRunaway : CardDef :=
  fromOracle [
    "Victor Mancha, Runaway",
    "{5}",
    "Legendary Artifact Creature — Human Hero",
    "4/4",
    "When Victor Mancha enters, exile target card from your graveyard. You may play it for as long as you control Victor Mancha."
  ]

def victorTimelyWilyTycoon : CardDef :=
  fromOracle [
    "Victor Timely, Wily Tycoon",
    "{4}{U}",
    "Legendary Creature — Human Artificer Villain",
    "3/4",
    "When Victor Timely enters, you may cast target artifact, instant, or sorcery card with mana value 4 or less from your graveyard without paying its mana cost. If that spell would be put into your graveyard, exile it instead."
  ]

def villainousSyndication : CardDef :=
  fromOracle [
    "Villainous Syndication",
    "{1}{B}",
    "Enchantment — Plan",
    "Tap an untapped Villain you control: Mill a card. Put a plan counter on this enchantment. Activate only as a sorcery. (To mill a card, put the top card of your library into your graveyard.)",
    "When the fourth plan counter is put on this enchantment, sacrifice it. When you do, return target creature card from your graveyard to the battlefield."
  ]

def viperCruelConspirator : CardDef :=
  fromOracle [
    "Viper, Cruel Conspirator",
    "{1}{B}",
    "Legendary Creature — Human Assassin Villain",
    "2/2",
    "{B}: Target creature that's attacking alone gets +1/+1 until end of turn.",
    "{B}: Target creature that's attacking alone gains your choice of deathtouch or lifelink until end of turn."
  ]

def virtualAssistant : CardDef :=
  fromOracle [
    "Virtual Assistant",
    "{1}{U}",
    "Artifact Creature — Illusion Advisor",
    "3/3",
    "Defender",
    "Whenever you cast a spell using teamwork, create a 1/1 colorless Robot Hero artifact creature token with flying."
  ]

def virtuousVariant : CardDef :=
  fromOracle [
    "Virtuous Variant",
    "{2}{W}",
    "Creature — Spider Human Hero",
    "1/2",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "When this creature enters, put a +1/+1 counter on target creature you control."
  ]

def visionSpectralSynthezoid : CardDef :=
  fromOracle [
    "Vision, Spectral Synthezoid",
    "{6}{U}{U}",
    "Legendary Artifact Creature — Robot Hero",
    "2/5",
    "Flying",
    "Once during each of your turns, you may cast a noncreature or Robot spell from your hand without paying its mana cost."
  ]

def visionSynthezoidAvenger : CardDef :=
  fromOracle [
    "Vision, Synthezoid Avenger",
    "{4}",
    "Legendary Artifact Creature — Robot Hero",
    "3/3",
    "Flying",
    "Whenever a player casts a spell, if it isn't that player's turn, choose one —",
    "• Put a +1/+1 counter on Vision.",
    "• Vision phases out. (Treat him and anything attached to him as though they don't exist until your next turn.)"
  ]

def voidHelix : CardDef :=
  fromOracle [
    "Void Helix",
    "{4}{B}{B}",
    "Instant",
    "Void Helix deals 5 damage to any target and you gain 5 life."
  ]

def voltaicWhip : CardDef :=
  fromOracle [
    "Voltaic Whip",
    "{2}{B}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0 and has \"Whenever this creature attacks alone, you draw a card and lose 1 life.\"",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def voraciousBrood : CardDef :=
  fromOracle [
    "Voracious Brood",
    "{2}{G}",
    "Creature — Alien Insect",
    "1/1",
    "This creature enters with a +1/+1 counter on it for each creature card in your graveyard.",
    "Whenever one or more creature cards are put into your graveyard from anywhere, put that many +1/+1 counters on this creature."
  ]

def vultureFeatheredFiend : CardDef :=
  fromOracle [
    "Vulture, Feathered Fiend",
    "{2}{U}{U}",
    "Legendary Creature — Human Artificer Villain",
    "2/4",
    "Flying",
    "Whenever one or more creatures you control with flying deal combat damage to a player, put a +1/+1 counter on each of those creatures and draw a card."
  ]

def wkabiShieldOfTheNation : CardDef :=
  fromOracle [
    "W'Kabi, Shield of the Nation",
    "{1}{G}",
    "Legendary Creature — Human Warrior Hero",
    "2/3",
    "Vigilance",
    "Whenever you attack with your commander, if you control an artifact with mana value 4 or greater, create a 4/4 green Rhino creature token with trample."
  ]

def wakandaForever : CardDef :=
  fromOracle [
    "Wakanda Forever!",
    "{4}{G}{G}",
    "Sorcery",
    "Reveal the top six cards of your library. You may put a permanent card from among them onto the battlefield with an indestructible counter on it. You may put a permanent card from among them into your hand. Put the rest into your graveyard."
  ]

def wakandanShieldGuard : CardDef :=
  fromOracle [
    "Wakandan Shield Guard",
    "{1}{W}",
    "Creature — Human Soldier",
    "1/1",
    "When this creature enters, create a 1/1 white Soldier creature token."
  ]

def wakandanTusker : CardDef :=
  fromOracle [
    "Wakandan Tusker",
    "{1}{G/W}",
    "Creature — Elephant",
    "2/3",
    "Whenever this creature becomes tapped, you gain 1 life and scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def wallOff : CardDef :=
  fromOracle [
    "Wall Off",
    "{3}{W}",
    "Instant",
    "This spell costs {1} less to cast for each creature your opponents control.",
    "Create a 0/4 colorless Wall creature token with defender. You gain 4 life."
  ]

def wandasVision : CardDef :=
  fromOracle [
    "Wanda's Vision",
    "{3}{R}{R}",
    "Enchantment",
    "Whenever you cast your second spell each turn, exile cards from the top of your library until you exile a nonland card. You may cast that card without paying its mana cost."
  ]

def warMachineAvengingArsenal : CardDef :=
  fromOracle [
    "War Machine, Avenging Arsenal",
    "{4}{R}",
    "Legendary Artifact Creature — Human Hero",
    "3/5",
    "Flying",
    "Whenever War Machine attacks, attacking modified creatures you control gain double strike until end of turn. (Equipment, Auras you control, and counters are modifications.)"
  ]

def warMachineJamesRhodes : CardDef :=
  fromOracle [
    "War Machine, James Rhodes",
    "{3}{W/U}",
    "Legendary Artifact Creature — Human Hero",
    "3/2",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Whenever War Machine attacks, tap up to one target creature."
  ]

def warriorsOfWakanda : CardDef :=
  fromOracle [
    "Warriors of Wakanda",
    "{3}{G}",
    "Creature — Human Warrior",
    "4/4",
    "Trample (This creature can deal excess combat damage to the player it's attacking.)"
  ]

def waspShrinkingSavior : CardDef :=
  fromOracle [
    "Wasp, Shrinking Savior",
    "{2}{U}",
    "Legendary Creature — Human Hero",
    "1/3",
    "Flying",
    "Whenever Wasp attacks, up to one other target creature gets -3/-0 until your next turn. Then draw a card for each creature with power less than 0 on the battlefield."
  ]

def westCoastExpansion : CardDef :=
  fromOracle [
    "West Coast Expansion",
    "{X}{U}{U}",
    "Sorcery",
    "Draw X cards. If X is 5 or more, you may cast a Hero spell from your hand without paying its mana cost."
  ]

def whirlwindKillerCyclone : CardDef :=
  fromOracle [
    "Whirlwind, Killer Cyclone",
    "{2}{R}",
    "Legendary Creature — Mutant Villain",
    "2/3",
    "Haste",
    "Whenever one or more creatures you control that entered this turn attack a player, target creature that player controls can't block this turn."
  ]

def whispersilkCloak : CardDef :=
  fromOracle [
    "Whispersilk Cloak",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature can't be blocked and has shroud. (It can't be the target of spells or abilities.)",
    "Equip {2}"
  ]

def whiteTigerAmuletKeeper : CardDef :=
  fromOracle [
    "White Tiger, Amulet Keeper",
    "{1}{G}",
    "Legendary Creature — Human Hero",
    "3/1",
    "{3}{G}, Exile this card from your graveyard: Draw a card. You may put a land card from your hand onto the battlefield."
  ]

def whiteWidowYelenaBelova : CardDef :=
  fromOracle [
    "White Widow, Yelena Belova",
    "{1}{B}",
    "Legendary Creature — Human Assassin Villain",
    "1/2",
    "Deathtouch",
    "Whenever a creature you control with deathtouch deals combat damage to a player, put a +1/+1 counter on it."
  ]

def whoosh : CardDef :=
  fromOracle [
    "Whoosh!",
    "{1}{U}",
    "Instant",
    "Kicker {1}{U} (You may pay an additional {1}{U} as you cast this spell.)",
    "Return target nonland permanent to its owner's hand. If this spell was kicked, draw a card."
  ]

def wiccanYoungAvenger : CardDef :=
  fromOracle [
    "Wiccan, Young Avenger",
    "{3}{R}",
    "Legendary Creature — Mutant Warlock Hero",
    "3/3",
    "Whenever you cast a noncreature spell, exile the top card of your library. Until your next end step, you may play that card."
  ]

def wildPackSquad : CardDef :=
  fromOracle [
    "Wild Pack Squad",
    "{2}{W}",
    "Creature — Human Mercenary",
    "2/3",
    "At the beginning of combat on your turn, up to one target creature gains first strike and vigilance until end of turn."
  ]

def willieLumpkinPostman : CardDef :=
  fromOracle [
    "Willie Lumpkin, Postman",
    "{W}{U}",
    "Legendary Creature — Human Citizen",
    "1/3",
    "Willie Lumpkin can't be blocked.",
    "Whenever Willie Lumpkin deals combat damage to an opponent, you draw a card and that player may draw a card. If they do, that player can't attack you or permanents you control during their next turn."
  ]

def winterSoldierBuckyBarnes : CardDef :=
  fromOracle [
    "Winter Soldier, Bucky Barnes",
    "{W}",
    "Legendary Creature — Human Soldier Hero",
    "2/2",
    "Winter Soldier enters tapped."
  ]

def winterSoldierRebornAvenger : CardDef :=
  fromOracle [
    "Winter Soldier, Reborn Avenger",
    "{4}{W}",
    "Legendary Creature — Human Soldier Hero",
    "3/5",
    "Whenever Winter Soldier attacks, return target creature card with mana value less than or equal to Winter Soldier's power from your graveyard to the battlefield. If a Hero enters this way, it enters with an additional +1/+1 counter on it."
  ]

def wisecrack : CardDef :=
  fromOracle [
    "Wisecrack",
    "{2}{R}",
    "Instant",
    "Target creature deals damage equal to its power to itself. If that creature is attacking, Wisecrack deals 2 damage to that creature's controller."
  ]

def witheringTorment : CardDef :=
  fromOracle [
    "Withering Torment",
    "{2}{B}",
    "Instant",
    "Destroy target creature or enchantment. You lose 2 life."
  ]

def wolfsbaneHighlandHero : CardDef :=
  fromOracle [
    "Wolfsbane, Highland Hero",
    "{1}{G}",
    "Legendary Creature — Mutant Werewolf Hero",
    "2/2",
    "Trample (This creature can deal excess combat damage to the player she's attacking.)",
    "{2}{G}: Wolfsbane gets +2/+2 until end of turn. Activate only once each turn."
  ]

def wolverineClawsOut : CardDef :=
  fromOracle [
    "Wolverine, Claws Out",
    "{3}{G}",
    "Legendary Creature — Mutant Berserker Hero",
    "2/5",
    "You may have Wolverine assign his combat damage as though he weren't blocked.",
    "Whenever a Mutant you control attacks, double its power until end of turn."
  ]

def wondrousRevival : CardDef :=
  fromOracle [
    "Wondrous Revival",
    "{4}{W}{W}",
    "Sorcery",
    "Return up to three target Hero creature cards from your graveyard to the battlefield."
  ]

def x23DeadlyWeapon : CardDef :=
  fromOracle [
    "X-23, Deadly Weapon",
    "{2}{G}",
    "Legendary Creature — Mutant Berserker Hero",
    "3/3",
    "Whenever another Mutant you control enters, put a +1/+1 counter on that creature and a +1/+1 counter on X-23."
  ]

def zardaThePowerPrincess : CardDef :=
  fromOracle [
    "Zarda, the Power Princess",
    "{3}{W}",
    "Legendary Creature — Human Warrior Hero",
    "2/4",
    "Flying",
    "Other Heroes you control have exalted. (Whenever a creature you control attacks alone, it gets +1/+1 until end of turn for each instance of exalted among permanents you control.)"
  ]

def zuriWarriorOfWakanda : CardDef :=
  fromOracle [
    "Zuri, Warrior of Wakanda",
    "{1}{G}",
    "Legendary Creature — Human Warrior Hero",
    "2/2",
    "Trample",
    "Whenever you cast an artifact spell with mana value 4 or greater, put a +1/+1 counter on each creature you control."
  ]

/-- Every unique card in Magic: The Gathering | Marvel Super Heroes Commander (MSC). -/
@[irreducible, noinline] def marvelSuperHeroesCommanderCards : Array CardDef := #[
  aimBot,
  abominationIrradiatedBrute,
  abominationWorldRavager,
  absorbingManAndTitania,
  acceleratedEvolution,
  advancingTheSpirit,
  ageOfUltron,
  alexWilderRunaway,
  aliciaMastersSkilledSculptor,
  alienSymbiosis,
  amazingSpiderGirl,
  ancestralCommunion,
  annieJoinsUp,
  antMansAirForce,
  antManElusiveAvenger,
  antManReformedRogue,
  antManScottLang,
  arcaneDenial,
  arcaneSignet,
  archnemesis,
  armedAssailant,
  asgardianInspiration,
  astonishingSpiderMan,
  atlanteanSkirmisher,
  atlasSizableStooge,
  auntMay,
  austereCommand,
  avenge,
  avengersQuinjet,
  bastPantherGoddess,
  bastionProtector,
  batrocTheLeaper,
  beastMode,
  beastWithin,
  bedevil,
  bigBertha,
  bigScore,
  bigWheel,
  bionicBlow,
  birdsOfParadise,
  blackBoltInhumanKing,
  blackMarketConnections,
  blackPantherClawsOfBast,
  blackPantherMostDangerous,
  blackTomCassidy,
  blackWidowAgileAvenger,
  blackWidowDaringOperative,
  blackWidowDeadlyHunter,
  blackWidowIntelExpert,
  blackWidowNatashaRomanoff,
  blasphemousAct,
  blueMarvelAdamBrashear,
  blurOfHeroism,
  bobReluctantHYDRAAgent,
  boomerangBladeFlinger,
  bountifulPromenade,
  bovineIntervention,
  brawnAmadeusCho,
  buckyBarnesEagerAlly,
  bushmasterCoiledHenchman,
  canopyVista,
  canyonSlough,
  captainAmericasMotorcycle,
  captainAmericaLiberator,
  captainAmericaSkybound,
  captainAmericaSteveRogers,
  captainAmericaTeamLeader,
  captainAmericaUnbowed,
  captainMarvelApexAvenger,
  captainMarvelShootingStar,
  captainsDefense,
  chameleonMasterOfDisguise,
  chaosWarp,
  chaseSteinRunaway,
  chokedEstuary,
  chromaticLantern,
  cinderGlade,
  citizenVHelmutZemo,
  cityPigeon,
  cleansingNova,
  cleverConcealment,
  clifftopRetreat,
  coastalPeak,
  collectiveEffort,
  collectorsCase,
  colossalCollision,
  colossusSteelStalwart,
  commandTower,
  commonCrook,
  communeWithDinosaurs,
  concentratedFire,
  conduitOfWorlds,
  containmentConstruct,
  contractHero,
  cosmicCrucible,
  costumeCloset,
  councilOfReeds,
  countNefaria,
  covetedJewel,
  criminalEnterprise,
  crimsonCowlMasterOfEvil,
  crimsonOperative,
  crossoverCollaboration,
  crumblingNecropolis,
  crystalInhumanPrincess,
  cultivate,
  currencyConverter,
  cutADeal,
  dailyBugleNewspaper,
  dailyBugleReporters,
  damoclesBaseSwordOfKang,
  daredevilsBillyClub,
  daredevilFearlessFighter,
  darkRitual,
  darwinAdaptiveMutant,
  daughterOfTheDeep,
  deadlyDispute,
  deepAnalysis,
  destroyEvil,
  devilDinosaur,
  directorNickFury,
  dismantlingWave,
  dismissiveDenial,
  dispatch,
  divineVisitation,
  docOcksHenchmen,
  docOckSinisterScientist,
  doctorDoomKingOfLatveria,
  doctorDoomUnrivaled,
  doctorJaneFoster,
  doctorSpectrum,
  doctorStrangeSurgeon,
  donaldBlakeGuiseOfThor,
  doomBlade,
  doomsServoGuards,
  doomsTimePlatform,
  doombotHarbinger,
  doomfall,
  doomsday,
  doorOfDestinies,
  doorman,
  doraMilajeElite,
  dragonManReformedRobot,
  dragonskullSummit,
  drownedCatacomb,
  eerieGravestone,
  elektraFemmeFatale,
  endlessRanksOfHYDRA,
  everettKRossHaplessAttache,
  evolvingWilds,
  exoticOrchard,
  experimentalArmor,
  expressiveIteration,
  extractPower,
  extremisElite,
  fabledPassage,
  falconAndRedwing,
  falconJoaquinTorres,
  fallToEarth,
  fantasticBounce,
  fantasticElasticity,
  farseek,
  fellwarStone,
  feralFerocity,
  fetidPools,
  fightForTheThrone,
  firebirdBlazingRanger,
  firstFamily,
  fixerTechnoTerror,
  flameOn,
  flashThompsonSpiderFan,
  flatman,
  fleecemaneLion,
  floraColossus,
  flyingDrone,
  flyingOctobot,
  foggyNelsonOnRetainer,
  fogwellsGym,
  folkHero,
  forebodingRuins,
  fortifiedVillage,
  franklinRichardsAscendant,
  frostboilSnarl,
  furiousStrength,
  furycalmSnarl,
  galactusDevourerOfWorlds,
  gallantCitizen,
  galvanicIteration,
  gammaGrotesque,
  generalThunderboltRoss,
  generousGift,
  genesisUltimatum,
  gertAndOldLaceRunaways,
  giantManGargantuanGenius,
  giftOfImmortality,
  gildedLotus,
  glacialFortress,
  glamorousGrapplers,
  glitteringMassif,
  gloriousPurpose,
  goliathMassManipulator,
  grapeshot,
  gravitonFundamentalForce,
  greaterGood,
  greenGoblinBackForMore,
  grimReapersScythe,
  herbieLovableRobot,
  hydraDisintegrator,
  hammerOfNazahn,
  hammerheadMaggiaBoss,
  happyHoganBodyguard,
  happyHoganDauntlessDriver,
  harmonize,
  hatutZerazeStrikeForce,
  hawkeyesShot,
  hawkeyeAvengingArcher,
  hawkeyeBowslinger,
  hawkeyeClintBarton,
  hawkeyeTrickShot,
  heartShapedHerb,
  helmOfTheHost,
  helmutZemoMastermind,
  heraldsHorn,
  herculesOlympianHero,
  heroInTraining,
  herosBlade,
  heroesForHire,
  heroesHangout,
  heroicReturn,
  heroicSacrifice,
  heroicTeamwork,
  hinterlandHarbor,
  hitMonkey,
  hobgoblinMantledMarauder,
  hulksThunderclap,
  hulkAlwaysAngry,
  hulkBruceBanner,
  hulkBrutalBrawler,
  hulkStrongestThereIs,
  hulkbusterArmor,
  hulklingYoungAvenger,
  hullBreach,
  humanTorch,
  hyperionsAtomicVision,
  hyperionSupremeHero,
  icemanAndFirestar,
  iconicShield,
  immortusMasterOfEternity,
  imperialCosmographer,
  impossibleMan,
  infernalRebirth,
  infinityFormula,
  ingeniousSmith,
  innerDemonsGangsters,
  inspiredFire,
  intoTheTimeVortex,
  intrepidAce,
  invisibleForceField,
  invisibleWoman,
  ironFistHeroForHire,
  ironLadYoungAvenger,
  ironManArmoredAvenger,
  ironManBleedingEdge,
  ironManFuturistParagon,
  ironManModernMarvel,
  ironManTonyStark,
  ironMongerSadisticTycoon,
  ironSuitcase,
  irrigatedFarmland,
  itsClobberinTime,
  jackOfHeartsVolatileHero,
  jarvisEarthsMightiestButler,
  jocastaAutomatonAvenger,
  kangDynasty,
  kangPrime,
  karolinaDeanRunaway,
  killmongerRuthlessUsurper,
  kimoyoBeads,
  kindredDiscovery,
  kindredDominance,
  kingSolomonsFrogs,
  kingpinWilsonFisk,
  klawMasterOfSound,
  ladyLokiAgentOfChaos,
  ladySpiderMaybelleReilly,
  lethalScheme,
  lightningBolt,
  lightningGreaves,
  livingLaser,
  livingLiesOfLoki,
  livingLightningChargedUp,
  lockjawSlobberingTeleporter,
  lokisScepter,
  lokiGodOfLies,
  lokiLordOfMisrule,
  lokiTheDeceiver,
  loveOnTheBattlefield,
  loyalGuardian,
  loyalRetainers,
  luckyThePizzaDog,
  lukeCageHeroForHire,
  lurkingLizards,
  luxurySuite,
  mbakuJabariChieftain,
  modokEvilIntellect,
  mach1SwoopingScoundrel,
  mjRisingStar,
  machineManModelX51,
  madameHydraReanimated,
  makeYourMove,
  mandroidSquadron,
  martialCoup,
  marvelBoyNohVarr,
  marvelousMelee,
  maskedMeower,
  mattMurdockJusticeSeeker,
  medusaInhumanQueen,
  metallicMimic,
  metalworkColossus,
  meteorGolem,
  methodsOfTheMighty,
  midnightAngelArmor,
  mindsDilation,
  mindsEye,
  minionMissile,
  minotaurRoxxonCEO,
  mirageMirror,
  mistCloakedHerald,
  misterFantastic,
  misterImmortal,
  mjolnirsMight,
  mobLookout,
  mockingbirdBobbiMorse,
  moleculeMan,
  mollyHayesRunaway,
  moltenLavamancer,
  monologueTax,
  moonBoyDinoRider,
  mountain,
  msMarvelElasticAlly,
  multiversalRecruitment,
  mysteriosMirage,
  mysticMonastery,
  nyamiClassMotherShip,
  nakiaWakandanOperative,
  namorAtlanteanKing,
  namorScourgeOfTheSeas,
  namoraTheSeaQueen,
  naturesLore,
  negativeZonePortal,
  nickFurySpymaster,
  nicoMinoruRunaway,
  nightsWhisper,
  nighthawkDarkDefender,
  novaFlame,
  okoyeMightyAndAdored,
  originOfBlackWidow,
  originOfCaptainAmerica,
  originOfIronMan,
  originOfThor,
  originOfTheHulk,
  overwhelmingStampede,
  pacifism,
  palaceJailer,
  pantherHabit,
  pantherRobot,
  patchworkBanner,
  pathOfAncestry,
  pathOfDiscovery,
  pathToExile,
  patriotYoungAvenger,
  peggyCarterSecretAgent,
  pharaohRamaTut,
  photonLadyOfLight,
  photonMightyMarvel,
  pickUpThePace,
  plains,
  plazaOfHeroes,
  portTown,
  powerBoost,
  powerPack,
  prairieStream,
  professorHulk,
  progenitorsIcon,
  promiseOfLoyalty,
  propaganda,
  prowlerClawedThief,
  pumpkinBombardment,
  puppetMasterStringPuller,
  quantumEntanglement,
  quantumMisalignment,
  quantumReduction,
  queenMotherRamonda,
  quicksilverPietroMaximoff,
  quicksilverSpeedster,
  quinjetTechnician,
  radiantSummit,
  radioactiveMan,
  raiseThePalisade,
  razorvergeThicket,
  reconnaissanceMission,
  recurringInsight,
  redGhostIntangibleGenius,
  reedRichardsSmartestMan,
  rejuvenatingSprings,
  relicOfLegends,
  repulsorBots,
  repulsorRays,
  rescuePepperPotts,
  returnOfTheMoleMan,
  rhinosRampage,
  rhinoTerribleTrampler,
  ripApart,
  roboticsMastery,
  rocketPoweredGoblinGlider,
  romanticRendezvous,
  rootboundCrag,
  royalTalonFighterJet,
  sadisticSlash,
  sauronDinoDevotee,
  savageLands,
  scarletWitchChaoticAvenger,
  scarletWitchWandaMaximoff,
  scatteredGroves,
  scavengerGrounds,
  scorchedGeyser,
  scourglass,
  scoutTheCity,
  secludedCourtyard,
  secureDetention,
  seizeTheDay,
  selflessPoliceCaptain,
  shangChiAndTheTenRings,
  shangChiMartialMentor,
  sheHulkAttorneyAtLaw,
  sheHulkJenniferWalters,
  sheHulkWallbreaker,
  shiarSoldier,
  shipwreckPatrol,
  shock,
  shurisFabricator,
  shuriVibraniumTechnologist,
  shuriTheBlackPanther,
  sifsSpearmaster,
  silverSurferCosmicVoyager,
  silverSurferGalactussHerald,
  skullclamp,
  skyCycle,
  smashingSpree,
  smolderingMarsh,
  soddenVerdure,
  solRing,
  soldierOn,
  solemnSimulacrum,
  songbirdSonicScreamer,
  spaceshift,
  sparkDouble,
  spectacularTactics,
  spectatorSeating,
  spiderGwenFreeSpirit,
  spiderManHometownHero,
  spiderManNewChampion,
  spiderManWebSlinger,
  spiderManWebSpinner,
  spiderMobile,
  spiderRexDaringDino,
  spiderUK,
  starksIngenuity,
  starlingAerialAlly,
  statureYoungAvenger,
  stegronTheDinosaurMan,
  stickFearlessMentor,
  stiltManToweringTerror,
  stormQueenOfWakanda,
  stormShakerOfSkies,
  strategicIntervention,
  stunningShot,
  suddenStrike,
  sulfurFalls,
  sungrassPrairie,
  sunkenHollow,
  sunpetalGrove,
  superiorFoesOfSpiderMan,
  swarmBeingOfBees,
  swiftfootBoots,
  swordOfTheAnimist,
  swordsToPlowshares,
  swordsmansSteel,
  syphonMind,
  tchakaVenerableKing,
  tchallaTheBlackPanther,
  tvaBureaucrat,
  talismanOfConviction,
  talismanOfCreativity,
  talismanOfDominance,
  talismanOfIndulgence,
  talismanOfProgress,
  tauntFromTheRampart,
  taxiDriver,
  teamTransmitter,
  terminate,
  terramorph,
  terramorphicExpanse,
  terrificTeamUp,
  thanosDeathsConsort,
  theCloneSaga,
  theFabulousFrogMan,
  theFalconSamWilson,
  theFantasticFour,
  theFantasticar,
  theFrightfulFour,
  theGreatMound,
  theHowlingCommandos,
  theImmortalWeapons,
  theSpearOfBashenga,
  theSpotsPortal,
  theSquadronSinister,
  theThanosCopter,
  theThing,
  theVisionAndScarletWitch,
  theWaspJanetVanDyne,
  theWaspWinsomeAvenger,
  theWhizzerClassicSpeedster,
  thingSwing,
  thinkTwice,
  thorAsgardsAvenger,
  thorGuardianOfMidgard,
  thoughtVessel,
  thranDynamo,
  threeVisits,
  thrivingBluff,
  thrivingGrove,
  thrivingHeath,
  thrivingIsle,
  thrivingMoor,
  throneOfTheHighCity,
  thwip,
  tigerSharkAbyssalHunter,
  timeWarp,
  timelineInquiry,
  tippyToeTerrificPartner,
  titanOfLittjara,
  titaniaProudPummeler,
  titaniumMan,
  tombstoneCareerCriminal,
  tomeOfLegends,
  toxicDeluge,
  tradingPost,
  tragicArrogance,
  triSentinelActOfVengeance,
  typhoidMaryFractured,
  ultimateAlliance,
  ultimateNullification,
  ultimoCivilizationsEnd,
  ultronTheAnnihilator,
  ultronsAuxiliary,
  ultronMachineOverlord,
  ultronUnlimited,
  unclaimedTerritory,
  undeadHandNinja,
  unluckyWitness,
  unstableExperiment,
  unstableMoleculeSuit,
  valentinaAllegraDeFontaine,
  valeriaRichardsPrecocious,
  valkyriorSkyrider,
  valorousStance,
  vandalblast,
  vanquishTheHorde,
  vaultGuardsman,
  venomEvilUnleashed,
  venomizedCat,
  vibraniumMiningMech,
  vibraniumStrikeGauntlets,
  victorManchaRunaway,
  victorTimelyWilyTycoon,
  villainousSyndication,
  viperCruelConspirator,
  virtualAssistant,
  virtuousVariant,
  visionSpectralSynthezoid,
  visionSynthezoidAvenger,
  voidHelix,
  voltaicWhip,
  voraciousBrood,
  vultureFeatheredFiend,
  wkabiShieldOfTheNation,
  wakandaForever,
  wakandanShieldGuard,
  wakandanTusker,
  wallOff,
  wandasVision,
  warMachineAvengingArsenal,
  warMachineJamesRhodes,
  warriorsOfWakanda,
  waspShrinkingSavior,
  westCoastExpansion,
  whirlwindOfThought,
  whirlwindKillerCyclone,
  whispersilkCloak,
  whiteTigerAmuletKeeper,
  whiteWidowYelenaBelova,
  whoosh,
  wiccanYoungAvenger,
  wildPackSquad,
  willieLumpkinPostman,
  winterSoldierBuckyBarnes,
  winterSoldierRebornAvenger,
  wisecrack,
  witheringTorment,
  wolfsbaneHighlandHero,
  wolverineClawsOut,
  wondrousRevival,
  x23DeadlyWeapon,
  zardaThePowerPrincess,
  zuriWarriorOfWakanda
]

end Mtg.Engine.Catalog
