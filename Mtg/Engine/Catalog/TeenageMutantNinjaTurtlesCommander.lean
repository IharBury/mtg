import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Teenage Mutant Ninja Turtles Commander catalog

Oracle characteristics for every unique card in *Magic: The Gathering | Teenage Mutant Ninja Turtles Commander* (TMC).
Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined
in earlier catalog modules are reused directly.

Source: Gatherer set `TMC` (https://gatherer.wizards.com/sets/TMC; 132 English
printings deduplicating to 117 unique Oracle cards). When Scryfall does not
match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def acidicSlime : CardDef :=
  fromOracle [
    "Acidic Slime",
    "{3}{G}{G}",
    "Creature — Ooze",
    "2/2",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "When this creature enters, destroy target artifact, enchantment, or land."
  ]

def aprilOneilHumanElement : CardDef :=
  fromOracle [
    "April O'Neil, Human Element",
    "{3}{U}",
    "Legendary Creature — Human Detective",
    "2/5",
    "Whenever a player casts an artifact, instant, or sorcery spell, you create a Mutagen token. (It's an artifact with \"{1}, {T}, Sacrifice this token: Put a +1/+1 counter on target creature. Activate only as a sorcery.\")"
  ]

def aprilOneilLiveOnTheScene : CardDef :=
  fromOracle [
    "April O'Neil, Live on the Scene",
    "{1}{U}",
    "Legendary Creature — Human Detective",
    "2/1",
    "Whenever a Mutant, Ninja, or Turtle you control enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Partner—Character select"
  ]

def arcadeCabinet : CardDef :=
  fromOracle [
    "Arcade Cabinet",
    "{3}",
    "Artifact",
    "When this artifact enters, put a +1/+1 counter on each of up to four target creatures.",
    "{2}, {T}, Sacrifice a token: Double the number of each kind of counter on target creature."
  ]

def ashBarrens : CardDef :=
  fromOracle [
    "Ash Barrens",
    "Land",
    "{T}: Add {C}.",
    "Basic landcycling {1} ({1}, Discard this card: Search your library for a basic land card, reveal it, put it into your hand, then shuffle.)"
  ]

def baxterFlyInTheOintment : CardDef :=
  fromOracle [
    "Baxter, Fly in the Ointment",
    "{3}{U}",
    "Legendary Creature — Insect Mutant Scientist",
    "2/2",
    "Whenever Baxter enters or attacks, each creature you control with a counter on it gains flying until end of turn.",
    "Whenever you draw a card, put a +1/+1 counter on Baxter."
  ]

def bebopSkullAndCrossbones : CardDef :=
  fromOracle [
    "Bebop, Skull & Crossbones",
    "{1}{B}",
    "Legendary Creature — Boar Mutant",
    "2/1",
    "Partner with Rocksteady, Mutant Marauder (When this creature enters, target player may put Rocksteady into their hand from their library, then shuffle.)",
    "Deathtouch",
    "Whenever Bebop deals combat damage to a player, you may draw X cards, where X is the number of counters on Bebop. If you do, you lose X life."
  ]

def bigApple3AM : CardDef :=
  fromOracle [
    "Big Apple, 3 a.m.",
    "Land",
    "This land enters tapped. As it enters, choose a color.",
    "{T}: Add one mana of the chosen color.",
    "{5}, {T}: Create a 1/1 black Rat creature token for each opponent you have."
  ]

def bigMotherMouser : CardDef :=
  fromOracle [
    "Big Mother Mouser",
    "{4}",
    "Artifact Creature — Robot",
    "0/0",
    "This creature enters with two +1/+1 counters on it.",
    "Whenever this creature attacks, double the number of +1/+1 counters on it.",
    "When this creature dies, create a number of 1/1 colorless Robot artifact creature tokens equal to the number of +1/+1 counters on this creature."
  ]

def biogenicOoze : CardDef :=
  fromOracle [
    "Biogenic Ooze",
    "{3}{G}{G}",
    "Creature — Ooze",
    "2/2",
    "When this creature enters, create a 2/2 green Ooze creature token.",
    "At the beginning of your end step, put a +1/+1 counter on each Ooze you control.",
    "{1}{G}{G}{G}: Create a 2/2 green Ooze creature token."
  ]

def caseyAndRaphHotheads : CardDef :=
  fromOracle [
    "Casey & Raph, Hotheads",
    "{4}{R}",
    "Legendary Creature — Mutant Ninja Human Turtle",
    "4/4",
    "When Casey & Raph enter, choose one or both. Each mode must target a different player.",
    "• Target player exiles the top card of their library. Until that player's next end step, they may play that card without paying its mana cost.",
    "• Target player creates two Treasure tokens."
  ]

def caseyJonesAsphaltHooligan : CardDef :=
  fromOracle [
    "Casey Jones, Asphalt Hooligan",
    "{2}{R}",
    "Legendary Creature — Human Berserker",
    "2/2",
    "Double strike (This creature deals both first-strike and regular combat damage.)",
    "{4}: Double Casey Jones's power until end of turn. Any player may activate this ability."
  ]

def caseyJonesBackAlleyBrute : CardDef :=
  fromOracle [
    "Casey Jones, Back Alley Brute",
    "{3}{R}",
    "Legendary Creature — Human Berserker",
    "4/2",
    "Menace",
    "Whenever Casey Jones attacks, put a +1/+1 counter on target attacking creature.",
    "Whenever you put one or more +1/+1 counters on a creature you control, Casey Jones deals that much damage to target opponent."
  ]

def cityOfBrass : CardDef :=
  fromOracle [
    "City of Brass",
    "Land",
    "Whenever this land becomes tapped, it deals 1 damage to you.",
    "{T}: Add one mana of any color."
  ]

def coinOfMastery : CardDef :=
  fromOracle [
    "Coin of Mastery",
    "{4}",
    "Artifact",
    "Each creature you control enters with an additional +1/+1 counter on it for each mana from an artifact source spent to cast it.",
    "{T}: Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def commandersPlate : CardDef :=
  fromOracle [
    "Commander's Plate",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+3 and has protection from each color that's not in your commander's color identity.",
    "Equip commander {3}",
    "Equip {5}"
  ]

def containmentProtocol : CardDef :=
  fromOracle [
    "Containment Protocol",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature.",
    "Enchanted creature doesn't untap during its controller's untap step."
  ]

def continueCard : CardDef :=
  fromOracle [
    "Continue?",
    "{1}{W}",
    "Instant",
    "Choose up to four target creature cards in your graveyard that were put there from the battlefield this turn. Return them to the battlefield."
  ]

def corpsejackMenace : CardDef :=
  fromOracle [
    "Corpsejack Menace",
    "{2}{B}{G}",
    "Creature — Fungus",
    "4/4",
    "If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on it instead."
  ]

def definitelyNotATurtle : CardDef :=
  fromOracle [
    "Definitely Not a Turtle",
    "{3}",
    "Creature — Mutant Ninja Turtle",
    "3/2",
    "When this creature dies, look at the top six cards of your library. You may reveal a land or legendary Turtle card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def dimensionXPizzasaur : CardDef :=
  fromOracle [
    "Dimension X Pizzasaur",
    "{3}{B}",
    "Artifact Creature — Food Alien Mutant",
    "2/1",
    "When this creature enters, put two +1/+1 counters on target creature. When you do, destroy up to one target creature with mana value less than or equal to the number of counters among permanents you control.",
    "{2}, {T}, Sacrifice this creature: You gain 3 life and each opponent loses 3 life."
  ]

def donatellosScienceLesson : CardDef :=
  fromOracle [
    "Donatello's Science Lesson",
    "{2}{U}",
    "Instant",
    "Tap up to two target creatures. Up to two target players each draw a card."
  ]

def donatelloRadScientist : CardDef :=
  fromOracle [
    "Donatello, Rad Scientist",
    "{5}{U}",
    "Legendary Creature — Mutant Ninja Turtle",
    "5/6",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "When Donatello enters, tap up to three target creatures your opponents control. Put a stun counter on each of them. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def donatelloTheBrains : CardDef :=
  fromOracle [
    "Donatello, the Brains",
    "{2}{U}",
    "Legendary Creature — Mutant Ninja Turtle",
    "2/4",
    "If one or more tokens would be created under your control, those tokens plus a Mutagen token are created instead.",
    "Partner—Character select (You can have two commanders if both have this ability.)"
  ]

def donnieAndAprilAdorkableDuo : CardDef :=
  fromOracle [
    "Donnie & April, Adorkable Duo",
    "{4}{U}",
    "Legendary Creature — Mutant Ninja Human Turtle",
    "3/3",
    "When Donnie & April enter, choose one or both. Each mode must target a different player.",
    "• Target player draws two cards.",
    "• Target player returns an artifact, instant, or sorcery card from their graveyard to their hand."
  ]

def doubleJumpFlyingKick : CardDef :=
  fromOracle [
    "Double Jump",
    "{1}{U}",
    "Instant",
    "Put a flying counter on target creature you control. Until end of turn, it has base power and toughness 5/5.",
    "Fuse (You may cast one or both halves of this card from your hand.)",
    "//SPLIT//",
    "Flying Kick",
    "{1}{R}",
    "Instant",
    "Target creature you control deals damage equal to its power to target creature an opponent controls.",
    "Fuse (You may cast one or both halves of this card from your hand.)"
  ]

def electricSeaweed : CardDef :=
  fromOracle [
    "Electric Seaweed",
    "{2}{R}{R}",
    "Creature — Plant Wall",
    "0/4",
    "Defender, haste",
    "When this creature enters, until end of turn, whenever another creature dies, this creature deals 1 damage to each non-Wall creature.",
    "{T}: This creature deals 1 damage to any target."
  ]

def endlessFootAssault : CardDef :=
  fromOracle [
    "Endless Foot Assault",
    "{2}{W}",
    "Enchantment",
    "Squad {1}{W} (As an additional cost to cast this spell, you may pay {1}{W} any number of times. When this enchantment enters, create that many tokens that are copies of it.)",
    "Whenever you attack, for each opponent, create a 1/1 black Ninja creature token that's tapped and attacking that player."
  ]

def explodingBarrel : CardDef :=
  fromOracle [
    "Exploding Barrel",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color. Put a pressure counter on this artifact.",
    "{8}, {T}, Sacrifice this artifact: It deals 20 damage to target creature. This ability costs {1} less to activate for each pressure counter on this artifact. Activate only as a sorcery."
  ]

def fastForward : CardDef :=
  fromOracle [
    "Fast Forward",
    "{4}{R}",
    "Sorcery",
    "This spell costs {1} less to cast for each opponent you attacked this turn.",
    "Goad all creatures your opponents control. (Until your next turn, those creatures attack each combat if able and attack a player other than you if able.)"
  ]

def foeLiage : CardDef :=
  fromOracle [
    "Foe-liage",
    "{3}{G}",
    "Creature — Plant Mutant",
    "3/3",
    "Whenever a land enters during your turn, put a +1/+1 counter on this creature."
  ]

def foodChain : CardDef :=
  fromOracle [
    "Food Chain",
    "{2}{G}",
    "Enchantment",
    "Exile a creature you control: Add X mana of any one color, where X is 1 plus the exiled creature's mana value. Spend this mana only to cast creature spells."
  ]

def footChopper : CardDef :=
  fromOracle [
    "Foot Chopper",
    "{1}{B}",
    "Artifact — Equipment",
    "When this Equipment enters, create a 1/1 black Ninja creature token, then attach this Equipment to it.",
    "Equipped creature has flying.",
    "Whenever equipped creature deals combat damage to a player, you may sacrifice it. If you do, draw cards equal to its power.",
    "Equip {2}"
  ]

def gameOver : CardDef :=
  fromOracle [
    "Game Over",
    "{3}{B}{B}",
    "Sorcery",
    "This spell costs {2} less to cast if a player's life total is less than or equal to half their starting life total.",
    "Destroy all creatures."
  ]

def grandColiseum : CardDef :=
  fromOracle [
    "Grand Coliseum",
    "Land",
    "This land enters tapped.",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. This land deals 1 damage to you."
  ]

def hamatoNinpo : CardDef :=
  fromOracle [
    "Hamato Ninpō",
    "{1}{W}",
    "Instant",
    "Hamato Ninpō deals 4 damage to target attacking or blocking creature."
  ]

def hereComesANewHero : CardDef :=
  fromOracle [
    "Here Comes a New Hero!",
    "{X}{2}{U}",
    "Sorcery",
    "Target player draws X cards. Create a token that's a copy of up to one target creature with mana value X or less."
  ]

def heroesInAHalfShell : CardDef :=
  fromOracle [
    "Heroes in a Half Shell",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Mutant Ninja Turtle",
    "5/5",
    "Vigilance, menace, trample, haste",
    "Whenever one or more Mutants, Ninjas, and/or Turtles you control deal combat damage to a player, put a +1/+1 counter on each of those creatures and draw a card."
  ]

def hiddenHideout : CardDef :=
  fromOracle [
    "Hidden Hideout",
    "Land",
    "This land enters tapped.",
    "{T}: Add one mana of any color in your commander's color identity.",
    "{2}, {T}: Target creature you control with a counter on it gains lifelink until end of turn."
  ]

def highScore : CardDef :=
  fromOracle [
    "High Score",
    "{2}{G}",
    "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead.",
    "At the beginning of your end step, draw a card if you control a creature with the greatest power among creatures on the battlefield."
  ]

def irmaPartTimeMutant : CardDef :=
  fromOracle [
    "Irma, Part-Time Mutant",
    "{2}{U}",
    "Legendary Creature — Human Mutant Shapeshifter",
    "1/1",
    "At the beginning of combat on your turn, Irma becomes a copy of up to one other target creature you control, except her name is Irma, Part-Time Mutant and she has this ability. Then put a +1/+1 counter on her."
  ]

def krangTheAllPowerful : CardDef :=
  fromOracle [
    "Krang, the All-Powerful",
    "{4}{U}",
    "Legendary Artifact Creature — Utrom Robot",
    "3/3",
    "If a player drawing a card causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time.",
    "Whenever a player draws their second card each turn, put a +1/+1 counter on Krang."
  ]

def leatherheadIronGator : CardDef :=
  fromOracle [
    "Leatherhead, Iron Gator",
    "{5}{G}{G}",
    "Legendary Creature — Crocodile Mutant Rogue",
    "5/5",
    "Trample, haste",
    "Whenever Leatherhead attacks, put two +1/+1 counters on each creature you control."
  ]

def leosGuidance : CardDef :=
  fromOracle [
    "Leo's Guidance",
    "{2}{W}",
    "Instant",
    "Put a +1/+1 counter on each of up to three target creatures. Untap them."
  ]

def leonardoWorldlyWarrior : CardDef :=
  fromOracle [
    "Leonardo, Worldly Warrior",
    "{7}{W}",
    "Legendary Creature — Mutant Ninja Turtle",
    "5/5",
    "Affinity for creatures (This spell costs {1} less to cast for each creature you control.)",
    "Double strike (This creature deals both first-strike and regular combat damage.)"
  ]

def leonardoTheBalance : CardDef :=
  fromOracle [
    "Leonardo, the Balance",
    "{3}{W}",
    "Legendary Creature — Mutant Ninja Turtle",
    "3/3",
    "Whenever a token you control enters, you may put a +1/+1 counter on each creature you control. Do this only once each turn.",
    "{W}{U}{B}{R}{G}: Creatures you control gain menace, trample, and lifelink until end of turn.",
    "Partner—Character select (You can have two commanders if both have this ability.)"
  ]

def levelUp : CardDef :=
  fromOracle [
    "Level Up",
    "{1}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, put a +1/+1 counter on enchanted creature.",
    "Enchanted creature has \"Whenever this creature attacks, double the number of +1/+1 counters on it. Then if it has power 10 or greater, draw a card.\""
  ]

def manholeCover : CardDef :=
  fromOracle [
    "Manhole Cover",
    "{2}",
    "Artifact",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "When this artifact enters, target creature gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)",
    "{2}, Sacrifice this artifact: Target player draws a card."
  ]

def michelangeloOnTheScene : CardDef :=
  fromOracle [
    "Michelangelo, On the Scene",
    "{4}{G}{G}",
    "Legendary Creature — Mutant Ninja Turtle",
    "2/2",
    "Trample (This creature can deal excess combat damage to the player it's attacking.)",
    "Michelangelo enters with a +1/+1 counter on him for each land you control.",
    "When Michelangelo dies, return this card to your hand."
  ]

def michelangeloTheHeart : CardDef :=
  fromOracle [
    "Michelangelo, the Heart",
    "{1}{G}",
    "Legendary Creature — Mutant Ninja Turtle",
    "2/1",
    "Trample",
    "Raid (the Fridge) — At the beginning of your second main phase, if you attacked this turn, put a +1/+1 counter on target creature and create a Food token.",
    "Partner—Character select (You can have two commanders if both have this ability.)"
  ]

def mikeyAndMonaMutantSitters : CardDef :=
  fromOracle [
    "Mikey & Mona, Mutant Sitters",
    "{2}{G}",
    "Legendary Creature — Mutant Ninja Turtle Lizard",
    "2/2",
    "When Mikey & Mona enter, choose one or both. Each mode must target a different player.",
    "• Target player chooses a creature they control and puts two +1/+1 counters on it.",
    "• Target player returns a creature or land card from their graveyard to their hand."
  ]

def moleModule : CardDef :=
  fromOracle [
    "Mole Module",
    "{5}",
    "Artifact — Vehicle",
    "6/6",
    "Menace",
    "Whenever this Vehicle deals combat damage to a player, mill four cards. You may put a permanent card from among them onto the battlefield.",
    "Crew 2"
  ]

def monaLisaEverAdaptable : CardDef :=
  fromOracle [
    "Mona Lisa, Ever Adaptable",
    "{3}{G}",
    "Legendary Creature — Lizard Mutant",
    "4/4",
    "Whenever a player casts a creature spell, you create a Mutagen token. (It's an artifact with \"{1}, {T}, Sacrifice this token: Put a +1/+1 counter on target creature. Activate only as a sorcery.\")"
  ]

def monsterMashup : CardDef :=
  fromOracle [
    "Monster Mashup",
    "{3}{R}",
    "Creature — Werewolf Fish Zombie Vampire",
    "4/3",
    "Reach (This creature can block creatures with flying.)",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def ninjaPizza : CardDef :=
  fromOracle [
    "Ninja Pizza",
    "{2}{G}",
    "Enchantment",
    "Foods you control have \"{T}, Sacrifice this artifact: Add one mana of any color.\"",
    "At the beginning of your second main phase, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def prehistoricTurtlesaurus : CardDef :=
  fromOracle [
    "Prehistoric Turtlesaurus",
    "{4}{G}",
    "Creature — Mutant Ninja Turtle Dinosaur",
    "4/5",
    "This spell costs {1} less to cast if you control a creature with a +1/+1 counter on it.",
    "Vigilance (Attacking doesn't cause this creature to tap.)"
  ]

def raphsBravado : CardDef :=
  fromOracle [
    "Raph's Bravado",
    "{1}{R}",
    "Enchantment",
    "During your turn, attacking creatures get +1/+0."
  ]

def raphaelTagTeamTough : CardDef :=
  fromOracle [
    "Raphael, Tag Team Tough",
    "{4}{R}{R}",
    "Legendary Creature — Mutant Ninja Turtle",
    "5/6",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever Raphael deals combat damage to a player for the first time each turn, untap all attacking creatures. After this combat phase, there is an additional combat phase."
  ]

def raphaelTheMuscle : CardDef :=
  fromOracle [
    "Raphael, the Muscle",
    "{4}{R}",
    "Legendary Creature — Mutant Ninja Turtle",
    "4/4",
    "Double all damage that creatures you control with counters on them would deal.",
    "When Raphael enters, create a Mutagen token.",
    "Partner—Character select (You can have two commanders if both have this ability.)"
  ]

def ratKingPalePiper : CardDef :=
  fromOracle [
    "Rat King, Pale Piper",
    "{3}{B}",
    "Legendary Creature — Rat Avatar",
    "3/3",
    "Menace",
    "Whenever Rat King or another nontoken creature you control leaves the battlefield, create a 1/1 black Rat creature token.",
    "{2}, Sacrifice a token: Draw a card."
  ]

def rayFilletWaveWarrior : CardDef :=
  fromOracle [
    "Ray Fillet, Wave Warrior",
    "{2}{U}",
    "Legendary Creature — Fish Mutant",
    "0/2",
    "Flying",
    "Evolve (Whenever a creature you control enters, if that creature has greater power or toughness than this creature, put a +1/+1 counter on this creature.)",
    "Whenever a creature you control with a counter on it deals combat damage to a player, draw a card."
  ]

def roadkillRodney : CardDef :=
  fromOracle [
    "Roadkill Rodney",
    "{2}",
    "Artifact Creature — Robot",
    "2/1",
    "Squad {3} (As an additional cost to cast this spell, you may pay {3} any number of times. When this creature enters, create that many tokens that are copies of it.)",
    "Deathtouch",
    "Whenever this creature deals combat damage to a player, create a Mutagen token."
  ]

def rocksteadyMutantMarauder : CardDef :=
  fromOracle [
    "Rocksteady, Mutant Marauder",
    "{2}{G}",
    "Legendary Creature — Rhino Mutant",
    "3/3",
    "Partner with Bebop, Skull & Crossbones (When this creature enters, target player may put Bebop into their hand from their library, then shuffle.)",
    "Trample",
    "Whenever another nontoken creature you control enters, put a +1/+1 counter on target creature."
  ]

def shellshock : CardDef :=
  fromOracle [
    "Shellshock",
    "{X}{R}",
    "Instant",
    "For each opponent, choose up to one target creature that player controls. Shellshock deals X damage to each of those creatures. You create a Mutagen token for each creature dealt damage this way. (They're artifacts with \"{1}, {T}, Sacrifice this token: Put a +1/+1 counter on target creature. Activate only as a sorcery.\")"
  ]

def shredderShadowMaster : CardDef :=
  fromOracle [
    "Shredder, Shadow Master",
    "{3}{B}{B}",
    "Legendary Creature — Human Ninja",
    "5/5",
    "Whenever Shredder attacks a player, for each other opponent, create a token that's a copy of Shredder tapped and attacking that player, except it isn't legendary. Sacrifice those tokens at end of combat.",
    "Whenever Shredder deals combat damage to a player, that player loses half their life, rounded up."
  ]

def specialMove : CardDef :=
  fromOracle [
    "Special Move",
    "{2}{R}",
    "Instant",
    "Choose two —",
    "• Jump Kick — Destroy target artifact.",
    "• Dash Attack — Put two +1/+1 counters on target attacking or blocking creature you control.",
    "• Foot Toss — Target creature you control deals damage equal to its power to any other target. Then sacrifice it."
  ]

def spireGarden : CardDef :=
  fromOracle [
    "Spire Garden",
    "Land",
    "This land enters tapped unless you have two or more opponents.",
    "{T}: Add {R} or {G}."
  ]

def splinterAndLeoFatherAndSon : CardDef :=
  fromOracle [
    "Splinter & Leo, Father & Son",
    "{2}{W}",
    "Legendary Creature — Mutant Ninja Rat Turtle",
    "2/2",
    "When Splinter & Leo enter, choose one or both. Each mode must target a different player.",
    "• Target player creates a 2/2 red Mutant creature token.",
    "• Put a +1/+1 counter on each other creature target player controls."
  ]

def splinterAgingChampion : CardDef :=
  fromOracle [
    "Splinter, Aging Champion",
    "{2}{W}",
    "Legendary Creature — Mutant Ninja Rat",
    "2/2",
    "When Splinter enters, destroy up to one target tapped creature.",
    "When Splinter leaves the battlefield, you and another target player each draw a card."
  ]

def splinterTheMentor : CardDef :=
  fromOracle [
    "Splinter, the Mentor",
    "{1}{B}",
    "Legendary Creature — Mutant Ninja Rat",
    "2/2",
    "Menace",
    "Whenever Splinter or another nontoken creature you control leaves the battlefield, create a Mutagen token.",
    "Partner—Character select (You can have two commanders if both have this ability.)"
  ]

def stormOfSteel : CardDef :=
  fromOracle [
    "Storm of Steel",
    "{3}{R}",
    "Sorcery",
    "Storm of Steel deals 2 damage to each of one or two targets."
  ]

def studyTheClassics : CardDef :=
  fromOracle [
    "Study the Classics",
    "{2}{G}",
    "Sorcery",
    "Put a +1/+1 counter on target creature, then double the number of +1/+1 counters on it. You gain life equal to the number of +1/+1 counters on that creature."
  ]

def superCombo : CardDef :=
  fromOracle [
    "Super Combo",
    "{1}{G}",
    "Sorcery",
    "Replicate {2} (When you cast this spell, copy it for each time you paid its replicate cost. You may choose new targets for the copies.)",
    "Target creature you control deals damage equal to its power to target creature an opponent controls."
  ]

def swiftDemise : CardDef :=
  fromOracle [
    "Swift Demise",
    "{2}{B}",
    "Instant",
    "Swift Demise deals 1 damage to target creature. Then destroy each creature you don't control that was dealt damage this turn."
  ]

def swordOfHearthAndHome : CardDef :=
  fromOracle [
    "Sword of Hearth and Home",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and has protection from green and from white.",
    "Whenever equipped creature deals combat damage to a player, exile up to one target creature you own, then search your library for a basic land card. Put both cards onto the battlefield under your control, then shuffle.",
    "Equip {2}"
  ]

def tempestraDameOfGames : CardDef :=
  fromOracle [
    "Tempestra, Dame of Games",
    "{1}{R}",
    "Legendary Creature — Elemental Illusion",
    "1/3",
    "{2}{R}, {T}, Sacrifice an artifact: Create a token that's a copy of another target creature you control, except it isn't legendary. It gains haste. Sacrifice it at the beginning of the next end step."
  ]

def tickedOff : CardDef :=
  fromOracle [
    "Ticked Off",
    "{1}{R}",
    "Sorcery",
    "Target creature gains double strike until end of turn. (It deals both first-strike and regular combat damage.)"
  ]

def togetherForever : CardDef :=
  fromOracle [
    "Together Forever",
    "{W}{W}",
    "Enchantment",
    "When this enchantment enters, support 2. (Put a +1/+1 counter on each of up to two target creatures.)",
    "{1}: Choose target creature with a counter on it. When that creature dies this turn, return that card to its owner's hand."
  ]

def tokkaAndRahzarUnsupervised : CardDef :=
  fromOracle [
    "Tokka & Rahzar, Unsupervised",
    "{2}{R}",
    "Legendary Creature — Turtle Wolf Mutant",
    "3/3",
    "First strike",
    "Whenever another nontoken creature you control leaves the battlefield, put a +1/+1 counter on Tokka & Rahzar and create a Treasure token. This ability triggers only once each turn."
  ]

def triceratonRegenta : CardDef :=
  fromOracle [
    "Triceraton Regenta",
    "{2}{W}",
    "Creature — Dinosaur Noble",
    "2/3",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Whenever this creature attacks, untap up to one other target creature."
  ]

def turtleTracks : CardDef :=
  fromOracle [
    "Turtle Tracks",
    "{2}{G}",
    "Sorcery",
    "Any number of target players may each search their library for a basic land card, put it onto the battlefield under their control, then shuffle."
  ]

def undergrowthStadium : CardDef :=
  fromOracle [
    "Undergrowth Stadium",
    "Land",
    "This land enters tapped unless you have two or more opponents.",
    "{T}: Add {B} or {G}."
  ]

def utromMonitor : CardDef :=
  fromOracle [
    "Utrom Monitor",
    "{4}{U}",
    "Artifact Creature — Utrom Scientist",
    "3/3",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)"
  ]

def vibrantCityscape : CardDef :=
  fromOracle [
    "Vibrant Cityscape",
    "Land",
    "{T}, Sacrifice this land: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def vigor : CardDef :=
  fromOracle [
    "Vigor",
    "{3}{G}{G}{G}",
    "Creature — Elemental Incarnation",
    "6/6",
    "Trample",
    "If damage would be dealt to another creature you control, prevent that damage. Put a +1/+1 counter on that creature for each 1 damage prevented this way.",
    "When Vigor is put into a graveyard from anywhere, shuffle it into its owner's library."
  ]

def voraciousHydra : CardDef :=
  fromOracle [
    "Voracious Hydra",
    "{X}{G}{G}",
    "Creature — Hydra",
    "0/1",
    "Trample",
    "This creature enters with X +1/+1 counters on it.",
    "When this creature enters, choose one —",
    "• Double the number of +1/+1 counters on this creature.",
    "• This creature fights target creature you don't control."
  ]

def wasteNot : CardDef :=
  fromOracle [
    "Waste Not",
    "{1}{B}",
    "Enchantment",
    "Whenever an opponent discards a creature card, create a 2/2 black Zombie creature token.",
    "Whenever an opponent discards a land card, add {B}{B}.",
    "Whenever an opponent discards a noncreature, nonland card, draw a card."
  ]

def waveGoodbye : CardDef :=
  fromOracle [
    "Wave Goodbye",
    "{2}{U}{U}",
    "Sorcery",
    "Return each creature without a +1/+1 counter on it to its owner's hand."
  ]

def woodenCane : CardDef :=
  fromOracle [
    "Wooden Cane",
    "{3}{W}",
    "Artifact — Equipment",
    "When this Equipment enters, create a 2/2 red Mutant creature token, then attach this Equipment to it.",
    "Equipped creature gets +2/+1.",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

/-- Every unique Oracle card in *Magic: The Gathering | Teenage Mutant Ninja Turtles Commander* (TMC),
ordered alphabetically by English Oracle name. -/
@[irreducible, noinline] def teenageMutantNinjaTurtlesCommanderCards : Array CardDef := #[
  acidicSlime,
  aprilOneilHumanElement,
  aprilOneilLiveOnTheScene,
  arcadeCabinet,
  arcaneSignet,
  ashBarrens,
  assassinsTrophy,
  baxterFlyInTheOintment,
  bebopSkullAndCrossbones,
  bigApple3AM,
  bigMotherMouser,
  biogenicOoze,
  blasphemousAct,
  caseyAndRaphHotheads,
  caseyJonesAsphaltHooligan,
  caseyJonesBackAlleyBrute,
  chromaticLantern,
  cinderGlade,
  cityOfBrass,
  coinOfMastery,
  commandTower,
  commandersPlate,
  containmentProtocol,
  continueCard,
  corpsejackMenace,
  cultivate,
  darkRitual,
  definitelyNotATurtle,
  dimensionXPizzasaur,
  donatellosScienceLesson,
  donatelloRadScientist,
  donatelloTheBrains,
  donnieAndAprilAdorkableDuo,
  doubleJumpFlyingKick,
  dragonskullSummit,
  electricSeaweed,
  endlessFootAssault,
  evolvingWilds,
  exoticOrchard,
  explodingBarrel,
  fabledPassage,
  fastForward,
  foeLiage,
  foodChain,
  footChopper,
  gameOver,
  grandColiseum,
  hamatoNinpo,
  harmonize,
  hereComesANewHero,
  heroesInAHalfShell,
  hiddenHideout,
  highScore,
  hinterlandHarbor,
  irmaPartTimeMutant,
  krangTheAllPowerful,
  leatherheadIronGator,
  leosGuidance,
  leonardoWorldlyWarrior,
  leonardoTheBalance,
  levelUp,
  manholeCover,
  michelangeloOnTheScene,
  michelangeloTheHeart,
  mikeyAndMonaMutantSitters,
  moleModule,
  monaLisaEverAdaptable,
  monsterMashup,
  ninjaPizza,
  pathOfAncestry,
  prehistoricTurtlesaurus,
  rainSlickedCopse,
  raphsBravado,
  raphaelTagTeamTough,
  raphaelTheMuscle,
  ratKingPalePiper,
  rayFilletWaveWarrior,
  roadkillRodney,
  rocksteadyMutantMarauder,
  rootboundCrag,
  shellshock,
  shredderShadowMaster,
  smolderingMarsh,
  soddenVerdure,
  solRing,
  specialMove,
  spireGarden,
  splinterAndLeoFatherAndSon,
  splinterAgingChampion,
  splinterTheMentor,
  steelbaneHydra,
  stormOfSteel,
  studyTheClassics,
  sunkenHollow,
  superCombo,
  supremeVerdict,
  swiftDemise,
  swordOfHearthAndHome,
  tempestraDameOfGames,
  thrivingGrove,
  thrivingIsle,
  thrivingMoor,
  tickedOff,
  togetherForever,
  tokkaAndRahzarUnsupervised,
  triceratonRegenta,
  turtleTracks,
  undergrowthStadium,
  utromMonitor,
  vanquishTheHorde,
  vernalFen,
  vibrantCityscape,
  vigor,
  voraciousHydra,
  wasteNot,
  waveGoodbye,
  woodenCane
]

end Mtg.Engine.Catalog
