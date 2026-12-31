import Mtg.Engine.Card
import Mtg.Engine.Catalog

/-!
# The Brothers' War Transformers Cards catalog

Oracle characteristics for every unique playable card in *The Brothers' War
Transformers Cards* (BOT). Every card is a brand-new transforming double-faced
card defined by its official Gatherer Oracle text, and every rules line is
modeled: no card keeps a line as printed text.

Source: Gatherer set `BOT` (https://gatherer.wizards.com/sets/BOT; 58 English
face entries — including Shattered Glass and foil printings — deduplicating to
15 unique playable double-faced Oracle cards: 15 new cards and 0 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def arceeSharpshooter : CardDef :=
  fromOracle [
    "Arcee, Sharpshooter",
    "{1}{R}{W}",
    "Legendary Artifact Creature — Robot",
    "2/2",
    "More Than Meets the Eye {R}{W} (You may cast this card converted for {R}{W}.)",
    "First strike",
    "{1}, Remove one or more +1/+1 counters from Arcee: It deals that much damage to target creature. Convert Arcee.",
    "//",
    "Arcee, Acrobatic Coupe",
    "Legendary Artifact — Vehicle",
    "2/2",
    "Color indicator: Red, White",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "Whenever you cast a spell that targets one or more creatures or Vehicles you control, put that many +1/+1 counters on Arcee. Convert Arcee."
  ]

def blasterCombatDj : CardDef :=
  fromOracle [
    "Blaster, Combat DJ",
    "{3}{R}{G}",
    "Legendary Artifact Creature — Robot",
    "3/3",
    "More Than Meets the Eye {1}{R}{G} (You may cast this card converted for {1}{R}{G}.)",
    "Other nontoken artifact creatures and Vehicles you control have modular 1. (They enter with an additional +1/+1 counter on them. When they die, you may put their +1/+1 counters on target artifact creature.)",
    "Whenever you put one or more +1/+1 counters on Blaster, convert it.",
    "//",
    "Blaster, Morale Booster",
    "Legendary Artifact",
    "Color indicator: Red, Green",
    "Modular 3",
    "{X}, {T}: Move X +1/+1 counters from Blaster onto another target artifact. That artifact gains haste until end of turn. If Blaster has no +1/+1 counters on it, convert it. Activate only as a sorcery."
  ]

def blitzwingCruelTormentor : CardDef :=
  fromOracle [
    "Blitzwing, Cruel Tormentor",
    "{5}{B}",
    "Legendary Artifact Creature — Robot",
    "6/5",
    "More Than Meets the Eye {3}{B} (You may cast this card converted for {3}{B}.)",
    "At the beginning of your end step, target opponent loses life equal to the life that player lost this turn. If no life is lost this way, convert Blitzwing.",
    "//",
    "Blitzwing, Adaptive Assailant",
    "Legendary Artifact — Vehicle",
    "3/5",
    "Color indicator: Black",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "At the beginning of combat on your turn, choose flying or indestructible at random. Blitzwing gains that ability until end of turn.",
    "Whenever Blitzwing deals combat damage to a player, convert it."
  ]

def cyclonusTheSaboteur : CardDef :=
  fromOracle [
    "Cyclonus, the Saboteur",
    "{2}{U}{B}",
    "Legendary Artifact Creature — Robot",
    "2/5",
    "More Than Meets the Eye {5}{U}{B} (You may cast this card converted for {5}{U}{B}.)",
    "Flying",
    "Whenever Cyclonus deals combat damage to a player, it connives. Then if Cyclonus's power is 5 or greater, convert it. (To have a creature connive, draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on that creature.)",
    "//",
    "Cyclonus, Cybertronian Fighter",
    "Legendary Artifact — Vehicle",
    "5/5",
    "Color indicator: Blue, Black",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "Flying",
    "Whenever Cyclonus deals combat damage to a player, convert it. If you do, there is an additional beginning phase after this phase. (The beginning phase includes the untap, upkeep, and draw steps.)"
  ]

def flamewarBrashVeteran : CardDef :=
  fromOracle [
    "Flamewar, Brash Veteran",
    "{1}{B}{R}",
    "Legendary Artifact Creature — Robot",
    "3/2",
    "More Than Meets the Eye {B}{R} (You may cast this card converted for {B}{R}.)",
    "Sacrifice another artifact: Put a +1/+1 counter on Flamewar and convert it. Activate only as a sorcery.",
    "{1}, Discard your hand: Put all exiled cards you own with intel counters on them into your hand.",
    "//",
    "Flamewar, Streetwise Operative",
    "Legendary Artifact — Vehicle",
    "2/1",
    "Color indicator: Black, Red",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "Menace, deathtouch",
    "Whenever Flamewar deals combat damage to a player, exile that many cards from the top of your library face down. Put an intel counter on each of them. Convert Flamewar."
  ]

def goldbugHumanitysAlly : CardDef :=
  fromOracle [
    "Goldbug, Humanity's Ally",
    "{1}{W}{U}",
    "Legendary Artifact Creature — Robot",
    "3/3",
    "More Than Meets the Eye {W}{U} (You may cast this card converted for {W}{U}.)",
    "Prevent all combat damage that would be dealt to attacking Humans you control.",
    "Whenever you cast your second spell each turn, convert Goldbug.",
    "//",
    "Goldbug, Scrappy Scout",
    "Legendary Artifact — Vehicle",
    "1/3",
    "Color indicator: White, Blue",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "Human spells you control can't be countered.",
    "Whenever Goldbug and at least one Human attack, draw a card and convert Goldbug."
  ]

def jetfireIngeniousScientist : CardDef :=
  fromOracle [
    "Jetfire, Ingenious Scientist",
    "{4}{U}",
    "Legendary Artifact Creature — Robot",
    "3/4",
    "More Than Meets the Eye {3}{U} (You may cast this card converted for {3}{U}.)",
    "Flying",
    "Remove one or more +1/+1 counters from among artifacts you control: Target player adds that much {C}. This mana can't be spent to cast nonartifact spells. Convert Jetfire.",
    "//",
    "Jetfire, Air Guardian",
    "Legendary Artifact — Vehicle",
    "3/4",
    "Color indicator: Blue",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "Flying",
    "{U}{U}{U}: Convert Jetfire, then adapt 3. (If it has no +1/+1 counters on it, put three +1/+1 counters on it.)"
  ]

def megatronTyrant : CardDef :=
  fromOracle [
    "Megatron, Tyrant",
    "{3}{R}{W}{B}",
    "Legendary Artifact Creature — Robot",
    "7/5",
    "More Than Meets the Eye {1}{R}{W}{B} (You may cast this card converted for {1}{R}{W}{B}.)",
    "Your opponents can't cast spells during combat.",
    "At the beginning of each of your postcombat main phases, you may convert Megatron. If you do, add {C} for each 1 life your opponents have lost this turn.",
    "//",
    "Megatron, Destructive Force",
    "Legendary Artifact — Vehicle",
    "4/5",
    "Color indicator: White, Black, Red",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "Whenever Megatron attacks, you may sacrifice another artifact. When you do, Megatron deals damage equal to the sacrificed artifact's mana value to target creature. If excess damage would be dealt to that creature this way, instead that damage is dealt to that creature's controller and you convert Megatron."
  ]

def optimusPrimeHero : CardDef :=
  fromOracle [
    "Optimus Prime, Hero",
    "{3}{U}{R}{W}",
    "Legendary Artifact Creature — Robot",
    "4/8",
    "More Than Meets the Eye {2}{U}{R}{W} (You may cast this card converted for {2}{U}{R}{W}.)",
    "At the beginning of each end step, bolster 1. (Choose a creature with the least toughness among creatures you control and put a +1/+1 counter on it.)",
    "When Optimus Prime dies, return it to the battlefield converted under its owner's control.",
    "//",
    "Optimus Prime, Autobot Leader",
    "Legendary Artifact — Vehicle",
    "6/8",
    "Color indicator: White, Blue, Red",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "Trample",
    "Whenever you attack, bolster 2. The chosen creature gains trample until end of turn. When that creature deals combat damage to a player this turn, convert Optimus Prime."
  ]

def prowlStoicStrategist : CardDef :=
  fromOracle [
    "Prowl, Stoic Strategist",
    "{3}{W}",
    "Legendary Artifact Creature — Robot",
    "3/3",
    "More Than Meets the Eye {2}{W} (You may cast this card converted for {2}{W}.)",
    "Whenever Prowl attacks, exile up to one other target tapped creature or Vehicle. For as long as that card remains exiled, its owner may play it.",
    "Whenever a player plays a card exiled with Prowl, you draw a card and convert Prowl.",
    "//",
    "Prowl, Pursuit Vehicle",
    "Legendary Artifact — Vehicle",
    "2/3",
    "Color indicator: White",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "Whenever another creature or Vehicle you control enters, put a +1/+1 counter on Prowl. If this is the second time this ability has resolved this turn, convert Prowl."
  ]

def ratchetFieldMedic : CardDef :=
  fromOracle [
    "Ratchet, Field Medic",
    "{2}{W}",
    "Legendary Artifact Creature — Robot",
    "2/4",
    "More Than Meets the Eye {1}{W} (You may cast this card converted for {1}{W}.)",
    "Lifelink",
    "Whenever you gain life, you may convert Ratchet. When you do, return target artifact card with mana value less than or equal to the amount of life you gained this turn from your graveyard to the battlefield tapped.",
    "//",
    "Ratchet, Rescue Racer",
    "Legendary Artifact — Vehicle",
    "1/4",
    "Color indicator: White",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "Lifelink",
    "Whenever one or more nontoken artifacts you control are put into a graveyard from the battlefield, convert Ratchet. This ability triggers only once each turn."
  ]

def slicerHiredMuscle : CardDef :=
  fromOracle [
    "Slicer, Hired Muscle",
    "{4}{R}",
    "Legendary Artifact Creature — Robot",
    "3/4",
    "More Than Meets the Eye {2}{R} (You may cast this card converted for {2}{R}.)",
    "Double strike, haste",
    "At the beginning of each opponent's upkeep, you may have that player gain control of Slicer until end of turn. If you do, untap Slicer, goad it, and it can't be sacrificed this turn. If you don't, convert it.",
    "//",
    "Slicer, High-Speed Antagonist",
    "Legendary Artifact — Vehicle",
    "3/2",
    "Color indicator: Red",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "First strike, haste",
    "Whenever Slicer deals combat damage to a player, convert it at end of combat."
  ]

def soundwaveSonicSpy : CardDef :=
  fromOracle [
    "Soundwave, Sonic Spy",
    "{1}{W}{U}{B}",
    "Legendary Artifact Creature — Robot",
    "5/4",
    "More Than Meets the Eye {2}{W}{U}{B} (You may cast this card converted for {2}{W}{U}{B}.)",
    "Whenever one or more creature tokens you control deal combat damage to a player, exile target instant or sorcery card with mana value equal to the damage dealt from their graveyard. Copy it. You may cast the copy without paying its mana cost. If you do, convert Soundwave.",
    "//",
    "Soundwave, Superior Captain",
    "Legendary Artifact",
    "Color indicator: White, Blue, Black",
    "Whenever you cast a spell with an odd mana value, convert Soundwave. If you do, create Ravage, a legendary 3/3 black Robot artifact creature token with menace and deathtouch.",
    "Whenever you cast a spell with an even mana value, convert Soundwave. If you do, create Laserbeak, a legendary 2/2 blue Robot artifact creature token with flying and hexproof."
  ]

def starscreamPowerHungry : CardDef :=
  fromOracle [
    "Starscream, Power Hungry",
    "{3}{B}",
    "Legendary Artifact Creature — Robot",
    "2/3",
    "More Than Meets the Eye {2}{B} (You may cast this card converted for {2}{B}.)",
    "Flying",
    "Whenever you draw a card, if you're the monarch, target opponent loses 2 life.",
    "Whenever one or more creatures deal combat damage to you, convert Starscream.",
    "//",
    "Starscream, Seeker Leader",
    "Legendary Artifact — Vehicle",
    "2/3",
    "Color indicator: Black",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "Flying, menace, haste",
    "Whenever Starscream deals combat damage to a player, if there is no monarch, that player becomes the monarch.",
    "Whenever you become the monarch, convert Starscream."
  ]

def ultraMagnusTactician : CardDef :=
  fromOracle [
    "Ultra Magnus, Tactician",
    "{4}{R}{G}{W}",
    "Legendary Artifact Creature — Robot",
    "7/7",
    "More Than Meets the Eye {2}{R}{G}{W} (You may cast this card converted for {2}{R}{G}{W}.)",
    "Ward {2}",
    "Whenever Ultra Magnus attacks, you may put an artifact creature card from your hand onto the battlefield tapped and attacking. If you do, convert Ultra Magnus at end of combat.",
    "//",
    "Ultra Magnus, Armored Carrier",
    "Legendary Artifact — Vehicle",
    "4/7",
    "Color indicator: White, Red, Green",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "Haste",
    "Formidable — Whenever Ultra Magnus attacks, attacking creatures you control gain indestructible until end of turn. If those creatures have total power 8 or greater, convert Ultra Magnus."
  ]

/-- Every unique playable card in *The Brothers' War Transformers Cards* (BOT). -/
@[irreducible, noinline] def theBrothersWarTransformersCards : Array CardDef := #[
  arceeSharpshooter,
  blasterCombatDj,
  blitzwingCruelTormentor,
  cyclonusTheSaboteur,
  flamewarBrashVeteran,
  goldbugHumanitysAlly,
  jetfireIngeniousScientist,
  megatronTyrant,
  optimusPrimeHero,
  prowlStoicStrategist,
  ratchetFieldMedic,
  slicerHiredMuscle,
  soundwaveSonicSpy,
  starscreamPowerHungry,
  ultraMagnusTactician
]

end Mtg.Engine.Catalog
