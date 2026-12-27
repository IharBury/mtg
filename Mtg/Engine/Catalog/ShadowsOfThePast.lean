import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.CommanderMasters
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.RavnicaClueEdition
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander

/-!
# Shadows of the Past catalog

Oracle characteristics for every unique playable card in *Shadows of the Past*
(SIS). Each new card is defined by its official Gatherer Oracle text, and every
rules line is modeled: no card keeps a line as printed text. Reprints already
defined in earlier catalog modules are reused directly.

Source: Gatherer set `SIS` (https://gatherer.wizards.com/sets/SIS; 83 English
entries across collector numbers 1–77 deduplicating to 76 unique playable Oracle
cards: 38 new cards plus 38 reprints, with 5 transforming double-faced cards
and an alternate-art #77 printing of Mayor of Avabruck // Howlpack Alpha).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def angelOfFlightAlabaster : CardDef :=
  fromOracle [
    "Angel of Flight Alabaster",
    "{4}{W}",
    "Creature — Angel",
    "4/4",
    "Flying",
    "At the beginning of your upkeep, return target Spirit card from your graveyard to your hand."
  ]

def avacynsCollar : CardDef :=
  fromOracle [
    "Avacyn's Collar",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+0 and has vigilance.",
    "Whenever equipped creature dies, if it was a Human, create a 1/1 white Spirit creature token with flying.",
    "Equip {2}"
  ]

def avacynsPilgrim : CardDef :=
  fromOracle [
    "Avacyn's Pilgrim",
    "{G}",
    "Creature — Human Monk",
    "1/1",
    "{T}: Add {W}."
  ]

def barterInBlood : CardDef :=
  fromOracle [
    "Barter in Blood",
    "{2}{B}{B}",
    "Sorcery",
    "Each player sacrifices two creatures of their choice."
  ]

def bloodflowConnoisseur : CardDef :=
  fromOracle [
    "Bloodflow Connoisseur",
    "{2}{B}",
    "Creature — Vampire",
    "1/1",
    "Sacrifice a creature: Put a +1/+1 counter on this creature."
  ]

def bondsOfFaith : CardDef :=
  fromOracle [
    "Bonds of Faith",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 as long as it's a Human. Otherwise, it can't attack or block."
  ]

def brimstoneVolley : CardDef :=
  fromOracle [
    "Brimstone Volley",
    "{2}{R}",
    "Instant",
    "Brimstone Volley deals 3 damage to any target.",
    "Morbid — Brimstone Volley deals 5 damage instead if a creature died this turn."
  ]

def bumpInTheNight : CardDef :=
  fromOracle [
    "Bump in the Night",
    "{B}",
    "Sorcery",
    "Target opponent loses 3 life.",
    "Flashback {5}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def devilsPlay : CardDef :=
  fromOracle [
    "Devil's Play",
    "{X}{R}",
    "Sorcery",
    "Devil's Play deals X damage to any target.",
    "Flashback {X}{R}{R}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def diregrafCaptain : CardDef :=
  fromOracle [
    "Diregraf Captain",
    "{1}{U}{B}",
    "Creature — Zombie Soldier",
    "2/2",
    "Deathtouch",
    "Other Zombie creatures you control get +1/+1.",
    "Whenever another Zombie you control dies, target opponent loses 1 life."
  ]

def divineReckoning : CardDef :=
  fromOracle [
    "Divine Reckoning",
    "{2}{W}{W}",
    "Sorcery",
    "Each player chooses a creature they control. Destroy the rest.",
    "Flashback {5}{W}{W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def drogskolCaptain : CardDef :=
  fromOracle [
    "Drogskol Captain",
    "{1}{W}{U}",
    "Creature — Spirit Soldier",
    "2/2",
    "Flying",
    "Other Spirit creatures you control get +1/+1 and have hexproof. (They can't be the targets of spells or abilities your opponents control.)"
  ]

def elderCathar : CardDef :=
  fromOracle [
    "Elder Cathar",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/2",
    "When this creature dies, put a +1/+1 counter on target creature you control. If that creature is a Human, put two +1/+1 counters on it instead."
  ]

def falkenrathAristocrat : CardDef :=
  fromOracle [
    "Falkenrath Aristocrat",
    "{2}{B}{R}",
    "Creature — Vampire Noble",
    "4/1",
    "Flying, haste",
    "Sacrifice a creature: This creature gains indestructible until end of turn. If the sacrificed creature was a Human, put a +1/+1 counter on this creature."
  ]

def feelingOfDread : CardDef :=
  fromOracle [
    "Feeling of Dread",
    "{1}{W}",
    "Instant",
    "Tap up to two target creatures.",
    "Flashback {1}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def forgeDevil : CardDef :=
  fromOracle [
    "Forge Devil",
    "{R}",
    "Creature — Devil",
    "1/1",
    "When this creature enters, it deals 1 damage to target creature and 1 damage to you."
  ]

def geistOfSaintTraft : CardDef :=
  fromOracle [
    "Geist of Saint Traft",
    "{1}{W}{U}",
    "Legendary Creature — Spirit Cleric",
    "2/2",
    "Hexproof (This creature can't be the target of spells or abilities your opponents control.)",
    "Whenever Geist of Saint Traft attacks, create a 4/4 white Angel creature token with flying that's tapped and attacking. Exile that token at end of combat."
  ]

def ghoulraiser : CardDef :=
  fromOracle [
    "Ghoulraiser",
    "{1}{B}{B}",
    "Creature — Zombie",
    "2/2",
    "When this creature enters, return a Zombie card at random from your graveyard to your hand."
  ]

def gnawToTheBone : CardDef :=
  fromOracle [
    "Gnaw to the Bone",
    "{2}{G}",
    "Instant",
    "You gain 2 life for each creature card in your graveyard.",
    "Flashback {2}{G} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def gutterGrime : CardDef :=
  fromOracle [
    "Gutter Grime",
    "{4}{G}",
    "Enchantment",
    "Whenever a nontoken creature you control dies, put a slime counter on this enchantment, then create a green Ooze creature token with \"This token's power and toughness are each equal to the number of slime counters on Gutter Grime.\""
  ]

def hauntedFengraf : CardDef :=
  fromOracle [
    "Haunted Fengraf",
    "Land",
    "{T}: Add {C}.",
    "{3}, {T}, Sacrifice this land: Return a creature card at random from your graveyard to your hand."
  ]

def havengulLich : CardDef :=
  fromOracle [
    "Havengul Lich",
    "{3}{U}{B}",
    "Creature — Zombie Wizard",
    "4/4",
    "{1}: You may cast target creature card in a graveyard this turn. When you cast it this turn, this creature gains all activated abilities of that card until end of turn."
  ]

def havengulRunebinder : CardDef :=
  fromOracle [
    "Havengul Runebinder",
    "{2}{U}{U}",
    "Creature — Human Wizard",
    "2/2",
    "{2}{U}, {T}, Exile a creature card from your graveyard: Create a 2/2 black Zombie creature token, then put a +1/+1 counter on each Zombie creature you control."
  ]

def hollowhengeScavenger : CardDef :=
  fromOracle [
    "Hollowhenge Scavenger",
    "{3}{G}{G}",
    "Creature — Elemental",
    "4/5",
    "Morbid — When this creature enters, if a creature died this turn, you gain 5 life."
  ]

def immerwolf : CardDef :=
  fromOracle [
    "Immerwolf",
    "{1}{R}{G}",
    "Creature — Wolf",
    "2/2",
    "Intimidate (This creature can't be blocked except by artifact creatures and/or creatures that share a color with it.)",
    "Each other creature you control that's a Wolf or a Werewolf gets +1/+1.",
    "Non-Human Werewolves you control can't transform."
  ]

def increasingAmbition : CardDef :=
  fromOracle [
    "Increasing Ambition",
    "{4}{B}",
    "Sorcery",
    "Search your library for a card and put that card into your hand. If this spell was cast from a graveyard, instead search your library for two cards and put those cards into your hand. Then shuffle.",
    "Flashback {7}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def invisibleStalker : CardDef :=
  fromOracle [
    "Invisible Stalker",
    "{1}{U}",
    "Creature — Human Rogue",
    "1/1",
    "Hexproof (This creature can't be the target of spells or abilities your opponents control.)",
    "This creature can't be blocked."
  ]

def moonmist : CardDef :=
  fromOracle [
    "Moonmist",
    "{1}{G}",
    "Instant",
    "Transform all Humans. Prevent all combat damage that would be dealt this turn by creatures other than Werewolves and Wolves. (Only double-faced cards can be transformed.)"
  ]

def pastInFlames : CardDef :=
  fromOracle [
    "Past in Flames",
    "{3}{R}",
    "Sorcery",
    "Each instant and sorcery card in your graveyard gains flashback until end of turn. The flashback cost is equal to its mana cost.",
    "Flashback {4}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def requiemAngel : CardDef :=
  fromOracle [
    "Requiem Angel",
    "{5}{W}",
    "Creature — Angel",
    "5/5",
    "Flying",
    "Whenever another non-Spirit creature you control dies, create a 1/1 white Spirit creature token with flying."
  ]

def selhoffOccultist : CardDef :=
  fromOracle [
    "Selhoff Occultist",
    "{2}{U}",
    "Creature — Human Rogue",
    "2/3",
    "Whenever this creature or another creature dies, target player mills a card."
  ]

def skirsdagCultist : CardDef :=
  fromOracle [
    "Skirsdag Cultist",
    "{2}{R}{R}",
    "Creature — Human Shaman",
    "2/2",
    "{R}, {T}, Sacrifice a creature: This creature deals 2 damage to any target."
  ]

def stitchersApprentice : CardDef :=
  fromOracle [
    "Stitcher's Apprentice",
    "{1}{U}",
    "Creature — Homunculus",
    "1/2",
    "{1}{U}, {T}: Create a 2/2 blue Homunculus creature token, then sacrifice a creature."
  ]

def stromkirkCaptain : CardDef :=
  fromOracle [
    "Stromkirk Captain",
    "{1}{B}{R}",
    "Creature — Vampire Soldier",
    "2/2",
    "First strike",
    "Other Vampire creatures you control get +1/+1 and have first strike."
  ]

def seance : CardDef :=
  fromOracle [
    "Séance",
    "{2}{W}{W}",
    "Enchantment",
    "At the beginning of each upkeep, you may exile target creature card from your graveyard. If you do, create a token that's a copy of that card, except it's a Spirit in addition to its other types. Exile it at the beginning of the next end step."
  ]

def traitorousBlood : CardDef :=
  fromOracle [
    "Traitorous Blood",
    "{1}{R}{R}",
    "Sorcery",
    "Gain control of target creature until end of turn. Untap it. It gains trample and haste until end of turn."
  ]

def unburialRites : CardDef :=
  fromOracle [
    "Unburial Rites",
    "{4}{B}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield.",
    "Flashback {3}{W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def vesselOfEndlessRest : CardDef :=
  fromOracle [
    "Vessel of Endless Rest",
    "{3}",
    "Artifact",
    "When this artifact enters, put target card from a graveyard on the bottom of its owner's library.",
    "{T}: Add one mana of any color."
  ]

/-- Every unique playable card in *Shadows of the Past* (SIS). -/
@[irreducible, noinline] def shadowsOfThePastCards : Array CardDef := #[
  angelOfFlightAlabaster,
  avacynsCollar,
  avacynsPilgrim,
  avacynAngelOfHope,
  balefireDragon,
  barterInBlood,
  battlegroundGeist,
  blazingTorch,
  bloodflowConnoisseur,
  bloodlineKeeper,
  bondsOfFaith,
  brimstoneVolley,
  bumpInTheNight,
  butchersCleaver,
  cacklingCounterpart,
  demonmailHauberk,
  devilsPlay,
  diregrafCaptain,
  divineReckoning,
  doomedTraveler,
  drogskolCaptain,
  elderCathar,
  evolvingWilds,
  faithlessLooting,
  falkenrathAristocrat,
  falkenrathNoble,
  feelingOfDread,
  fiendHunter,
  forbiddenAlchemy,
  forgeDevil,
  galvanicJuggernaut,
  garrukRelentless,
  geistOfSaintTraft,
  ghoulraiser,
  gnawToTheBone,
  griselbrand,
  gutterGrime,
  hauntedFengraf,
  havengulLich,
  havengulRunebinder,
  hollowhengeScavenger,
  huntmasterOfTheFells,
  immerwolf,
  increasingAmbition,
  invisibleStalker,
  kruinOutlaw,
  lingeringSouls,
  mayorOfAvabruck,
  mistRaven,
  moonmist,
  murderOfCrows,
  mysticRetrieval,
  pastInFlames,
  rallyThePeasants,
  requiemAngel,
  selhoffOccultist,
  severTheBloodline,
  sigardaHostOfHerons,
  silentDeparture,
  skirsdagCultist,
  skirsdagHighPriest,
  snapcasterMage,
  somberwaldSage,
  spiderSpawning,
  stitchersApprentice,
  stromkirkCaptain,
  seance,
  tragicSlip,
  traitorousBlood,
  travelPreparations,
  travelersAmulet,
  unburialRites,
  vampiricFury,
  vesselOfEndlessRest,
  youngWolf,
  zealousConscripts
]

end Mtg.Engine.Catalog
