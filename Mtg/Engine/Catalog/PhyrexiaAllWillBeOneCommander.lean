import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.CommanderMasters
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.Fallout
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarthCommander
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarchOfTheMachineCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RavnicaClueEdition
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Phyrexia: All Will Be One Commander catalog

Oracle characteristics for every unique playable card in *Phyrexia: All Will Be
One Commander* (ONC). Each new card is defined by its official Gatherer Oracle
text, and every rules line is modeled: no card keeps a line as printed text.
Reprints already defined in earlier catalog modules are reused directly.

Source: Gatherer set `ONC` (https://gatherer.wizards.com/sets/ONC; 172 English
entries across collector numbers 1–174 deduplicating to 144 unique playable
Oracle cards: 46 new cards plus 98 reprints, accounting for 28 extended-art
reprint variants). When Scryfall does not match Gatherer, Gatherer is
authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def adrianaCaptainOfTheGuard : CardDef :=
  fromOracle [
    "Adriana, Captain of the Guard",
    "{3}{R}{W}",
    "Legendary Creature — Human Knight",
    "4/4",
    "Melee (Whenever this creature attacks, it gets +1/+1 until end of turn for each opponent you attacked this combat.)",
    "Other creatures you control have melee. (If a creature has multiple instances of melee, each triggers separately.)"
  ]

def blightMamba : CardDef :=
  fromOracle [
    "Blight Mamba",
    "{1}{G}",
    "Creature — Phyrexian Snake",
    "1/1",
    "Infect (This creature deals damage to creatures in the form of -1/-1 counters and to players in the form of poison counters.)",
    "{1}{G}: Regenerate this creature."
  ]

def callTheCoppercoats : CardDef :=
  fromOracle [
    "Call the Coppercoats",
    "{2}{W}",
    "Instant",
    "Strive — This spell costs {1}{W} more to cast for each target beyond the first.",
    "Choose any number of target opponents. Create X 1/1 white Human Soldier creature tokens, where X is the number of creatures those opponents control."
  ]

def caressOfPhyrexia : CardDef :=
  fromOracle [
    "Caress of Phyrexia",
    "{3}{B}{B}",
    "Sorcery",
    "Target player draws three cards, loses 3 life, and gets three poison counters."
  ]

def carrionCall : CardDef :=
  fromOracle [
    "Carrion Call",
    "{3}{G}",
    "Instant",
    "Create two 1/1 green Phyrexian Insect creature tokens with infect. (They deal damage to creatures in the form of -1/-1 counters and to players in the form of poison counters.)"
  ]

def chissGoriaForgeTyrant : CardDef :=
  fromOracle [
    "Chiss-Goria, Forge Tyrant",
    "{6}{R}{R}{R}",
    "Legendary Creature — Dragon",
    "5/4",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "Flying, haste",
    "Whenever Chiss-Goria attacks, exile the top five cards of your library. You may cast an artifact spell from among them this turn. If you do, it has affinity for artifacts."
  ]

def contaminantGrafter : CardDef :=
  fromOracle [
    "Contaminant Grafter",
    "{4}{G}",
    "Creature — Phyrexian Druid",
    "5/5",
    "Trample, toxic 1",
    "Whenever one or more creatures you control deal combat damage to one or more players, proliferate.",
    "Corrupted — At the beginning of your end step, if an opponent has three or more poison counters, draw a card, then you may put a land card from your hand onto the battlefield."
  ]

def elspethTirel : CardDef :=
  fromOracle [
    "Elspeth Tirel",
    "{3}{W}{W}",
    "Legendary Planeswalker — Elspeth",
    "Loyalty: 4",
    "+2: You gain 1 life for each creature you control.",
    "−2: Create three 1/1 white Soldier creature tokens.",
    "−5: Destroy all other permanents except for lands and tokens."
  ]

def gethsSummons : CardDef :=
  fromOracle [
    "Geth's Summons",
    "{2}{B}{B}",
    "Sorcery",
    "Return up to one target creature card from your graveyard to the battlefield.",
    "Corrupted — For each opponent who has three or more poison counters as you cast this spell, put up to one target creature card from that player's graveyard onto the battlefield under your control."
  ]

def glimmerLens : CardDef :=
  fromOracle [
    "Glimmer Lens",
    "{1}{W}",
    "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "Whenever equipped creature and at least one other creature attack, draw a card.",
    "Equip {1}{W}"
  ]

def glissasRetriever : CardDef :=
  fromOracle [
    "Glissa's Retriever",
    "{5}{G}",
    "Creature — Phyrexian Beast",
    "6/6",
    "Haste, toxic 3 (Players dealt combat damage by this creature also get three poison counters.)",
    "This creature can't be blocked by creatures with power 2 or less.",
    "Corrupted — When this creature dies, exile it. When you do, return up to X target cards from your graveyard to your hand, where X is the number of opponents who have three or more poison counters."
  ]

def glisteningSphere : CardDef :=
  fromOracle [
    "Glistening Sphere",
    "{3}",
    "Artifact",
    "This artifact enters tapped.",
    "When this artifact enters, proliferate.",
    "{T}: Add one mana of any color.",
    "Corrupted — {T}: Add three mana of any one color. Activate only if an opponent has three or more poison counters."
  ]

def goldwardensGambit : CardDef :=
  fromOracle [
    "Goldwardens' Gambit",
    "{6}{R}{R}",
    "Sorcery",
    "Affinity for Equipment (This spell costs {1} less to cast for each Equipment you control.)",
    "Create five 2/2 red Rebel creature tokens. They gain haste until end of turn. For each of those tokens, you may attach an Equipment you control to it."
  ]

def graftedExoskeleton : CardDef :=
  fromOracle [
    "Grafted Exoskeleton",
    "{4}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and has infect. (It deals damage to creatures in the form of -1/-1 counters and to players in the form of poison counters.)",
    "Whenever this Equipment becomes unattached from a permanent, sacrifice that permanent.",
    "Equip {2}"
  ]

def harmoniousArchon : CardDef :=
  fromOracle [
    "Harmonious Archon",
    "{4}{W}{W}",
    "Creature — Archon",
    "4/5",
    "Flying",
    "Non-Archon creatures have base power and toughness 3/3.",
    "When this creature enters, create two 1/1 white Human creature tokens."
  ]

def hateMirage : CardDef :=
  fromOracle [
    "Hate Mirage",
    "{3}{R}",
    "Sorcery",
    "Choose up to two target creatures you don't control. For each of those creatures, create a token that's a copy of that creature. Those tokens gain haste. Exile them at the beginning of the next end step."
  ]

def hexplateWallbreaker : CardDef :=
  fromOracle [
    "Hexplate Wallbreaker",
    "{3}{R}{R}",
    "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "Equipped creature gets +2/+2.",
    "Whenever equipped creature attacks, if it's the first combat phase of the turn, untap each attacking creature. After this phase, there is an additional combat phase.",
    "Equip {3}{R}"
  ]

def hordelingOutburst : CardDef :=
  fromOracle [
    "Hordeling Outburst",
    "{1}{R}{R}",
    "Sorcery",
    "Create three 1/1 red Goblin creature tokens."
  ]

def ichorRats : CardDef :=
  fromOracle [
    "Ichor Rats",
    "{1}{B}{B}",
    "Creature — Phyrexian Rat",
    "2/1",
    "Infect (This creature deals damage to creatures in the form of -1/-1 counters and to players in the form of poison counters.)",
    "When this creature enters, each player gets a poison counter."
  ]

def ichorclawMyr : CardDef :=
  fromOracle [
    "Ichorclaw Myr",
    "{2}",
    "Artifact Creature — Phyrexian Myr",
    "1/1",
    "Infect (This creature deals damage to creatures in the form of -1/-1 counters and to players in the form of poison counters.)",
    "Whenever this creature becomes blocked, it gets +2/+2 until end of turn."
  ]

def ixhelScionOfAtraxa : CardDef :=
  fromOracle [
    "Ixhel, Scion of Atraxa",
    "{1}{W}{B}{G}",
    "Legendary Creature — Phyrexian Angel",
    "2/5",
    "Flying, vigilance, toxic 2",
    "Corrupted — At the beginning of your end step, each opponent who has three or more poison counters exiles the top card of their library face down. You may look at and play those cards for as long as they remain exiled, and you may spend mana as though it were mana of any color to cast those spells."
  ]

def jorKadeenThePrevailer : CardDef :=
  fromOracle [
    "Jor Kadeen, the Prevailer",
    "{3}{R}{W}",
    "Legendary Creature — Human Warrior",
    "5/4",
    "First strike",
    "Metalcraft — Creatures you control get +3/+0 as long as you control three or more artifacts."
  ]

def kembasBanner : CardDef :=
  fromOracle [
    "Kemba's Banner",
    "{3}{W}",
    "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "Equipped creature gets +1/+1 for each creature you control.",
    "Equip {2}{W}"
  ]

def loxodonWarhammer : CardDef :=
  fromOracle [
    "Loxodon Warhammer",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+0 and has trample and lifelink.",
    "Equip {3}"
  ]

def mercilessEviction : CardDef :=
  fromOracle [
    "Merciless Eviction",
    "{4}{W}{B}",
    "Sorcery",
    "Choose one —",
    "• Exile all artifacts.",
    "• Exile all creatures.",
    "• Exile all enchantments.",
    "• Exile all planeswalkers."
  ]

def midnightHaunting : CardDef :=
  fromOracle [
    "Midnight Haunting",
    "{2}{W}",
    "Instant",
    "Create two 1/1 white Spirit creature tokens with flying."
  ]

def mirageMockery : CardDef :=
  fromOracle [
    "Mirage Mockery",
    "{2}{U}",
    "Sorcery",
    "Choose one —",
    "• Create a token that's a copy of target artifact creature you control.",
    "• Create a token that's a copy of target nonartifact creature you control.",
    "Entwine {2}{U} (Choose both if you pay the entwine cost.)"
  ]

def monumentalCorruption : CardDef :=
  fromOracle [
    "Monumental Corruption",
    "{3}{B}{B}",
    "Sorcery",
    "Target player draws X cards and loses X life, where X is the number of artifacts you control."
  ]

def mycosynthFiend : CardDef :=
  fromOracle [
    "Mycosynth Fiend",
    "{2}{G}",
    "Creature — Phyrexian Horror",
    "2/2",
    "This creature gets +1/+1 for each poison counter your opponents have."
  ]

def neyaliSunsVanguard : CardDef :=
  fromOracle [
    "Neyali, Suns' Vanguard",
    "{2}{R}{W}",
    "Legendary Creature — Human Rebel",
    "3/3",
    "Attacking tokens you control have double strike.",
    "Whenever one or more tokens you control attack a player, exile the top card of your library. During any turn you attacked with a token, you may play that card."
  ]

def nornsDecree : CardDef :=
  fromOracle [
    "Norn's Decree",
    "{2}{W}",
    "Enchantment",
    "Whenever one or more creatures an opponent controls deal combat damage to you, that opponent gets a poison counter.",
    "Whenever a player attacks, if one or more players being attacked are poisoned, the attacking player draws a card."
  ]

def otharriSunsGlory : CardDef :=
  fromOracle [
    "Otharri, Suns' Glory",
    "{3}{R}{W}",
    "Legendary Creature — Phoenix",
    "3/3",
    "Flying, lifelink, haste",
    "Whenever Otharri attacks, you get an experience counter. Then create a 2/2 red Rebel creature token that's tapped and attacking for each experience counter you have.",
    "{2}{R}{W}, Tap an untapped Rebel you control: Return this card from your graveyard to the battlefield tapped."
  ]

def phantomGeneral : CardDef :=
  fromOracle [
    "Phantom General",
    "{3}{W}",
    "Creature — Spirit Soldier",
    "2/3",
    "Creature tokens you control get +1/+1."
  ]

def phyresisOutbreak : CardDef :=
  fromOracle [
    "Phyresis Outbreak",
    "{2}{B}",
    "Sorcery",
    "Each opponent gets a poison counter. Then each creature your opponents control gets -1/-1 until end of turn for each poison counter its controller has."
  ]

def phyrexianSwarmlord : CardDef :=
  fromOracle [
    "Phyrexian Swarmlord",
    "{4}{G}{G}",
    "Creature — Phyrexian Insect Horror",
    "4/4",
    "Infect (This creature deals damage to creatures in the form of -1/-1 counters and to players in the form of poison counters.)",
    "At the beginning of your upkeep, create a 1/1 green Phyrexian Insect creature token with infect for each poison counter your opponents have."
  ]

def plagueMyr : CardDef :=
  fromOracle [
    "Plague Myr",
    "{2}",
    "Artifact Creature — Phyrexian Myr",
    "1/1",
    "Infect (This creature deals damage to creatures in the form of -1/-1 counters and to players in the form of poison counters.)",
    "{T}: Add {C}."
  ]

def plagueStinger : CardDef :=
  fromOracle [
    "Plague Stinger",
    "{1}{B}",
    "Creature — Phyrexian Insect Horror",
    "1/1",
    "Flying",
    "Infect (This creature deals damage to creatures in the form of -1/-1 counters and to players in the form of poison counters.)"
  ]

def pravaOfTheSteelLegion : CardDef :=
  fromOracle [
    "Prava of the Steel Legion",
    "{2}{W}",
    "Legendary Creature — Cat Soldier",
    "1/4",
    "During your turn, creature tokens you control get +1/+4.",
    "{3}{W}: Create a 1/1 white Soldier creature token.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def roarOfResistance : CardDef :=
  fromOracle [
    "Roar of Resistance",
    "{1}{R}",
    "Enchantment",
    "Creature tokens you control have haste.",
    "Whenever one or more creatures attack, you may pay {1}{R}. If you do, creatures attacking your opponents and/or planeswalkers they control get +2/+0 until end of turn."
  ]

def skyhunterStrikeForce : CardDef :=
  fromOracle [
    "Skyhunter Strike Force",
    "{2}{W}",
    "Creature — Cat Knight",
    "2/2",
    "Flying",
    "Melee (Whenever this creature attacks, it gets +1/+1 until end of turn for each opponent you attacked this combat.)",
    "Lieutenant — As long as you control your commander, other creatures you control have melee."
  ]

def synthesisPod : CardDef :=
  fromOracle [
    "Synthesis Pod",
    "{3}{U/P}",
    "Artifact",
    "({U/P} can be paid with either {U} or 2 life.)",
    "{1}{U/P}, {T}, Exile a spell you control: Target opponent reveals cards from the top of their library until they reveal a card with mana value equal to 1 plus the exiled spell's mana value. Exile that card, then that player shuffles. You may cast that exiled card without paying its mana cost."
  ]

def urtetRemnantOfMemnarch : CardDef :=
  fromOracle [
    "Urtet, Remnant of Memnarch",
    "{3}",
    "Legendary Artifact Creature — Myr",
    "2/2",
    "Whenever you cast a Myr spell, create a 1/1 colorless Myr artifact creature token.",
    "At the beginning of combat on your turn, untap each Myr you control.",
    "{W}{U}{B}{R}{G}, {T}: Put three +1/+1 counters on each Myr you control. Activate only during your turn."
  ]

def viridianCorrupter : CardDef :=
  fromOracle [
    "Viridian Corrupter",
    "{1}{G}{G}",
    "Creature — Phyrexian Elf Shaman",
    "2/2",
    "Infect (This creature deals damage to creatures in the form of -1/-1 counters and to players in the form of poison counters.)",
    "When this creature enters, destroy target artifact."
  ]

def vishgrazTheDoomhive : CardDef :=
  fromOracle [
    "Vishgraz, the Doomhive",
    "{2}{W}{B}{G}",
    "Legendary Creature — Phyrexian Insect",
    "3/3",
    "Menace, toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "When Vishgraz enters, create three 1/1 colorless Phyrexian Mite artifact creature tokens with toxic 1 and \"This token can't block.\"",
    "Vishgraz gets +1/+1 for each poison counter your opponents have."
  ]

def vulshokFactory : CardDef :=
  fromOracle [
    "Vulshok Factory",
    "{2}{R}",
    "Artifact",
    "{T}: Add {R}. Put a charge counter on this artifact.",
    "{2}{R}, {T}, Sacrifice this artifact: Create an X/X colorless Golem artifact creature token with haste, where X is the number of charge counters on Vulshok Factory. Activate only as a sorcery."
  ]

def wurmquake : CardDef :=
  fromOracle [
    "Wurmquake",
    "{4}{G}{G}",
    "Sorcery",
    "Corrupted — Create an X/X green Phyrexian Wurm creature token with trample and toxic 1, where X is the amount of mana spent to cast this spell. Then for each opponent with three or more poison counters, you create another one of those tokens.",
    "Flashback {8}{G}{G} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

/-- Every unique playable card in Phyrexia: All Will Be One Commander (ONC). -/
@[irreducible, noinline] def phyrexiaAllWillBeOneCommanderCards : Array CardDef := #[
  adrianaCaptainOfTheGuard,
  arcaneSignet,
  assembleTheLegion,
  battleScreech,
  beastWithin,
  blightMamba,
  bojukaBog,
  borosCharm,
  borosGarrison,
  borosSignet,
  buriedRuin,
  callTheCoppercoats,
  canopyVista,
  caressOfPhyrexia,
  carrionCall,
  castleArdenvale,
  castleEmbereth,
  chainReaction,
  chissGoriaForgeTyrant,
  chromaticLantern,
  cleverConcealment,
  collectiveEffort,
  commandTower,
  commandersSphere,
  contagionClasp,
  contaminantGrafter,
  courtOfGrace,
  cullingRitual,
  cultivate,
  cutADeal,
  dragonmasterOutcast,
  elspethTirel,
  emeriaAngel,
  evolutionSage,
  exoticOrchard,
  felidarRetreat,
  fellwarStone,
  finaleOfGlory,
  flawlessManeuver,
  forgottenCave,
  fortifiedVillage,
  fumigate,
  furycalmSnarl,
  generousGift,
  gethsSummons,
  ghostlyPrison,
  glimmerLens,
  glissasRetriever,
  glisteningSphere,
  goldnightCommander,
  goldwardensGambit,
  golgariSignet,
  graftedExoskeleton,
  gratefulApparition,
  harmoniousArchon,
  hateMirage,
  heroicReinforcements,
  hexplateWallbreaker,
  hordelingOutburst,
  hourOfReckoning,
  ichorRats,
  ichorclawMyr,
  idolOfOblivion,
  increasingDevotion,
  intangibleVirtue,
  ixhelScionOfAtraxa,
  jorKadeenThePrevailer,
  karnsBastion,
  kembasBanner,
  kherKeep,
  krosanVerge,
  legionWarboss,
  loxodonWarhammer,
  loyalApprentice,
  luxArtillery,
  maceOfTheValiant,
  martialCoup,
  maskOfMemory,
  maulOfTheSkyclaves,
  mentorOfTheMeek,
  mercilessEviction,
  midnightHaunting,
  mindStone,
  mirageMockery,
  moldervineReclamation,
  monumentalCorruption,
  mortify,
  mycosynthFiend,
  myrBattlesphere,
  myriadLandscape,
  necroblossomSnarl,
  neyaliSunsVanguard,
  nightsWhisper,
  nornsAnnex,
  nornsChoirmaster,
  nornsDecree,
  noxiousRevival,
  otharriSunsGlory,
  painfulTruths,
  pathOfAncestry,
  pathToExile,
  phantomGeneral,
  phyresisOutbreak,
  phyrexianRebirth,
  phyrexianSwarmlord,
  plagueMyr,
  plagueStinger,
  pravaOfTheSteelLegion,
  putrefy,
  ripApart,
  roarOfResistance,
  sandsteppeCitadel,
  scavengingOoze,
  secludedSteppe,
  shineshadowSnarl,
  siegeGangCommander,
  silverwingSquadron,
  skyhunterStrikeForce,
  slayersStronghold,
  solRing,
  solemnSimulacrum,
  soulGuideLantern,
  staffOfTheStoryteller,
  sungrassPrairie,
  swordsToPlowshares,
  synthesisPod,
  taintedField,
  taintedWood,
  talismanOfConviction,
  tangleweaveArmor,
  templeOfMalady,
  templeOfPlenty,
  templeOfSilence,
  templeOfTriumph,
  templeOfTheFalseGod,
  trailblazersBoots,
  urtetRemnantOfMemnarch,
  viridianCorrupter,
  vishgrazTheDoomhive,
  vulshokFactory,
  whiteSunsZenith,
  windbornMuse,
  windbriskHeights,
  wurmquake
]

end Mtg.Engine.Catalog
