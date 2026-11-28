import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander

/-!
# Star Trek Commander catalog

Oracle characteristics for every unique card in Magic: The Gathering | Star Trek
Commander (TRC). Each card is defined by its official Gatherer Oracle text, and
every rules line is modeled: no card keeps a line as printed text. Reprints
already defined in earlier catalog modules are reused directly.

Source: Gatherer set `TRC` (https://gatherer.wizards.com/sets/TRC; 567 English
printings deduplicating to 351 unique Oracle cards). When Scryfall does not match
Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def abrade : CardDef :=
  fromOracle [
    "Abrade",
    "{1}{R}",
    "Instant",
    "Choose one —",
    "• Abrade deals 3 damage to target creature.",
    "• Destroy target artifact."
  ]

def academyRuins : CardDef :=
  fromOracle [
    "Academy Ruins",
    "Legendary Land",
    "{T}: Add {C}.",
    "{1}{U}, {T}: Put target artifact card from your graveyard on top of your library."
  ]

def alexanderShipsFool : CardDef :=
  fromOracle [
    "Alexander, Ship's Fool",
    "{3}{R}{W}",
    "Legendary Creature — Klingon Human",
    "3/5",
    "Vigilance, haste",
    "{T}: Each player reveals the top card of their library, then draws a card. Alexander deals X damage to a random opponent, where X is the greatest mana value among cards revealed this way."
  ]

def alhammarretsArchive : CardDef :=
  fromOracle [
    "Alhammarret's Archive",
    "{5}",
    "Legendary Artifact",
    "If you would gain life, you gain twice that much life instead.",
    "If you would draw a card except the first one you draw in each of your draw steps, draw two cards instead."
  ]

def amandaGraysonLogicsLink : CardDef :=
  fromOracle [
    "Amanda Grayson, Logic's Link",
    "{3}{G}",
    "Legendary Creature — Human Advisor",
    "2/3",
    "Affinity for Vulcans (This spell costs {1} less to cast for each Vulcan you control.)",
    "Landfall — Whenever a land you control enters, put two +1/+1 counters on target creature you control."
  ]

def ambassadorKehleyr : CardDef :=
  fromOracle [
    "Ambassador K'Ehleyr",
    "{2}{W}",
    "Legendary Creature — Klingon Human Advisor",
    "2/2",
    "Vigilance",
    "Parley — At the beginning of combat on your turn, each player reveals the top card of their library, then draws a card. For each nonland card revealed this way, put a +1/+1 counter on Ambassador K'Ehleyr."
  ]

def ambulatoryReactor : CardDef :=
  fromOracle [
    "Ambulatory Reactor",
    "{3}{U}",
    "Artifact Creature — Borg",
    "2/5",
    "Artifact creatures you control have \"{T}: Add {C}. Spend this mana only to cast an artifact spell or activate an ability of an artifact source.\""
  ]

def ancientGreenwarden : CardDef :=
  fromOracle [
    "Ancient Greenwarden",
    "{4}{G}{G}",
    "Creature — Elemental",
    "5/7",
    "Reach (This creature can block creatures with flying.)",
    "You may play lands from your graveyard.",
    "If a land entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

def anguishedUnmaking : CardDef :=
  fromOracle [
    "Anguished Unmaking",
    "{1}{W}{B}",
    "Instant",
    "Exile target nonland permanent. You lose 3 life."
  ]

def arcaneSanctum : CardDef :=
  fromOracle [
    "Arcane Sanctum",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W}, {U}, or {B}."
  ]

def assimilateTheWounded : CardDef :=
  fromOracle [
    "Assimilate the Wounded",
    "{2}{B}",
    "Instant",
    "For each opponent, assimilate up to one target creature card from that player's graveyard that was put there from the battlefield this turn. (Put it onto the battlefield under your control with a +1/+1 counter. It's a Borg artifact creature and loses all other creature types.)"
  ]

def assimilationAssessor : CardDef :=
  fromOracle [
    "Assimilation Assessor",
    "{4}{B}",
    "Artifact Creature — Borg",
    "5/5",
    "When this creature enters, exile target opponent's graveyard.",
    "Whenever this creature attacks, assimilate a creature card exiled with it. (Put it onto the battlefield under your control with a +1/+1 counter. It's a Borg artifact creature and loses all other creature types.)"
  ]

def astralCornucopia : CardDef :=
  fromOracle [
    "Astral Cornucopia",
    "{X}{X}{X}",
    "Artifact",
    "This artifact enters with X charge counters on it.",
    "{T}: Choose a color. Add one mana of that color for each charge counter on this artifact."
  ]

def augurOfAutumn : CardDef :=
  fromOracle [
    "Augur of Autumn",
    "{1}{G}{G}",
    "Creature — Human Druid",
    "2/3",
    "You may look at the top card of your library any time.",
    "You may play lands from the top of your library.",
    "Coven — As long as you control three or more creatures with different powers, you may cast creature spells from the top of your library."
  ]

def austereCommand : CardDef :=
  fromOracle [
    "Austere Command",
    "{4}{W}{W}",
    "Sorcery",
    "Choose two —",
    "• Destroy all artifacts.",
    "• Destroy all enchantments.",
    "• Destroy all creatures with mana value 3 or less.",
    "• Destroy all creatures with mana value 4 or greater."
  ]

def awayTeamMedkit : CardDef :=
  fromOracle [
    "Away Team Medkit",
    "{2}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +2/+2.",
    "Equip {4} ({4}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def belannaTorresScrapper : CardDef :=
  fromOracle [
    "B'Elanna Torres, Scrapper",
    "{1}{U}{R}",
    "Legendary Creature — Klingon Human Artificer",
    "2/2",
    "Vigilance, trample",
    "{2}, {T}: Surveil 2, then you may reveal the top card of your library. Draw a card if it's an artifact card. If you don't draw a card this way, put two +1/+1 counters on B'Elanna Torres."
  ]

def badgeyMaliciousGlitch : CardDef :=
  fromOracle [
    "Badgey, Malicious Glitch",
    "{3}{B}",
    "Legendary Artifact Creature — Illusion Horror",
    "4/3",
    "Whenever Badgey becomes tapped, each opponent loses 1 life and you gain 1 life."
  ]

def balanceOfTerror : CardDef :=
  fromOracle [
    "Balance of Terror",
    "{2}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Destroy up to one other target artifact or enchantment.",
    "II, III — Exile up to one other target permanent you control. Return that card to the battlefield under its owner's control at the beginning of the next end step."
  ]

def battleOfWolf359 : CardDef :=
  fromOracle [
    "Battle of Wolf 359",
    "{3}{B}{B}",
    "Sorcery",
    "All nonartifact creatures get -X/-X until end of turn, where X is the number of artifact creatures you control."
  ]

def beastWithin : CardDef :=
  fromOracle [
    "Beast Within",
    "{2}{G}",
    "Instant",
    "Destroy target permanent. Its controller creates a 3/3 green Beast creature token."
  ]

def benjaminSiskoBesieged : CardDef :=
  fromOracle [
    "Benjamin Sisko, Besieged",
    "{4}{G}{G}",
    "Legendary Creature — Human Officer",
    "5/5",
    "Play with the top card of your library revealed.",
    "You may play lands and cast creature spells from the top of your library."
  ]

def beverlyCrusherShipsDoctor : CardDef :=
  fromOracle [
    "Beverly Crusher, Ship's Doctor",
    "{2}{W}",
    "Legendary Creature — Human Doctor",
    "2/2",
    "Seek out — Whenever you draw your second card each turn, put a +1/+1 counter on each of up to three target creatures."
  ]

def bioAssetAllocator : CardDef :=
  fromOracle [
    "Bio-Asset Allocator",
    "{3}{B}{B}",
    "Artifact Creature — Borg",
    "3/4",
    "Artifact creatures you control have \"Whenever this creature attacks, each opponent loses 1 life and you gain 1 life.\""
  ]

def bitterTriumph : CardDef :=
  fromOracle [
    "Bitter Triumph",
    "{1}{B}",
    "Instant",
    "As an additional cost to cast this spell, discard a card or pay 3 life.",
    "Destroy target creature or planeswalker."
  ]

def bloodSportChampion : CardDef :=
  fromOracle [
    "Blood-Sport Champion",
    "{1}{B}",
    "Creature — Klingon Warrior",
    "2/2",
    "Kicker {2} (You may pay an additional {2} as you cast this spell.)",
    "Deathtouch",
    "When this creature enters, if it was kicked, other creatures you control gain deathtouch until end of turn."
  ]

def borgIncursion : CardDef :=
  fromOracle [
    "Borg Incursion",
    "{2}{W}",
    "Instant",
    "Create two 1/1 colorless Borg artifact creature tokens, then artifact creatures you control gain protection from the color of your choice until end of turn. (They can't be blocked, targeted, dealt damage, enchanted, or equipped by anything of that color.)"
  ]

def borgQueenPerfectionManifest : CardDef :=
  fromOracle [
    "Borg Queen, Perfection Manifest",
    "{4}{B}{B}",
    "Legendary Artifact Creature — Borg Noble",
    "1/4",
    "Artifact creatures you control get +2/+0.",
    "When Borg Queen enters, assimilate target creature card from an opponent's graveyard. (Put it onto the battlefield under your control with a +1/+1 counter. It's a Borg artifact creature and loses all other creature types.)"
  ]

def borgScoutSphere : CardDef :=
  fromOracle [
    "Borg Scout Sphere",
    "{2}{U}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, draw a card.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 6+.)",
    "6+ | [5/5] Artifact creatures you control have flying."
  ]

def canopyVista : CardDef :=
  fromOracle [
    "Canopy Vista",
    "Land — Forest Plains",
    "({T}: Add {G} or {W}.)",
    "This land enters tapped unless you control two or more basic lands."
  ]

def canyonSlough : CardDef :=
  fromOracle [
    "Canyon Slough",
    "Land — Swamp Mountain",
    "({T}: Add {B} or {R}.)",
    "This land enters tapped.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def captainChristopherPike : CardDef :=
  fromOracle [
    "Captain Christopher Pike",
    "{3}{G}",
    "Legendary Creature — Human Officer",
    "1/1",
    "When Captain Pike enters, search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "Landfall — Whenever a land you control enters, put two +1/+1 counters on Captain Pike."
  ]

def captainJanewayEndgame : CardDef :=
  fromOracle [
    "Captain Janeway, Endgame",
    "{1}{U}{R}{W}",
    "Legendary Creature — Human Officer",
    "3/3",
    "Whenever one or more Officers you control deal combat damage to a player, you draw a card and create a 1/1 red Officer creature token.",
    "{2}, Tap an untapped creature you control: Captain Janeway can't be blocked this turn."
  ]

def captainKirkBoldlyGoing : CardDef :=
  fromOracle [
    "Captain Kirk, Boldly Going",
    "{1}{G}{W}{U}",
    "Legendary Creature — Human Officer",
    "3/4",
    "Vigilance",
    "Spacecraft creatures you control get +3/+3.",
    "Whenever Captain Kirk enters or attacks, search your library and/or graveyard for a basic land card or a card named Starship Enterprise, reveal it, and put it into your hand. If you search your library this way, shuffle."
  ]

def cardassianVole : CardDef :=
  fromOracle [
    "Cardassian Vole",
    "{1}{G}",
    "Creature — Beast",
    "3/2",
    "{1}, Sacrifice this creature: Destroy target artifact or enchantment."
  ]

def cetiEel : CardDef :=
  fromOracle [
    "Ceti Eel",
    "{3}{B}",
    "Creature — Worm",
    "2/2",
    "When this creature enters, mill two cards, then put a +1/+1 counter on this creature for each artifact and/or creature card in your graveyard. (To mill two cards, put the top two cards of your library into your graveyard.)"
  ]

def chainReaction : CardDef :=
  fromOracle [
    "Chain Reaction",
    "{2}{R}{R}",
    "Sorcery",
    "Chain Reaction deals X damage to each creature, where X is the number of creatures on the battlefield."
  ]

def chancellorGorkon : CardDef :=
  fromOracle [
    "Chancellor Gorkon",
    "{3}{W}{B}",
    "Legendary Creature — Klingon Noble",
    "5/3",
    "Vigilance",
    "When Chancellor Gorkon dies, exile up to two target creatures."
  ]

def chekovAndMccoy : CardDef :=
  fromOracle [
    "Chekov and McCoy",
    "{3}{G}{U}",
    "Legendary Creature — Human Pilot Doctor",
    "3/3",
    "Whenever you put one or more +1/+1 counters on Chekov and McCoy, you may draw that many cards. Do this only once each turn."
  ]

def chiefKyleTransporterTech : CardDef :=
  fromOracle [
    "Chief Kyle, Transporter Tech",
    "{2}{W}{U}",
    "Legendary Creature — Human Artificer",
    "3/2",
    "Landfall — Whenever a land you control enters, exile up to one other target creature you control. Return that card to the battlefield under its owner's control at the beginning of the next end step."
  ]

def chiefMilesObrien : CardDef :=
  fromOracle [
    "Chief Miles O'Brien",
    "{2}{U}",
    "Legendary Creature — Human Artificer",
    "2/4",
    "Seek out — Whenever you draw your second card each turn, double the number of each kind of counter on target artifact or creature you control."
  ]

def chiefMontgomeryScott : CardDef :=
  fromOracle [
    "Chief Montgomery Scott",
    "{2}{G}{U}",
    "Legendary Creature — Human Artificer",
    "3/3",
    "Strange new worlds — {6}, {T}: You may put a creature or Spacecraft card from your hand onto the battlefield. It enters with X additional +1/+1 counters on it if it's a creature and X additional charge counters on it if it's a Spacecraft, where X is the number of differently named lands you control."
  ]

def chokedEstuary : CardDef :=
  fromOracle [
    "Choked Estuary",
    "Land",
    "As this land enters, you may reveal an Island or Swamp card from your hand. If you don't, this land enters tapped.",
    "{T}: Add {U} or {B}."
  ]

def christineChapelCombatMedic : CardDef :=
  fromOracle [
    "Christine Chapel, Combat Medic",
    "{3}{G}",
    "Legendary Creature — Human Doctor",
    "2/2",
    "Strange new worlds — When Christine Chapel enters, you gain life equal to the number of differently named lands you control.",
    "Whenever you gain life, put two +1/+1 counters on Christine Chapel."
  ]

def chronomanticEscape : CardDef :=
  fromOracle [
    "Chronomantic Escape",
    "{4}{W}{W}",
    "Sorcery",
    "Until your next turn, creatures can't attack you. Exile Chronomantic Escape with three time counters on it.",
    "Suspend 3—{2}{W} (Rather than cast this card from your hand, you may pay {2}{W} and exile it with three time counters on it. At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost.)"
  ]

def class4TacticalCube : CardDef :=
  fromOracle [
    "Class-4 Tactical Cube",
    "{4}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, create two 1/1 colorless Borg artifact creature tokens.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 7+.)",
    "7+ | [4/4] Flying",
    "Artifact creatures you control get +1/+1."
  ]

def cmdrTroiOutgoingEmpath : CardDef :=
  fromOracle [
    "Cmdr. Troi, Outgoing Empath",
    "{2}{U}{R}",
    "Legendary Creature — Betazoid Human Advisor",
    "3/3",
    "Vigilance",
    "{T}: Target opponent whose turn it is may cast a spell from their hand without paying its mana cost. If they do, you copy that spell. You may choose new targets for the copy. If they don't, you draw a card."
  ]

def coOptionAdjutant : CardDef :=
  fromOracle [
    "Co-Option Adjutant",
    "{3}{U}",
    "Artifact Creature — Borg",
    "3/3",
    "Artifact creatures you control have \"Whenever this creature deals combat damage to a player, draw a card.\""
  ]

def coastalPeak : CardDef :=
  fromOracle [
    "Coastal Peak",
    "Land — Island Mountain",
    "({T}: Add {U} or {R}.)",
    "This land enters tapped.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def collectiveOverride : CardDef :=
  fromOracle [
    "Collective Override",
    "{2}{W}{U}",
    "Instant",
    "Choose one. If you control a commander as you cast this spell, you may choose both instead.",
    "• Create a 1/1 colorless Borg artifact creature token for each attacking creature.",
    "• Draw a card for each attacking creature."
  ]

def colossalCloneMaster : CardDef :=
  fromOracle [
    "Colossal Clone Master",
    "{5}{U}",
    "Creature — Giant",
    "0/0",
    "Strange new worlds — You may have this creature enter as a copy of any creature on the battlefield, except it isn't legendary and it has \"This creature's power and toughness are each equal to the number of differently named lands you control.\""
  ]

def combatCelebrant : CardDef :=
  fromOracle [
    "Combat Celebrant",
    "{2}{R}",
    "Creature — Human Warrior",
    "4/1",
    "If this creature hasn't been exerted this turn, you may exert it as it attacks. When you do, untap all other creatures you control and after this phase, there is an additional combat phase. (An exerted creature won't untap during your next untap step.)"
  ]

def commandBeacon : CardDef :=
  fromOracle [
    "Command Beacon",
    "Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice this land: Put your commander into your hand from the command zone."
  ]

def commandChair : CardDef :=
  fromOracle [
    "Command Chair",
    "{6}",
    "Artifact",
    "This artifact enters tapped.",
    "{T}: Add three mana of any one color.",
    "{T}: Add X mana of any one color, where X is the greatest mana value among commanders you control."
  ]

def commanderSpock : CardDef :=
  fromOracle [
    "Commander Spock",
    "{2}{G}{W}{U}",
    "Legendary Creature — Vulcan Human Scientist",
    "3/5",
    "Strange new worlds — Whenever Commander Spock enters or attacks, reveal the top card of your library. You may cast that card without paying its mana cost if that spell's mana value is equal to or less than the number of differently named lands you control. If it's a land card, you may put it onto the battlefield tapped. If that card is still on top of your library, draw a card."
  ]

def commanderWilliamRiker : CardDef :=
  fromOracle [
    "Commander William Riker",
    "{1}{R}{W}",
    "Legendary Creature — Human Officer",
    "3/3",
    "Vigilance, haste",
    "{1}, {T}: You and target opponent each draw two cards."
  ]

def commandersSphere : CardDef :=
  fromOracle [
    "Commander's Sphere",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color in your commander's color identity.",
    "Sacrifice this artifact: Draw a card."
  ]

def concertedEffort : CardDef :=
  fromOracle [
    "Concerted Effort",
    "{2}{W}{W}",
    "Enchantment",
    "At the beginning of each upkeep, creatures you control gain flying until end of turn if a creature you control has flying. The same is true for fear, first strike, double strike, landwalk, protection, trample, and vigilance."
  ]

def cryogenicStasis : CardDef :=
  fromOracle [
    "Cryogenic Stasis",
    "{1}{U}",
    "Instant",
    "Tap target creature and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Draw a card."
  ]

def crypticCommand : CardDef :=
  fromOracle [
    "Cryptic Command",
    "{1}{U}{U}{U}",
    "Instant",
    "Choose two —",
    "• Counter target spell.",
    "• Return target permanent to its owner's hand.",
    "• Tap all creatures your opponents control.",
    "• Draw a card."
  ]

def cultivate : CardDef :=
  fromOracle [
    "Cultivate",
    "{2}{G}",
    "Sorcery",
    "Search your library for up to two basic land cards, reveal those cards, put one onto the battlefield tapped and the other into your hand, then shuffle."
  ]

def curzonDaxBoundByBlood : CardDef :=
  fromOracle [
    "Curzon Dax, Bound by Blood",
    "{2}{R}{W}",
    "Legendary Creature — Trill Warrior",
    "4/3",
    "Whenever another Klingon or Warrior you control dies, Curzon Dax deals 1 damage to each opponent.",
    "When Curzon Dax dies, you may put a creature card with mana value 3 or less from your hand onto the battlefield."
  ]

def darksteelPlate : CardDef :=
  fromOracle [
    "Darksteel Plate",
    "{3}",
    "Artifact — Equipment",
    "Indestructible",
    "Equipped creature has indestructible.",
    "Equip {2}"
  ]

def dataExploringHumanity : CardDef :=
  fromOracle [
    "Data, Exploring Humanity",
    "{4}{U}",
    "Legendary Artifact Creature — Android Scientist",
    "4/4",
    "Seek out — Whenever you draw your second card each turn, discover 4. (Exile cards from the top of your library until you exile a nonland card with mana value 4 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def dataPositronicMind : CardDef :=
  fromOracle [
    "Data, Positronic Mind",
    "{3}{U}",
    "Legendary Artifact Creature — Android Scientist",
    "3/3",
    "Whenever Data becomes tapped, draw a card."
  ]

def dataProfessorOfHumanities : CardDef :=
  fromOracle [
    "Data, Professor of Humanities",
    "{3}{U}",
    "Legendary Artifact Creature — Android Scientist",
    "3/4",
    "Seek out — Whenever you draw your second card each turn, create two 1/1 blue Faerie creature tokens with flying."
  ]

def defenseForceAggressor : CardDef :=
  fromOracle [
    "Defense Force Aggressor",
    "{R}",
    "Creature — Klingon Warrior",
    "2/1"
  ]

def deliverFromChaos : CardDef :=
  fromOracle [
    "Deliver from Chaos",
    "{3}{W}{B}",
    "Instant",
    "Exile target artifact or creature. Create X 1/1 colorless Borg artifact creature tokens, where X is that permanent's mana value."
  ]

def demandingDisassembler : CardDef :=
  fromOracle [
    "Demanding Disassembler",
    "{2}{U}",
    "Creature — Pandronian Advisor",
    "2/2",
    "This creature can't be blocked.",
    "Whenever you cast a noncreature spell, this creature gets +1/+0 until end of turn."
  ]

def desolateLighthouse : CardDef :=
  fromOracle [
    "Desolate Lighthouse",
    "Land",
    "{T}: Add {C}.",
    "{1}{U}{R}, {T}: Draw a card, then discard a card."
  ]

def directHit : CardDef :=
  fromOracle [
    "Direct Hit",
    "{2}{R}",
    "Sorcery",
    "Direct Hit deals 5 damage to target creature."
  ]

def disallow : CardDef :=
  fromOracle [
    "Disallow",
    "{1}{U}{U}",
    "Instant",
    "Counter target spell, activated ability, or triggered ability. (Mana abilities can't be targeted.)"
  ]

def dispatch : CardDef :=
  fromOracle [
    "Dispatch",
    "{W}",
    "Instant",
    "Tap target creature.",
    "Metalcraft — If you control three or more artifacts, exile that creature."
  ]

def disruptDecorum : CardDef :=
  fromOracle [
    "Disrupt Decorum",
    "{2}{R}{R}",
    "Sorcery",
    "Goad all creatures you don't control. (Until your next turn, those creatures attack each combat if able and attack a player other than you if able.)"
  ]

def disruptorPistol : CardDef :=
  fromOracle [
    "Disruptor Pistol",
    "{2}",
    "Artifact",
    "{4}, {T}, Sacrifice this artifact: It deals 5 damage to target creature."
  ]

def doorOfDestinies : CardDef :=
  fromOracle [
    "Door of Destinies",
    "{4}",
    "Artifact",
    "As this artifact enters, choose a creature type.",
    "Whenever you cast a spell of the chosen type, put a charge counter on this artifact.",
    "Creatures you control of the chosen type get +1/+1 for each charge counter on this artifact."
  ]

def drPulaskiCynicalClinician : CardDef :=
  fromOracle [
    "Dr. Pulaski, Cynical Clinician",
    "{1}{W}",
    "Legendary Creature — Human Doctor",
    "2/2",
    "Seek out — Whenever you draw your second card each turn, you gain 4 life."
  ]

def dragonskullSummit : CardDef :=
  fromOracle [
    "Dragonskull Summit",
    "Land",
    "This land enters tapped unless you control a Swamp or a Mountain.",
    "{T}: Add {B} or {R}."
  ]

def duelistsHeritage : CardDef :=
  fromOracle [
    "Duelist's Heritage",
    "{2}{W}",
    "Enchantment",
    "Whenever one or more creatures attack, you may have target attacking creature gain double strike until end of turn."
  ]

def echoOfEons : CardDef :=
  fromOracle [
    "Echo of Eons",
    "{4}{U}{U}",
    "Sorcery",
    "Each player shuffles their hand and graveyard into their library, then draws seven cards.",
    "Flashback {2}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def eclipsedSteppe : CardDef :=
  fromOracle [
    "Eclipsed Steppe",
    "Land — Plains Swamp",
    "({T}: Add {W} or {B}.)",
    "This land enters tapped unless you control two or more basic lands."
  ]

def emergencyRegeneration : CardDef :=
  fromOracle [
    "Emergency Regeneration",
    "{1}{W}",
    "Instant",
    "Artifacts you control gain hexproof and indestructible until end of turn."
  ]

def ensignHarryKimOperations : CardDef :=
  fromOracle [
    "Ensign Harry Kim, Operations",
    "{1}{W}",
    "Legendary Creature — Human Officer",
    "1/2",
    "Whenever another creature you control enters, if it has greater power than Ensign Kim, put a +1/+1 counter on Ensign Kim.",
    "{2}, Remove two +1/+1 counters from among creatures you control: Draw a card."
  ]

def evasiveManeuvers : CardDef :=
  fromOracle [
    "Evasive Maneuvers",
    "{W}",
    "Instant",
    "Target blocking creature you control gets +2/+2 until end of turn.",
    "Draw a card."
  ]

def everflowingChalice : CardDef :=
  fromOracle [
    "Everflowing Chalice",
    "{0}",
    "Artifact",
    "Multikicker {2} (You may pay an additional {2} any number of times as you cast this spell.)",
    "This artifact enters with a charge counter on it for each time it was kicked.",
    "{T}: Add {C} for each charge counter on this artifact."
  ]

def evolvingWilds : CardDef :=
  fromOracle [
    "Evolving Wilds",
    "Land",
    "{T}, Sacrifice this land: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def exocomp : CardDef :=
  fromOracle [
    "Exocomp",
    "{2}{U}",
    "Artifact Creature — Construct",
    "3/1",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)"
  ]

def exploration : CardDef :=
  fromOracle [
    "Exploration",
    "{G}",
    "Enchantment",
    "You may play an additional land on each of your turns."
  ]

def extractionIntegrant : CardDef :=
  fromOracle [
    "Extraction Integrant",
    "{1}{B}",
    "Artifact Creature — Borg",
    "1/1",
    "Artifact creatures you control have menace and \"Whenever a creature blocks this creature, that creature gets -1/-1 until end of turn.\""
  ]

def ezriDaxNewlyJoined : CardDef :=
  fromOracle [
    "Ezri Dax, Newly Joined",
    "{1}{W}",
    "Legendary Creature — Trill Advisor",
    "2/2",
    "Flash",
    "You may have Ezri Dax enter as a copy of any creature card in your graveyard that was put there from the battlefield this turn, except her name is Ezri Dax, Newly Joined and she's a legendary Trill in addition to her other types."
  ]

def faithfulMending : CardDef :=
  fromOracle [
    "Faithful Mending",
    "{W}{U}",
    "Instant",
    "You gain 2 life, draw two cards, then discard two cards.",
    "Flashback {1}{W}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def farseek : CardDef :=
  fromOracle [
    "Farseek",
    "{1}{G}",
    "Sorcery",
    "Search your library for a Plains, Island, Swamp, or Mountain card, put it onto the battlefield tapped, then shuffle."
  ]

def ferociousColonist : CardDef :=
  fromOracle [
    "Ferocious Colonist",
    "{1}{R}",
    "Creature — Klingon Citizen",
    "0/1",
    "Double strike",
    "Melee (Whenever this creature attacks, it gets +1/+1 until end of turn for each opponent you attacked this combat.)"
  ]

def fetidPools : CardDef :=
  fromOracle [
    "Fetid Pools",
    "Land — Island Swamp",
    "({T}: Add {U} or {B}.)",
    "This land enters tapped.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def feveredVisions : CardDef :=
  fromOracle [
    "Fevered Visions",
    "{1}{U}{R}",
    "Enchantment",
    "At the beginning of each player's end step, that player draws a card. If the player is your opponent and has four or more cards in hand, this enchantment deals 2 damage to that player."
  ]

def fightToTheFinish : CardDef :=
  fromOracle [
    "Fight to the Finish",
    "{2}{G}",
    "Sorcery",
    "Target creature you control gets +2/+2 until end of turn. It fights up to one target creature an opponent controls. (Each deals damage equal to its power to the other.)"
  ]

def fleetCaptainChristopherPike : CardDef :=
  fromOracle [
    "Fleet Captain Christopher Pike",
    "{2}{U}",
    "Legendary Creature — Human Officer",
    "0/6",
    "Yes — {1}, {T}: Untap two other target creatures.",
    "No — {2}, {T}: Tap two other target creatures."
  ]

def forebodingRuins : CardDef :=
  fromOracle [
    "Foreboding Ruins",
    "Land",
    "As this land enters, you may reveal a Swamp or Mountain card from your hand. If you don't, this land enters tapped.",
    "{T}: Add {B} or {R}."
  ]

def forsakenMonument : CardDef :=
  fromOracle [
    "Forsaken Monument",
    "{5}",
    "Legendary Artifact",
    "Colorless creatures you control get +2/+2.",
    "Whenever you tap a permanent for {C}, add an additional {C}.",
    "Whenever you cast a colorless spell, you gain 2 life."
  ]

def fortifiedVillage : CardDef :=
  fromOracle [
    "Fortified Village",
    "Land",
    "As this land enters, you may reveal a Forest or Plains card from your hand. If you don't, this land enters tapped.",
    "{T}: Add {G} or {W}."
  ]

def fracturedIdentity : CardDef :=
  fromOracle [
    "Fractured Identity",
    "{3}{W}{U}",
    "Sorcery",
    "Exile target nonland permanent. Each player other than its controller creates a token that's a copy of it."
  ]

def franticSearch : CardDef :=
  fromOracle [
    "Frantic Search",
    "{2}{U}",
    "Instant",
    "Draw two cards, then discard two cards. Untap up to three lands."
  ]

def frostboilSnarl : CardDef :=
  fromOracle [
    "Frostboil Snarl",
    "Land",
    "As this land enters, you may reveal an Island or Mountain card from your hand. If you don't, this land enters tapped.",
    "{T}: Add {U} or {R}."
  ]

def furycalmSnarl : CardDef :=
  fromOracle [
    "Furycalm Snarl",
    "Land",
    "As this land enters, you may reveal a Mountain or Plains card from your hand. If you don't, this land enters tapped.",
    "{T}: Add {R} or {W}."
  ]

def gaghSlinger : CardDef :=
  fromOracle [
    "Gagh Slinger",
    "{2}{R}",
    "Creature — Klingon Warrior",
    "3/2",
    "Klingon spells and Warrior spells you cast cost {1} less to cast.",
    "Whenever another Klingon or Warrior you control enters, this creature deals 1 damage to each opponent."
  ]

def galvanizingTenor : CardDef :=
  fromOracle [
    "Galvanizing Tenor",
    "{3}{R}",
    "Creature — Klingon Performer",
    "4/3",
    "Menace",
    "Battlefront — Whenever this creature attacks, goad up to X target creatures, where X is the number of opponents you attacked this turn. (Until your next turn, those creatures attack each combat if able and attack a player other than you if able.)"
  ]

def geordiLaForgeInnovator : CardDef :=
  fromOracle [
    "Geordi La Forge, Innovator",
    "{2}{U}",
    "Legendary Creature — Human Artificer",
    "2/3",
    "Geordi La Forge can't be blocked if you control a Spacecraft.",
    "Whenever Geordi La Forge deals combat damage to a player, draw a card."
  ]

def giantSpaceAmoeba : CardDef :=
  fromOracle [
    "Giant Space Amoeba",
    "{4}{U}",
    "Creature — Germ",
    "3/3",
    "Flying",
    "Whenever this creature attacks, target creature defending player controls gets -3/-0 until end of turn, then create a token that's a copy of this creature."
  ]

def giftOfPerfection : CardDef :=
  fromOracle [
    "Gift of Perfection",
    "{4}{U}",
    "Sorcery",
    "Each opponent reveals cards from the top of their library until they reveal a creature card. Assimilate one of the creature cards revealed this way. Then each opponent puts the other cards they revealed this way on the bottom of their library in a random order. (To assimilate a card, put it onto the battlefield under your control with a +1/+1 counter. It's a Borg artifact creature and loses all other creature types.)"
  ]

def gintakCharge : CardDef :=
  fromOracle [
    "Gin'tak Charge",
    "{R}",
    "Sorcery",
    "Gin'tak Charge deals 2 damage to any target."
  ]

def glitteringMassif : CardDef :=
  fromOracle [
    "Glittering Massif",
    "Land — Mountain Plains",
    "({T}: Add {R} or {W}.)",
    "This land enters tapped.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def gloryToTheEmpire : CardDef :=
  fromOracle [
    "Glory to the Empire!",
    "{5}{R}",
    "Enchantment",
    "When this enchantment enters, create a number of 2/1 red Klingon Warrior creature tokens with haste equal to the number of opponents you have.",
    "Creatures you control have melee. (Whenever a creature with melee attacks, it gets +1/+1 until end of turn for each opponent you attacked this combat.)"
  ]

def gnarlingTarg : CardDef :=
  fromOracle [
    "Gnarling Targ",
    "{4}{R}",
    "Creature — Boar",
    "4/5",
    "Trample",
    "Whenever you attack, Klingons and Warriors you control get +2/+0 and gain trample until end of turn."
  ]

def gornCaptain : CardDef :=
  fromOracle [
    "Gorn Captain",
    "{3}{G}",
    "Creature — Gorn Soldier",
    "4/3",
    "Trample (This creature can deal excess combat damage to the player it's attacking.)"
  ]

def grilkaWidowedWarrior : CardDef :=
  fromOracle [
    "Grilka, Widowed Warrior",
    "{5}{R}",
    "Legendary Creature — Klingon Warrior",
    "5/5",
    "When Grilka enters, gain control of target creature an opponent controls until end of turn. Untap it. Until end of turn, it gains trample, haste, and \"Whenever this creature deals combat damage to a player, create that many tapped Treasure tokens.\""
  ]

def growthSpiral : CardDef :=
  fromOracle [
    "Growth Spiral",
    "{G}{U}",
    "Instant",
    "Draw a card. You may put a land card from your hand onto the battlefield."
  ]

def guardianProject : CardDef :=
  fromOracle [
    "Guardian Project",
    "{3}{G}",
    "Enchantment",
    "Whenever a nontoken creature you control enters, if it doesn't have the same name as another creature you control or a creature card in your graveyard, draw a card."
  ]

def guinanAncientAdvisor : CardDef :=
  fromOracle [
    "Guinan, Ancient Advisor",
    "{2}{W}",
    "Legendary Creature — El-Aurian Advisor",
    "1/4",
    "{1}, {T}: Put a +1/+1 counter on each creature you control that entered this turn. If you put two or more +1/+1 counters on creatures this way, draw a card."
  ]

def gulDukatOccupier : CardDef :=
  fromOracle [
    "Gul Dukat, Occupier",
    "{4}{B}",
    "Legendary Creature — Cardassian Officer",
    "4/4",
    "When Gul Dukat enters, each opponent discards a card."
  ]

def gumato : CardDef :=
  fromOracle [
    "Gumato",
    "{4}{G}",
    "Creature — Ape Beast",
    "4/5",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "{T}: Add {G}{G}{G}."
  ]

def harmonize : CardDef :=
  fromOracle [
    "Harmonize",
    "{2}{G}{G}",
    "Sorcery",
    "Draw three cards."
  ]

def headOfSecurity : CardDef :=
  fromOracle [
    "Head of Security",
    "{1}{W}",
    "Creature — Andorian Soldier",
    "2/2",
    "First strike (This creature deals combat damage before creatures without first strike.)"
  ]

def hedronArchive : CardDef :=
  fromOracle [
    "Hedron Archive",
    "{4}",
    "Artifact",
    "{T}: Add {C}{C}.",
    "{2}, {T}, Sacrifice this artifact: Draw two cards."
  ]

def hengrauggi : CardDef :=
  fromOracle [
    "Hengrauggi",
    "{5}{G}{G}",
    "Creature — Beast",
    "10/10",
    "Hexproof (This creature can't be the target of spells or abilities your opponents control.)"
  ]

def heraldsHorn : CardDef :=
  fromOracle [
    "Herald's Horn",
    "{3}",
    "Artifact",
    "As this artifact enters, choose a creature type.",
    "Creature spells you cast of the chosen type cost {1} less to cast.",
    "At the beginning of your upkeep, look at the top card of your library. If it's a creature card of the chosen type, you may reveal it and put it into your hand."
  ]

def heroicIntervention : CardDef :=
  fromOracle [
    "Heroic Intervention",
    "{1}{G}",
    "Instant",
    "Permanents you control gain hexproof and indestructible until end of turn."
  ]

def hinterlandHarbor : CardDef :=
  fromOracle [
    "Hinterland Harbor",
    "Land",
    "This land enters tapped unless you control a Forest or an Island.",
    "{T}: Add {G} or {U}."
  ]

def howlingMine : CardDef :=
  fromOracle [
    "Howling Mine",
    "{2}",
    "Artifact",
    "At the beginning of each player's draw step, if this artifact is untapped, that player draws an additional card."
  ]

def hughFirstOfMany : CardDef :=
  fromOracle [
    "Hugh, First of Many",
    "{1}{W}{U}{B}",
    "Legendary Artifact Creature — Borg",
    "3/4",
    "Artifact spells you cast have replicate {2}{U}. (Whenever you cast an artifact spell, copy it for each time you paid its replicate cost. Each copy becomes a token.)"
  ]

def iKSNeghvarImperialFlagship : CardDef :=
  fromOracle [
    "I.K.S. Negh'Var, Imperial Flagship",
    "{3}",
    "Legendary Artifact — Spacecraft",
    "Klingons and Warriors you control have vigilance.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 10+.)",
    "10+ | [6/6] Flying, vigilance"
  ]

def imperialHullbreachers : CardDef :=
  fromOracle [
    "Imperial Hullbreachers",
    "{2}{W}",
    "Creature — Klingon Warrior",
    "2/2",
    "Squad {2} (As an additional cost to cast this spell, you may pay {2} any number of times. When this creature enters, create that many tokens that are copies of it.)",
    "Flying",
    "Battle cry (Whenever this creature attacks, each other attacking creature gets +1/+0 until end of turn.)"
  ]

def indelicateHealer : CardDef :=
  fromOracle [
    "Indelicate Healer",
    "{2}{W}",
    "Creature — Klingon Warrior Doctor",
    "3/3",
    "Whenever this creature or another Klingon or Warrior you control enters, creatures you control gain lifelink until end of turn."
  ]

def irrigatedFarmland : CardDef :=
  fromOracle [
    "Irrigated Farmland",
    "Land — Plains Island",
    "({T}: Add {W} or {U}.)",
    "This land enters tapped.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def jamesKirkAmbitiousCaptain : CardDef :=
  fromOracle [
    "James Kirk, Ambitious Captain",
    "{4}{R}",
    "Legendary Creature — Human Officer",
    "4/3",
    "Whenever you attack while creatures you control have total power 8 or greater, create two 1/1 red Officer creature tokens."
  ]

def janiceRandEssentialAide : CardDef :=
  fromOracle [
    "Janice Rand, Essential Aide",
    "{3}{G}",
    "Legendary Creature — Human Advisor",
    "3/3",
    "Whenever a commander you control enters or attacks, put a +1/+1 counter on it, then reveal cards from the top of your library until you reveal a land card. Put that card onto the battlefield tapped and the rest on the bottom of your library in a random order."
  ]

def jeanLucPicardLuminary : CardDef :=
  fromOracle [
    "Jean-Luc Picard, Luminary",
    "{1}{U}{R}{W}",
    "Legendary Creature — Human Officer",
    "2/4",
    "Whenever another historic permanent you control with mana value 3 or greater enters, draw a card. (Artifacts, legendaries, and Sagas are historic.)",
    "Seek out — Whenever you draw your second card each turn, put a +1/+1 counter on up to one other target creature and two charge counters on up to one target Spacecraft."
  ]

def jeanLucMonCapitaine : CardDef :=
  fromOracle [
    "Jean-Luc, Mon Capitaine",
    "{2}{U}{R}{W}",
    "Legendary Creature — Human Officer",
    "5/3",
    "Flying",
    "Federation — Faeries you control enter with an additional +1/+1 counter on them for each creature type among non-Borg creatures you already control."
  ]

def jefferiesTube : CardDef :=
  fromOracle [
    "Jefferies Tube",
    "{1}",
    "Artifact",
    "{2}, {T}: Put two charge counters on target artifact.",
    "{3}, {T}: Target creature you control can't be blocked this turn.",
    "{4}, {T}: Draw a card. You may put a land card from your hand onto the battlefield tapped."
  ]

def joinTheCollective : CardDef :=
  fromOracle [
    "Join the Collective",
    "{5}{W}{W}",
    "Sorcery",
    "Destroy all creatures. Create X 1/1 colorless Borg artifact creature tokens, where X is the number of nonartifact creatures destroyed this way."
  ]

def julianBashirFrontierDoctor : CardDef :=
  fromOracle [
    "Julian Bashir, Frontier Doctor",
    "{2}{W}",
    "Legendary Creature — Human Doctor",
    "1/1",
    "Seek out — Whenever you draw your second card each turn, put a +1/+1 counter on Julian Bashir.",
    "Whenever Julian Bashir attacks, return target creature card with mana value X or less from your graveyard to the battlefield, where X is Julian Bashir's power."
  ]

def juratiCordialQueen : CardDef :=
  fromOracle [
    "Jurati, Cordial Queen",
    "{1}{W}{U}",
    "Legendary Artifact Creature — Borg Scientist",
    "3/3",
    "Whenever one or more artifact creatures you control deal combat damage to a player, create a token that's a copy of target artifact token you control."
  ]

def ktingaClassBattleCruiser : CardDef :=
  fromOracle [
    "K't'inga-Class Battle Cruiser",
    "{3}",
    "Artifact — Spacecraft",
    "Whenever this Spacecraft enters or attacks, one or two target Klingons and/or Warriors you control gain flying until end of turn.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 4+.)",
    "4+ | [5/5] Flying"
  ]

def kvortClassRaider : CardDef :=
  fromOracle [
    "K'Vort-Class Raider",
    "{4}",
    "Artifact — Spacecraft",
    "During your turn, this Spacecraft and creatures you control have hexproof.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 4+.)",
    "4+ | [5/3] Flying, menace, haste"
  ]

def kangSuspiciousCaptain : CardDef :=
  fromOracle [
    "Kang, Suspicious Captain",
    "{3}{R}",
    "Legendary Creature — Klingon Warrior Officer",
    "4/4",
    "When Kang enters, choose target creature an opponent controls. Kang and that creature are goaded for as long as you control Kang. (They attack each combat if able and attack a player other than you if able.)",
    "Whenever one or more goaded creatures attack, put a +1/+1 counter on target creature you control."
  ]

def kesEvolvingTelepath : CardDef :=
  fromOracle [
    "Kes, Evolving Telepath",
    "{4}{U}",
    "Legendary Creature — Ocampa Advisor",
    "2/6",
    "At the beginning of your end step, put a time counter on Kes, then draw X cards, where X is the number of time counters on her. Then if she has nine or more time counters on her, sacrifice her."
  ]

def khanNoonienSingh : CardDef :=
  fromOracle [
    "Khan Noonien Singh",
    "{4}{B}{B}",
    "Legendary Creature — Human Rogue",
    "5/5",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever Khan Noonien Singh enters or attacks, each opponent loses 3 life unless they sacrifice a nonland permanent of their choice or discard a card."
  ]

def kirkEnterprisingCaptain : CardDef :=
  fromOracle [
    "Kirk, Enterprising Captain",
    "{3}{R}",
    "Legendary Creature — Human Officer",
    "4/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever Kirk attacks while creatures you control have total power 8 or greater, exile the top card of your library. You may play that card this turn."
  ]

def kirkManOfAction : CardDef :=
  fromOracle [
    "Kirk, Man of Action",
    "{2}{G}{W}{U}",
    "Legendary Creature — Human Officer",
    "3/3",
    "Other Officers, Artificers, Doctors, Pilots, Scientists, and Spacecraft creatures you control get +2/+2."
  ]

def klingonStrikeForce : CardDef :=
  fromOracle [
    "Klingon Strike Force",
    "{3}{R}{R}",
    "Creature — Klingon Warrior",
    "5/5",
    "Trample (This creature can deal excess combat damage to the player it's attacking.)",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
    "When this creature dies, it deals 2 damage to each opponent."
  ]

def kolinahrPriest : CardDef :=
  fromOracle [
    "Kolinahr Priest",
    "{2}{U}",
    "Creature — Vulcan Monk",
    "3/2",
    "Flash (You may cast this spell any time you could cast an instant.)"
  ]

def kolothTribbleHunter : CardDef :=
  fromOracle [
    "Koloth, Tribble Hunter",
    "{3}{R}",
    "Legendary Creature — Klingon Warrior Officer",
    "3/3",
    "At the beginning of your end step, each player creates two 1/1 white Tribble creature tokens with \"This token can't block.\"",
    "All Tribbles get +1/+0 and are goaded. (They attack each combat if able and attack a player other than you if able.)"
  ]

def korCauseOfVengeance : CardDef :=
  fromOracle [
    "Kor, Cause of Vengeance",
    "{1}{R}{W}{B}",
    "Legendary Creature — Klingon Warrior Officer",
    "4/4",
    "Whenever you attack, you may sacrifice another creature. If you do, draw a card, then Klingons and Warriors you control get +2/+2 until end of turn."
  ]

def korokLiberatedRage : CardDef :=
  fromOracle [
    "Korok, Liberated Rage",
    "{3}{W}",
    "Legendary Artifact Creature — Klingon Borg",
    "2/2",
    "Battlefront — Whenever Korok attacks, creatures you control get +X/+X until end of turn, where X is the number of opponents you attacked this turn."
  ]

def krugeGenesisSeeker : CardDef :=
  fromOracle [
    "Kruge, Genesis Seeker",
    "{2}{R}",
    "Legendary Creature — Klingon Officer",
    "2/2",
    "Whenever Kruge attacks, attacking Klingons you control get +1/+1 until end of turn."
  ]

def kurnSonOfMogh : CardDef :=
  fromOracle [
    "Kurn, Son of Mogh",
    "{2}{B}",
    "Legendary Creature — Klingon Warrior Officer",
    "2/3",
    "Deathtouch",
    "Battlefront — Whenever Kurn attacks, you draw X cards and lose X life, where X is the number of opponents you attacked this turn."
  ]

def laForgePerceptiveEngineer : CardDef :=
  fromOracle [
    "La Forge, Perceptive Engineer",
    "{1}{U}",
    "Legendary Creature — Human Artificer",
    "1/4",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "{T}: Add {U}. Spend this mana only to cast an artifact spell."
  ]

def laForgeThoughtfulAsEver : CardDef :=
  fromOracle [
    "La Forge, Thoughtful as Ever",
    "{3}{U}",
    "Legendary Creature — Human Artificer",
    "2/4",
    "{T}: For each permanent you control that you've put a counter on this turn, create a 1/1 blue Faerie creature token with flying."
  ]

def lieutenantHikaruSulu : CardDef :=
  fromOracle [
    "Lieutenant Hikaru Sulu",
    "{2}{G}",
    "Legendary Creature — Human Pilot",
    "3/3",
    "Whenever Lieutenant Sulu becomes tapped, he explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard.)",
    "{2}{U}: Target creature can't be blocked this turn."
  ]

def lieutenantNyotaUhura : CardDef :=
  fromOracle [
    "Lieutenant Nyota Uhura",
    "{2}{U}",
    "Legendary Creature — Human Officer",
    "2/3",
    "Strange new worlds — {4}, {T}: Target opponent exiles the top X cards of their library, where X is the number of differently named lands you control. You may cast an instant or sorcery spell from among them without paying its mana cost. Then that player puts the rest on the bottom of their library in a random order."
  ]

def lightningGreaves : CardDef :=
  fromOracle [
    "Lightning Greaves",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature has haste and shroud. (It can't be the target of spells or abilities.)",
    "Equip {0}"
  ]

def locutusOfBorg : CardDef :=
  fromOracle [
    "Locutus of Borg",
    "{1}{W}{U}{B}",
    "Legendary Artifact Creature — Borg",
    "3/3",
    "Lifelink",
    "Artifact creatures you control have \"Whenever this creature deals combat damage to a player, create a 1/1 colorless Borg artifact creature token.\""
  ]

def loranOfTheThirdPath : CardDef :=
  fromOracle [
    "Loran of the Third Path",
    "{2}{W}",
    "Legendary Creature — Human Artificer",
    "2/1",
    "Vigilance",
    "When Loran enters, destroy up to one target artifact or enchantment.",
    "{T}: You and target opponent each draw a card."
  ]

def lotusCobra : CardDef :=
  fromOracle [
    "Lotus Cobra",
    "{1}{G}",
    "Creature — Snake",
    "2/1",
    "Landfall — Whenever a land you control enters, add one mana of any color."
  ]

def ltArexEverAdapting : CardDef :=
  fromOracle [
    "Lt. Arex, Ever-Adapting",
    "{5}{G}{U}",
    "Legendary Creature — Edosian Officer",
    "*/*",
    "Trample",
    "Strange new worlds — Lt. Arex's power and toughness are each equal to the number of differently named lands you control.",
    "When Lt. Arex enters, draw three cards. You may put up to three land cards from your hand onto the battlefield tapped."
  ]

def mressCrewCoordinator : CardDef :=
  fromOracle [
    "M'Ress, Crew Coordinator",
    "{4}{W}",
    "Legendary Creature — Caitian Officer",
    "4/4",
    "Landfall — Whenever a land you control enters, create two 1/1 red Officer creature tokens."
  ]

def martokHeroOfTheEmpire : CardDef :=
  fromOracle [
    "Martok, Hero of the Empire",
    "{2}{W}",
    "Legendary Creature — Klingon Warrior",
    "2/2",
    "Battlefront — Whenever you attack, put a +1/+1 counter on each of up to X target creatures you control, where X is the number of opponents you attacked this turn."
  ]

def maturationChamber : CardDef :=
  fromOracle [
    "Maturation Chamber",
    "{1}{W}",
    "Artifact",
    "Whenever you cast an artifact spell, put a charge counter on this artifact.",
    "{4}, {T}: Create a 1/1 colorless Borg artifact creature token for each charge counter on this artifact. Activate only as a sorcery."
  ]

def mccoyNotABricklayer : CardDef :=
  fromOracle [
    "McCoy, Not a Bricklayer",
    "{3}{G}{W}",
    "Legendary Creature — Human Doctor",
    "0/4",
    "Whenever McCoy or another Doctor you control enters, put a +1/+1 counter on each creature you control.",
    "Creatures you control with counters on them have lifelink."
  ]

def meklethBerserker : CardDef :=
  fromOracle [
    "Mek'leth Berserker",
    "{3}{R}",
    "Creature — Klingon Berserker",
    "4/3",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def mercifulMandate : CardDef :=
  fromOracle [
    "Merciful Mandate",
    "{1}{W}",
    "Instant",
    "Untap all creatures you control. If it's a combat phase, you may end the combat phase. (Remove all attackers and blockers from combat. Exile all spells and abilities from the stack, including this spell.)"
  ]

def mindStone : CardDef :=
  fromOracle [
    "Mind Stone",
    "{2}",
    "Artifact",
    "{T}: Add {C}.",
    "{1}, {T}, Sacrifice this artifact: Draw a card."
  ]

def morphicPool : CardDef :=
  fromOracle [
    "Morphic Pool",
    "Land",
    "This land enters tapped unless you have two or more opponents.",
    "{T}: Add {U} or {B}."
  ]

def mosswortBridge : CardDef :=
  fromOracle [
    "Mosswort Bridge",
    "Land",
    "Hideaway 4 (When this land enters, look at the top four cards of your library, exile one face down, then put the rest on the bottom in a random order.)",
    "This land enters tapped.",
    "{T}: Add {G}.",
    "{G}, {T}: You may play the exiled card without paying its mana cost if creatures you control have total power 10 or greater."
  ]

def mutavault : CardDef :=
  fromOracle [
    "Mutavault",
    "Land",
    "{T}: Add {C}.",
    "{1}: This land becomes a 2/2 creature with all creature types until end of turn. It's still a land."
  ]

def mysticMonastery : CardDef :=
  fromOracle [
    "Mystic Monastery",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U}, {R}, or {W}."
  ]

def naturesLore : CardDef :=
  fromOracle [
    "Nature's Lore",
    "{1}{G}",
    "Sorcery",
    "Search your library for a Forest card, put that card onto the battlefield, then shuffle."
  ]

def negate : CardDef :=
  fromOracle [
    "Negate",
    "{1}{U}",
    "Instant",
    "Counter target noncreature spell."
  ]

def nomadOutpost : CardDef :=
  fromOracle [
    "Nomad Outpost",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R}, {W}, or {B}."
  ]

def onTheShouldersOfGiants : CardDef :=
  fromOracle [
    "On the Shoulders of Giants",
    "{2}{U}",
    "Enchantment",
    "Historic creatures you control have flying. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def oneBorgEvolved : CardDef :=
  fromOracle [
    "One, Borg Evolved",
    "{4}{W}{U}{B}",
    "Legendary Artifact Creature — Borg Artificer",
    "3/3",
    "Artifact creatures you control have flying, double strike, vigilance, menace, lifelink, and ward {2}."
  ]

def operationsOfficer : CardDef :=
  fromOracle [
    "Operations Officer",
    "{3}{W}",
    "Creature — Human Officer",
    "2/2",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "When this creature enters, draw a card.",
    "Whenever this creature attacks, put a +1/+1 counter on it."
  ]

def optimizationAnnex : CardDef :=
  fromOracle [
    "Optimization Annex",
    "{1}{U}",
    "Artifact Creature — Borg",
    "1/3",
    "If one or more charge counters would be put on an artifact you control, that many plus one charge counters are put on it instead."
  ]

def ownTheDay : CardDef :=
  fromOracle [
    "Own the Day",
    "{4}{R}{R}",
    "Sorcery",
    "Battlefront — This spell costs {1} less to cast for each opponent you attacked this turn.",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

def painfulTruths : CardDef :=
  fromOracle [
    "Painful Truths",
    "{2}{B}",
    "Sorcery",
    "Converge — You draw X cards and lose X life, where X is the number of colors of mana spent to cast this spell."
  ]

def pavelChekovFirstPosting : CardDef :=
  fromOracle [
    "Pavel Chekov, First Posting",
    "{2}{G}{U}",
    "Legendary Creature — Human Pilot",
    "1/4",
    "If you would draw a card, you may instead choose land or nonland and reveal cards from the top of your library until you reveal a card of the chosen kind. Put that card into your hand and put all other cards revealed this way on the bottom of your library in a random order."
  ]

def peliaImmortalInnovator : CardDef :=
  fromOracle [
    "Pelia, Immortal Innovator",
    "{3}{U}",
    "Legendary Creature — Lanthanite Artificer",
    "3/3",
    "When Pelia enters, return target creature an opponent controls to its owner's hand."
  ]

def pestControl : CardDef :=
  fromOracle [
    "Pest Control",
    "{W}{B}",
    "Sorcery",
    "Destroy all nonland permanents with mana value 1 or less.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def picardSteadfastCaptain : CardDef :=
  fromOracle [
    "Picard, Steadfast Captain",
    "{4}{W}{W}",
    "Legendary Creature — Human Officer",
    "4/4",
    "Whenever Picard enters or attacks, put two +1/+1 counters on another target creature you control."
  ]

def planetKiller : CardDef :=
  fromOracle [
    "Planet Killer",
    "{8}",
    "Artifact Creature — Construct",
    "9/9",
    "Flying, indestructible",
    "This creature attacks each combat if able.",
    "Whenever this creature deals combat damage to a player, put a +1/+1 counter on it for each land that player controls."
  ]

def ponder : CardDef :=
  fromOracle [
    "Ponder",
    "{U}",
    "Sorcery",
    "Look at the top three cards of your library, then put them back in any order. You may shuffle.",
    "Draw a card."
  ]

def pongify : CardDef :=
  fromOracle [
    "Pongify",
    "{U}",
    "Instant",
    "Destroy target creature. It can't be regenerated. Its controller creates a 3/3 green Ape creature token."
  ]

def portTown : CardDef :=
  fromOracle [
    "Port Town",
    "Land",
    "As this land enters, you may reveal a Plains or Island card from your hand. If you don't, this land enters tapped.",
    "{T}: Add {W} or {U}."
  ]

def professionalFaceBreaker : CardDef :=
  fromOracle [
    "Professional Face-Breaker",
    "{2}{R}",
    "Creature — Human Warrior",
    "2/3",
    "Menace",
    "Whenever one or more creatures you control deal combat damage to a player, create a Treasure token.",
    "Sacrifice a Treasure: Exile the top card of your library. You may play that card this turn."
  ]

def promiseOfLoyalty : CardDef :=
  fromOracle [
    "Promise of Loyalty",
    "{4}{W}",
    "Sorcery",
    "Each player puts a vow counter on a creature they control and sacrifices the rest. Each of those creatures can't attack you or planeswalkers you control for as long as it has a vow counter on it."
  ]

def qYourIllustriousHost : CardDef :=
  fromOracle [
    "Q, Your Illustrious Host",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Q",
    "5/5",
    "Tap three untapped Faeries you control: Exile cards from the top of your library until you exile a nonland card. You may cast that card without paying its mana cost."
  ]

def qonosQuartermaster : CardDef :=
  fromOracle [
    "Qo'noS Quartermaster",
    "{1}{R}",
    "Creature — Klingon Warrior",
    "2/2",
    "Menace",
    "Whenever this creature attacks, add one mana of any color. Until end of turn, you don't lose this mana as steps and phases end."
  ]

def queensDiamond : CardDef :=
  fromOracle [
    "Queen's Diamond",
    "{4}",
    "Legendary Artifact — Spacecraft",
    "{T}: Choose a color. Add one mana of that color for each charge counter on Queen's Diamond. Spend this mana only to cast your commander.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 8+.)",
    "8+ | [5/5] Flying, vigilance, haste"
  ]

def rainSlickedCopse : CardDef :=
  fromOracle [
    "Rain-Slicked Copse",
    "Land — Forest Island",
    "({T}: Add {G} or {U}.)",
    "This land enters tapped.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def rampantGrowth : CardDef :=
  fromOracle [
    "Rampant Growth",
    "{1}{G}",
    "Sorcery",
    "Search your library for a basic land card, put that card onto the battlefield tapped, then shuffle."
  ]

def realityShift : CardDef :=
  fromOracle [
    "Reality Shift",
    "{1}{U}",
    "Instant",
    "Exile target creature. Its controller manifests the top card of their library. (That player puts the top card of their library onto the battlefield face down as a 2/2 creature. If it's a creature card, it can be turned face up any time for its mana cost.)"
  ]

def reclamationSpecialist : CardDef :=
  fromOracle [
    "Reclamation Specialist",
    "{2}{B}",
    "Artifact Creature — Borg",
    "2/2",
    "{1}, Sacrifice an artifact creature: Draw a card."
  ]

def reconnaissancePartition : CardDef :=
  fromOracle [
    "Reconnaissance Partition",
    "{4}",
    "Artifact Creature — Borg",
    "3/3",
    "This creature enters with two charge counters on it.",
    "{T}, Remove a counter from this creature: Choose one —",
    "• Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "• Draw a card."
  ]

def refute : CardDef :=
  fromOracle [
    "Refute",
    "{1}{U}{U}",
    "Instant",
    "Counter target spell. Draw a card, then discard a card."
  ]

def regBarclayFidgetyFantasist : CardDef :=
  fromOracle [
    "Reg Barclay, Fidgety Fantasist",
    "{2}{U}{R}",
    "Legendary Creature — Human Artificer",
    "1/5",
    "Seek out — Whenever you draw your second card each turn, create a token that's a copy of another target creature you control, except it isn't legendary, it's an Illusion artifact in addition to its other types, and it has haste. Exile that token at the beginning of the next end step."
  ]

def reliquaryTower : CardDef :=
  fromOracle [
    "Reliquary Tower",
    "Land",
    "You have no maximum hand size.",
    "{T}: Add {C}."
  ]

def returnToDust : CardDef :=
  fromOracle [
    "Return to Dust",
    "{2}{W}{W}",
    "Instant",
    "Exile target artifact or enchantment. If you cast this spell during your main phase, you may exile up to one other target artifact or enchantment."
  ]

def rightOfVengeance : CardDef :=
  fromOracle [
    "Right of Vengeance",
    "{3}{W}",
    "Instant",
    "Until end of turn, whenever a creature deals combat damage to you, destroy that creature and create a 2/1 red Klingon Warrior creature token with haste."
  ]

def riteOfAscension : CardDef :=
  fromOracle [
    "Rite of Ascension",
    "{2}{R}{W}",
    "Enchantment",
    "Battlefront — Whenever you attack, for each opponent you attacked this turn, create a tapped and attacking 2/1 red Klingon Warrior creature token with haste."
  ]

def riteOfOblivion : CardDef :=
  fromOracle [
    "Rite of Oblivion",
    "{W}{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a nonland permanent.",
    "Exile target nonland permanent.",
    "Flashback {2}{W}{B} (You may cast this card from your graveyard for its flashback cost and any additional costs. Then exile it.)"
  ]

def roLarenDoubleAgent : CardDef :=
  fromOracle [
    "Ro Laren, Double Agent",
    "{2}{R}",
    "Legendary Creature — Bajoran Rogue Officer",
    "3/2",
    "Seek out — Whenever you draw your second card each turn, Ro Laren deals 2 damage to each opponent.",
    "{1}, {T}, Discard a card: Draw a card."
  ]

def romAndLeetaUnlikelyPair : CardDef :=
  fromOracle [
    "Rom and Leeta, Unlikely Pair",
    "{3}{R}",
    "Legendary Creature — Ferengi Bajoran",
    "4/3",
    "Seek out — Whenever you draw your second card each turn, create two tapped Treasure tokens."
  ]

def ruinousUltimatum : CardDef :=
  fromOracle [
    "Ruinous Ultimatum",
    "{R}{R}{W}{W}{W}{B}{B}",
    "Sorcery",
    "Destroy all nonland permanents your opponents control."
  ]

def runAmok : CardDef :=
  fromOracle [
    "Run Amok",
    "{1}{R}",
    "Instant",
    "Target attacking creature gets +3/+3 and gains trample until end of turn."
  ]

def sSBotanyBay : CardDef :=
  fromOracle [
    "S.S. Botany Bay",
    "{3}",
    "Legendary Artifact — Spacecraft",
    "{T}: Each opponent exiles a card from their graveyard. You may exile a card from your graveyard.",
    "Station",
    "8+ | [3/5] Flying",
    "Whenever S.S. Botany Bay deals combat damage to a player, return each creature card you own exiled with it to the battlefield."
  ]

def samKirkXenoanthropologist : CardDef :=
  fromOracle [
    "Sam Kirk, Xenoanthropologist",
    "{3}{U}",
    "Legendary Creature — Human Scientist",
    "3/3",
    "Whenever an opponent casts a creature spell, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def satyrWayfinder : CardDef :=
  fromOracle [
    "Satyr Wayfinder",
    "{1}{G}",
    "Creature — Satyr",
    "1/1",
    "When this creature enters, reveal the top four cards of your library. You may put a land card from among them into your hand. Put the rest into your graveyard."
  ]

def scatteredGroves : CardDef :=
  fromOracle [
    "Scattered Groves",
    "Land — Forest Plains",
    "({T}: Add {G} or {W}.)",
    "This land enters tapped.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def scorchedGeyser : CardDef :=
  fromOracle [
    "Scorched Geyser",
    "Land — Island Mountain",
    "({T}: Add {U} or {R}.)",
    "This land enters tapped unless you control two or more basic lands."
  ]

def scottyChiefEngineer : CardDef :=
  fromOracle [
    "Scotty, Chief Engineer",
    "{3}{U}",
    "Legendary Creature — Human Artificer",
    "3/4",
    "Tap an untapped artifact you control: Target creature can't be blocked this turn."
  ]

def scuteSwarm : CardDef :=
  fromOracle [
    "Scute Swarm",
    "{2}{G}",
    "Creature — Insect",
    "1/1",
    "Landfall — Whenever a land you control enters, create a 1/1 green Insect creature token. If you control six or more lands, create a token that's a copy of this creature instead."
  ]

def seaOfClouds : CardDef :=
  fromOracle [
    "Sea of Clouds",
    "Land",
    "This land enters tapped unless you have two or more opponents.",
    "{T}: Add {W} or {U}."
  ]

def seasideCitadel : CardDef :=
  fromOracle [
    "Seaside Citadel",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G}, {W}, or {U}."
  ]

def sevenOfNineTertiaryAdjunct : CardDef :=
  fromOracle [
    "Seven of Nine, Tertiary Adjunct",
    "{2}{U}",
    "Legendary Artifact Creature — Borg",
    "1/4",
    "That Is Irrelevant — {T}: Draw a card, then discard a card. When you discard a nonland card this way, put two charge counters on up to one target artifact."
  ]

def sharedAnimosity : CardDef :=
  fromOracle [
    "Shared Animosity",
    "{2}{R}",
    "Enchantment",
    "Whenever a creature you control attacks, it gets +1/+0 until end of turn for each other attacking creature that shares a creature type with it."
  ]

def shatteredLandscape : CardDef :=
  fromOracle [
    "Shattered Landscape",
    "Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice this land: Search your library for a basic Mountain, Plains, or Swamp card, put it onto the battlefield tapped, then shuffle.",
    "Cycling {R}{W}{B} ({R}{W}{B}, Discard this card: Draw a card.)"
  ]

def shineshadowSnarl : CardDef :=
  fromOracle [
    "Shineshadow Snarl",
    "Land",
    "As this land enters, you may reveal a Plains or Swamp card from your hand. If you don't, this land enters tapped.",
    "{T}: Add {W} or {B}."
  ]

def shoreLeavePlanet : CardDef :=
  fromOracle [
    "Shore Leave Planet",
    "Land — Planet",
    "This land enters tapped.",
    "{T}: Add {U}.",
    "{4}{U}: This land becomes a copy of target creature you control until end of turn, except it isn't legendary and it's a Robot artifact in addition to its other types."
  ]

def shuttleCrew : CardDef :=
  fromOracle [
    "Shuttle Crew",
    "{2}{W}",
    "Creature — Human Officer",
    "1/1",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "When this creature enters, it deals 4 damage to target tapped creature an opponent controls."
  ]

def shuttlecraftGalileo : CardDef :=
  fromOracle [
    "Shuttlecraft Galileo",
    "{3}{W}",
    "Legendary Artifact — Spacecraft",
    "Landfall — Whenever a land you control enters, create a 1/1 red Officer creature token.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 6+.)",
    "6+ | [3/3] Flying",
    "Whenever Shuttlecraft Galileo attacks, up to seven target attacking creatures gain flying until end of turn."
  ]

def sickbayOrderly : CardDef :=
  fromOracle [
    "Sickbay Orderly",
    "{2}{W}",
    "Creature — Caitian Doctor",
    "3/2",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)"
  ]

def sinsOfTheFather : CardDef :=
  fromOracle [
    "Sins of the Father",
    "{3}{B}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Each opponent sacrifices a nontoken creature of their choice.",
    "II — For each opponent, you create a 2/1 red Klingon Warrior creature token with haste.",
    "III — Exile target player's graveyard. Each opponent loses life equal to the number of creature cards exiled this way."
  ]

def skullclamp : CardDef :=
  fromOracle [
    "Skullclamp",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/-1.",
    "Whenever equipped creature dies, draw two cards.",
    "Equip {1}"
  ]

def skycloudExpanse : CardDef :=
  fromOracle [
    "Skycloud Expanse",
    "Land",
    "{1}, {T}: Add {W}{U}."
  ]

def smolderingMarsh : CardDef :=
  fromOracle [
    "Smoldering Marsh",
    "Land — Swamp Mountain",
    "({T}: Add {B} or {R}.)",
    "This land enters tapped unless you control two or more basic lands."
  ]

def soddenVerdure : CardDef :=
  fromOracle [
    "Sodden Verdure",
    "Land — Forest Island",
    "({T}: Add {G} or {U}.)",
    "This land enters tapped unless you control two or more basic lands."
  ]

def spireOfIndustry : CardDef :=
  fromOracle [
    "Spire of Industry",
    "Land",
    "{T}: Add {C}.",
    "{T}, Pay 1 life: Add one mana of any color. Activate only if you control an artifact."
  ]

def spockLogicalChoice : CardDef :=
  fromOracle [
    "Spock, Logical Choice",
    "{3}{U}{U}",
    "Legendary Creature — Vulcan Human Scientist",
    "3/5",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "{T}: Draw a card."
  ]

def spockStarfleetScientist : CardDef :=
  fromOracle [
    "Spock, Starfleet Scientist",
    "{3}{U}{U}",
    "Legendary Creature — Vulcan Human Scientist",
    "2/4",
    "Instant and sorcery spells you cast cost {1} less to cast.",
    "When Spock enters, return target instant or sorcery card from your graveyard to your hand."
  ]

def spockVoiceOfReason : CardDef :=
  fromOracle [
    "Spock, Voice of Reason",
    "{2}{U}",
    "Legendary Creature — Vulcan Human Scientist",
    "3/2",
    "{2}, {T}: Draw a card for each nontoken permanent you control that entered this turn."
  ]

def spotFelisCatus : CardDef :=
  fromOracle [
    "Spot, Felis catus",
    "{2}{W}",
    "Legendary Creature — Cat",
    "1/1",
    "Whenever Spot or another nontoken legendary permanent you control enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "{4}, Sacrifice a Food: Destroy target artifact."
  ]

def starEmpireUhlan : CardDef :=
  fromOracle [
    "Star Empire Uhlan",
    "{1}{B}",
    "Creature — Romulan Soldier",
    "1/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When this creature enters, mill two cards. (Put the top two cards of your library into your graveyard.)"
  ]

def starfleetCommunicator : CardDef :=
  fromOracle [
    "Starfleet Communicator",
    "{3}",
    "Artifact — Communicator Equipment",
    "When you cast this spell, copy it. (The copy becomes a token.)",
    "Equipped creature has \"Whenever this creature attacks, draw X cards, then you may put up to X land cards from your hand onto the battlefield tapped, where X is the number of other creatures you control with a Communicator attached to them.\"",
    "Equip {1}"
  ]

def starfleetCrew : CardDef :=
  fromOracle [
    "Starfleet Crew",
    "{1}{W}",
    "Creature — Officer",
    "2/3"
  ]

def starshipEnterprise : CardDef :=
  fromOracle [
    "Starship Enterprise",
    "{5}",
    "Legendary Artifact — Spacecraft",
    "Landfall — Whenever a land you control enters, put four charge counters on Starship Enterprise.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 16+.)",
    "16+ | [4/6] Flying",
    "Whenever Starship Enterprise deals combat damage to a player, draw that many cards."
  ]

def stonespeakerCrystal : CardDef :=
  fromOracle [
    "Stonespeaker Crystal",
    "{4}",
    "Artifact",
    "{T}: Add {C}{C}.",
    "{2}, {T}, Sacrifice this artifact: Exile any number of target players' graveyards. Draw a card."
  ]

def stratagemEmulator : CardDef :=
  fromOracle [
    "Stratagem Emulator",
    "{2}{W}",
    "Artifact Creature — Borg",
    "2/1",
    "When this creature dies, create X 1/1 colorless Borg artifact creature tokens, where X is its power."
  ]

def suluHeroicHelmsman : CardDef :=
  fromOracle [
    "Sulu, Heroic Helmsman",
    "{1}{W}",
    "Legendary Creature — Human Pilot",
    "2/2",
    "Sulu stations Spacecraft and crews Vehicles as though his power were tripled."
  ]

def sunTitan : CardDef :=
  fromOracle [
    "Sun Titan",
    "{4}{W}{W}",
    "Creature — Giant",
    "6/6",
    "Vigilance",
    "Whenever this creature enters or attacks, you may return target permanent card with mana value 3 or less from your graveyard to the battlefield."
  ]

def sunkenHollow : CardDef :=
  fromOracle [
    "Sunken Hollow",
    "Land — Island Swamp",
    "({T}: Add {U} or {B}.)",
    "This land enters tapped unless you control two or more basic lands."
  ]

def sunpetalGrove : CardDef :=
  fromOracle [
    "Sunpetal Grove",
    "Land",
    "This land enters tapped unless you control a Forest or a Plains.",
    "{T}: Add {G} or {W}."
  ]

def supplementationNode : CardDef :=
  fromOracle [
    "Supplementation Node",
    "{2}{W}",
    "Artifact Creature — Borg",
    "2/2",
    "Artifact creatures you control have \"Whenever this creature deals combat damage to a player, put a +1/+1 counter on it.\""
  ]

def supremeVerdict : CardDef :=
  fromOracle [
    "Supreme Verdict",
    "{1}{W}{W}{U}",
    "Sorcery",
    "This spell can't be countered.",
    "Destroy all creatures."
  ]

def swiftfootBoots : CardDef :=
  fromOracle [
    "Swiftfoot Boots",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature has hexproof and haste. (It can't be the target of spells or abilities your opponents control. It can attack and {T} no matter when it came under your control.)",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def swordOfLightAndShadow : CardDef :=
  fromOracle [
    "Sword of Light and Shadow",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and has protection from white and from black.",
    "Whenever equipped creature deals combat damage to a player, you gain 3 life and you may return up to one target creature card from your graveyard to your hand.",
    "Equip {2}"
  ]

def tplanaHathUnexpectedEnvoy : CardDef :=
  fromOracle [
    "T'Plana-Hath, Unexpected Envoy",
    "{4}{U}",
    "Legendary Artifact — Spacecraft",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 6+.)",
    "6+ | [5/5] Flying"
  ]

def tpolVulcanRepresentative : CardDef :=
  fromOracle [
    "T'Pol, Vulcan Representative",
    "{4}{U}",
    "Legendary Creature — Vulcan Scientist",
    "4/3",
    "When T'Pol enters, tap target creature an opponent controls and put two stun counters on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def tpringNeverParted : CardDef :=
  fromOracle [
    "T'Pring, Never Parted",
    "{3}{G}{U}",
    "Legendary Creature — Vulcan Citizen",
    "3/3",
    "Kal-if-fee — When T'Pring enters, choose another target creature you control and target creature an opponent controls. You may have the chosen creatures fight each other. Whenever a creature that fought this way dies this turn, you draw a card."
  ]

def talShiarAssassin : CardDef :=
  fromOracle [
    "Tal Shiar Assassin",
    "{B}",
    "Creature — Romulan Assassin",
    "1/1",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)"
  ]

def talarianHookSpider : CardDef :=
  fromOracle [
    "Talarian Hook Spider",
    "{1}{G}",
    "Creature — Spider",
    "2/2",
    "Reach (This creature can block creatures with flying.)"
  ]

def talismanOfConviction : CardDef :=
  fromOracle [
    "Talisman of Conviction",
    "{2}",
    "Artifact",
    "{T}: Add {C}.",
    "{T}: Add {R} or {W}. This artifact deals 1 damage to you."
  ]

def talismanOfHierarchy : CardDef :=
  fromOracle [
    "Talisman of Hierarchy",
    "{2}",
    "Artifact",
    "{T}: Add {C}.",
    "{T}: Add {W} or {B}. This artifact deals 1 damage to you."
  ]

def temperedSteel : CardDef :=
  fromOracle [
    "Tempered Steel",
    "{1}{W}{W}",
    "Enchantment",
    "Artifact creatures you control get +2/+2."
  ]

def templeOfEnlightenment : CardDef :=
  fromOracle [
    "Temple of Enlightenment",
    "Land",
    "This land enters tapped.",
    "When this land enters, scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "{T}: Add {W} or {U}."
  ]

def templeOfMalice : CardDef :=
  fromOracle [
    "Temple of Malice",
    "Land",
    "This land enters tapped.",
    "When this land enters, scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "{T}: Add {B} or {R}."
  ]

def templeOfMystery : CardDef :=
  fromOracle [
    "Temple of Mystery",
    "Land",
    "This land enters tapped.",
    "When this land enters, scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "{T}: Add {G} or {U}."
  ]

def templeOfPlenty : CardDef :=
  fromOracle [
    "Temple of Plenty",
    "Land",
    "This land enters tapped.",
    "When this land enters, scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "{T}: Add {G} or {W}."
  ]

def templeOfTheFalseGod : CardDef :=
  fromOracle [
    "Temple of the False God",
    "Land",
    "{T}: Add {C}{C}. Activate only if you control five or more lands."
  ]

def temporalTribulation : CardDef :=
  fromOracle [
    "Temporal Tribulation",
    "{2}{U}",
    "Instant",
    "Exile two target permanents you control. Return those cards to the battlefield under their owner's control at the beginning of the next end step.",
    "Flashback {5}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def tenaciousTosk : CardDef :=
  fromOracle [
    "Tenacious Tosk",
    "{3}{G}",
    "Creature — Tosk Rogue",
    "4/4",
    "This creature can't be blocked by more than one creature.",
    "Whenever this creature deals combat damage to a player, put a +1/+1 counter on it."
  ]

def terminate : CardDef :=
  fromOracle [
    "Terminate",
    "{B}{R}",
    "Instant",
    "Destroy target creature. It can't be regenerated."
  ]

def terramorphicExpanse : CardDef :=
  fromOracle [
    "Terramorphic Expanse",
    "Land",
    "{T}, Sacrifice this land: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def theBeaconOfKahless : CardDef :=
  fromOracle [
    "The Beacon of Kahless",
    "{2}{R}",
    "Legendary Artifact",
    "{T}: Add one mana of any color.",
    "Battlefront — {T}: Choose a color. Add an amount of mana of that color equal to the number of opponents you attacked this turn."
  ]

def theBestOfBothWorlds : CardDef :=
  fromOracle [
    "The Best of Both Worlds",
    "{4}{W}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Assimilate target nonartifact creature an opponent controls. (Gain control of it and put a +1/+1 counter on it. It's a Borg artifact creature and loses all other creature types.)",
    "II — Artifact creatures you control get +2/+2 until end of turn.",
    "III — Exile the Borg assimilated with this Saga, then return it to the battlefield under its owner's control."
  ]

def theBorgQueen : CardDef :=
  fromOracle [
    "The Borg Queen",
    "{4}{W}{U}{B}",
    "Legendary Artifact Creature — Borg Noble",
    "4/4",
    "Artifact creatures you control get +2/+2.",
    "Whenever The Borg Queen enters or attacks, target opponent exiles cards from the top of their library until they exile a creature card. Assimilate that card. They put the rest on the bottom in a random order. (To assimilate a card, put it onto the battlefield under your control with a +1/+1 counter. It's a Borg artifact creature and loses all other creature types.)"
  ]

def theGuardianOfForever : CardDef :=
  fromOracle [
    "The Guardian of Forever",
    "{3}",
    "Legendary Artifact Creature — Construct",
    "0/6",
    "Defender",
    "{4}, Sacrifice another nontoken creature: Return that card to the battlefield under its owner's control at the beginning of the next end step."
  ]

def theImmortalSun : CardDef :=
  fromOracle [
    "The Immortal Sun",
    "{6}",
    "Legendary Artifact",
    "Players can't activate planeswalkers' loyalty abilities.",
    "At the beginning of your draw step, draw an additional card.",
    "Spells you cast cost {1} less to cast.",
    "Creatures you control get +1/+1."
  ]

def thePromiseOfKahless : CardDef :=
  fromOracle [
    "The Promise of Kahless",
    "{4}{B}",
    "Sorcery",
    "You may sacrifice a Klingon or Warrior. If you do, return all other Klingon and Warrior creature cards from your graveyard to the battlefield."
  ]

def theSwordOfKahless : CardDef :=
  fromOracle [
    "The Sword of Kahless",
    "{4}",
    "Legendary Artifact — Equipment",
    "Equipped creature gets +2/+2 and has \"Whenever this creature attacks, look at the top five cards of your library. You may put a Klingon or Warrior creature card from among them onto the battlefield. Put the rest on the bottom of your library in a random order.\"",
    "Equip {2}"
  ]

def thoughtVessel : CardDef :=
  fromOracle [
    "Thought Vessel",
    "{2}",
    "Artifact",
    "You have no maximum hand size.",
    "{T}: Add {C}."
  ]

def thoughtcast : CardDef :=
  fromOracle [
    "Thoughtcast",
    "{4}{U}",
    "Sorcery",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "Draw two cards."
  ]

def thrillOfPossibility : CardDef :=
  fromOracle [
    "Thrill of Possibility",
    "{1}{R}",
    "Instant",
    "As an additional cost to cast this spell, discard a card.",
    "Draw two cards."
  ]

def tirelessTracker : CardDef :=
  fromOracle [
    "Tireless Tracker",
    "{2}{G}",
    "Creature — Human Scout",
    "3/2",
    "Landfall — Whenever a land you control enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Whenever you sacrifice a Clue, put a +1/+1 counter on this creature."
  ]

def tolianSoranNexusObsessed : CardDef :=
  fromOracle [
    "Tolian Soran, Nexus-Obsessed",
    "{4}{B}",
    "Legendary Creature — El-Aurian Scientist",
    "4/3",
    "When Tolian Soran enters, choose target creature an opponent controls. Mill two cards, then the chosen creature gets -X/-X until end of turn, where X is the number of cards in your graveyard. (To mill two cards, put the top two cards of your library into your graveyard.)"
  ]

def tomParisRiskTaker : CardDef :=
  fromOracle [
    "Tom Paris, Risk-Taker",
    "{4}{U}{R}",
    "Legendary Creature — Human Pilot",
    "4/4",
    "Seek out — Whenever you draw your second card each turn, creatures you control gain flying, double strike, vigilance, and haste until end of turn."
  ]

def toxicDeluge : CardDef :=
  fromOracle [
    "Toxic Deluge",
    "{2}{B}",
    "Sorcery",
    "As an additional cost to cast this spell, pay X life.",
    "All creatures get -X/-X until end of turn."
  ]

def trainingCenter : CardDef :=
  fromOracle [
    "Training Center",
    "Land",
    "This land enters tapped unless you have two or more opponents.",
    "{T}: Add {U} or {R}."
  ]

def tranquilLandscape : CardDef :=
  fromOracle [
    "Tranquil Landscape",
    "Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice this land: Search your library for a basic Forest, Plains, or Island card, put it onto the battlefield tapped, then shuffle.",
    "Cycling {G}{W}{U} ({G}{W}{U}, Discard this card: Draw a card.)"
  ]

def transwarpHub : CardDef :=
  fromOracle [
    "Transwarp Hub",
    "{2}{U}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, mill five cards. You may put up to two artifact cards from among them into your hand.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery.)",
    "3+ | {T}: Target creature can't be blocked this turn."
  ]

def trelaneSquireOfGothos : CardDef :=
  fromOracle [
    "Trelane, Squire of Gothos",
    "{5}{U}",
    "Legendary Creature — Q",
    "4/5",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "Trelane can't be blocked."
  ]

def tribbleCluster : CardDef :=
  fromOracle [
    "Tribble Cluster",
    "{2}{W}",
    "Creature — Tribble",
    "1/1",
    "At the beginning of combat on your turn, put a +1/+1 counter on this creature.",
    "When this creature dies, create X 1/1 white Tribble creature tokens with \"This token can't block,\" where X is this creature's power."
  ]

def troiWingingIt : CardDef :=
  fromOracle [
    "Troi, Winging It",
    "{3}{W}",
    "Legendary Creature — Betazoid Human Advisor",
    "3/2",
    "Whenever an opponent draws a card during your turn, create a 1/1 blue Faerie creature token with flying."
  ]

def tuvokChiefTacticalOfficer : CardDef :=
  fromOracle [
    "Tuvok, Chief Tactical Officer",
    "{2}{U}",
    "Legendary Creature — Vulcan Officer",
    "2/3",
    "Flash",
    "When Tuvok enters during the declare attackers step, choose up to two target attacking creatures. For each of them, you may reselect which player or permanent that creature is attacking. (A creature can't attack its controller.)"
  ]

def type03BorgVessel : CardDef :=
  fromOracle [
    "Type-03 Borg Vessel",
    "{3}{W}",
    "Artifact — Spacecraft",
    "Artifact spells you cast cost {1} less to cast.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 7+.)",
    "7+ | [5/5] Flying",
    "Whenever you cast a spell, create a 1/1 colorless Borg artifact creature token."
  ]

def uSSDefiantMirrorMigrant : CardDef :=
  fromOracle [
    "U.S.S. Defiant, Mirror Migrant",
    "{2}",
    "Legendary Artifact — Spacecraft",
    "Flash",
    "When U.S.S. Defiant enters, it and up to one target creature you control phase out. (Treat them and anything attached to them as though they don't exist until your next turn.)",
    "Station",
    "8+ | [5/5] Flying"
  ]

def uSSDefiantToughLittleShip : CardDef :=
  fromOracle [
    "U.S.S. Defiant, Tough Little Ship",
    "{6}",
    "Legendary Artifact — Spacecraft",
    "When U.S.S. Defiant enters, destroy up to one target artifact or enchantment.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 5+.)",
    "5+ | [7/4] Flying, hexproof"
  ]

def uSSEnterpriseCTimeTossed : CardDef :=
  fromOracle [
    "U.S.S. Enterprise-C, Time-Tossed",
    "{5}",
    "Legendary Artifact — Spacecraft",
    "When U.S.S. Enterprise-C enters or dies, you may discard your hand. If you do, draw a card for each card discarded this way.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 3+.)",
    "3+ | [6/6] Flying"
  ]

def uSSEnterpriseESovereign : CardDef :=
  fromOracle [
    "U.S.S. Enterprise-E, Sovereign",
    "{3}{W}{W}",
    "Legendary Artifact — Spacecraft",
    "When U.S.S. Enterprise-E enters, destroy all tapped creatures.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 8+.)",
    "8+ | [7/7] Flying, vigilance"
  ]

def uSSFarragutBoldExplorer : CardDef :=
  fromOracle [
    "U.S.S. Farragut, Bold Explorer",
    "{6}",
    "Legendary Artifact — Spacecraft",
    "Landfall — Whenever a land you control enters, you may put a creature card from your hand onto the battlefield. That creature gains haste. At the beginning of the next end step, put it on the bottom of your library. When you do, draw a card.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 7+.)",
    "7+ | [4/4] Flying"
  ]

def uSSPrometheusPrototype : CardDef :=
  fromOracle [
    "U.S.S. Prometheus, Prototype",
    "{5}",
    "Legendary Artifact — Spacecraft",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 4+.)",
    "4+ | [6/6] Flying",
    "8+ | Multivector Assault Mode — Whenever U.S.S. Prometheus deals combat damage to an opponent, it deals that much damage to each other opponent."
  ]

def uSSStargazerHereAndThere : CardDef :=
  fromOracle [
    "U.S.S. Stargazer, Here and There",
    "{3}",
    "Legendary Artifact — Spacecraft",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 6+.)",
    "6+ | [4/3] Flying",
    "Picard Maneuver — Whenever U.S.S. Stargazer attacks, create a tapped and attacking 4/3 colorless Spacecraft Illusion artifact creature token with flying. Exile that token at end of combat."
  ]

def uhuraXenolinguist : CardDef :=
  fromOracle [
    "Uhura, Xenolinguist",
    "{4}{U}",
    "Legendary Creature — Human Officer",
    "3/4",
    "Whenever a non-Human creature enters, you may pay {1}. If you do, draw a card."
  ]

def umbralExpanse : CardDef :=
  fromOracle [
    "Umbral Expanse",
    "Land — Plains Swamp",
    "({T}: Add {W} or {B}.)",
    "This land enters tapped.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def unification : CardDef :=
  fromOracle [
    "Unification",
    "{3}{W}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — The owner of up to one target creature draws two cards, then shuffles that creature into their library.",
    "II — You may put a Spacecraft card from your hand or graveyard onto the battlefield.",
    "III — You and target opponent each draw two cards."
  ]

def unwindingClock : CardDef :=
  fromOracle [
    "Unwinding Clock",
    "{4}",
    "Artifact",
    "Untap all artifacts you control during each other player's untap step."
  ]

def valorousStance : CardDef :=
  fromOracle [
    "Valorous Stance",
    "{1}{W}",
    "Instant",
    "Choose one —",
    "• Target creature gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)",
    "• Destroy target creature with toughness 4 or greater."
  ]

def vanquishTheHorde : CardDef :=
  fromOracle [
    "Vanquish the Horde",
    "{6}{W}{W}",
    "Sorcery",
    "This spell costs {1} less to cast for each creature on the battlefield.",
    "Destroy all creatures."
  ]

def vaultOfChampions : CardDef :=
  fromOracle [
    "Vault of Champions",
    "Land",
    "This land enters tapped unless you have two or more opponents.",
    "{T}: Add {W} or {B}."
  ]

def vicFontaineOneNightOnly : CardDef :=
  fromOracle [
    "Vic Fontaine, One Night Only",
    "{1}{R}{W}",
    "Legendary Artifact Creature — Illusion Performer",
    "3/3",
    "Seek out — Whenever you draw your second card each turn, one or two target creatures each get +2/+0 and gain lifelink until end of turn."
  ]

def vindicate : CardDef :=
  fromOracle [
    "Vindicate",
    "{1}{W}{B}",
    "Sorcery",
    "Destroy target permanent."
  ]

def vineglimmerSnarl : CardDef :=
  fromOracle [
    "Vineglimmer Snarl",
    "Land",
    "As this land enters, you may reveal a Forest or Island card from your hand. If you don't, this land enters tapped.",
    "{T}: Add {G} or {U}."
  ]

def voqTorchbearer : CardDef :=
  fromOracle [
    "Voq, Torchbearer",
    "{3}{B}",
    "Legendary Creature — Klingon Spy",
    "4/3",
    "Menace",
    "ChoH'a' — You may have Voq enter as a copy of a creature card in a graveyard, except he's a Klingon Spy in addition to his other types and has menace."
  ]

def voxChildOfTheCollective : CardDef :=
  fromOracle [
    "Võx, Child of the Collective",
    "{4}{U}",
    "Legendary Artifact Creature — Borg",
    "3/3",
    "When Võx enters and at the beginning of your first main phase, the next artifact creature spell and the next Spacecraft spell you cast this turn have undaunted. (They cost {1} less to cast for each opponent.)"
  ]

def warleadersCall : CardDef :=
  fromOracle [
    "Warleader's Call",
    "{1}{R}{W}",
    "Enchantment",
    "Creatures you control get +1/+1.",
    "Whenever a creature you control enters, this enchantment deals 1 damage to each opponent."
  ]

def warshipFlightCrew : CardDef :=
  fromOracle [
    "Warship Flight Crew",
    "{1}{R}",
    "Creature — Klingon Pilot",
    "2/2"
  ]

def willRikerAssumingCommand : CardDef :=
  fromOracle [
    "Will Riker, Assuming Command",
    "{4}{W}",
    "Legendary Creature — Human Officer",
    "4/5",
    "When Will Riker enters, put a +1/+1 counter on another target creature you control."
  ]

def worfChiefTacticalOfficer : CardDef :=
  fromOracle [
    "Worf, Chief Tactical Officer",
    "{2}{W}",
    "Legendary Creature — Klingon Warrior Officer",
    "2/3",
    "Vigilance (Attacking doesn't cause this creature to tap.)"
  ]

def worfDefiantCommander : CardDef :=
  fromOracle [
    "Worf, Defiant Commander",
    "{2}{R}{W}{B}",
    "Legendary Creature — Klingon Warrior Officer",
    "3/4",
    "When Worf enters, create a 2/1 red Klingon Warrior creature token with haste.",
    "Battlefront — Whenever you attack, exile the top X cards of your library, where X is the number of opponents you attacked this turn. Until the end of your next turn, you may play those cards."
  ]

def worfSonOfMogh : CardDef :=
  fromOracle [
    "Worf, Son of Mogh",
    "{1}{R}{W}",
    "Legendary Creature — Klingon Warrior Officer",
    "3/3",
    "Menace",
    "Other Officers you control get +1/+1.",
    "Seek out — Whenever you draw your second card each turn, create a 1/1 red Officer creature token."
  ]

def worfStillNotMerry : CardDef :=
  fromOracle [
    "Worf, Still Not Merry",
    "{3}{R}{W}",
    "Legendary Creature — Klingon Warrior Officer",
    "5/5",
    "Whenever Worf attacks, for each attacking non-Faerie creature, create a tapped and attacking 1/1 blue Faerie creature token with flying."
  ]

def worldAtWar : CardDef :=
  fromOracle [
    "World at War",
    "{3}{R}{R}",
    "Sorcery",
    "After the second main phase this turn, there's an additional combat phase followed by an additional main phase. At the beginning of that combat, untap all creatures that attacked this turn.",
    "Rebound (If you cast this spell from your hand, exile it as it resolves. At the beginning of your next upkeep, you may cast this card from exile without paying its mana cost.)"
  ]

def wrathOfGod : CardDef :=
  fromOracle [
    "Wrath of God",
    "{2}{W}{W}",
    "Sorcery",
    "Destroy all creatures. They can't be regenerated."
  ]

def starTrekCommanderCards : Array CardDef := #[
  abrade,
  academyRuins,
  alexanderShipsFool,
  alhammarretsArchive,
  amandaGraysonLogicsLink,
  ambassadorKehleyr,
  ambulatoryReactor,
  ancientGreenwarden,
  anguishedUnmaking,
  arcaneSanctum,
  arcaneSignet,
  assimilateTheWounded,
  assimilationAssessor,
  astralCornucopia,
  augurOfAutumn,
  austereCommand,
  awayTeamMedkit,
  belannaTorresScrapper,
  badgeyMaliciousGlitch,
  balanceOfTerror,
  battleOfWolf359,
  battlefieldForge,
  beastWithin,
  benjaminSiskoBesieged,
  beverlyCrusherShipsDoctor,
  bioAssetAllocator,
  bitterTriumph,
  bloodSportChampion,
  borgIncursion,
  borgQueenPerfectionManifest,
  borgScoutSphere,
  brainstorm,
  canopyVista,
  canyonSlough,
  captainChristopherPike,
  captainJanewayEndgame,
  captainKirkBoldlyGoing,
  cardassianVole,
  cetiEel,
  chainReaction,
  chancellorGorkon,
  chekovAndMccoy,
  chiefKyleTransporterTech,
  chiefMilesObrien,
  chiefMontgomeryScott,
  chokedEstuary,
  christineChapelCombatMedic,
  chronomanticEscape,
  class4TacticalCube,
  clifftopRetreat,
  cmdrTroiOutgoingEmpath,
  coOptionAdjutant,
  coastalPeak,
  collectiveOverride,
  colossalCloneMaster,
  combatCelebrant,
  commandBeacon,
  commandChair,
  commandTower,
  commanderSpock,
  commanderWilliamRiker,
  commandersSphere,
  concertedEffort,
  contaminatedLandscape,
  cryogenicStasis,
  crypticCommand,
  cultivate,
  curzonDaxBoundByBlood,
  darksteelPlate,
  dataExploringHumanity,
  dataPositronicMind,
  dataProfessorOfHumanities,
  defenseForceAggressor,
  deliverFromChaos,
  demandingDisassembler,
  desolateLighthouse,
  directHit,
  disallow,
  dispatch,
  disruptDecorum,
  disruptorPistol,
  doorOfDestinies,
  drPulaskiCynicalClinician,
  dragonskullSummit,
  drownedCatacomb,
  duelistsHeritage,
  echoOfEons,
  eclipsedSteppe,
  emergencyRegeneration,
  ensignHarryKimOperations,
  evasiveManeuvers,
  everflowingChalice,
  evolvingWilds,
  exocomp,
  exoticOrchard,
  exploration,
  extractionIntegrant,
  ezriDaxNewlyJoined,
  fabledPassage,
  faithfulMending,
  farseek,
  ferociousColonist,
  fetidPools,
  feveredVisions,
  fightToTheFinish,
  fleetCaptainChristopherPike,
  forebodingRuins,
  forsakenMonument,
  fortifiedVillage,
  fracturedIdentity,
  franticSearch,
  frostboilSnarl,
  furycalmSnarl,
  gaghSlinger,
  galvanizingTenor,
  geordiLaForgeInnovator,
  giantSpaceAmoeba,
  giftOfPerfection,
  gintakCharge,
  glacialFortress,
  glitteringMassif,
  gloryToTheEmpire,
  gnarlingTarg,
  gornCaptain,
  grandCrescendo,
  grilkaWidowedWarrior,
  growthSpiral,
  guardianProject,
  guinanAncientAdvisor,
  gulDukatOccupier,
  gumato,
  harmonize,
  headOfSecurity,
  hedronArchive,
  hengrauggi,
  heraldsHorn,
  heroicIntervention,
  hinterlandHarbor,
  howlingMine,
  hughFirstOfMany,
  iKSNeghvarImperialFlagship,
  imperialHullbreachers,
  indelicateHealer,
  irrigatedFarmland,
  isolatedChapel,
  jamesKirkAmbitiousCaptain,
  janiceRandEssentialAide,
  jeanLucPicardLuminary,
  jeanLucMonCapitaine,
  jefferiesTube,
  joinTheCollective,
  julianBashirFrontierDoctor,
  juratiCordialQueen,
  ktingaClassBattleCruiser,
  kvortClassRaider,
  kangSuspiciousCaptain,
  kesEvolvingTelepath,
  khanNoonienSingh,
  kirkEnterprisingCaptain,
  kirkManOfAction,
  klingonStrikeForce,
  kolinahrPriest,
  kolothTribbleHunter,
  korCauseOfVengeance,
  korokLiberatedRage,
  krugeGenesisSeeker,
  kurnSonOfMogh,
  laForgePerceptiveEngineer,
  laForgeThoughtfulAsEver,
  lastGasp,
  lieutenantHikaruSulu,
  lieutenantNyotaUhura,
  lightningGreaves,
  locutusOfBorg,
  loranOfTheThirdPath,
  lotusCobra,
  ltArexEverAdapting,
  mressCrewCoordinator,
  martokHeroOfTheEmpire,
  maturationChamber,
  mccoyNotABricklayer,
  meklethBerserker,
  mercifulMandate,
  mindStone,
  morphicPool,
  mosswortBridge,
  mutavault,
  mysticMonastery,
  naturesLore,
  negate,
  nightsWhisper,
  nomadOutpost,
  onTheShouldersOfGiants,
  oneBorgEvolved,
  operationsOfficer,
  optimizationAnnex,
  ownTheDay,
  painfulTruths,
  pathOfAncestry,
  pathToExile,
  pavelChekovFirstPosting,
  peliaImmortalInnovator,
  perilousLandscape,
  pestControl,
  picardSteadfastCaptain,
  planetKiller,
  ponder,
  pongify,
  portTown,
  prairieStream,
  professionalFaceBreaker,
  promiseOfLoyalty,
  qYourIllustriousHost,
  qonosQuartermaster,
  queensDiamond,
  radiantSummit,
  rainSlickedCopse,
  rampantGrowth,
  realityShift,
  reclamationSpecialist,
  reconnaissancePartition,
  refute,
  regBarclayFidgetyFantasist,
  reliquaryTower,
  returnToDust,
  rightOfVengeance,
  riteOfAscension,
  riteOfOblivion,
  roLarenDoubleAgent,
  roguesPassage,
  romAndLeetaUnlikelyPair,
  ruinousUltimatum,
  runAmok,
  sSBotanyBay,
  samKirkXenoanthropologist,
  satyrWayfinder,
  scatteredGroves,
  scorchedGeyser,
  scottyChiefEngineer,
  scuteSwarm,
  seaOfClouds,
  seasideCitadel,
  sevenOfNineTertiaryAdjunct,
  sharedAnimosity,
  shatteredLandscape,
  shineshadowSnarl,
  shoreLeavePlanet,
  shuttleCrew,
  shuttlecraftGalileo,
  sickbayOrderly,
  sinsOfTheFather,
  skullclamp,
  skycloudExpanse,
  smolderingMarsh,
  soddenVerdure,
  solRing,
  spireOfIndustry,
  spockLogicalChoice,
  spockStarfleetScientist,
  spockVoiceOfReason,
  spotFelisCatus,
  starEmpireUhlan,
  starfleetCommunicator,
  starfleetCrew,
  starshipEnterprise,
  stonespeakerCrystal,
  stratagemEmulator,
  sulfurFalls,
  suluHeroicHelmsman,
  sunTitan,
  sunkenHollow,
  sunpetalGrove,
  supplementationNode,
  supremeVerdict,
  swiftfootBoots,
  swordOfLightAndShadow,
  swordsToPlowshares,
  tplanaHathUnexpectedEnvoy,
  tpolVulcanRepresentative,
  tpringNeverParted,
  talShiarAssassin,
  talarianHookSpider,
  talismanOfConviction,
  talismanOfCreativity,
  talismanOfDominance,
  talismanOfHierarchy,
  talismanOfIndulgence,
  talismanOfProgress,
  temperedSteel,
  templeOfEnlightenment,
  templeOfMalice,
  templeOfMystery,
  templeOfPlenty,
  templeOfTheFalseGod,
  temporalTribulation,
  tenaciousTosk,
  terminate,
  terramorphicExpanse,
  theBeaconOfKahless,
  theBestOfBothWorlds,
  theBorgQueen,
  theGuardianOfForever,
  theImmortalSun,
  thePromiseOfKahless,
  theSwordOfKahless,
  thirstForKnowledge,
  thoughtVessel,
  thoughtcast,
  thrillOfPossibility,
  tirelessTracker,
  tolianSoranNexusObsessed,
  tomParisRiskTaker,
  toxicDeluge,
  trainingCenter,
  tranquilLandscape,
  transwarpHub,
  trelaneSquireOfGothos,
  tribbleCluster,
  troiWingingIt,
  tuvokChiefTacticalOfficer,
  type03BorgVessel,
  uSSDefiantMirrorMigrant,
  uSSDefiantToughLittleShip,
  uSSEnterpriseCTimeTossed,
  uSSEnterpriseESovereign,
  uSSFarragutBoldExplorer,
  uSSPrometheusPrototype,
  uSSStargazerHereAndThere,
  uhuraXenolinguist,
  umbralExpanse,
  undergroundRiver,
  unification,
  unwindingClock,
  valorousStance,
  vanquishTheHorde,
  vaultOfChampions,
  vicFontaineOneNightOnly,
  vindicate,
  vineglimmerSnarl,
  voqTorchbearer,
  voxChildOfTheCollective,
  warleadersCall,
  warshipFlightCrew,
  wayfarersBauble,
  willRikerAssumingCommand,
  worfChiefTacticalOfficer,
  worfDefiantCommander,
  worfSonOfMogh,
  worfStillNotMerry,
  worldAtWar,
  wrathOfGod
]

#guard starTrekCommanderCards.size == 351
#guard starTrekCommanderCards.all (fun c => c.modellingError?.isNone)
#guard starTrekCommanderCards.any (fun c => c.name == "World at War" && c.hasSimpleKeyword .rebound)
#guard starTrekCommanderCards.any (fun c => c.name == "Own the Day" && c.modellingError?.isNone)
#guard starTrekCommanderCards.any (fun c => c.name == "Chronomantic Escape" && c.keywords.any (fun | .suspend 3 _ => true | _ => false))
#guard starTrekCommanderCards.any (fun c => c.name == "Imperial Hullbreachers" && c.keywords.any (fun | .squad _ => true | _ => false) && c.hasSimpleKeyword .battleCry)
#guard starTrekCommanderCards.any (fun c => c.name == "Everflowing Chalice" && c.keywords.any (fun | .multikicker _ => true | _ => false))
#guard starTrekCommanderCards.any (fun c => c.name == "Hugh, First of Many" && c.modellingError?.isNone)
#guard starTrekCommanderCards.any (fun c => c.name == "Võx, Child of the Collective" && c.modellingError?.isNone)
#guard starTrekCommanderCards.any (fun c => c.name == "Queen's Diamond" && c.hasSimpleKeyword .station && c.hasSubtype .spacecraft)

end Mtg.Engine.Catalog
