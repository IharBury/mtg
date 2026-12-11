import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Avatar: The Last Airbender Extra catalog

Oracle characteristics for every unique card in *Magic: The Gathering | Avatar: The Last Airbender* Extra (TLE).
Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined
in earlier catalog modules are reused directly.

Source: Gatherer set `TLE` (https://gatherer.wizards.com/sets/TLE; 277 English
printings deduplicating to 238 unique Oracle cards). When Scryfall does not
match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aangAirbendingMaster : CardDef :=
  fromOracle [
    "Aang, Airbending Master",
    "{4}{W}",
    "Legendary Creature — Human Avatar Ally",
    "4/4",
    "When Aang enters, airbend another target creature. (Exile it. While it's exiled, its owner may cast it for {2} rather than its mana cost.)",
    "Whenever one or more creatures you control leave the battlefield without dying, you get an experience counter.",
    "At the beginning of your upkeep, create a 1/1 white Ally creature token for each experience counter you have."
  ]

def aangAirNomad : CardDef :=
  fromOracle [
    "Aang, Air Nomad",
    "{3}{W}{W}",
    "Legendary Creature — Human Avatar Ally",
    "5/4",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Other creatures you control have vigilance."
  ]

def aangALotToLearn : CardDef :=
  fromOracle [
    "Aang, A Lot to Learn",
    "{2}{G/W}",
    "Legendary Creature — Human Avatar Ally",
    "3/2",
    "Aang has vigilance as long as there's a Lesson card in your graveyard.",
    "Whenever another creature you control dies, put a +1/+1 counter on Aang."
  ]

def aangAndKatara : CardDef :=
  fromOracle [
    "Aang and Katara",
    "{3}{G}{W}{U}",
    "Legendary Creature — Human Avatar Ally",
    "5/5",
    "Whenever Aang and Katara enter or attack, create X 1/1 white Ally creature tokens, where X is the number of tapped artifacts and/or creatures you control."
  ]

def aangsDefense : CardDef :=
  fromOracle [
    "Aang's Defense",
    "{W}",
    "Instant",
    "Target blocking creature you control gets +2/+2 until end of turn.",
    "Draw a card."
  ]

def aardvarkSloth : CardDef :=
  fromOracle [
    "Aardvark Sloth",
    "{3}{W}",
    "Creature — Sloth Beast",
    "3/3",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)"
  ]

def acrobaticLeap : CardDef :=
  fromOracle [
    "Acrobatic Leap",
    "{W}",
    "Instant",
    "Target creature gets +1/+3 and gains flying until end of turn. Untap it."
  ]

def agentOfTreachery : CardDef :=
  fromOracle [
    "Agent of Treachery",
    "{5}{U}{U}",
    "Creature — Human Rogue",
    "2/3",
    "When this creature enters, gain control of target permanent.",
    "At the beginning of your end step, if you control three or more permanents you don't own, draw three cards."
  ]

def airNomadStudent : CardDef :=
  fromOracle [
    "Air Nomad Student",
    "{3}{W}",
    "Creature — Human Monk",
    "2/2",
    "Flying",
    "At the beginning of your end step, if this creature didn't attack this turn, put a +1/+1 counter on it."
  ]

def alliedTeamwork : CardDef :=
  fromOracle [
    "Allied Teamwork",
    "{2}{W}",
    "Enchantment",
    "When this enchantment enters, create a 1/1 white Ally creature token.",
    "Allies you control get +1/+1."
  ]

def animalAttendant : CardDef :=
  fromOracle [
    "Animal Attendant",
    "{1}{G}",
    "Creature — Human Citizen",
    "2/2",
    "{T}: Add one mana of any color. If that mana is spent to cast a non-Human creature spell, that creature enters with an additional +1/+1 counter on it."
  ]

def appaAangsCompanion : CardDef :=
  fromOracle [
    "Appa, Aang's Companion",
    "{3}{W}",
    "Legendary Creature — Bison Ally",
    "2/4",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Whenever Appa attacks, another target attacking creature without flying gains flying until end of turn."
  ]

def appaTheVigilant : CardDef :=
  fromOracle [
    "Appa, the Vigilant",
    "{5}{W}{W}",
    "Legendary Creature — Bison Ally",
    "6/6",
    "Flying, vigilance",
    "Whenever Appa or another Ally you control enters, creatures you control get +1/+1 and gain flying and vigilance until end of turn."
  ]

def avatarKyoshiEarthbender : CardDef :=
  fromOracle [
    "Avatar Kyoshi, Earthbender",
    "{5}{G}{G}{G}",
    "Legendary Creature — Human Avatar",
    "6/6",
    "During your turn, Avatar Kyoshi has hexproof.",
    "At the beginning of combat on your turn, earthbend 8, then untap that land. (Target land you control becomes a 0/0 creature with haste that's still a land. Put eight +1/+1 counters on it. When it dies or is exiled, return it to the battlefield tapped.)"
  ]

def avatarRokuFirebender : CardDef :=
  fromOracle [
    "Avatar Roku, Firebender",
    "{3}{R}{R}{R}",
    "Legendary Creature — Human Avatar",
    "6/6",
    "Whenever a player attacks, add six {R}. Until end of combat, you don't lose this mana as steps end.",
    "{R}{R}{R}: Target creature gets +3/+0 until end of turn."
  ]

def azulaRuthlessFirebender : CardDef :=
  fromOracle [
    "Azula, Ruthless Firebender",
    "{2}{B}",
    "Legendary Creature — Human Noble",
    "3/3",
    "Firebending 1 (Whenever this creature attacks, add {R}. This mana lasts until end of combat.)",
    "Whenever Azula attacks, you may discard a card. Then you get an experience counter for each player who discarded a card this turn.",
    "{2}{B}: Until end of turn, Azula gets +1/+1 for each experience counter you have and gains menace."
  ]

def baboonSpirit : CardDef :=
  fromOracle [
    "Baboon Spirit",
    "{2}{U}",
    "Creature — Monkey Spirit",
    "2/4",
    "Whenever another nontoken Spirit you control enters, create a 1/1 colorless Spirit creature token with \"This token can't block or be blocked by non-Spirit creatures.\"",
    "{3}{U}: Exile another target creature you control. Return it to the battlefield under its owner's control at the beginning of the next end step."
  ]

def bastionOfRemembrance : CardDef :=
  fromOracle [
    "Bastion of Remembrance",
    "{2}{B}",
    "Enchantment",
    "When this enchantment enters, create a 1/1 white Human Soldier creature token.",
    "Whenever a creature you control dies, each opponent loses 1 life and you gain 1 life."
  ]

def beastmasterAscension : CardDef :=
  fromOracle [
    "Beastmaster Ascension",
    "{2}{G}",
    "Enchantment",
    "Whenever a creature you control attacks, you may put a quest counter on this enchantment.",
    "As long as this enchantment has seven or more quest counters on it, creatures you control get +5/+5."
  ]

def bisonWhistle : CardDef :=
  fromOracle [
    "Bison Whistle",
    "{1}{G}",
    "Artifact",
    "{1}, {T}: Look at the top card of your library. If it's a Bison card, you may put it onto the battlefield. If it's a creature card, you may reveal it and put it into your hand. Otherwise, you may put it into your graveyard."
  ]

def bloodchiefAscension : CardDef :=
  fromOracle [
    "Bloodchief Ascension",
    "{B}",
    "Enchantment",
    "At the beginning of each end step, if an opponent lost 2 or more life this turn, you may put a quest counter on this enchantment. (Damage causes loss of life.)",
    "Whenever a card is put into an opponent's graveyard from anywhere, if this enchantment has three or more quest counters on it, you may have that player lose 2 life. If you do, you gain 2 life."
  ]

def boltBend : CardDef :=
  fromOracle [
    "Bolt Bend",
    "{3}{R}",
    "Instant",
    "This spell costs {3} less to cast if you control a creature with power 4 or greater.",
    "Change the target of target spell or ability with a single target."
  ]

def boscoJustABear : CardDef :=
  fromOracle [
    "Bosco, Just a Bear",
    "{4}{G}",
    "Legendary Creature — Bear",
    "4/4",
    "When Bosco enters, create a Food token for each legendary creature you control. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "{2}{G}, Sacrifice a Food: Put two +1/+1 counters on Bosco. He gains trample until end of turn."
  ]

def bribery : CardDef :=
  fromOracle [
    "Bribery",
    "{3}{U}{U}",
    "Sorcery",
    "Search target opponent's library for a creature card and put that card onto the battlefield under your control. Then that player shuffles."
  ]

def broughtBack : CardDef :=
  fromOracle [
    "Brought Back",
    "{W}{W}",
    "Instant",
    "Choose up to two target permanent cards in your graveyard that were put there from the battlefield this turn. Return them to the battlefield tapped."
  ]

def bumiEclecticEarthbender : CardDef :=
  fromOracle [
    "Bumi, Eclectic Earthbender",
    "{3}{G}{G}",
    "Legendary Creature — Human Noble Ally",
    "4/4",
    "When Bumi enters, earthbend 1. (Target land you control becomes a 0/0 creature with haste that's still a land. Put a +1/+1 counter on it. When it dies or is exiled, return it to the battlefield tapped.)",
    "Whenever Bumi attacks, put two +1/+1 counters on each land creature you control."
  ]

def bumisFeastLecture : CardDef :=
  fromOracle [
    "Bumi's Feast Lecture",
    "{1}{G}",
    "Sorcery — Lesson",
    "Create a Food token. Then earthbend X, where X is twice the number of Foods you control. (A Food token is an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\" To earthbend X, target land you control becomes a 0/0 creature with haste that's still a land. Put X +1/+1 counters on it. When it dies or is exiled, return it to the battlefield tapped.)"
  ]

def capitalGuard : CardDef :=
  fromOracle [
    "Capital Guard",
    "{1}{R}",
    "Creature — Human Soldier",
    "2/2"
  ]

def chakraMeditation : CardDef :=
  fromOracle [
    "Chakra Meditation",
    "{2}{U}",
    "Enchantment",
    "When this enchantment enters, return up to one target instant or sorcery card from your graveyard to your hand.",
    "Whenever you cast an instant or sorcery spell, draw a card. Then discard a card unless there are three or more Lesson cards in your graveyard."
  ]

def chongAndLilyNomads : CardDef :=
  fromOracle [
    "Chong and Lily, Nomads",
    "{3}{R}",
    "Legendary Creature — Human Bard Ally",
    "3/3",
    "Whenever one or more Bards you control attack, choose one —",
    "• Put a lore counter on each of any number of target Sagas you control.",
    "• Creatures you control get +1/+0 until end of turn for each lore counter among Sagas you control."
  ]

def cityscapeLeveler : CardDef :=
  fromOracle [
    "Cityscape Leveler",
    "{8}",
    "Artifact Creature — Construct",
    "8/8",
    "Trample",
    "When you cast this spell and whenever this creature attacks, destroy up to one target nonland permanent. Its controller creates a tapped Powerstone token.",
    "Unearth {8}"
  ]

def cloneLegion : CardDef :=
  fromOracle [
    "Clone Legion",
    "{7}{U}{U}",
    "Sorcery",
    "For each creature target player controls, create a token that's a copy of that creature."
  ]

def cloudshift : CardDef :=
  fromOracle [
    "Cloudshift",
    "{W}",
    "Instant",
    "Exile target creature you control, then return that card to the battlefield under your control."
  ]

def coastalPiracy : CardDef :=
  fromOracle [
    "Coastal Piracy",
    "{2}{U}{U}",
    "Enchantment",
    "Whenever a creature you control deals combat damage to an opponent, you may draw a card."
  ]

def crackedEarthTechnique : CardDef :=
  fromOracle [
    "Cracked Earth Technique",
    "{4}{G}",
    "Sorcery — Lesson",
    "Earthbend 3, then earthbend 3. You gain 3 life. (To earthbend 3, target land you control becomes a 0/0 creature with haste that's still a land. Put three +1/+1 counters on it. When it dies or is exiled, return it to the battlefield tapped.)"
  ]

def creepingCrystalCoating : CardDef :=
  fromOracle [
    "Creeping Crystal Coating",
    "{2}{G}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "Enchanted creature gets +0/+3 and has \"Whenever this creature attacks, create a Food token.\" (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def cruelTutor : CardDef :=
  fromOracle [
    "Cruel Tutor",
    "{2}{B}",
    "Sorcery",
    "Search your library for a card, then shuffle and put that card on top. You lose 2 life."
  ]

def crystallineArmor : CardDef :=
  fromOracle [
    "Crystalline Armor",
    "{3}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 for each land you control and has trample."
  ]

def daiLiCensor : CardDef :=
  fromOracle [
    "Dai Li Censor",
    "{1}{B}",
    "Creature — Human Soldier Advisor",
    "2/1",
    "{1}, Sacrifice another creature: This creature gets +2/+2 until end of turn. Activate only once each turn."
  ]

def darkDeal : CardDef :=
  fromOracle [
    "Dark Deal",
    "{2}{B}",
    "Sorcery",
    "Each player discards all the cards in their hand, then draws that many cards minus one."
  ]

def darkDepths : CardDef :=
  fromOracle [
    "Dark Depths",
    "Legendary Snow Land",
    "Dark Depths enters with ten ice counters on it.",
    "{3}: Remove an ice counter from Dark Depths.",
    "When Dark Depths has no ice counters on it, sacrifice it. If you do, create Marit Lage, a legendary 20/20 black Avatar creature token with flying and indestructible."
  ]

def deadlyRollick : CardDef :=
  fromOracle [
    "Deadly Rollick",
    "{3}{B}",
    "Instant",
    "If you control a commander, you may cast this spell without paying its mana cost.",
    "Exile target creature."
  ]

def deerDog : CardDef :=
  fromOracle [
    "Deer-Dog",
    "{1}{R}",
    "Creature — Elk Dog",
    "1/3",
    "First strike (This creature deals combat damage before creatures without first strike.)"
  ]

def deflectingSwat : CardDef :=
  fromOracle [
    "Deflecting Swat",
    "{2}{R}",
    "Instant",
    "If you control a commander, you may cast this spell without paying its mana cost.",
    "You may choose new targets for target spell or ability."
  ]

def denyEntry : CardDef :=
  fromOracle [
    "Deny Entry",
    "{2}{U}",
    "Instant",
    "Counter target creature spell. Draw a card, then discard a card."
  ]

def descendantsPath : CardDef :=
  fromOracle [
    "Descendants' Path",
    "{2}{G}",
    "Enchantment",
    "At the beginning of your upkeep, reveal the top card of your library. If it's a creature card that shares a creature type with a creature you control, you may cast it without paying its mana cost. If you don't cast it, put it on the bottom of your library."
  ]

def desperatePlea : CardDef :=
  fromOracle [
    "Desperate Plea",
    "{1}{B}",
    "Sorcery — Lesson",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Choose one or both —",
    "• Return target creature card from your graveyard to the battlefield if its power is less than or equal to the sacrificed creature's power.",
    "• Destroy target creature."
  ]

def diaochanArtfulBeauty : CardDef :=
  fromOracle [
    "Diaochan, Artful Beauty",
    "{3}{R}",
    "Legendary Creature — Human Advisor",
    "1/1",
    "{T}: Destroy target creature of your choice, then destroy target creature of an opponent's choice. Activate only during your turn, before attackers are declared."
  ]

def diresight : CardDef :=
  fromOracle [
    "Diresight",
    "{2}{B}",
    "Sorcery",
    "Surveil 2, then draw two cards. You lose 2 life. (To surveil 2, look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def docksideExtortionist : CardDef :=
  fromOracle [
    "Dockside Extortionist",
    "{1}{R}",
    "Creature — Goblin Pirate",
    "1/2",
    "When this creature enters, create X Treasure tokens, where X is the number of artifacts and enchantments your opponents control. (Treasure tokens are artifacts with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def dragonMoose : CardDef :=
  fromOracle [
    "Dragon Moose",
    "{3}{R}",
    "Creature — Dragon Elk",
    "3/3",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)"
  ]

def dramaticReversal : CardDef :=
  fromOracle [
    "Dramatic Reversal",
    "{1}{U}",
    "Instant",
    "Untap all nonland permanents you control."
  ]

def drannithMagistrate : CardDef :=
  fromOracle [
    "Drannith Magistrate",
    "{1}{W}",
    "Creature — Human Wizard",
    "1/3",
    "Your opponents can't cast spells from anywhere other than their hands."
  ]

def dutifulKnowledgeSeeker : CardDef :=
  fromOracle [
    "Dutiful Knowledge Seeker",
    "{2}{U}",
    "Creature — Fox Spirit",
    "2/2",
    "Whenever one or more cards are put into a library from anywhere, put a +1/+1 counter on this creature.",
    "{3}: Put target card from a graveyard on the bottom of its owner's library."
  ]

def earthbendingStudent : CardDef :=
  fromOracle [
    "Earthbending Student",
    "{2}{G}",
    "Creature — Human Warrior Ally",
    "1/3",
    "When this creature enters, earthbend 2. (Target land you control becomes a 0/0 creature with haste that's still a land. Put two +1/+1 counters on it. When it dies or is exiled, return it to the battlefield tapped.)",
    "Land creatures you control have vigilance. (Attacking doesn't cause them to tap.)"
  ]

def earthshape : CardDef :=
  fromOracle [
    "Earthshape",
    "{2}{W}",
    "Instant",
    "Earthbend 3. Then each creature you control with power less than or equal to that land's power gains hexproof and indestructible until end of turn.",
    "You gain hexproof until end of turn."
  ]

def eelHounds : CardDef :=
  fromOracle [
    "Eel-Hounds",
    "{3}{G}",
    "Creature — Fish Dog",
    "4/2",
    "Trample (This creature can deal excess combat damage to the player it's attacking.)",
    "Whenever this creature attacks, another target creature you control gets +2/+2 and gains trample until end of turn."
  ]

def eladamrisCall : CardDef :=
  fromOracle [
    "Eladamri's Call",
    "{G}{W}",
    "Instant",
    "Search your library for a creature card, reveal that card, put it into your hand, then shuffle."
  ]

def elementalBond : CardDef :=
  fromOracle [
    "Elemental Bond",
    "{2}{G}",
    "Enchantment",
    "Whenever a creature you control with power 3 or greater enters, draw a card."
  ]

def elephantMandrill : CardDef :=
  fromOracle [
    "Elephant-Mandrill",
    "{2}{G}",
    "Creature — Elephant Monkey",
    "3/2",
    "Reach",
    "When this creature enters, each player creates a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "At the beginning of combat on your turn, this creature gets +1/+1 until end of turn for each artifact your opponents control."
  ]

def elephantRat : CardDef :=
  fromOracle [
    "Elephant-Rat",
    "{1}{B}",
    "Creature — Elephant Rat",
    "1/3",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def emptyCityRuse : CardDef :=
  fromOracle [
    "Empty City Ruse",
    "{W}",
    "Sorcery",
    "Target opponent skips all combat phases of their next turn."
  ]

def enlightenedTutor : CardDef :=
  fromOracle [
    "Enlightened Tutor",
    "{W}",
    "Instant",
    "Search your library for an artifact or enchantment card, reveal it, then shuffle and put that card on top."
  ]

def entomb : CardDef :=
  fromOracle [
    "Entomb",
    "{B}",
    "Instant",
    "Search your library for a card, put that card into your graveyard, then shuffle."
  ]

def explore : CardDef :=
  fromOracle [
    "Explore",
    "{1}{G}",
    "Sorcery",
    "You may play an additional land this turn.",
    "Draw a card."
  ]

def explosiveShot : CardDef :=
  fromOracle [
    "Explosive Shot",
    "{1}{R}",
    "Sorcery",
    "Explosive Shot deals 4 damage to target creature."
  ]

def fangRokusCompanion : CardDef :=
  fromOracle [
    "Fang, Roku's Companion",
    "{3}{R}{R}",
    "Legendary Creature — Dragon",
    "4/4",
    "Flying",
    "Whenever Fang attacks, another target legendary creature you control gets +X/+0 until end of turn, where X is Fang's power.",
    "When Fang dies, if he wasn't a Spirit, return this card to the battlefield under your control. He's a Spirit in addition to his other types."
  ]

def fervor : CardDef :=
  fromOracle [
    "Fervor",
    "{2}{R}",
    "Enchantment",
    "Creatures you control have haste. (They can attack and {T} as soon as they come under your control.)"
  ]

def fierceGuardianship : CardDef :=
  fromOracle [
    "Fierce Guardianship",
    "{2}{U}",
    "Instant",
    "If you control a commander, you may cast this spell without paying its mana cost.",
    "Counter target noncreature spell."
  ]

def fieryConfluence : CardDef :=
  fromOracle [
    "Fiery Confluence",
    "{2}{R}{R}",
    "Sorcery",
    "Choose three. You may choose the same mode more than once.",
    "• Fiery Confluence deals 1 damage to each creature.",
    "• Fiery Confluence deals 2 damage to each opponent.",
    "• Destroy target artifact."
  ]

def fireLordOzai : CardDef :=
  fromOracle [
    "Fire Lord Ozai",
    "{3}{B}",
    "Legendary Creature — Human Noble",
    "4/4",
    "Whenever Fire Lord Ozai attacks, you may sacrifice another creature. If you do, add an amount of {R} equal to the sacrificed creature's power. Until end of combat, you don't lose this mana as steps end.",
    "{6}: Exile the top card of each opponent's library. Until end of turn, you may play one of those cards without paying its mana cost."
  ]

def fireNationAmbushers : CardDef :=
  fromOracle [
    "Fire Nation Ambushers",
    "{2}{B}",
    "Creature — Human Soldier",
    "3/2",
    "Flash (You may cast this spell any time you could cast an instant.)"
  ]

def fireNationArchers : CardDef :=
  fromOracle [
    "Fire Nation Archers",
    "{3}{R}",
    "Creature — Human Archer",
    "3/4",
    "Reach (This creature can block creatures with flying.)",
    "{5}: This creature deals 2 damage to each opponent. Create a 2/2 red Soldier creature token."
  ]

def fireNationOccupation : CardDef :=
  fromOracle [
    "Fire Nation Occupation",
    "{2}{B}",
    "Enchantment",
    "When this enchantment enters, create a 2/2 red Soldier creature token with firebending 1. (Whenever it attacks, add {R}. This mana lasts until end of combat.)",
    "Whenever you cast a spell during an opponent's turn, create a 2/2 red Soldier creature token with firebending 1."
  ]

def fireNationSalvagers : CardDef :=
  fromOracle [
    "Fire Nation Salvagers",
    "{3}{B}{B}",
    "Creature — Human Soldier",
    "3/3",
    "Menace",
    "When this creature enters, put a +1/+1 counter on target creature or Vehicle you control.",
    "Whenever one or more creatures you control with counters on them deal combat damage to a player, put target creature or Vehicle card from that player's graveyard onto the battlefield under your control."
  ]

def fireNationsConquest : CardDef :=
  fromOracle [
    "Fire Nation's Conquest",
    "{2}{R}",
    "Enchantment",
    "Creatures you control get +1/+0."
  ]

def fireNationSentinels : CardDef :=
  fromOracle [
    "Fire Nation Sentinels",
    "{3}{B}{B}",
    "Creature — Human Soldier",
    "4/4",
    "Whenever a nontoken creature an opponent controls dies, put a +1/+1 counter on each creature you control."
  ]

def fireNationSoldier : CardDef :=
  fromOracle [
    "Fire Nation Soldier",
    "{2}{R}",
    "Creature — Human Soldier",
    "3/2",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)"
  ]

def fireNationTurret : CardDef :=
  fromOracle [
    "Fire Nation Turret",
    "{2}{R}",
    "Artifact",
    "At the beginning of combat on your turn, up to one target creature gets +2/+0 and gains firebending 2 until end of turn.",
    "{R}: Put a charge counter on this artifact.",
    "Remove fifty charge counters from this artifact: It deals 50 damage to any target."
  ]

def fistsOfFlame : CardDef :=
  fromOracle [
    "Fists of Flame",
    "{1}{R}",
    "Instant",
    "Draw a card. Until end of turn, target creature gains trample and gets +1/+0 for each card you've drawn this turn. (A creature with trample can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def flyingDolphinFish : CardDef :=
  fromOracle [
    "Flying Dolphin-Fish",
    "{1}{U}",
    "Creature — Whale Fish",
    "1/3",
    "Flying(This creature can't be blocked except by creatures with flying or reach.)"
  ]

def forceOfNegation : CardDef :=
  fromOracle [
    "Force of Negation",
    "{1}{U}{U}",
    "Instant",
    "If it's not your turn, you may exile a blue card from your hand rather than pay this spell's mana cost.",
    "Counter target noncreature spell. If that spell is countered this way, exile it instead of putting it into its owner's graveyard."
  ]

def foundingOfOmashu : CardDef :=
  fromOracle [
    "Founding of Omashu",
    "{2}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Create two 1/1 white Ally creature tokens.",
    "II — You may discard a card. If you do, draw a card.",
    "III — Creatures you control get +1/+0 until end of turn."
  ]

def franticConfrontation : CardDef :=
  fromOracle [
    "Frantic Confrontation",
    "{X}{R}",
    "Instant",
    "Target creature you control gets +X/+0 and gains first strike and trample until end of turn."
  ]

def freedomFighterRecruit : CardDef :=
  fromOracle [
    "Freedom Fighter Recruit",
    "{1}{R}",
    "Creature — Human Rebel Ally",
    "*/2",
    "Freedom Fighter Recruit's power is equal to the number of creatures you control."
  ]

def frogSquirrels : CardDef :=
  fromOracle [
    "Frog-Squirrels",
    "{1}{G}",
    "Creature — Frog Squirrel",
    "2/2",
    "Reach (This creature can block creatures with flying.)"
  ]

def giantFly : CardDef :=
  fromOracle [
    "Giant Fly",
    "{2}{B}",
    "Creature — Insect",
    "2/2",
    "Flying",
    "Whenever you sacrifice another permanent, this creature gets +1/+0 until end of turn."
  ]

def gilacorn : CardDef :=
  fromOracle [
    "Gilacorn",
    "{B}",
    "Creature — Lizard",
    "1/1",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)"
  ]

def heartbeatOfSpring : CardDef :=
  fromOracle [
    "Heartbeat of Spring",
    "{2}{G}",
    "Enchantment",
    "Whenever a player taps a land for mana, that player adds one mana of any type that land produced."
  ]

def heiBaiForestGuardian : CardDef :=
  fromOracle [
    "Hei Bai, Forest Guardian",
    "{3}{G}",
    "Legendary Creature — Bear Spirit",
    "4/4",
    "When Hei Bai enters, reveal cards from the top of your library until you reveal a Shrine card. You may put that card onto the battlefield. Then shuffle.",
    "{W}{U}{B}{R}{G}, {T}: For each legendary enchantment you control, create a 1/1 colorless Spirit creature token with \"This token can't block or be blocked by non-Spirit creatures.\""
  ]

def hippoCows : CardDef :=
  fromOracle [
    "Hippo-Cows",
    "{4}{G}",
    "Creature — Hippo Ox",
    "5/4",
    "Trample (This creature can deal excess combat damage to the player it's attacking.)"
  ]

def hogMonkeyRampage : CardDef :=
  fromOracle [
    "Hog-Monkey Rampage",
    "{1}{R/G}",
    "Instant",
    "Choose target creature you control and target creature an opponent controls. Put a +1/+1 counter on the creature you control if it has power 4 or greater. Then those creatures fight each other. (Each deals damage equal to its power to the other.)"
  ]

def hookSwords : CardDef :=
  fromOracle [
    "Hook Swords",
    "{2}{R/W}",
    "Artifact — Equipment",
    "When this Equipment enters, create a 1/1 white Ally creature token, then attach this Equipment to it.",
    "During your turn, equipped creature gets +1/+1 and has first strike.",
    "Equip {3}"
  ]

def humbleDefector : CardDef :=
  fromOracle [
    "Humble Defector",
    "{1}{R}",
    "Creature — Human Rogue",
    "2/1",
    "{T}: Draw two cards. Target opponent gains control of this creature. Activate only during your turn."
  ]

def inspiredInsurgent : CardDef :=
  fromOracle [
    "Inspired Insurgent",
    "{1}{W}",
    "Creature — Human Peasant Ally",
    "2/2",
    "{1}, Sacrifice this creature: Destroy target artifact or enchantment."
  ]

def inspiringCall : CardDef :=
  fromOracle [
    "Inspiring Call",
    "{2}{G}",
    "Instant",
    "Draw a card for each creature you control with a +1/+1 counter on it. Those creatures gain indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy them.)"
  ]

def insurrection : CardDef :=
  fromOracle [
    "Insurrection",
    "{5}{R}{R}{R}",
    "Sorcery",
    "Untap all creatures and gain control of them until end of turn. They gain haste until end of turn."
  ]

def intruderAlarm : CardDef :=
  fromOracle [
    "Intruder Alarm",
    "{2}{U}",
    "Enchantment",
    "Creatures don't untap during their controllers' untap steps.",
    "Whenever a creature enters, untap all creatures."
  ]

def irohDragonOfTheWest : CardDef :=
  fromOracle [
    "Iroh, Dragon of the West",
    "{2}{R}{R}",
    "Legendary Creature — Human Noble Ally",
    "4/4",
    "Haste",
    "Mentor (Whenever this creature attacks, put a +1/+1 counter on target attacking creature with lesser power.)",
    "At the beginning of combat on your turn, each creature you control with a counter on it gains firebending 2 until end of turn. (Whenever it attacks, add {R}{R}. This mana lasts until end of combat.)"
  ]

def irohFirebendingInstructor : CardDef :=
  fromOracle [
    "Iroh, Firebending Instructor",
    "{2}{R}",
    "Legendary Creature — Human Noble Ally",
    "2/2",
    "Whenever Iroh attacks, attacking creatures get +1/+1 until end of turn."
  ]

def jetRebelLeader : CardDef :=
  fromOracle [
    "Jet, Rebel Leader",
    "{3}{W}",
    "Legendary Creature — Human Rebel Ally",
    "3/4",
    "Whenever Jet attacks, look at the top five cards of your library. You may put a creature card with mana value 3 or less from among them onto the battlefield tapped and attacking. Put the rest on the bottom of your library in a random order."
  ]

def joinTheDance : CardDef :=
  fromOracle [
    "Join the Dance",
    "{G}{W}",
    "Sorcery",
    "Create two 1/1 white Human creature tokens.",
    "Flashback {3}{G}{W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def kataraHeroicHealer : CardDef :=
  fromOracle [
    "Katara, Heroic Healer",
    "{4}{W}",
    "Legendary Creature — Human Warrior Ally",
    "2/3",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "When Katara enters, put a +1/+1 counter on each other creature you control."
  ]

def kataraSeekingRevenge : CardDef :=
  fromOracle [
    "Katara, Seeking Revenge",
    "{3}{U/B}",
    "Legendary Creature — Human Warrior Ally",
    "3/3",
    "As an additional cost to cast this spell, you may waterbend {2}. (While paying a waterbend cost, you can tap your artifacts and creatures to help. Each one pays for {1}.)",
    "When Katara enters, draw a card, then discard a card unless her additional cost was paid.",
    "Katara gets +1/+1 for each Lesson card in your graveyard."
  ]

def katarasReversal : CardDef :=
  fromOracle [
    "Katara's Reversal",
    "{2}{U}{U}",
    "Instant",
    "Counter up to four target spells and/or abilities.",
    "Untap up to four target artifacts and/or creatures."
  ]

def kataraWaterbendingMaster : CardDef :=
  fromOracle [
    "Katara, Waterbending Master",
    "{1}{U}",
    "Legendary Creature — Human Warrior Ally",
    "1/3",
    "Whenever you cast a spell during an opponent's turn, you get an experience counter.",
    "Whenever Katara attacks, you may draw a card for each experience counter you have. If you do, discard a card."
  ]

def kindlyCustomer : CardDef :=
  fromOracle [
    "Kindly Customer",
    "{1}{W}",
    "Creature — Human Citizen",
    "1/1",
    "When this creature enters, draw a card."
  ]

def koalaSheep : CardDef :=
  fromOracle [
    "Koala-Sheep",
    "{2}{W}",
    "Creature — Bear Sheep",
    "3/2",
    "When this creature enters, you gain 3 life."
  ]

def komaCosmosSerpent : CardDef :=
  fromOracle [
    "Koma, Cosmos Serpent",
    "{3}{G}{G}{U}{U}",
    "Legendary Creature — Serpent",
    "6/6",
    "This spell can't be countered.",
    "At the beginning of each upkeep, create a 3/3 blue Serpent creature token named Koma's Coil.",
    "Sacrifice another Serpent: Choose one —",
    "• Tap target permanent. Its activated abilities can't be activated this turn.",
    "• Koma gains indestructible until end of turn."
  ]

def komodoRhino : CardDef :=
  fromOracle [
    "Komodo Rhino",
    "{3}{R}",
    "Creature — Lizard Rhino",
    "5/2",
    "Trample (This creature can deal excess combat damage to the player it's attacking.)"
  ]

def kyoshiWarriorExemplars : CardDef :=
  fromOracle [
    "Kyoshi Warrior Exemplars",
    "{3}{G}",
    "Creature — Human Warrior Ally",
    "4/3",
    "Whenever this creature attacks, if you control eight or more lands, creatures you control get +2/+2 until end of turn."
  ]

def kyoshiWarriorGuard : CardDef :=
  fromOracle [
    "Kyoshi Warrior Guard",
    "{1}{W}",
    "Creature — Human Warrior Ally",
    "2/3"
  ]

def lionVulture : CardDef :=
  fromOracle [
    "Lion Vulture",
    "{3}{B}",
    "Creature — Cat Bird",
    "2/2",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "At the beginning of your end step, if an opponent lost life this turn, put a +1/+1 counter on this creature and draw a card. (Damage causes loss of life.)"
  ]

def litaMechanicalEngineer : CardDef :=
  fromOracle [
    "Lita, Mechanical Engineer",
    "{2}{W}",
    "Legendary Artifact Creature — Artificer",
    "3/3",
    "Vigilance",
    "At the beginning of your end step, untap each other artifact creature you control.",
    "{3}{W}, {T}: Create a 5/5 colorless Vehicle artifact token named Zeppelin with flying and crew 3. (It has \"Tap any number of creatures you control with total power 3 or more: This token becomes an artifact creature until end of turn.\")"
  ]

def loAndLiRoyalAdvisors : CardDef :=
  fromOracle [
    "Lo and Li, Royal Advisors",
    "{2}{B}{B}",
    "Legendary Creature — Human Advisor",
    "3/3",
    "Whenever an opponent discards a card or mills one or more cards, put a +1/+1 counter on each Advisor you control.",
    "{2}{U/B}: Target player mills four cards. (They put the top four cards of their library into their graveyard.)"
  ]

def longshotRebelBowman : CardDef :=
  fromOracle [
    "Longshot, Rebel Bowman",
    "{3}{R}",
    "Legendary Creature — Human Rebel Ally",
    "3/3",
    "Reach (This creature can block creatures with flying.)",
    "Noncreature spells you cast cost {1} less to cast.",
    "Whenever you cast a noncreature spell, Longshot deals 2 damage to each opponent."
  ]

def lostInMemories : CardDef :=
  fromOracle [
    "Lost in Memories",
    "{1}{R}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature you control",
    "Enchanted creature gets +1/+1 and has \"Whenever this creature deals combat damage to a player, target instant or sorcery card in your graveyard gains flashback until end of turn. The flashback cost is equal to its mana cost.\" (You may cast that card from your graveyard for its flashback cost. Then exile it.)"
  ]

def lostInTheSpiritWorld : CardDef :=
  fromOracle [
    "Lost in the Spirit World",
    "{2}{U}",
    "Sorcery",
    "Return up to one target creature to its owner's hand. Create a 1/1 colorless Spirit creature token with \"This token can't block or be blocked by non-Spirit creatures.\""
  ]

def loyalFireSage : CardDef :=
  fromOracle [
    "Loyal Fire Sage",
    "{2}{R}",
    "Creature — Human Cleric Ally",
    "3/3",
    "Firebending 1 (Whenever this creature attacks, add {R}. This mana lasts until end of combat.)",
    "{5}: Create a 1/1 white Ally creature token."
  ]

def maiAndZuko : CardDef :=
  fromOracle [
    "Mai and Zuko",
    "{1}{U}{B}{R}",
    "Legendary Creature — Human Noble Ally",
    "3/5",
    "Firebending 3",
    "You may cast Ally spells and artifact spells as though they had flash."
  ]

def manyPartings : CardDef :=
  fromOracle [
    "Many Partings",
    "{G}",
    "Sorcery",
    "Search your library for a basic land card, reveal it, put it into your hand, then shuffle. Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def mastersGuidance : CardDef :=
  fromOracle [
    "Master's Guidance",
    "{2}{G}",
    "Enchantment",
    "Whenever you attack with two or more legendary creatures, put a +1/+1 counter on each of up to two target attacking creatures.",
    "At the beginning of your end step, if you control a creature with power 4 or greater, draw a card."
  ]

def matchTheOdds : CardDef :=
  fromOracle [
    "Match the Odds",
    "{2}{G}",
    "Sorcery — Lesson",
    "Create a 1/1 white Ally creature token. Put a +1/+1 counter on it for each creature your opponents control."
  ]

def mechanicalGlider : CardDef :=
  fromOracle [
    "Mechanical Glider",
    "{1}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature has flying. (It can't be blocked except by creatures with flying or reach.)",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def meteorite : CardDef :=
  fromOracle [
    "Meteorite",
    "{5}",
    "Artifact",
    "When this artifact enters, it deals 2 damage to any target.",
    "{T}: Add one mana of any color."
  ]

def mokuMeanderingDrummer : CardDef :=
  fromOracle [
    "Moku, Meandering Drummer",
    "{1}{R}",
    "Legendary Creature — Human Bard Ally",
    "2/2",
    "Whenever you cast a noncreature spell, you may pay {1}. If you do, Moku gets +2/+1 and creatures you control gain haste until end of turn."
  ]

def momoRambunctiousRascal : CardDef :=
  fromOracle [
    "Momo, Rambunctious Rascal",
    "{2}{W}",
    "Legendary Creature — Lemur Bat Ally",
    "1/1",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "When Momo enters, he deals 4 damage to target tapped creature an opponent controls."
  ]

def momosHeist : CardDef :=
  fromOracle [
    "Momo's Heist",
    "{2}{R}",
    "Sorcery",
    "Gain control of target artifact. Untap it. It gains haste. At the beginning of the next end step, sacrifice it."
  ]

def monkGyatso : CardDef :=
  fromOracle [
    "Monk Gyatso",
    "{3}{W}",
    "Legendary Creature — Human Monk",
    "3/3",
    "Whenever another creature you control becomes the target of a spell or ability, you may airbend that creature. (Exile it. While it's exiled, its owner may cast it for {2} rather than its mana cost.)"
  ]

def mysticalTutor : CardDef :=
  fromOracle [
    "Mystical Tutor",
    "{U}",
    "Instant",
    "Search your library for an instant or sorcery card, reveal it, then shuffle and put that card on top."
  ]

def mysticRemora : CardDef :=
  fromOracle [
    "Mystic Remora",
    "{U}",
    "Enchantment",
    "Cumulative upkeep {1} (At the beginning of your upkeep, put an age counter on this permanent, then sacrifice it unless you pay its upkeep cost for each age counter on it.)",
    "Whenever an opponent casts a noncreature spell, you may draw a card unless that player pays {4}."
  ]

def nightmaresAndDaydreams : CardDef :=
  fromOracle [
    "Nightmares and Daydreams",
    "{2}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I, II, III — Until your next turn, whenever you cast an instant or sorcery spell, target player mills cards equal to that spell's mana value.",
    "IV — Draw a card. If a graveyard has twenty or more cards in it, draw three cards instead."
  ]

def noxiousGearhulk : CardDef :=
  fromOracle [
    "Noxious Gearhulk",
    "{4}{B}{B}",
    "Artifact Creature — Construct",
    "5/4",
    "Menace",
    "When this creature enters, you may destroy another target creature. If a creature is destroyed this way, you gain life equal to its toughness."
  ]

def nylaShirshuSleuth : CardDef :=
  fromOracle [
    "Nyla, Shirshu Sleuth",
    "{4}{B}",
    "Legendary Creature — Mole Beast",
    "4/5",
    "When Nyla enters, exile up to one target creature card from your graveyard. If you do, you lose X life and create X Clue tokens, where X is that card's mana value. (A Clue token is an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "At the beginning of your end step, if you control no Clues, return target card exiled with Nyla to its owner's hand."
  ]

def obscuringHaze : CardDef :=
  fromOracle [
    "Obscuring Haze",
    "{2}{G}",
    "Instant",
    "If you control a commander, you may cast this spell without paying its mana cost.",
    "Prevent all damage that would be dealt this turn by creatures your opponents control."
  ]

def overwhelmingVictory : CardDef :=
  fromOracle [
    "Overwhelming Victory",
    "{4}{R}",
    "Instant — Lesson",
    "Overwhelming Victory deals 5 damage to target creature. Each creature you control gains trample and gets +X/+0 until end of turn, where X is the amount of excess damage dealt this way."
  ]

def pipsqueakRebelStrongarm : CardDef :=
  fromOracle [
    "Pipsqueak, Rebel Strongarm",
    "{2}{W}",
    "Legendary Creature — Human Rebel Ally",
    "4/4",
    "Pipsqueak can't attack alone unless he has a +1/+1 counter on him."
  ]

def princessYue : CardDef :=
  fromOracle [
    "Princess Yue",
    "{2}{U}",
    "Legendary Creature — Human Noble Ally",
    "3/2",
    "When Princess Yue dies, if she was a nonland creature, return this card to the battlefield tapped under your control. She's a land named Moon. She gains \"{T}: Add {C}.\" (She's still legendary.)",
    "{T}: Scry 2."
  ]

def prosperity : CardDef :=
  fromOracle [
    "Prosperity",
    "{X}{U}",
    "Sorcery",
    "Each player draws X cards."
  ]

def purplePentapus : CardDef :=
  fromOracle [
    "Purple Pentapus",
    "{B}",
    "Creature — Octopus Starfish",
    "1/1",
    "When this creature enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)",
    "{2}{B}, Tap an untapped creature you control: Return this card from your graveyard to the battlefield tapped."
  ]

def recklessBlaze : CardDef :=
  fromOracle [
    "Reckless Blaze",
    "{3}{R}{R}",
    "Sorcery — Lesson",
    "Reckless Blaze deals 5 damage to each creature. Whenever a creature you control dealt damage this way dies this turn, add {R}."
  ]

def releaseToMemory : CardDef :=
  fromOracle [
    "Release to Memory",
    "{3}{W}",
    "Instant",
    "Exile target opponent's graveyard. For each creature card exiled this way, create a 1/1 colorless Spirit creature token."
  ]

def rendingVolley : CardDef :=
  fromOracle [
    "Rending Volley",
    "{R}",
    "Instant",
    "This spell can't be countered.",
    "Rending Volley deals 4 damage to target white or blue creature."
  ]

def rhysTheRedeemed : CardDef :=
  fromOracle [
    "Rhys the Redeemed",
    "{G/W}",
    "Legendary Creature — Elf Warrior",
    "1/1",
    "{2}{G/W}, {T}: Create a 1/1 green and white Elf Warrior creature token.",
    "{4}{G/W}{G/W}, {T}: For each creature token you control, create a token that's a copy of that creature."
  ]

def ritesOfFlourishing : CardDef :=
  fromOracle [
    "Rites of Flourishing",
    "{2}{G}",
    "Enchantment",
    "At the beginning of each player's draw step, that player draws an additional card.",
    "Each player may play an additional land on each of their turns."
  ]

def rokusMastery : CardDef :=
  fromOracle [
    "Roku's Mastery",
    "{X}{R}{R}",
    "Instant",
    "Roku's Mastery deals X damage to target creature. If X is 4 or more, scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def ruthlessWaterbender : CardDef :=
  fromOracle [
    "Ruthless Waterbender",
    "{1}{B}",
    "Creature — Human Soldier Ally",
    "1/3",
    "Waterbend {2}: This creature gets +1/+1 until end of turn. Activate only during your turn. (While paying a waterbend cost, you can tap your artifacts and creatures to help. Each one pays for {1}.)"
  ]

def sakashimaOfAThousandFaces : CardDef :=
  fromOracle [
    "Sakashima of a Thousand Faces",
    "{3}{U}",
    "Legendary Creature — Human Rogue",
    "3/1",
    "You may have Sakashima enter as a copy of another creature you control, except it has Sakashima's other abilities.",
    "The \"legend rule\" doesn't apply to permanents you control.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def scarringMemories : CardDef :=
  fromOracle [
    "Scarring Memories",
    "{3}{B}",
    "Sorcery — Lesson",
    "You may cast this spell as though it had flash if you control an attacking legendary creature.",
    "Target opponent sacrifices a creature of their choice, discards a card, and loses 3 life."
  ]

def scoutsWarning : CardDef :=
  fromOracle [
    "Scout's Warning",
    "{W}",
    "Instant",
    "The next creature card you play this turn can be played as though it had flash.",
    "Draw a card."
  ]

def searingBlood : CardDef :=
  fromOracle [
    "Searing Blood",
    "{R}{R}",
    "Instant",
    "Searing Blood deals 2 damage to target creature. When that creature dies this turn, Searing Blood deals 3 damage to the creature's controller."
  ]

def seismicTutelage : CardDef :=
  fromOracle [
    "Seismic Tutelage",
    "{3}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, put a +1/+1 counter on enchanted creature.",
    "Whenever enchanted creature attacks, double the number of +1/+1 counters on it."
  ]

def shatteringSpree : CardDef :=
  fromOracle [
    "Shattering Spree",
    "{R}",
    "Sorcery",
    "Replicate {R} (When you cast this spell, copy it for each time you paid its replicate cost. You may choose new targets for the copies.)",
    "Destroy target artifact."
  ]

def sleddingOtterPenguin : CardDef :=
  fromOracle [
    "Sledding Otter-Penguin",
    "{2}{W}",
    "Creature — Otter Bird",
    "2/3",
    "{3}: Put a +1/+1 counter on this creature."
  ]

def smellerbeeRebelFighter : CardDef :=
  fromOracle [
    "Smellerbee, Rebel Fighter",
    "{3}{R}",
    "Legendary Creature — Human Rebel Ally",
    "3/3",
    "First strike",
    "Other creatures you control have haste.",
    "Whenever Smellerbee attacks, you may discard your hand. If you do, draw cards equal to the number of attacking creatures."
  ]

def sokkaAndSuki : CardDef :=
  fromOracle [
    "Sokka and Suki",
    "{U}{R}{W}",
    "Legendary Creature — Human Warrior Ally",
    "3/3",
    "Whenever Sokka and Suki or another Ally you control enters, attach up to one target Equipment you control to that creature.",
    "Whenever an Equipment you control enters, create a 1/1 white Ally creature token."
  ]

def sokkasCharge : CardDef :=
  fromOracle [
    "Sokka's Charge",
    "{3}{W}",
    "Enchantment",
    "During your turn, Allies you control have double strike and lifelink."
  ]

def sokkasSwordTraining : CardDef :=
  fromOracle [
    "Sokka's Sword Training",
    "{1}{W}",
    "Instant — Lesson",
    "Target creature gets +2/+2 until end of turn.",
    "Create a Clue token. (It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def sokkaSwordmaster : CardDef :=
  fromOracle [
    "Sokka, Swordmaster",
    "{2}{W}",
    "Legendary Creature — Human Warrior Ally",
    "3/3",
    "Vigilance",
    "Equipment spells you cast cost {1} less to cast for each Ally you control.",
    "At the beginning of combat on your turn, attach up to one target Equipment you control to Sokka."
  ]

def sokkaWolfCovesProtector : CardDef :=
  fromOracle [
    "Sokka, Wolf Cove's Protector",
    "{2}{W}",
    "Legendary Creature — Human Warrior Ally",
    "3/3",
    "Vigilance (Attacking doesn't cause this creature to tap.)"
  ]

def solidGround : CardDef :=
  fromOracle [
    "Solid Ground",
    "{3}{G}",
    "Enchantment",
    "When this enchantment enters, earthbend 3. (Target land you control becomes a 0/0 creature with haste that's still a land. Put three +1/+1 counters on it. When it dies or is exiled, return it to the battlefield tapped.)",
    "If one or more +1/+1 counters would be put on a permanent you control, that many plus one +1/+1 counters are put on it instead."
  ]

def standstill : CardDef :=
  fromOracle [
    "Standstill",
    "{1}{U}",
    "Enchantment",
    "When a player casts a spell, sacrifice this enchantment. If you do, each of that player's opponents draws three cards."
  ]

def standUnited : CardDef :=
  fromOracle [
    "Stand United",
    "{1}{G/W}",
    "Instant",
    "Target creature gets +2/+2 until end of turn. If it's an Ally, scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def stormOfMemories : CardDef :=
  fromOracle [
    "Storm of Memories",
    "{2}{R}{R}{R}",
    "Sorcery",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn.)",
    "Exile an instant or sorcery card with mana value 3 or less from your graveyard at random. You may cast it without paying its mana cost. If that spell would be put into a graveyard, exile it instead."
  ]

def sukiKyoshiCaptain : CardDef :=
  fromOracle [
    "Suki, Kyoshi Captain",
    "{2}{W}",
    "Legendary Creature — Human Warrior Ally",
    "3/3",
    "Other Warriors you control get +1/+1.",
    "{3}{W}: Attacking Warriors you control gain double strike until end of turn."
  ]

def sunbakedCanyon : CardDef :=
  fromOracle [
    "Sunbaked Canyon",
    "Land",
    "{T}, Pay 1 life: Add {R} or {W}.",
    "{1}, {T}, Sacrifice this land: Draw a card."
  ]

def sundialOfTheInfinite : CardDef :=
  fromOracle [
    "Sundial of the Infinite",
    "{2}",
    "Artifact",
    "{1}, {T}: End the turn. Activate only during your turn. (Exile all spells and abilities from the stack. Discard down to your maximum hand size. Damage wears off, and \"this turn\" and \"until end of turn\" effects end.)"
  ]

def suspiciousBookcase : CardDef :=
  fromOracle [
    "Suspicious Bookcase",
    "{2}",
    "Artifact Creature — Wall",
    "0/4",
    "Defender",
    "{3}, {T}: Target creature can't be blocked this turn."
  ]

def swampbenders : CardDef :=
  fromOracle [
    "Swampbenders",
    "{4}{G}{G}",
    "Creature — Human Druid Ally",
    "*/*",
    "Swampbenders's power and toughness are each equal to the number of Swamps on the battlefield.",
    "Lands you control are Swamps in addition to their other types."
  ]

def taleOfKataraAndToph : CardDef :=
  fromOracle [
    "Tale of Katara and Toph",
    "{2}{G}",
    "Enchantment",
    "Creatures you control have \"Whenever this creature becomes tapped for the first time during each of your turns, put a +1/+1 counter on it.\""
  ]

def taleOfMomo : CardDef :=
  fromOracle [
    "Tale of Momo",
    "{2}{W}",
    "Sorcery",
    "This spell costs {2} less to cast if a creature left the battlefield under your control this turn.",
    "Search your library and/or graveyard for an Ally creature card, reveal it, and put it into your hand. If you search your library this way, shuffle."
  ]

def tarnishedCitadel : CardDef :=
  fromOracle [
    "Tarnished Citadel",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. This land deals 3 damage to you."
  ]

def tauntingChallenge : CardDef :=
  fromOracle [
    "Taunting Challenge",
    "{1}{G}{G}",
    "Sorcery",
    "All creatures able to block target creature this turn do so."
  ]

def tectonicSplit : CardDef :=
  fromOracle [
    "Tectonic Split",
    "{4}{G}{G}",
    "Enchantment",
    "As an additional cost to cast this spell, sacrifice half the lands you control, rounded up.",
    "Hexproof",
    "Lands you control have \"{T}: Add three mana of any one color.\""
  ]

def thatsRoughBuddy : CardDef :=
  fromOracle [
    "That's Rough Buddy",
    "{1}{W}",
    "Instant — Lesson",
    "Put a +1/+1 counter on target creature. Put two +1/+1 counters on that creature instead if a creature left the battlefield under your control this turn.",
    "Draw a card."
  ]

def theArtOfTea : CardDef :=
  fromOracle [
    "The Art of Tea",
    "{1}{G}",
    "Instant — Lesson",
    "Put a +1/+1 counter on up to one target creature you control. Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def theBlueSpirit : CardDef :=
  fromOracle [
    "The Blue Spirit",
    "{3}{U}",
    "Legendary Creature — Human Rogue Ally",
    "2/4",
    "You may cast the first creature spell you cast each turn as though it had flash.",
    "Whenever a nontoken creature you control enters during combat, draw a card."
  ]

def theCabbageMerchant : CardDef :=
  fromOracle [
    "The Cabbage Merchant",
    "{2}{G}",
    "Legendary Creature — Human Citizen",
    "2/2",
    "Whenever an opponent casts a noncreature spell, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Whenever a creature deals combat damage to you, sacrifice a Food token.",
    "Tap two untapped Foods you control: Add one mana of any color."
  ]

def theDukeRebelSentry : CardDef :=
  fromOracle [
    "The Duke, Rebel Sentry",
    "{W}",
    "Legendary Creature — Human Rebel Ally",
    "0/1",
    "The Duke enters with a +1/+1 counter on him.",
    "{T}, Remove a counter from The Duke: Put a +1/+1 counter on another target creature you control. It gains hexproof until end of turn. (It can't be the target of spells or abilities your opponents control.)"
  ]

def theGreatHenge : CardDef :=
  fromOracle [
    "The Great Henge",
    "{7}{G}{G}",
    "Legendary Artifact",
    "This spell costs {X} less to cast, where X is the greatest power among creatures you control.",
    "{T}: Add {G}{G}. You gain 2 life.",
    "Whenever a nontoken creature you control enters, put a +1/+1 counter on it and draw a card."
  ]

def theTerrorOfSerpentsPass : CardDef :=
  fromOracle [
    "The Terror of Serpent's Pass",
    "{5}{U}{U}",
    "Legendary Creature — Serpent",
    "8/8",
    "Hexproof (This creature can't be the target of spells or abilities your opponents control.)"
  ]

def threeDreams : CardDef :=
  fromOracle [
    "Three Dreams",
    "{4}{W}",
    "Sorcery",
    "Search your library for up to three Aura cards with different names, reveal them, put them into your hand, then shuffle."
  ]

def tophEarthbendingMaster : CardDef :=
  fromOracle [
    "Toph, Earthbending Master",
    "{3}{G}",
    "Legendary Creature — Human Warrior Ally",
    "2/4",
    "Landfall — Whenever a land you control enters, you get an experience counter.",
    "Whenever you attack, earthbend X, where X is the number of experience counters you have. (Target land you control becomes a 0/0 creature with haste that's still a land. Put X +1/+1 counters on it. When it dies or is exiled, return it to the battlefield tapped.)"
  ]

def tophGreatestEarthbender : CardDef :=
  fromOracle [
    "Toph, Greatest Earthbender",
    "{2}{R}{G}",
    "Legendary Creature — Human Warrior Ally",
    "3/3",
    "When Toph enters, earthbend X, where X is the amount of mana spent to cast her.",
    "Land creatures you control have double strike."
  ]

def toucanPuffin : CardDef :=
  fromOracle [
    "Toucan-Puffin",
    "{2}{W}",
    "Creature — Bird",
    "2/2",
    "Flying",
    "When this creature enters, target creature you control gets +2/+0 until end of turn."
  ]

def trainingGrounds : CardDef :=
  fromOracle [
    "Training Grounds",
    "{U}",
    "Enchantment",
    "Activated abilities of creatures you control cost {2} less to activate. This effect can't reduce the mana in that cost to less than one mana."
  ]

def treetopVillage : CardDef :=
  fromOracle [
    "Treetop Village",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G}.",
    "{1}{G}: This land becomes a 3/3 green Ape creature with trample until end of turn. It's still a land. (It can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def tuiAndLaMoonAndOcean : CardDef :=
  fromOracle [
    "Tui and La, Moon and Ocean",
    "{3}{U}",
    "Legendary Creature — Fish Spirit",
    "3/3",
    "Whenever Tui and La become tapped, draw a card.",
    "Whenever Tui and La become untapped, put a +1/+1 counter on them."
  ]

def tundraWall : CardDef :=
  fromOracle [
    "Tundra Wall",
    "{1}{W}",
    "Creature — Wall",
    "0/4",
    "Defender (This creature can't attack.)"
  ]

def turtleSeals : CardDef :=
  fromOracle [
    "Turtle-Seals",
    "{3}{U}",
    "Creature — Turtle Seal",
    "2/4",
    "Vigilance (Attacking doesn't cause this creature to tap.)"
  ]

def unagisSpray : CardDef :=
  fromOracle [
    "Unagi's Spray",
    "{U}",
    "Instant",
    "Target creature gets -4/-0 until end of turn. If you control a Fish, Octopus, Otter, Seal, Serpent, or Whale, draw a card."
  ]

def unclesMusings : CardDef :=
  fromOracle [
    "Uncle's Musings",
    "{2}{G}{G}",
    "Sorcery",
    "Converge — Return up to X permanent cards from your graveyard to your hand, where X is the number of colors of mana spent to cast this spell.",
    "Exile Uncle's Musings."
  ]

def valakutTheMoltenPinnacle : CardDef :=
  fromOracle [
    "Valakut, the Molten Pinnacle",
    "Land",
    "This land enters tapped.",
    "Whenever a Mountain you control enters, if you control at least five other Mountains, you may have this land deal 3 damage to any target.",
    "{T}: Add {R}."
  ]

def visionsOfBeyond : CardDef :=
  fromOracle [
    "Visions of Beyond",
    "{U}",
    "Instant",
    "Draw a card. If a graveyard has twenty or more cards in it, draw three cards instead."
  ]

def wanShiTongAllKnowing : CardDef :=
  fromOracle [
    "Wan Shi Tong, All-Knowing",
    "{3}{U}{U}",
    "Legendary Creature — Bird Spirit",
    "4/4",
    "Flying",
    "When Wan Shi Tong enters, target nonland permanent's owner puts it into their library second from the top or on the bottom.",
    "Whenever one or more cards are put into a library from anywhere, create two 1/1 colorless Spirit creature tokens with \"This token can't block or be blocked by non-Spirit creatures.\""
  ]

def warshipScout : CardDef :=
  fromOracle [
    "Warship Scout",
    "{R}",
    "Creature — Human Scout",
    "2/1"
  ]

def warstormSurge : CardDef :=
  fromOracle [
    "Warstorm Surge",
    "{5}{R}",
    "Enchantment",
    "Whenever a creature you control enters, it deals damage equal to its power to any target."
  ]

def waterbendersRestoration : CardDef :=
  fromOracle [
    "Waterbender's Restoration",
    "{U}{U}",
    "Instant — Lesson",
    "As an additional cost to cast this spell, waterbend {X}. (While paying a waterbend cost, you can tap your artifacts and creatures to help. Each one pays for {1}.)",
    "Exile X target creatures you control. Return those cards to the battlefield under their owner's control at the beginning of the next end step."
  ]

def waterWhip : CardDef :=
  fromOracle [
    "Water Whip",
    "{U}{U}",
    "Sorcery — Lesson",
    "As an additional cost to cast this spell, waterbend {5}. (While paying a waterbend cost, you can tap your artifacts and creatures to help. Each one pays for {1}.)",
    "Return up to two target creatures to their owners' hands. Draw two cards."
  ]

def whirlwindTechnique : CardDef :=
  fromOracle [
    "Whirlwind Technique",
    "{4}{U}{U}",
    "Instant — Lesson",
    "Target player draws two cards, then discards a card.",
    "Airbend up to two target creatures. (To airbend a creature, exile it. While it's exiled, its owner may cast it for {2} rather than its mana cost.)"
  ]

def wolfCoveVillager : CardDef :=
  fromOracle [
    "Wolf Cove Villager",
    "{W}",
    "Creature — Human Peasant",
    "2/2",
    "This creature enters tapped."
  ]

def worldlyTutor : CardDef :=
  fromOracle [
    "Worldly Tutor",
    "{G}",
    "Instant",
    "Search your library for a creature card, reveal it, then shuffle and put the card on top."
  ]

def zhaoTheSeethingFlame : CardDef :=
  fromOracle [
    "Zhao, the Seething Flame",
    "{4}{R}",
    "Legendary Creature — Human Soldier",
    "5/5",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def zukoAvatarHunter : CardDef :=
  fromOracle [
    "Zuko, Avatar Hunter",
    "{3}{R}{R}",
    "Legendary Creature — Human Noble",
    "4/5",
    "Reach (This creature can block creatures with flying.)",
    "Whenever you cast a red spell, create a 2/2 red Soldier creature token."
  ]

def zukoFirebendingMaster : CardDef :=
  fromOracle [
    "Zuko, Firebending Master",
    "{1}{R}",
    "Legendary Creature — Human Noble Ally",
    "2/2",
    "First strike",
    "Firebending X, where X is the number of experience counters you have. (Whenever this creature attacks, add X {R}. This mana lasts until end of combat.)",
    "Whenever you cast a spell during combat, you get an experience counter."
  ]

def zukoSeekingHonor : CardDef :=
  fromOracle [
    "Zuko, Seeking Honor",
    "{2}{B/R}",
    "Legendary Creature — Human Noble",
    "2/2",
    "Firebending 1 (Whenever this creature attacks, add {R}. This mana lasts until end of combat.)",
    "Whenever you cast a noncreature spell, Zuko gains first strike until end of turn.",
    "Whenever Zuko deals combat damage to a player, put a +1/+1 counter on him."
  ]

def zukosOffense : CardDef :=
  fromOracle [
    "Zuko's Offense",
    "{R}",
    "Sorcery",
    "Zuko's Offense deals 2 damage to any target."
  ]

/-- Every unique card in *Magic: The Gathering | Avatar: The Last Airbender* Extra (TLE). -/
@[irreducible, noinline] def avatarTheLastAirbenderExtraCards : Array CardDef := #[
  aangAirbendingMaster, aangAirNomad, aangALotToLearn, aangAndKatara, aangsDefense,
  aardvarkSloth, acrobaticLeap, agentOfTreachery, airNomadStudent, alliedTeamwork,
  animalAttendant, appaAangsCompanion, appaTheVigilant, arcaneSignet, avatarKyoshiEarthbender,
  avatarRokuFirebender, azulaRuthlessFirebender, baboonSpirit, bastionOfRemembrance, beastmasterAscension,
  bisonWhistle, blackSunsZenith, blasphemousAct, bloodchiefAscension, boltBend,
  boscoJustABear, brainstorm, bribery, broughtBack, bumiEclecticEarthbender,
  bumisFeastLecture, capitalGuard, captainSisay, catharticReunion, chakraMeditation,
  chongAndLilyNomads, cityscapeLeveler, clone, cloneLegion, cloudshift,
  coastalPiracy, consider, crackedEarthTechnique, creepingCrystalCoating, cruelTutor,
  crystallineArmor, daiLiCensor, darkDeal, darkDepths, deadlyRollick,
  deerDog, deflectingSwat, denyEntry, descendantsPath, desperatePlea,
  diaochanArtfulBeauty, diresight, docksideExtortionist, dragonMoose, dramaticReversal,
  drannithMagistrate, duelistsHeritage, dutifulKnowledgeSeeker, earthbendingStudent, earthshape,
  eelHounds, eladamrisCall, elementalBond, elephantMandrill, elephantRat,
  emptyCityRuse, enlightenedTutor, entomb, explore, explosiveShot,
  fabledPassage, fangRokusCompanion, feedTheSwarm, fervor, feveredVisions,
  fierceGuardianship, fieryConfluence, fireLordOzai, fireNationAmbushers, fireNationArchers,
  fireNationOccupation, fireNationSalvagers, fireNationsConquest, fireNationSentinels, fireNationSoldier,
  fireNationTurret, fistsOfFlame, flawlessManeuver, flyingDolphinFish, forceOfNegation,
  foundingOfOmashu, franticConfrontation, franticSearch, freedomFighterRecruit, frogSquirrels,
  gamble, giantFly, gilacorn, heartbeatOfSpring, heiBaiForestGuardian,
  heroicIntervention, hippoCows, hogMonkeyRampage, hookSwords, humbleDefector,
  imprisonedInTheMoon, inspiredInsurgent, inspiringCall, insurrection, intruderAlarm,
  irohDragonOfTheWest, irohFirebendingInstructor, jetRebelLeader, joinTheDance, kataraHeroicHealer,
  kataraSeekingRevenge, katarasReversal, kataraWaterbendingMaster, kindlyCustomer, koalaSheep,
  komaCosmosSerpent, komodoRhino, kyoshiWarriorExemplars, kyoshiWarriorGuard, lightningBolt,
  lionVulture, litaMechanicalEngineer, loAndLiRoyalAdvisors, longshotRebelBowman, lostInMemories,
  lostInTheSpiritWorld, loyalFireSage, maiAndZuko, manyPartings, mastersGuidance,
  matchTheOdds, mechanicalGlider, meteorite, mirrorwingDragon, mokuMeanderingDrummer,
  momoRambunctiousRascal, momosHeist, monkGyatso, mysticalTutor, mysticRemora,
  nightmaresAndDaydreams, noxiousGearhulk, nylaShirshuSleuth, obscuringHaze, overwhelmingVictory,
  pipsqueakRebelStrongarm, princessYue, prosperity, purplePentapus, recklessBlaze,
  releaseToMemory, rendingVolley, returnOfTheWildspeaker, rhysTheRedeemed, ritesOfFlourishing,
  rokusMastery, runAmok, ruthlessWaterbender, sakashimaOfAThousandFaces, scarringMemories,
  scoutsWarning, searingBlood, seismicTutelage, shatteringSpree, sleddingOtterPenguin,
  smellerbeeRebelFighter, sokkaAndSuki, sokkasCharge, sokkasSwordTraining, sokkaSwordmaster,
  sokkaWolfCovesProtector, solidGround, solRing, standstill, standUnited,
  stormOfMemories, sukiKyoshiCaptain, sunbakedCanyon, sundialOfTheInfinite, suspiciousBookcase,
  swampbenders, swiftfootBoots, taleOfKataraAndToph, taleOfMomo, tarnishedCitadel,
  tauntingChallenge, tectonicSplit, teferisProtection, thatsRoughBuddy, theArtOfTea,
  theBlueSpirit, theCabbageMerchant, theDukeRebelSentry, theGreatHenge, theTerrorOfSerpentsPass,
  threeDreams, thrivingBluff, thrivingGrove, thrivingHeath, thrivingIsle,
  thrivingMoor, tophEarthbendingMaster, tophGreatestEarthbender, toucanPuffin, trainingGrounds,
  treetopVillage, tuiAndLaMoonAndOcean, tundraWall, turtleSeals, unagisSpray,
  unclesMusings, valakutTheMoltenPinnacle, valorousStance, visionsOfBeyond, volcanicTorrent,
  wanShiTongAllKnowing, warshipScout, warstormSurge, waterbendersRestoration, waterWhip,
  whirlwindTechnique, wolfCoveVillager, worldlyTutor, zhaoTheSeethingFlame, zukoAvatarHunter,
  zukoFirebendingMaster, zukoSeekingHonor, zukosOffense
]

end Mtg.Engine.Catalog
