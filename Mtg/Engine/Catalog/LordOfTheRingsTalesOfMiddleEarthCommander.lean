import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.LostCavernsOfIxalan
import Mtg.Engine.Catalog.LostCavernsOfIxalanCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionBreakingNews
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.TheZetaSet

/-!
# The Lord of the Rings: Tales of Middle-earth Commander catalog

Oracle characteristics for every unique playable card in *The Lord of the Rings:
Tales of Middle-earth Commander* (LTC). Each new card is defined by its official
Gatherer Oracle text, and every rules line is modeled: no card keeps a line as
printed text. Reprints already defined in earlier catalog modules are reused
directly.

Source: Gatherer set `LTC` (https://gatherer.wizards.com/sets/LTC; 501 English
entries deduplicating to 341 unique playable Oracle cards: 150 new cards, plus
191 reprints). When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def abyssalPersecutor : CardDef :=
  fromOracle [
    "Abyssal Persecutor",
    "{2}{B}{B}",
    "Creature — Demon",
    "6/6",
    "Flying, trample",
    "You can't win the game and your opponents can't lose the game."
  ]

def aragornHornburgHero : CardDef :=
  fromOracle [
    "Aragorn, Hornburg Hero",
    "{1}{R}{G}{W}",
    "Legendary Creature — Human Soldier",
    "4/4",
    "Attacking creatures you control have first strike and renown 1. (When a creature with renown 1 deals combat damage to a player, if it isn't renowned, put a +1/+1 counter on it and it becomes renowned.)",
    "Whenever a renowned creature you control deals combat damage to a player, double the number of +1/+1 counters on it."
  ]

def aragornKingOfGondor : CardDef :=
  fromOracle [
    "Aragorn, King of Gondor",
    "{1}{U}{R}{W}",
    "Legendary Creature — Human Noble",
    "4/4",
    "Vigilance, lifelink",
    "When Aragorn enters, you become the monarch.",
    "Whenever Aragorn attacks, up to one target creature can't block this turn. If you're the monarch, creatures can't block this turn."
  ]

def arborElf : CardDef :=
  fromOracle [
    "Arbor Elf",
    "{G}",
    "Creature — Elf Druid",
    "1/1",
    "{T}: Untap target Forest."
  ]

def arborealAlliance : CardDef :=
  fromOracle [
    "Arboreal Alliance",
    "{X}{G}{G}",
    "Enchantment",
    "When this enchantment enters, create an X/X green Treefolk creature token.",
    "Whenever you attack with one or more Elves, populate. (Create a token that's a copy of a creature token you control.)"
  ]

def archivistOfGondor : CardDef :=
  fromOracle [
    "Archivist of Gondor",
    "{2}{U}",
    "Creature — Human Advisor",
    "2/3",
    "When your commander deals combat damage to a player, if there is no monarch, you become the monarch.",
    "At the beginning of the monarch's end step, that player draws a card."
  ]

def asceticism : CardDef :=
  fromOracle [
    "Asceticism",
    "{3}{G}{G}",
    "Enchantment",
    "Creatures you control have hexproof.",
    "{1}{G}: Regenerate target creature. (The next time it would be destroyed this turn, instead tap it, remove it from combat, and heal all damage on it.)"
  ]

def assembleTheEntmoot : CardDef :=
  fromOracle [
    "Assemble the Entmoot",
    "{3}{G}",
    "Enchantment",
    "Creatures you control have reach.",
    "Sacrifice this enchantment: Create three tapped X/X green Treefolk creature tokens, where X is the amount of life you gained this turn. Put a reach counter on each of them."
  ]

def banquetGuests : CardDef :=
  fromOracle [
    "Banquet Guests",
    "{X}{G}{W}",
    "Creature — Halfling Citizen",
    "0/0",
    "Affinity for Foods (This spell costs {1} less to cast for each Food you control.)",
    "Trample",
    "This creature enters with twice X +1/+1 counters on it.",
    "{2}, Sacrifice a Food: This creature gains indestructible until end of turn."
  ]

def beregondOfTheGuard : CardDef :=
  fromOracle [
    "Beregond of the Guard",
    "{3}{W}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "Whenever Beregond or another Human you control enters, creatures you control get +1/+1 and gain vigilance until end of turn."
  ]

def bilboBirthdayCelebrant : CardDef :=
  fromOracle [
    "Bilbo, Birthday Celebrant",
    "{W}{B}{G}",
    "Legendary Creature — Halfling Rogue",
    "2/3",
    "If you would gain life, you gain that much life plus 1 instead.",
    "{2}{W}{B}{G}, {T}, Exile Bilbo: Search your library for any number of creature cards, put them onto the battlefield, then shuffle. Activate only if you have 111 or more life."
  ]

def boonOfTheWishGiver : CardDef :=
  fromOracle [
    "Boon of the Wish-Giver",
    "{4}{U}{U}",
    "Sorcery",
    "Draw four cards.",
    "Cycling {1} ({1}, Discard this card: Draw a card.)"
  ]

def boromirGondorsHope : CardDef :=
  fromOracle [
    "Boromir, Gondor's Hope",
    "{2}{W}{U}",
    "Legendary Creature — Human Warrior",
    "3/4",
    "Whenever Boromir enters or attacks, look at the top six cards of your library. You may reveal a Human or artifact card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def boseijuWhoSheltersAll : CardDef :=
  fromOracle [
    "Boseiju, Who Shelters All",
    "Legendary Land",
    "Boseiju enters tapped.",
    "{T}, Pay 2 life: Add {C}. If that mana is spent on an instant or sorcery spell, that spell can't be countered."
  ]

def callForAid : CardDef :=
  fromOracle [
    "Call for Aid",
    "{4}{R}",
    "Sorcery",
    "Gain control of all creatures target opponent controls until end of turn. Untap those creatures. They gain haste until end of turn. You can't attack that player this turn. You can't sacrifice those creatures this turn."
  ]

def callForUnity : CardDef :=
  fromOracle [
    "Call for Unity",
    "{3}{W}{W}",
    "Enchantment",
    "Revolt — At the beginning of your end step, if a permanent left the battlefield under your control this turn, put a unity counter on this enchantment.",
    "Creatures you control get +1/+1 for each unity counter on this enchantment."
  ]

def championsOfMinasTirith : CardDef :=
  fromOracle [
    "Champions of Minas Tirith",
    "{5}{W}",
    "Creature — Human Soldier",
    "4/6",
    "When this creature enters, you become the monarch.",
    "At the beginning of combat on each opponent's turn, if you're the monarch, that opponent may pay {X}, where X is the number of cards in their hand. If they don't, they can't attack you this combat."
  ]

def corsairsOfUmbar : CardDef :=
  fromOracle [
    "Corsairs of Umbar",
    "{3}{U}",
    "Creature — Human Pirate",
    "3/3",
    "{2}{U}: Target Goblin, Orc, or Pirate can't be blocked this turn.",
    "Whenever this creature deals combat damage to a player, amass Orcs 3. (Put three +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def courageousResolve : CardDef :=
  fromOracle [
    "Courageous Resolve",
    "{2}{W}",
    "Instant",
    "Up to one target creature you control gains protection from each of your opponents until end of turn. Draw a card. (It can't be blocked, targeted, dealt damage, enchanted, or equipped by anything controlled by those players.)",
    "Fateful hour — If you have 5 or less life, you can't lose life this turn, you can't lose the game this turn, and your opponents can't win the game this turn."
  ]

def courtOfIre : CardDef :=
  fromOracle [
    "Court of Ire",
    "{3}{R}{R}",
    "Enchantment",
    "When this enchantment enters, you become the monarch.",
    "At the beginning of your upkeep, this enchantment deals 2 damage to any target. If you're the monarch, it deals 7 damage instead."
  ]

def crownOfGondor : CardDef :=
  fromOracle [
    "Crown of Gondor",
    "{3}",
    "Legendary Artifact — Equipment",
    "Equipped creature gets +1/+1 for each creature you control.",
    "When a legendary creature you control enters, if there is no monarch, you become the monarch.",
    "Equip {4}. This ability costs {3} less to activate if you're the monarch."
  ]

def cryptIncursion : CardDef :=
  fromOracle [
    "Crypt Incursion",
    "{2}{B}",
    "Instant",
    "Exile all creature cards from target player's graveyard. You gain 3 life for each card exiled this way."
  ]

def cirdanTheShipwright : CardDef :=
  fromOracle [
    "Círdan the Shipwright",
    "{3}{G}{U}",
    "Legendary Creature — Elf Noble",
    "3/4",
    "Vigilance",
    "Secret council — Whenever Círdan enters or attacks, each player secretly votes for a player, then those votes are revealed. Each player draws a card for each vote they received. Each player who received no votes may put a permanent card from their hand onto the battlefield."
  ]

def dawnOfHope : CardDef :=
  fromOracle [
    "Dawn of Hope",
    "{1}{W}",
    "Enchantment",
    "Whenever you gain life, you may pay {2}. If you do, draw a card.",
    "{3}{W}: Create a 1/1 white Soldier creature token with lifelink."
  ]

def dearlyDeparted : CardDef :=
  fromOracle [
    "Dearly Departed",
    "{4}{W}{W}",
    "Creature — Spirit",
    "5/5",
    "Flying",
    "As long as this creature is in your graveyard, each Human creature you control enters with an additional +1/+1 counter on it."
  ]

def denethorStoneSeer : CardDef :=
  fromOracle [
    "Denethor, Stone Seer",
    "{1}{U}",
    "Legendary Creature — Human Noble",
    "1/3",
    "When Denethor enters, scry 2.",
    "{3}{R}, {T}, Sacrifice Denethor: Target player becomes the monarch. Denethor deals 3 damage to any target."
  ]

def devastationTide : CardDef :=
  fromOracle [
    "Devastation Tide",
    "{3}{U}{U}",
    "Sorcery",
    "Return all nonland permanents to their owners' hands.",
    "Miracle {1}{U} (You may cast this card for its miracle cost when you draw it if it's the first card you drew this turn.)"
  ]

def doranTheSiegeTower : CardDef :=
  fromOracle [
    "Doran, the Siege Tower",
    "{W}{B}{G}",
    "Legendary Creature — Treefolk Shaman",
    "0/5",
    "Each creature assigns combat damage equal to its toughness rather than its power."
  ]

def earthquake : CardDef :=
  fromOracle [
    "Earthquake",
    "{X}{R}",
    "Sorcery",
    "Earthquake deals X damage to each creature without flying and each player."
  ]

def elrondOfTheWhiteCouncil : CardDef :=
  fromOracle [
    "Elrond of the White Council",
    "{3}{G}{U}",
    "Legendary Creature — Elf Noble",
    "3/3",
    "Secret council — When Elrond enters, each player secretly votes for fellowship or aid, then those votes are revealed. For each fellowship vote, the voter chooses a creature they control. You gain control of each creature chosen this way, and they gain \"This creature can't attack its owner.\" Then for each aid vote, put a +1/+1 counter on each creature you control."
  ]

def elvishHarbinger : CardDef :=
  fromOracle [
    "Elvish Harbinger",
    "{2}{G}",
    "Creature — Elf Druid",
    "1/2",
    "When this creature enters, you may search your library for an Elf card, reveal it, then shuffle and put that card on top.",
    "{T}: Add one mana of any color."
  ]

def elvishPiper : CardDef :=
  fromOracle [
    "Elvish Piper",
    "{3}{G}",
    "Creature — Elf Shaman",
    "1/1",
    "{G}, {T}: You may put a creature card from your hand onto the battlefield."
  ]

def elvishWarmaster : CardDef :=
  fromOracle [
    "Elvish Warmaster",
    "{1}{G}",
    "Creature — Elf Warrior",
    "2/2",
    "Whenever one or more other Elves you control enter, create a 1/1 green Elf Warrior creature token. This ability triggers only once each turn.",
    "{5}{G}{G}: Elves you control get +2/+2 and gain deathtouch until end of turn."
  ]

def erestorOfTheCouncil : CardDef :=
  fromOracle [
    "Erestor of the Council",
    "{1}{G}{U}",
    "Legendary Creature — Elf Noble",
    "2/4",
    "Whenever players finish voting, each opponent who voted for a choice you voted for creates a Treasure token. You scry X, where X is the number of opponents who voted for a choice you didn't vote for. Draw a card."
  ]

def essenceWarden : CardDef :=
  fromOracle [
    "Essence Warden",
    "{G}",
    "Creature — Elf Shaman",
    "1/1",
    "Whenever another creature enters, you gain 1 life."
  ]

def extractFromDarkness : CardDef :=
  fromOracle [
    "Extract from Darkness",
    "{3}{U}{B}",
    "Sorcery",
    "Each player mills two cards. Then you put a creature card from a graveyard onto the battlefield under your control."
  ]

def faramirStewardOfGondor : CardDef :=
  fromOracle [
    "Faramir, Steward of Gondor",
    "{1}{W}{U}",
    "Legendary Creature — Human Noble",
    "2/2",
    "Whenever a legendary creature you control with mana value 4 or greater enters, you become the monarch.",
    "At the beginning of your end step, if you're the monarch, create two 1/1 white Human Soldier creature tokens."
  ]

def farhavenElf : CardDef :=
  fromOracle [
    "Farhaven Elf",
    "{2}{G}",
    "Creature — Elf Druid",
    "1/1",
    "When this creature enters, you may search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def farmerCotton : CardDef :=
  fromOracle [
    "Farmer Cotton",
    "{X}{G}{W}",
    "Legendary Creature — Halfling Peasant",
    "1/1",
    "When this creature enters, create X 1/1 white Halfling creature tokens and X Food tokens. (They're artifacts with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def fealtyToTheRealm : CardDef :=
  fromOracle [
    "Fealty to the Realm",
    "{4}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, you become the monarch.",
    "The monarch controls enchanted creature.",
    "Enchanted creature attacks each combat if able and can't attack you."
  ]

def feastingHobbit : CardDef :=
  fromOracle [
    "Feasting Hobbit",
    "{1}{G}",
    "Creature — Halfling Citizen",
    "2/2",
    "Devour Food 3 (As this creature enters, you may sacrifice any number of Foods. It enters with three times that many +1/+1 counters on it.)",
    "Creatures with power less than this creature's power can't block it."
  ]

def fellBeastOfMordor : CardDef :=
  fromOracle [
    "Fell Beast of Mordor",
    "{2}{B}{B}",
    "Creature — Drake Beast",
    "3/3",
    "Flying",
    "Devour 1 (As this creature enters, you may sacrifice any number of creatures. It enters with that many +1/+1 counters on it.)",
    "Whenever this creature enters or attacks, target opponent loses X life and you gain X life, where X is the number of +1/+1 counters on it."
  ]

def fellBeastsShriek : CardDef :=
  fromOracle [
    "Fell Beast's Shriek",
    "{U}{R}",
    "Sorcery",
    "Each opponent chooses a creature they control. Tap and goad the chosen creatures. (Until your next turn, those creatures attack each combat if able and attack a player other than you if able.)",
    "Splice onto instant or sorcery {2}{U}{R} (As you cast an instant or sorcery spell, you may reveal this card from your hand and pay its splice cost. If you do, add this card's effects to that spell.)"
  ]

def fieldOfRuin : CardDef :=
  fromOracle [
    "Field of Ruin",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}, Sacrifice this land: Destroy target nonbasic land an opponent controls. Each player searches their library for a basic land card, puts it onto the battlefield, then shuffles."
  ]

def fieldTestedFryingPan : CardDef :=
  fromOracle [
    "Field-Tested Frying Pan",
    "{2}{W}",
    "Artifact — Equipment",
    "When this Equipment enters, create a Food token, then create a 1/1 white Halfling creature token and attach this Equipment to it.",
    "Equipped creature has \"Whenever you gain life, this creature gets +X/+X until end of turn, where X is the amount of life you gained.\"",
    "Equip {2}"
  ]

def flamerushRider : CardDef :=
  fromOracle [
    "Flamerush Rider",
    "{4}{R}",
    "Creature — Human Warrior",
    "3/3",
    "Whenever this creature attacks, create a token that's a copy of another target attacking creature and that's tapped and attacking. Exile the token at end of combat.",
    "Dash {2}{R}{R} (You may cast this spell for its dash cost. If you do, it gains haste, and it's returned from the battlefield to its owner's hand at the beginning of the next end step.)"
  ]

def forthEorlingas : CardDef :=
  fromOracle [
    "Forth Eorlingas!",
    "{X}{R}{W}",
    "Sorcery",
    "Create X 2/2 red Human Knight creature tokens with trample and haste.",
    "Whenever one or more creatures you control deal combat damage to one or more players this turn, you become the monarch."
  ]

def frodoAdventurousHobbit : CardDef :=
  fromOracle [
    "Frodo, Adventurous Hobbit",
    "{W}{B}",
    "Legendary Creature — Halfling Scout",
    "1/3",
    "Partner with Sam, Loyal Attendant",
    "Vigilance",
    "Whenever Frodo attacks, if you gained 3 or more life this turn, the Ring tempts you. Then if Frodo is your Ring-bearer and the Ring has tempted you two or more times this game, draw a card."
  ]

def frontlineMedic : CardDef :=
  fromOracle [
    "Frontline Medic",
    "{2}{W}",
    "Creature — Human Cleric",
    "3/3",
    "Battalion — Whenever this creature and at least two other creatures attack, creatures you control gain indestructible until end of turn.",
    "Sacrifice this creature: Counter target spell with {X} in its mana cost unless its controller pays {3}."
  ]

def galadhrimAmbush : CardDef :=
  fromOracle [
    "Galadhrim Ambush",
    "{3}{G}",
    "Instant",
    "Create X 1/1 green Elf Warrior creature tokens, where X is the number of attacking creatures.",
    "Prevent all combat damage that would be dealt this turn by non-Elf creatures."
  ]

def galadhrimBrigade : CardDef :=
  fromOracle [
    "Galadhrim Brigade",
    "{2}{G}",
    "Creature — Elf Soldier",
    "2/2",
    "Squad {1}{G} (As an additional cost to cast this spell, you may pay {1}{G} any number of times. When this creature enters, create that many tokens that are copies of it.)",
    "Other Elves you control get +1/+1."
  ]

def galadrielElvenQueen : CardDef :=
  fromOracle [
    "Galadriel, Elven-Queen",
    "{2}{G}{U}",
    "Legendary Creature — Elf Noble",
    "4/5",
    "Will of the council — At the beginning of combat on your turn, if another Elf entered the battlefield under your control this turn, starting with you, each player votes for dominion or guidance. If dominion gets more votes, the Ring tempts you, then you put a +1/+1 counter on your Ring-bearer. If guidance gets more votes or the vote is tied, draw a card."
  ]

def gandalfOfTheSecretFire : CardDef :=
  fromOracle [
    "Gandalf of the Secret Fire",
    "{1}{U}{R}{W}",
    "Legendary Creature — Avatar Wizard",
    "3/4",
    "Whenever you cast an instant or sorcery spell from your hand during an opponent's turn, exile that card with three time counters on it instead of putting it into your graveyard as it resolves. Then if the exiled card doesn't have suspend, it gains suspend. (At the beginning of your upkeep, remove a time counter. When the last is removed, you may play it without paying its mana cost.)"
  ]

def gandalfWestwardVoyager : CardDef :=
  fromOracle [
    "Gandalf, Westward Voyager",
    "{3}{G}{U}",
    "Legendary Creature — Avatar Wizard",
    "5/5",
    "Whenever you cast a spell with mana value 5 or greater, each opponent reveals the top card of their library. If any of those cards shares a card type with that spell, copy that spell, you may choose new targets for the copy, and each opponent draws a card. Otherwise, you draw a card. (A copy of a permanent spell becomes a token.)"
  ]

def gilraenDunedainProtector : CardDef :=
  fromOracle [
    "Gilraen, Dúnedain Protector",
    "{2}{W}",
    "Legendary Creature — Human Noble",
    "2/3",
    "{2}, {T}: Exile another target creature you control. You may return that card to the battlefield under its owner's control. If you don't, at the beginning of the next end step, return that card to the battlefield under its owner's control with a vigilance counter and a lifelink counter on it."
  ]

def gimliOfTheGlitteringCaves : CardDef :=
  fromOracle [
    "Gimli of the Glittering Caves",
    "{2}{R}",
    "Legendary Creature — Dwarf Warrior",
    "1/1",
    "Double strike",
    "Whenever another legendary creature you control enters, put a +1/+1 counter on Gimli.",
    "Whenever Gimli deals combat damage to a player, create a Treasure token."
  ]

def gimlisRecklessMight : CardDef :=
  fromOracle [
    "Gimli's Reckless Might",
    "{3}{R}",
    "Enchantment",
    "Creatures you control have haste.",
    "Formidable — Whenever you attack, if creatures you control have total power 8 or greater, target attacking creature you control fights up to one target creature you don't control."
  ]

def gollumObsessedStalker : CardDef :=
  fromOracle [
    "Gollum, Obsessed Stalker",
    "{1}{B}",
    "Legendary Creature — Halfling Horror",
    "1/1",
    "Skulk (This creature can't be blocked by creatures with greater power.)",
    "At the beginning of your end step, each opponent dealt combat damage this game by a creature named Gollum, Obsessed Stalker loses life equal to the amount of life you gained this turn."
  ]

def graypeltRefuge : CardDef :=
  fromOracle [
    "Graypelt Refuge",
    "Land",
    "This land enters tapped.",
    "When this land enters, you gain 1 life.",
    "{T}: Add {G} or {W}."
  ]

def greatOakGuardian : CardDef :=
  fromOracle [
    "Great Oak Guardian",
    "{5}{G}",
    "Creature — Treefolk",
    "4/5",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Reach",
    "When this creature enters, creatures target player controls get +2/+2 until end of turn. Untap them."
  ]

def greyHostReinforcements : CardDef :=
  fromOracle [
    "Grey Host Reinforcements",
    "{3}{W}",
    "Creature — Spirit Soldier",
    "1/1",
    "Flying, ward {3}",
    "When this creature enters, exile target player's graveyard. Put a number of +1/+1 counters on this creature equal to the number of creature cards exiled this way."
  ]

def gwaihirGreatestOfTheEagles : CardDef :=
  fromOracle [
    "Gwaihir, Greatest of the Eagles",
    "{4}{W}",
    "Legendary Creature — Bird Noble",
    "5/5",
    "Flying",
    "Whenever Gwaihir attacks, target attacking creature gains flying until end of turn.",
    "At the beginning of each end step, if you gained 3 or more life this turn, create a 3/3 white Bird creature token with flying and \"Whenever this token attacks, target attacking creature gains flying until end of turn.\""
  ]

def haldirLorienLieutenant : CardDef :=
  fromOracle [
    "Haldir, Lórien Lieutenant",
    "{X}{G}",
    "Legendary Creature — Elf Soldier",
    "0/0",
    "Haldir enters with X +1/+1 counters on it.",
    "Vigilance",
    "{5}{G}: Until end of turn, other Elves you control gain vigilance and get +1/+1 for each +1/+1 counter on Haldir."
  ]

def hammerheim : CardDef :=
  fromOracle [
    "Hammerheim",
    "Legendary Land",
    "{T}: Add {R}.",
    "{T}: Target creature loses all landwalk abilities until end of turn."
  ]

def hithlainRope : CardDef :=
  fromOracle [
    "Hithlain Rope",
    "{2}",
    "Artifact",
    "This artifact can't be sacrificed.",
    "{1}, {T}: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle. The player to your right gains control of this artifact.",
    "{2}, {T}: Draw a card. The player to your right gains control of this artifact."
  ]

def homewardPath : CardDef :=
  fromOracle [
    "Homeward Path",
    "Land",
    "{T}: Add {C}.",
    "{T}: Each player gains control of all creatures they own."
  ]

def horizonCanopy : CardDef :=
  fromOracle [
    "Horizon Canopy",
    "Land",
    "{T}, Pay 1 life: Add {G} or {W}.",
    "{1}, {T}, Sacrifice this land: Draw a card."
  ]

def inTheDarknessBindThem : CardDef :=
  fromOracle [
    "In the Darkness Bind Them",
    "{2}{U}{B}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I, II, III — Create a 3/3 black Wraith creature token with menace. The Ring tempts you.",
    "IV — For each opponent, gain control of up to one target creature that player controls until end of turn. Untap those creatures. They gain haste until end of turn. The Ring tempts you."
  ]

def increasingDevotion : CardDef :=
  fromOracle [
    "Increasing Devotion",
    "{3}{W}{W}",
    "Sorcery",
    "Create five 1/1 white Human creature tokens. If this spell was cast from a graveyard, create ten of those tokens instead.",
    "Flashback {7}{W}{W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def isengardUnleashed : CardDef :=
  fromOracle [
    "Isengard Unleashed",
    "{2}{R}{R}{R}",
    "Sorcery",
    "Damage can't be prevented this turn. If a source you control would deal damage this turn to an opponent or a permanent an opponent controls, it deals triple that damage instead.",
    "Flashback {4}{R}{R}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def karakas : CardDef :=
  fromOracle [
    "Karakas",
    "Legendary Land",
    "{T}: Add {W}.",
    "{T}: Return target legendary creature to its owner's hand."
  ]

def knollspineDragon : CardDef :=
  fromOracle [
    "Knollspine Dragon",
    "{5}{R}{R}",
    "Creature — Dragon",
    "7/5",
    "Flying",
    "When this creature enters, you may discard your hand and draw cards equal to the damage dealt to target opponent this turn."
  ]

def korHaven : CardDef :=
  fromOracle [
    "Kor Haven",
    "Legendary Land",
    "{T}: Add {C}.",
    "{1}{W}, {T}: Prevent all combat damage that would be dealt by target attacking creature this turn."
  ]

def learnFromThePast : CardDef :=
  fromOracle [
    "Learn from the Past",
    "{3}{U}",
    "Instant",
    "Target player shuffles their graveyard into their library.",
    "Draw a card."
  ]

def legolasGreenleaf : CardDef :=
  fromOracle [
    "Legolas Greenleaf",
    "{2}{G}",
    "Legendary Creature — Elf Archer",
    "2/2",
    "Reach",
    "Legolas can't be blocked by creatures with power 2 or less.",
    "Whenever another legendary creature you control enters, put a +1/+1 counter on Legolas.",
    "Whenever Legolas deals combat damage to a player, draw a card."
  ]

def legolassQuickReflexes : CardDef :=
  fromOracle [
    "Legolas's Quick Reflexes",
    "{G}",
    "Instant",
    "Split second (As long as this spell is on the stack, players can't cast spells or activate abilities that aren't mana abilities.)",
    "Untap target creature. Until end of turn, it gains reach, hexproof, and \"Whenever this creature becomes tapped, it deals damage equal to its power to up to one target creature.\""
  ]

def lidlessGaze : CardDef :=
  fromOracle [
    "Lidless Gaze",
    "{2}{B}{R}",
    "Sorcery",
    "Exile the top card of each player's library. Until the end of your next turn, you may play those cards, and mana of any type can be spent to cast those spells.",
    "Flashback {2}{B}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def lignify : CardDef :=
  fromOracle [
    "Lignify",
    "{1}{G}",
    "Kindred Enchantment — Treefolk Aura",
    "Enchant creature",
    "Enchanted creature is a Treefolk with base power and toughness 0/4 and loses all abilities."
  ]

def lobeliaDefenderOfBagEnd : CardDef :=
  fromOracle [
    "Lobelia, Defender of Bag End",
    "{2}{B}",
    "Legendary Creature — Halfling Citizen",
    "2/2",
    "When Lobelia enters, look at the top card of each opponent's library and exile those cards face down.",
    "{T}, Sacrifice an artifact: Choose one —",
    "• Until end of turn, you may play a card exiled with Lobelia without paying its mana cost.",
    "• Each opponent loses 2 life and you gain 2 life."
  ]

def lordOfTheNazgul : CardDef :=
  fromOracle [
    "Lord of the Nazgûl",
    "{3}{U}{B}",
    "Legendary Creature — Wraith Noble",
    "4/3",
    "Flying",
    "Wraiths you control have protection from Ring-bearers.",
    "Whenever you cast an instant or sorcery spell, create a 3/3 black Wraith creature token with menace. Then if you control nine or more Wraiths, Wraiths you control have base power and toughness 9/9 until end of turn."
  ]

def lossarnachCaptain : CardDef :=
  fromOracle [
    "Lossarnach Captain",
    "{3}{W}",
    "Creature — Human Soldier",
    "3/1",
    "First strike",
    "Whenever this creature or another Human you control enters, tap target creature an opponent controls.",
    "At the beginning of your upkeep, create a 1/1 white Human Soldier creature token."
  ]

def lothlorienBlade : CardDef :=
  fromOracle [
    "Lothlórien Blade",
    "{3}",
    "Artifact — Equipment",
    "Whenever equipped creature attacks, it deals damage equal to its power to target creature defending player controls.",
    "Equip Elf {2}",
    "Equip {5}"
  ]

def merryWardenOfIsengard : CardDef :=
  fromOracle [
    "Merry, Warden of Isengard",
    "{1}{G}{W}",
    "Legendary Creature — Halfling Advisor",
    "1/4",
    "Partner with Pippin, Warden of Isengard (When this creature enters, target player may put Pippin into their hand from their library, then shuffle.)",
    "Whenever one or more artifacts you control enter, create a 1/1 white Soldier creature token with lifelink. This ability triggers only once each turn."
  ]

def mirkwoodTrapper : CardDef :=
  fromOracle [
    "Mirkwood Trapper",
    "{1}{G}{U}",
    "Creature — Elf Scout",
    "1/4",
    "Whenever a player attacks you, target attacking creature gets -2/-0 until end of turn.",
    "Whenever a player attacks, if they aren't attacking you, that player chooses an attacking creature. It gets +2/+0 until end of turn."
  ]

def mistsOfLorien : CardDef :=
  fromOracle [
    "Mists of Lórien",
    "{2}{U}",
    "Sorcery",
    "Replicate {U} (When you cast this spell, copy it for each time you paid its replicate cost. You may choose new targets for the copies.)",
    "Return target nonland permanent and each other nonland permanent with the same mana value as that permanent to their owners' hands."
  ]

def modelOfUnity : CardDef :=
  fromOracle [
    "Model of Unity",
    "{3}",
    "Artifact",
    "Whenever players finish voting, you and each opponent who voted for a choice you voted for may scry 2.",
    "{T}: Add one mana of any color."
  ]

def monstrosityOfTheLake : CardDef :=
  fromOracle [
    "Monstrosity of the Lake",
    "{4}{U}",
    "Legendary Creature — Kraken",
    "4/6",
    "When Monstrosity of the Lake enters, you may pay {5}. If you do, tap all creatures your opponents control, then put a stun counter on each of those creatures. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Islandcycling {2} ({2}, Discard this card: Search your library for an Island card, reveal it, put it into your hand, then shuffle.)"
  ]

def mordorOnTheMarch : CardDef :=
  fromOracle [
    "Mordor on the March",
    "{3}{B}{R}",
    "Sorcery",
    "Exile a creature card from your graveyard. Create a token that's a copy of it. It gains haste until end of turn. Exile it at the beginning of the next end step.",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn.)"
  ]

def moriaScavenger : CardDef :=
  fromOracle [
    "Moria Scavenger",
    "{1}{B}{R}",
    "Creature — Orc Rogue",
    "1/4",
    "Deathtouch, haste",
    "{T}, Discard a card: Draw a card. If the discarded card was a creature card, amass Orcs 1. (Put a +1/+1 counter on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def motivatedPony : CardDef :=
  fromOracle [
    "Motivated Pony",
    "{4}{G}",
    "Creature — Horse",
    "3/3",
    "Trample, haste",
    "Whenever this creature attacks, attacking creatures get +1/+1 until end of turn. If a Food entered the battlefield under your control this turn, untap those creatures and they get an additional +2/+2 until end of turn."
  ]

def mouthOfRonom : CardDef :=
  fromOracle [
    "Mouth of Ronom",
    "Snow Land",
    "{T}: Add {C}.",
    "{4}{S}, {T}, Sacrifice this land: It deals 4 damage to target creature. ({S} can be paid with one mana from a snow source.)"
  ]

def murmuringBosk : CardDef :=
  fromOracle [
    "Murmuring Bosk",
    "Land — Forest",
    "({T}: Add {G}.)",
    "As this land enters, you may reveal a Treefolk card from your hand. If you don't, this land enters tapped.",
    "{T}: Add {W} or {B}. This land deals 1 damage to you."
  ]

def nazgulBattleMace : CardDef :=
  fromOracle [
    "Nazgûl Battle-Mace",
    "{5}",
    "Artifact — Equipment",
    "Equipped creature has menace, deathtouch, annihilator 1, and \"Whenever an opponent sacrifices a nontoken permanent, put that card onto the battlefield under your control unless that player pays 3 life.\" (Whenever a creature with annihilator 1 attacks, defending player sacrifices a permanent of their choice.)",
    "Equip {3}"
  ]

def oathOfEorl : CardDef :=
  fromOracle [
    "Oath of Eorl",
    "{3}{R}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Create two 1/1 white Human Soldier creature tokens.",
    "II — Create two 2/2 red Human Knight creature tokens with trample and haste.",
    "III — Put an indestructible counter on up to one target Human. You become the monarch."
  ]

def ofHerbsAndStewedRabbit : CardDef :=
  fromOracle [
    "Of Herbs and Stewed Rabbit",
    "{2}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Put a +1/+1 counter on up to one target creature. Create a Food token.",
    "II — Draw a card. Create a Food token.",
    "III — Create a 1/1 white Halfling creature token for each Food you control."
  ]

def olorinsSearingLight : CardDef :=
  fromOracle [
    "Olórin's Searing Light",
    "{2}{R}{W}",
    "Instant",
    "Each opponent exiles a creature with the greatest power among creatures that player controls.",
    "Spell mastery — If there are two or more instant and/or sorcery cards in your graveyard, Olórin's Searing Light deals damage to each opponent equal to the power of the creature they exiled."
  ]

def pillarOfTheParuns : CardDef :=
  fromOracle [
    "Pillar of the Paruns",
    "Land",
    "{T}: Add one mana of any color. Spend this mana only to cast a multicolored spell."
  ]

def pippinWardenOfIsengard : CardDef :=
  fromOracle [
    "Pippin, Warden of Isengard",
    "{B}{G}",
    "Legendary Creature — Halfling Advisor",
    "2/2",
    "Partner with Merry, Warden of Isengard (When this creature enters, target player may put Merry into their hand from their library, then shuffle.)",
    "{1}, {T}: Create a Food token.",
    "{T}, Sacrifice four Foods: Other creatures you control get +3/+3 and gain haste until end of turn. Activate only as a sorcery."
  ]

def pleaForPower : CardDef :=
  fromOracle [
    "Plea for Power",
    "{3}{U}",
    "Sorcery",
    "Will of the council — Starting with you, each player votes for time or knowledge. If time gets more votes, take an extra turn after this one. If knowledge gets more votes or the vote is tied, draw three cards."
  ]

def pristineTalisman : CardDef :=
  fromOracle [
    "Pristine Talisman",
    "{3}",
    "Artifact",
    "{T}: Add {C}. You gain 1 life."
  ]

def prizePig : CardDef :=
  fromOracle [
    "Prize Pig",
    "{1}{G}",
    "Creature — Boar",
    "0/3",
    "Whenever you gain life, put that many ribbon counters on this creature. Then if there are three or more ribbon counters on this creature, remove those counters and untap it.",
    "{T}: Add one mana of any color."
  ]

def radagastWizardOfWilds : CardDef :=
  fromOracle [
    "Radagast, Wizard of Wilds",
    "{2}{G}{U}",
    "Legendary Creature — Avatar Wizard",
    "3/5",
    "Ward {1}",
    "Beasts and Birds you control have ward {1}.",
    "Whenever you cast a spell with mana value 5 or greater, choose one —",
    "• Create a 3/3 green Beast creature token.",
    "• Create a 2/2 blue Bird creature token with flying."
  ]

def rallyTheGaladhrim : CardDef :=
  fromOracle [
    "Rally the Galadhrim",
    "{2}{G}{U}",
    "Sorcery",
    "Create a token that's a copy of target creature you control.",
    "Conspire (As you cast this spell, you may tap two untapped creatures you control that share a color with it. When you do, copy it and you may choose a new target for the copy.)"
  ]

def rammasEchorAncientShield : CardDef :=
  fromOracle [
    "Rammas Echor, Ancient Shield",
    "{3}{W}",
    "Legendary Artifact",
    "Whenever you cast your second spell each turn, draw a card, then create a 0/3 white Wall creature token with defender.",
    "At the beginning of combat on your turn, creatures you control with defender gain exalted until end of turn. (Whenever a creature you control attacks alone, it gets +1/+1 until end of turn for each instance of exalted among permanents you control.)"
  ]

def rampagingWarMammoth : CardDef :=
  fromOracle [
    "Rampaging War Mammoth",
    "{5}{R}{R}",
    "Creature — Elephant",
    "9/7",
    "Trample",
    "Cycling {X}{2}{R} ({X}{2}{R}, Discard this card: Draw a card.)",
    "When you cycle this card, destroy up to X target artifacts."
  ]

def rapaciousGuest : CardDef :=
  fromOracle [
    "Rapacious Guest",
    "{2}{B}",
    "Creature — Halfling Citizen",
    "2/2",
    "Menace",
    "Whenever one or more creatures you control deal combat damage to a player, create a Food token.",
    "Whenever you sacrifice a Food, put a +1/+1 counter on this creature.",
    "When this creature leaves the battlefield, target opponent loses life equal to its power."
  ]

def revengeOfRavens : CardDef :=
  fromOracle [
    "Revenge of Ravens",
    "{3}{B}",
    "Enchantment",
    "Whenever a creature attacks you or a planeswalker you control, that creature's controller loses 1 life and you gain 1 life."
  ]

def ridersOfRohan : CardDef :=
  fromOracle [
    "Riders of Rohan",
    "{3}{R}{W}",
    "Creature — Human Knight",
    "4/4",
    "When this creature enters, create two 2/2 red Human Knight creature tokens with trample and haste.",
    "Dash {4}{R}{W} (You may cast this spell for its dash cost. If you do, it gains haste, and it's returned from the battlefield to its owner's hand at the beginning of the next end step.)"
  ]

def ringsOfBrighthearth : CardDef :=
  fromOracle [
    "Rings of Brighthearth",
    "{3}",
    "Artifact",
    "Whenever you activate an ability, if it isn't a mana ability, you may pay {2}. If you do, copy that ability. You may choose new targets for the copy."
  ]

def rohirrimChargers : CardDef :=
  fromOracle [
    "Rohirrim Chargers",
    "{2}{R}{W}",
    "Creature — Human Knight",
    "4/4",
    "You may exert this creature as it attacks. (It won't untap during your next untap step.)",
    "Whenever you exert a creature, reveal cards from the top of your library until you reveal an Equipment card. Put that card onto the battlefield attached to that creature, then put the rest on the bottom of your library in a random order."
  ]

def sailIntoTheWest : CardDef :=
  fromOracle [
    "Sail into the West",
    "{2}{G}{U}",
    "Instant",
    "Will of the council — Starting with you, each player votes for return or embark. If return gets more votes, each player returns up to two cards from their graveyard to their hand, then you exile Sail into the West. If embark gets more votes or the vote is tied, each player may discard their hand and draw seven cards."
  ]

def samLoyalAttendant : CardDef :=
  fromOracle [
    "Sam, Loyal Attendant",
    "{1}{G}{W}",
    "Legendary Creature — Halfling Peasant",
    "2/4",
    "Partner with Frodo, Adventurous Hobbit (When this creature enters, target player may put Frodo into their hand from their library, then shuffle.)",
    "At the beginning of combat on your turn, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Activated abilities of Foods you control cost {1} less to activate."
  ]

def sanguineBond : CardDef :=
  fromOracle [
    "Sanguine Bond",
    "{3}{B}{B}",
    "Enchantment",
    "Whenever you gain life, target opponent loses that much life."
  ]

def sarumanTheWhiteHand : CardDef :=
  fromOracle [
    "Saruman, the White Hand",
    "{1}{U}{B}{R}",
    "Legendary Creature — Avatar Wizard",
    "2/5",
    "Whenever you cast a noncreature spell, amass Orcs X, where X is that spell's mana value. (Put X +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)",
    "Goblins and Orcs you control have ward {2}."
  ]

def sauronLordOfTheRings : CardDef :=
  fromOracle [
    "Sauron, Lord of the Rings",
    "{5}{U}{B}{R}",
    "Legendary Creature — Avatar Horror",
    "9/9",
    "When you cast this spell, amass Orcs 5, mill five cards, then return a creature card from your graveyard to the battlefield.",
    "Trample",
    "Whenever a commander an opponent controls dies, the Ring tempts you."
  ]

def savvyHunter : CardDef :=
  fromOracle [
    "Savvy Hunter",
    "{1}{B}{G}",
    "Creature — Human Warrior",
    "3/3",
    "Whenever this creature attacks or blocks, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Sacrifice two Foods: Draw a card."
  ]

def seasonsPast : CardDef :=
  fromOracle [
    "Seasons Past",
    "{4}{G}{G}",
    "Sorcery",
    "Return any number of cards with different mana values from your graveyard to your hand. Put Seasons Past on the bottom of its owner's library."
  ]

def seedsOfRenewal : CardDef :=
  fromOracle [
    "Seeds of Renewal",
    "{6}{G}",
    "Sorcery",
    "Undaunted (This spell costs {1} less to cast for each opponent.)",
    "Return up to two target cards from your graveyard to your hand. Exile Seeds of Renewal."
  ]

def shelobDreadWeaver : CardDef :=
  fromOracle [
    "Shelob, Dread Weaver",
    "{3}{B}",
    "Legendary Creature — Spider Demon",
    "3/3",
    "Whenever a nontoken creature an opponent controls dies, exile it.",
    "{2}{B}, Put a creature card exiled with Shelob into its owner's graveyard: Put two +1/+1 counters on Shelob. Draw a card.",
    "{X}{1}{B}: Put target creature card with mana value X exiled with Shelob onto the battlefield tapped under your control."
  ]

def shinkaTheBloodsoakedKeep : CardDef :=
  fromOracle [
    "Shinka, the Bloodsoaked Keep",
    "Legendary Land",
    "{T}: Add {R}.",
    "{R}, {T}: Target legendary creature gains first strike until end of turn."
  ]

def songOfEarendil : CardDef :=
  fromOracle [
    "Song of Eärendil",
    "{3}{G}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Scry 2, then draw two cards.",
    "II — Create a Treasure token and a 2/2 blue Bird creature token with flying.",
    "III — Put a flying counter on each creature you control without flying."
  ]

def sorcerousSquall : CardDef :=
  fromOracle [
    "Sorcerous Squall",
    "{6}{U}{U}{U}",
    "Sorcery",
    "Delve (Each card you exile from your graveyard while casting this spell pays for {1}.)",
    "Target opponent mills nine cards, then you may cast an instant or sorcery spell from that player's graveyard without paying its mana cost. If that spell would be put into a graveyard, exile it instead."
  ]

def soulsAttendant : CardDef :=
  fromOracle [
    "Soul's Attendant",
    "{W}",
    "Creature — Human Cleric",
    "1/1",
    "Whenever another creature enters, you may gain 1 life."
  ]

def stonehewerGiant : CardDef :=
  fromOracle [
    "Stonehewer Giant",
    "{3}{W}{W}",
    "Creature — Giant Warrior",
    "4/4",
    "Vigilance",
    "{1}{W}, {T}: Search your library for an Equipment card, put it onto the battlefield, attach it to a creature you control, then shuffle."
  ]

def subjugateTheHobbits : CardDef :=
  fromOracle [
    "Subjugate the Hobbits",
    "{5}{U}{U}",
    "Sorcery",
    "Gain control of each noncommander creature with mana value 3 or less."
  ]

def summonsOfSaruman : CardDef :=
  fromOracle [
    "Summons of Saruman",
    "{X}{U}{R}",
    "Sorcery",
    "Amass Orcs X. Mill X cards. You may cast an instant or sorcery spell with mana value X or less from among them without paying its mana cost. (To amass Orcs X, put X +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)",
    "Flashback—{3}{U}{R}, Exile X cards from your graveyard."
  ]

def sunsetRevelry : CardDef :=
  fromOracle [
    "Sunset Revelry",
    "{1}{W}",
    "Sorcery",
    "If an opponent has more life than you, you gain 4 life.",
    "If an opponent controls more creatures than you, create two 1/1 white Human creature tokens.",
    "If an opponent has more cards in hand than you, draw a card."
  ]

def sylvanOffering : CardDef :=
  fromOracle [
    "Sylvan Offering",
    "{X}{G}",
    "Sorcery",
    "Choose an opponent. You and that player each create an X/X green Treefolk creature token.",
    "Choose an opponent. You and that player each create X 1/1 green Elf Warrior creature tokens."
  ]

def theBalrogOfMoria : CardDef :=
  fromOracle [
    "The Balrog of Moria",
    "{4}{B}{B}{R}",
    "Legendary Creature — Avatar Demon",
    "8/8",
    "Trample, haste",
    "When The Balrog of Moria dies, you may exile it. When you do, for each opponent, exile up to one target creature that player controls.",
    "Cycling {3}{R} ({3}{R}, Discard this card: Draw a card.)",
    "When you cycle this card, create two Treasure tokens."
  ]

def theOzolith : CardDef :=
  fromOracle [
    "The Ozolith",
    "{1}",
    "Legendary Artifact",
    "Whenever a creature you control leaves the battlefield, if it had counters on it, put those counters on The Ozolith.",
    "At the beginning of combat on your turn, if The Ozolith has counters on it, you may move all counters from The Ozolith onto target creature."
  ]

def thornOfAmethyst : CardDef :=
  fromOracle [
    "Thorn of Amethyst",
    "{2}",
    "Artifact",
    "Noncreature spells cost {1} more to cast."
  ]

def timberProtector : CardDef :=
  fromOracle [
    "Timber Protector",
    "{4}{G}",
    "Creature — Treefolk Warrior",
    "4/6",
    "Other Treefolk creatures you control get +1/+1.",
    "Other Treefolk and Forests you control have indestructible."
  ]

def tooGreedilyTooDeep : CardDef :=
  fromOracle [
    "Too Greedily, Too Deep",
    "{5}{B}{R}",
    "Sorcery",
    "Put target creature card from a graveyard onto the battlefield under your control. That creature deals damage equal to its power to each other creature."
  ]

def trapTheTrespassers : CardDef :=
  fromOracle [
    "Trap the Trespassers",
    "{2}{U}",
    "Instant",
    "Secret council — Each player secretly votes for a creature you don't control, then those votes are revealed. For each creature with one or more votes, put that many stun counters on it, then tap it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def travelThroughCaradhras : CardDef :=
  fromOracle [
    "Travel Through Caradhras",
    "{5}{G}",
    "Sorcery",
    "Council's dilemma — Starting with you, each player votes for Redhorn Pass or Mines of Moria. For each Redhorn Pass vote, search your library for a basic land card and put it onto the battlefield tapped. If you search your library this way, shuffle. For each Mines of Moria vote, return a card from your graveyard to your hand.",
    "Exile Travel Through Caradhras."
  ]

def treasureNabber : CardDef :=
  fromOracle [
    "Treasure Nabber",
    "{2}{R}",
    "Creature — Goblin Rogue",
    "3/2",
    "Whenever an opponent taps an artifact for mana, gain control of that artifact until the end of your next turn."
  ]

def treebeardGraciousHost : CardDef :=
  fromOracle [
    "Treebeard, Gracious Host",
    "{2}{G}{W}",
    "Legendary Creature — Treefolk",
    "0/5",
    "Trample, ward {2}",
    "When Treebeard enters, create two Food tokens.",
    "Whenever you gain life, put that many +1/+1 counters on target Halfling or Treefolk."
  ]

def urborg : CardDef :=
  fromOracle [
    "Urborg",
    "Legendary Land",
    "{T}: Add {B}.",
    "{T}: Target creature loses first strike or swampwalk until end of turn."
  ]

def villageBellRinger : CardDef :=
  fromOracle [
    "Village Bell-Ringer",
    "{2}{W}",
    "Creature — Human Scout",
    "1/4",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "When this creature enters, untap all creatures you control."
  ]

def visionsOfGlory : CardDef :=
  fromOracle [
    "Visions of Glory",
    "{4}{W}",
    "Sorcery",
    "Create a 1/1 white Human creature token for each creature you control.",
    "Flashback {8}{W}{W}. This spell costs {X} less to cast this way, where X is the greatest mana value of a commander you own on the battlefield or in the command zone. (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def wakeTheDragon : CardDef :=
  fromOracle [
    "Wake the Dragon",
    "{4}{B}{R}",
    "Sorcery",
    "Create a 6/6 black and red Dragon creature token with flying, menace, and \"Whenever this token deals combat damage to a player, gain control of target artifact that player controls.\"",
    "Flashback {6}{B}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def weatheredWayfarer : CardDef :=
  fromOracle [
    "Weathered Wayfarer",
    "{W}",
    "Creature — Human Nomad Cleric",
    "1/1",
    "{W}, {T}: Search your library for a land card, reveal it, put it into your hand, then shuffle. Activate only if an opponent controls more lands than you."
  ]

def wellOfLostDreams : CardDef :=
  fromOracle [
    "Well of Lost Dreams",
    "{4}",
    "Artifact",
    "Whenever you gain life, you may pay {X}, where X is less than or equal to the amount of life you gained. If you do, draw X cards."
  ]

def windswiftSlice : CardDef :=
  fromOracle [
    "Windswift Slice",
    "{2}{G}",
    "Instant",
    "Target creature you control deals damage equal to its power to target creature you don't control. Create a number of 1/1 green Elf Warrior creature tokens equal to the amount of excess damage dealt this way."
  ]

def witchKingSkyScourge : CardDef :=
  fromOracle [
    "Witch-king, Sky Scourge",
    "{5}{B}{R}",
    "Legendary Creature — Wraith Noble",
    "5/5",
    "Flying",
    "Whenever you attack with one or more Wraiths, exile the top X cards of your library, where X is their total power. You may play those cards this turn.",
    "Undying (When this creature dies, if it had no +1/+1 counters on it, return it to the battlefield under its owner's control with a +1/+1 counter on it.)"
  ]

def woodfallPrimus : CardDef :=
  fromOracle [
    "Woodfall Primus",
    "{5}{G}{G}{G}",
    "Creature — Treefolk Shaman",
    "6/6",
    "Trample",
    "When this creature enters, destroy target noncreature permanent.",
    "Persist (When this creature dies, if it had no -1/-1 counters on it, return it to the battlefield under its owner's control with a -1/-1 counter on it.)"
  ]

def woodlandStream : CardDef :=
  fromOracle [
    "Woodland Stream",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G} or {U}."
  ]

def worship : CardDef :=
  fromOracle [
    "Worship",
    "{3}{W}",
    "Enchantment",
    "If you control a creature, damage that would reduce your life total to less than 1 reduces it to 1 instead."
  ]

def eomerKingOfRohan : CardDef :=
  fromOracle [
    "Éomer, King of Rohan",
    "{3}{R}{W}",
    "Legendary Creature — Human Noble",
    "2/2",
    "Double strike",
    "Éomer enters with a +1/+1 counter on it for each other Human you control.",
    "When Éomer enters, target player becomes the monarch. Éomer deals damage equal to its power to any target."
  ]

def eowynShieldmaiden : CardDef :=
  fromOracle [
    "Éowyn, Shieldmaiden",
    "{2}{U}{R}{W}",
    "Legendary Creature — Human Knight",
    "5/4",
    "First strike",
    "At the beginning of combat on your turn, if another Human entered the battlefield under your control this turn, create two 2/2 red Human Knight creature tokens with trample and haste. Then if you control six or more Humans, draw a card."
  ]

/-- Every unique playable card in *The Lord of the Rings: Tales of Middle-earth Commander* (LTC). -/
@[irreducible, noinline] def lordOfTheRingsTalesOfMiddleEarthCommanderCards : Array CardDef := #[
  abyssalPersecutor, accessTunnel, ancientTomb, andurilNarsilReforged,
  anger, anguishedUnmaking, aragornHornburgHero, aragornKingOfGondor,
  arborElf, arborealAlliance, arcaneDenial, arcaneSignet,
  archivistOfGondor, arwenWeaverOfHope, asceticism, ashBarrens,
  assembleTheEntmoot, banishingLight, banquetGuests, basaltMonolith,
  bastionProtector, battlefieldForge, beastWithin, beregondOfTheGuard,
  bilboBirthdayCelebrant, birdsOfParadise, blasphemousAct, bojukaBog,
  boonOfTheWishGiver, boromirGondorsHope, boseijuWhoSheltersAll, brushland,
  cabalCoffers, callForthTheTempest, callForAid, callForUnity,
  canopyVista, castleArdenvale, cavernOfSouls, cavernHoardDragon,
  championsOfMinasTirith, chokedEstuary, chromaticLantern, clifftopRetreat,
  cloudstoneCurio, colossalWhale, combatCelebrant, commandTower,
  commandersSphere, consider, corsairsOfUmbar, courageousResolve,
  courtOfIre, crownOfGondor, crumblingNecropolis, cryptIncursion,
  cultivate, cirdanTheShipwright, dawnOfHope, dearlyDeparted,
  decreeOfPain, deepAnalysis, denethorStoneSeer, desertedTemple,
  desolateLighthouse, devastationTide, diabolicIntent, doorOfDestinies,
  doranTheSiegeTower, dragonskullSummit, drownedCatacomb, duskDawn,
  earthquake, elrondOfTheWhiteCouncil, elvishArchdruid, elvishHarbinger,
  elvishMystic, elvishPiper, elvishVisionary, elvishWarmaster,
  ensnaringBridge, erestorOfTheCouncil, essenceWarden, everflowingChalice,
  evolvingWilds, exoticOrchard, explore, extractFromDarkness,
  factOrFiction, faithlessLooting, faramirStewardOfGondor, farhavenElf,
  farmerCotton, farseek, fealtyToTheRealm, feastingHobbit,
  feedTheSwarm, fellBeastOfMordor, fellBeastsShriek, fellTheMighty,
  fieldOfRuin, fieldTestedFryingPan, fiendHunter, flamerushRider,
  floodedGrove, forbiddenAlchemy, forebodingRuins, forthEorlingas,
  fortifiedVillage, frodoAdventurousHobbit, frontierWarmonger, frontlineMedic,
  frostboilSnarl, fumigate, furycalmSnarl, galadhrimAmbush,
  galadhrimBrigade, galadrielSDismissal, galadrielElvenQueen, galadrielLightOfValinor,
  gandalfOfTheSecretFire, gandalfWestwardVoyager, gemstoneCaverns, genesisWave,
  ghostQuarter, gildedGoose, gilraenDunedainProtector, gimliOfTheGlitteringCaves,
  gimlisRecklessMight, glacialFortress, goForTheThroat, goblinCratermaker,
  goblinDarkDwellers, gollumObsessedStalker, graypeltRefuge, greatOakGuardian,
  greyHostReinforcements, growthSpiral, grimaSarumanSFootman, guttersnipe,
  gwaihirGreatestOfTheEagles, haldirLorienLieutenant, hammerheim, harmonize,
  harshMentor, heirloomBlade, heraldsHorn, heroicIntervention,
  hinterlandHarbor, hithlainRope, homewardPath, horizonCanopy,
  hornetQueen, hostageTaker, humbleDefector, inTheDarknessBindThem,
  increasingDevotion, infernoTitan, inscriptionOfAbundance, isengardUnleashed,
  ishkanahGrafwidow, isolatedChapel, karakas, kenrithTheReturnedKing,
  knollspineDragon, korHaven, languish, learnFromThePast,
  legolasGreenleaf, legolassQuickReflexes, lidlessGaze, lightningGreaves,
  lignify, livingDeath, lobeliaDefenderOfBagEnd, lonelySandbar,
  lordOfTheNazgul, lossarnachCaptain, lothlorienBlade, marshalsAnthem,
  mentorOfTheMeek, mercilessExecutioner, merryWardenOfIsengard, minamoSchoolAtWatersEdge,
  minasMorgulDarkFortress, mindStone, mirkwoodElk, mirkwoodTrapper,
  mistsOfLorien, modelOfUnity, monstrosityOfTheLake, mordorOnTheMarch,
  moriaScavenger, mortify, motivatedPony, mouthOfRonom,
  murmuringBosk, myriadLandscape, mysticConfluence, nazgulBattleMace,
  necroblossomSnarl, nightsWhisper, notionThief, oathOfEorl,
  oboroPalaceInTheClouds, ofHerbsAndStewedRabbit, olorinsSearingLight, opt,
  orchardStrider, orcishSiegemaster, overwhelmingStampede, pactOfNegation,
  palaceJailer, paradiseDruid, pathOfAncestry, pathToExile,
  pillarOfTheParuns, pippinWardenOfIsengard, pleaForPower, portTown,
  prairieStream, preordain, pristineTalisman, prizePig,
  prosperousInnkeeper, radagastWizardOfWilds, raiseThePalisade, rallyTheGaladhrim,
  rammasEchorAncientShield, rampagingWarMammoth, rampantGrowth, rapaciousGuest,
  realmSeekers, reanimate, reclamationSage, reflectingPool,
  rejuvenatingSprings, relicOfSauron, revengeOfRavens, ridersOfRohan,
  ringsOfBrighthearth, riverKelpie, roguesPassage, rohirrimChargers,
  sailIntoTheWest, samLoyalAttendant, sandsteppeCitadel, sanguineBond,
  sarumanTheWhiteHand, sauronLordOfTheRings, savvyHunter, scatteredGroves,
  scouredBarrens, scourgeOfTheThrone, seasonsPast, secludedCourtyard,
  secondHarvest, seedsOfRenewal, selflessSquire, shadowspear,
  sharedAnimosity, shelobDreadWeaver, shineshadowSnarl, shinkaTheBloodsoakedKeep,
  shinyImpetus, siegeGangCommander, smolderingMarsh, solRing,
  songOfEarendil, sorcerousSquall, soulsAttendant, stonehewerGiant,
  subjugateTheHobbits, sulfurFalls, sulfurousSprings, summonsOfSaruman,
  sunkenHollow, sunpetalGrove, sunsetRevelry, supremeVerdict,
  swanSong, swordOfHearthAndHome, swordOfTheAnimist, swordsToPlowshares,
  sylvanOffering, sylvanTutor, talismanOfConviction, talismanOfProgress,
  tauntFromTheRampart, temptWithDiscovery, terramorphicExpanse, theBalrogOfMoria,
  theBlackGate, theGaffer, theGreatHenge, theOzolith,
  thornOfAmethyst, thornwoodFalls, thoughtVessel, thrillOfPossibility,
  throneOfTheHighCity, timberProtector, tirelessProvisioner, tooGreedilyTooDeep,
  toxicDeluge, tradingPost, tranquilCove, tranquilThicket,
  trapTheTrespassers, travelThroughCaradhras, treasureNabber, treebeardGraciousHost,
  unbreakableFormation, undergroundRiver, urborg, urborgTombOfYawgmoth,
  vanquishersBanner, vergeRangers, villageBellRinger, vineglimmerSnarl,
  visionsOfGlory, wakeTheDragon, wasteland, wayfarersBauble,
  weatheredWayfarer, wellOfLostDreams, whispersilkCloak, windScarredCrag,
  windbriskHeights, windswiftSlice, witchKingSkyScourge, woodElves,
  woodfallPrimus, woodlandCemetery, woodlandStream, wornPowerstone,
  worship, yavimayaCradleOfGrowth, zealousConscripts, eomerKingOfRohan,
  eowynShieldmaiden
]

end Mtg.Engine.Catalog
