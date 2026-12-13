import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Final Fantasy: Through the Ages catalog

Oracle characteristics for every unique card in
*FINAL FANTASY: Through the Ages* (FCA). Each new card is defined by its
official Gatherer Oracle text, and every rules line is modeled: no card keeps
a line as printed text. Reprints already defined in earlier catalog modules
are reused directly.

Source: Gatherer set `FCA` (https://gatherer.wizards.com/sets/FCA; 64 English
cards: 21 reprints and 43 new cards). When Scryfall does not match Gatherer,
Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def adelineResplendentCathar : CardDef :=
  fromOracle [
    "Adeline, Resplendent Cathar",
    "{1}{W}{W}",
    "Legendary Creature — Human Knight",
    "*/4",
    "Vigilance",
    "Adeline's power is equal to the number of creatures you control.",
    "Whenever you attack, for each opponent, create a 1/1 white Human creature token that's tapped and attacking that player or a planeswalker they control."
  ]

def ancientCopperDragon : CardDef :=
  fromOracle [
    "Ancient Copper Dragon",
    "{4}{R}{R}",
    "Creature — Elder Dragon",
    "6/5",
    "Flying",
    "Whenever this creature deals combat damage to a player, roll a d20. You create a number of Treasure tokens equal to the result."
  ]

def atraxaGrandUnifier : CardDef :=
  fromOracle [
    "Atraxa, Grand Unifier",
    "{3}{G}{W}{U}{B}",
    "Legendary Creature — Phyrexian Angel",
    "7/7",
    "Flying, vigilance, deathtouch, lifelink",
    "When Atraxa enters, reveal the top ten cards of your library. For each card type, you may put a card of that type from among the revealed cards into your hand. Put the rest on the bottom of your library in a random order. (Artifact, battle, creature, enchantment, instant, land, planeswalker, and sorcery are card types.)"
  ]

def azusaLostButSeeking : CardDef :=
  fromOracle [
    "Azusa, Lost but Seeking",
    "{2}{G}",
    "Legendary Creature — Human Monk",
    "1/2",
    "You may play two additional lands on each of your turns."
  ]

def bolassCitadel : CardDef :=
  fromOracle [
    "Bolas's Citadel",
    "{3}{B}{B}{B}",
    "Legendary Artifact",
    "You may look at the top card of your library any time.",
    "You may play lands and cast spells from the top of your library. If you cast a spell this way, pay life equal to its mana value rather than pay its mana cost.",
    "{T}, Sacrifice ten nonland permanents: Each opponent loses 10 life."
  ]

def bruseTarlBoorishHerder : CardDef :=
  fromOracle [
    "Bruse Tarl, Boorish Herder",
    "{2}{R}{W}",
    "Legendary Creature — Human Ally",
    "3/3",
    "Whenever Bruse Tarl enters or attacks, target creature you control gains double strike and lifelink until end of turn.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def captainLanneryStorm : CardDef :=
  fromOracle [
    "Captain Lannery Storm",
    "{2}{R}",
    "Legendary Creature — Human Pirate",
    "2/2",
    "Haste",
    "Whenever Captain Lannery Storm attacks, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Whenever you sacrifice a Treasure, Captain Lannery Storm gets +1/+0 until end of turn."
  ]

def carpetOfFlowers : CardDef :=
  fromOracle [
    "Carpet of Flowers",
    "{G}",
    "Enchantment",
    "At the beginning of each of your main phases, if you haven't added mana with this ability this turn, you may add X mana of any one color, where X is the number of Islands target opponent controls."
  ]

def danithaCapashenParagon : CardDef :=
  fromOracle [
    "Danitha Capashen, Paragon",
    "{2}{W}",
    "Legendary Creature — Human Knight",
    "2/2",
    "First strike, vigilance, lifelink",
    "Aura and Equipment spells you cast cost {1} less to cast."
  ]

def diabolicIntent : CardDef :=
  fromOracle [
    "Diabolic Intent",
    "{1}{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Search your library for a card, put that card into your hand, then shuffle."
  ]

def dovinsVeto : CardDef :=
  fromOracle [
    "Dovin's Veto",
    "{W}{U}",
    "Instant",
    "This spell can't be countered.",
    "Counter target noncreature spell."
  ]

def fatalPush : CardDef :=
  fromOracle [
    "Fatal Push",
    "{B}",
    "Instant",
    "Destroy target creature if it has mana value 2 or less.",
    "Revolt — Destroy that creature if it has mana value 4 or less instead if a permanent left the battlefield under your control this turn."
  ]

def fynnTheFangbearer : CardDef :=
  fromOracle [
    "Fynn, the Fangbearer",
    "{1}{G}",
    "Legendary Creature — Human Warrior",
    "1/3",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "Whenever a creature you control with deathtouch deals combat damage to a player, that player gets two poison counters. (A player with ten or more poison counters loses the game.)"
  ]

def gixYawgmothPraetor : CardDef :=
  fromOracle [
    "Gix, Yawgmoth Praetor",
    "{1}{B}{B}",
    "Legendary Creature — Phyrexian Praetor",
    "3/3",
    "Whenever a creature deals combat damage to one of your opponents, its controller may pay 1 life. If they do, they draw a card.",
    "{4}{B}{B}{B}, Discard X cards: Exile the top X cards of target opponent's library. You may play lands and cast spells from among cards exiled this way without paying their mana costs."
  ]

def godoBanditWarlord : CardDef :=
  fromOracle [
    "Godo, Bandit Warlord",
    "{5}{R}",
    "Legendary Creature — Human Barbarian",
    "3/3",
    "When Godo enters, you may search your library for an Equipment card, put it onto the battlefield, then shuffle.",
    "Whenever Godo attacks for the first time each turn, untap it and all Samurai you control. After this phase, there is an additional combat phase."
  ]

def inallaArchmageRitualist : CardDef :=
  fromOracle [
    "Inalla, Archmage Ritualist",
    "{2}{U}{B}{R}",
    "Legendary Creature — Human Wizard",
    "4/5",
    "Eminence — Whenever another nontoken Wizard you control enters, if Inalla is in the command zone or on the battlefield, you may pay {1}. If you do, create a token that's a copy of that Wizard. The token gains haste. Exile it at the beginning of the next end step.",
    "Tap five untapped Wizards you control: Target player loses 7 life."
  ]

def ishaiOjutaiDragonspeaker : CardDef :=
  fromOracle [
    "Ishai, Ojutai Dragonspeaker",
    "{2}{W}{U}",
    "Legendary Creature — Bird Monk",
    "1/1",
    "Flying",
    "Whenever an opponent casts a spell, put a +1/+1 counter on Ishai.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def jodahTheUnifier : CardDef :=
  fromOracle [
    "Jodah, the Unifier",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Human Wizard",
    "5/5",
    "Legendary creatures you control get +X/+X, where X is the number of legendary creatures you control.",
    "Whenever you cast a legendary spell from your hand, exile cards from the top of your library until you exile a legendary nonland card with lesser mana value. You may cast that card without paying its mana cost. Put the rest on the bottom of your library in a random order."
  ]

def krrikSonOfYawgmoth : CardDef :=
  fromOracle [
    "K'rrik, Son of Yawgmoth",
    "{4}{B/P}{B/P}{B/P}",
    "Legendary Creature — Phyrexian Horror Minion",
    "2/2",
    "({B/P} can be paid with either {B} or 2 life.)",
    "Lifelink",
    "For each {B} in a cost, you may pay 2 life rather than pay that mana.",
    "Whenever you cast a black spell, put a +1/+1 counter on K'rrik."
  ]

def kinnanBonderProdigy : CardDef :=
  fromOracle [
    "Kinnan, Bonder Prodigy",
    "{G}{U}",
    "Legendary Creature — Human Druid",
    "2/2",
    "Whenever you tap a nonland permanent for mana, add one mana of any type that permanent produced.",
    "{5}{G}{U}: Look at the top five cards of your library. You may put a non-Human creature card from among them onto the battlefield. Put the rest on the bottom of your library in a random order."
  ]

def kraumLudevicsOpus : CardDef :=
  fromOracle [
    "Kraum, Ludevic's Opus",
    "{3}{U}{R}",
    "Legendary Creature — Zombie Horror",
    "4/4",
    "Flying, haste",
    "Whenever an opponent casts their second spell each turn, draw a card.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def lightUpTheStage : CardDef :=
  fromOracle [
    "Light Up the Stage",
    "{2}{R}",
    "Sorcery",
    "Spectacle {R} (You may cast this spell for its spectacle cost rather than its mana cost if an opponent lost life this turn.)",
    "Exile the top two cards of your library. Until the end of your next turn, you may play those cards."
  ]

def mizzixsMastery : CardDef :=
  fromOracle [
    "Mizzix's Mastery",
    "{3}{R}",
    "Sorcery",
    "Exile target card that's an instant or sorcery from your graveyard. For each card exiled this way, copy it, and you may cast the copy without paying its mana cost. Exile Mizzix's Mastery.",
    "Overload {5}{R}{R}{R} (You may cast this spell for its overload cost. If you do, change \"target\" in its text to \"each.\")"
  ]

def nyxbloomAncient : CardDef :=
  fromOracle [
    "Nyxbloom Ancient",
    "{4}{G}{G}{G}",
    "Enchantment Creature — Elemental",
    "5/5",
    "Trample",
    "If you tap a permanent for mana, it produces three times as much of that mana instead."
  ]

def primevalTitan : CardDef :=
  fromOracle [
    "Primeval Titan",
    "{4}{G}{G}",
    "Creature — Giant",
    "6/6",
    "Trample",
    "Whenever this creature enters or attacks, you may search your library for up to two land cards, put them onto the battlefield tapped, then shuffle."
  ]

def purphorosGodOfTheForge : CardDef :=
  fromOracle [
    "Purphoros, God of the Forge",
    "{3}{R}",
    "Legendary Enchantment Creature — God",
    "6/5",
    "Indestructible",
    "As long as your devotion to red is less than five, Purphoros isn't a creature.",
    "Whenever another creature you control enters, Purphoros deals 2 damage to each opponent.",
    "{2}{R}: Creatures you control get +1/+0 until end of turn."
  ]

def ragavanNimblePilferer : CardDef :=
  fromOracle [
    "Ragavan, Nimble Pilferer",
    "{R}",
    "Legendary Creature — Monkey Pirate",
    "2/1",
    "Whenever Ragavan deals combat damage to a player, create a Treasure token and exile the top card of that player's library. Until end of turn, you may cast that card.",
    "Dash {1}{R} (You may cast this spell for its dash cost. If you do, it gains haste, and it's returned from the battlefield to its owner's hand at the beginning of the next end step.)"
  ]

def rangerCaptainOfEos : CardDef :=
  fromOracle [
    "Ranger-Captain of Eos",
    "{1}{W}{W}",
    "Creature — Human Soldier Ranger",
    "3/3",
    "When this creature enters, you may search your library for a creature card with mana value 1 or less, reveal it, put it into your hand, then shuffle.",
    "Sacrifice this creature: Your opponents can't cast noncreature spells this turn."
  ]

def rhysticStudy : CardDef :=
  fromOracle [
    "Rhystic Study",
    "{2}{U}",
    "Enchantment",
    "Whenever an opponent casts a spell, you may draw a card unless that player pays {1}."
  ]

def smugglersCopter : CardDef :=
  fromOracle [
    "Smuggler's Copter",
    "{2}",
    "Artifact — Vehicle",
    "3/3",
    "Flying",
    "Whenever this Vehicle attacks or blocks, you may draw a card. If you do, discard a card.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def strixhavenStadium : CardDef :=
  fromOracle [
    "Strixhaven Stadium",
    "{3}",
    "Artifact",
    "{T}: Add {C}. Put a point counter on this artifact.",
    "Whenever a creature deals combat damage to you, remove a point counter from this artifact.",
    "Whenever a creature you control deals combat damage to an opponent, put a point counter on this artifact. Then if it has ten or more point counters on it, remove them all and that player loses the game."
  ]

def syrKonradTheGrim : CardDef :=
  fromOracle [
    "Syr Konrad, the Grim",
    "{3}{B}{B}",
    "Legendary Creature — Human Knight",
    "5/4",
    "Whenever another creature dies, or a creature card is put into a graveyard from anywhere other than the battlefield, or a creature card leaves your graveyard, Syr Konrad deals 1 damage to each opponent.",
    "{1}{B}: Each player mills a card. (They each put the top card of their library into their graveyard.)"
  ]

def teferiMageOfZhalfir : CardDef :=
  fromOracle [
    "Teferi, Mage of Zhalfir",
    "{2}{U}{U}{U}",
    "Legendary Creature — Human Wizard",
    "3/4",
    "Flash",
    "Creature cards you own that aren't on the battlefield have flash.",
    "Each opponent can cast spells only any time they could cast a sorcery."
  ]

def traxosScourgeOfKroog : CardDef :=
  fromOracle [
    "Traxos, Scourge of Kroog",
    "{4}",
    "Legendary Artifact Creature — Dragon Construct",
    "7/7",
    "Trample",
    "Traxos enters tapped and doesn't untap during your untap step.",
    "Whenever you cast a historic spell, untap Traxos. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def tymnaTheWeaver : CardDef :=
  fromOracle [
    "Tymna the Weaver",
    "{1}{W}{B}",
    "Legendary Creature — Human Cleric",
    "2/2",
    "Lifelink",
    "At the beginning of each of your postcombat main phases, you may pay X life, where X is the number of opponents that were dealt combat damage this turn. If you do, draw X cards.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def urzaLordHighArtificer : CardDef :=
  fromOracle [
    "Urza, Lord High Artificer",
    "{2}{U}{U}",
    "Legendary Creature — Human Artificer",
    "1/4",
    "When Urza enters, create a 0/0 colorless Construct artifact creature token with \"This token gets +1/+1 for each artifact you control.\"",
    "Tap an untapped artifact you control: Add {U}.",
    "{5}: Shuffle your library, then exile the top card. Until end of turn, you may play that card without paying its mana cost."
  ]

def varragothBloodskySire : CardDef :=
  fromOracle [
    "Varragoth, Bloodsky Sire",
    "{2}{B}",
    "Legendary Creature — Demon Rogue",
    "2/3",
    "Deathtouch",
    "Boast — {1}{B}: Target player searches their library for a card, then shuffles and puts that card on top. (Activate only if this creature attacked this turn and only once each turn.)"
  ]

def venserShaperSavant : CardDef :=
  fromOracle [
    "Venser, Shaper Savant",
    "{2}{U}{U}",
    "Legendary Creature — Human Wizard",
    "2/2",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "When Venser enters, return target spell or permanent to its owner's hand."
  ]

def vialSmasherTheFierce : CardDef :=
  fromOracle [
    "Vial Smasher the Fierce",
    "{1}{B}{R}",
    "Legendary Creature — Goblin Berserker",
    "2/3",
    "Whenever you cast your first spell each turn, choose an opponent at random. Vial Smasher deals damage equal to that spell's mana value to that player or a planeswalker that player controls.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def wallOfOmens : CardDef :=
  fromOracle [
    "Wall of Omens",
    "{1}{W}",
    "Creature — Wall",
    "0/4",
    "Defender",
    "When this creature enters, draw a card."
  ]

def winotaJoinerOfForces : CardDef :=
  fromOracle [
    "Winota, Joiner of Forces",
    "{2}{R}{W}",
    "Legendary Creature — Human Warrior",
    "4/4",
    "Whenever a non-Human creature you control attacks, look at the top six cards of your library. You may put a Human creature card from among them onto the battlefield tapped and attacking. It gains indestructible until end of turn. Put the rest of the cards on the bottom of your library in a random order."
  ]

def yawgmothThranPhysician : CardDef :=
  fromOracle [
    "Yawgmoth, Thran Physician",
    "{2}{B}{B}",
    "Legendary Creature — Human Cleric",
    "2/4",
    "Protection from Humans",
    "Pay 1 life, Sacrifice another creature: Put a -1/-1 counter on up to one target creature and draw a card.",
    "{B}{B}, Discard a card: Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def yurikoTheTigersShadow : CardDef :=
  fromOracle [
    "Yuriko, the Tiger's Shadow",
    "{1}{U}{B}",
    "Legendary Creature — Human Ninja",
    "1/3",
    "Commander ninjutsu {U}{B} ({U}{B}, Return an unblocked attacker you control to hand: Put this card onto the battlefield from your hand or the command zone tapped and attacking.)",
    "Whenever a Ninja you control deals combat damage to a player, reveal the top card of your library and put that card into your hand. Each opponent loses life equal to that card's mana value."
  ]

/-- Every unique card in *FINAL FANTASY: Through the Ages* (FCA). -/
@[irreducible, noinline] def finalFantasyThroughTheAgesCards : Array CardDef := #[
  adelineResplendentCathar,
  akromasWill,
  ancientCopperDragon,
  atraxaGrandUnifier,
  azusaLostButSeeking,
  bolassCitadel,
  brainstorm,
  bruseTarlBoorishHerder,
  captainLanneryStorm,
  carpetOfFlowers,
  chromaticLantern,
  commandBeacon,
  counterspell,
  crypticCommand,
  danithaCapashenParagon,
  darkRitual,
  deadlyDispute,
  diabolicIntent,
  dovinsVeto,
  farseek,
  fatalPush,
  fynnTheFangbearer,
  gixYawgmothPraetor,
  godoBanditWarlord,
  inallaArchmageRitualist,
  ishaiOjutaiDragonspeaker,
  isshinTwoHeavensAsOne,
  jodahTheUnifier,
  krrikSonOfYawgmoth,
  kenrithTheReturnedKing,
  kinnanBonderProdigy,
  kraumLudevicsOpus,
  laboratoryManiac,
  lightUpTheStage,
  lightningBolt,
  loranOfTheThirdPath,
  mangaraTheDiplomat,
  mizzixsMastery,
  muldrothaTheGravetide,
  najeelaTheBladeBlossom,
  naturesClaim,
  nyxbloomAncient,
  primevalTitan,
  purphorosGodOfTheForge,
  ragavanNimblePilferer,
  rangerCaptainOfEos,
  rhysticStudy,
  smugglersCopter,
  sramSeniorEdificer,
  strixhavenStadium,
  strokeOfMidnight,
  syrKonradTheGrim,
  teferiMageOfZhalfir,
  thrasiosTritonHero,
  traxosScourgeOfKroog,
  tymnaTheWeaver,
  urzaLordHighArtificer,
  varragothBloodskySire,
  venserShaperSavant,
  vialSmasherTheFierce,
  wallOfOmens,
  winotaJoinerOfForces,
  yawgmothThranPhysician,
  yurikoTheTigersShadow
]

end Mtg.Engine.Catalog
