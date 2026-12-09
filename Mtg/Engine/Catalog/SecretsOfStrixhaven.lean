import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.StarTrekCommander

/-!
# Secrets of Strixhaven catalog

Oracle characteristics for every unique card in Secrets of Strixhaven (SOS).
Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined
in earlier catalog modules are reused directly.

Source: Gatherer set `SOS` (https://gatherer.wizards.com/sets/SOS; 368 English
printings deduplicating to 271 unique Oracle cards). When Scryfall does not
match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aberrantManawurm : CardDef :=
  fromOracle [
    "Aberrant Manawurm",
    "{3}{G}",
    "Creature — Wurm",
    "2/5",
    "Trample",
    "Whenever you cast an instant or sorcery spell, this creature gets +X/+0 until end of turn, where X is the amount of mana spent to cast that spell."
  ]

def abigalePoetLaureate : CardDef :=
  fromOracle [
    "Abigale, Poet Laureate",
    "{1}{W}{B}",
    "Legendary Creature — Bird Bard",
    "2/3",
    "Flying",
    "Whenever you cast a creature spell, Abigale becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Heroic Stanza",
    "{1}{W/B}",
    "Sorcery",
    "Put a +1/+1 counter on target creature."
  ]

def abstractPaintmage : CardDef :=
  fromOracle [
    "Abstract Paintmage",
    "{U}{U/R}{R}",
    "Creature — Djinn Sorcerer",
    "2/2",
    "At the beginning of your first main phase, add {U}{R}. Spend this mana only to cast instant and sorcery spells."
  ]

def additiveEvolution : CardDef :=
  fromOracle [
    "Additive Evolution",
    "{3}{G}{G}",
    "Enchantment",
    "When this enchantment enters, create a 0/0 green and blue Fractal creature token. Put three +1/+1 counters on it.",
    "At the beginning of combat on your turn, put a +1/+1 counter on target creature you control. It gains vigilance until end of turn."
  ]

def adventurousEater : CardDef :=
  fromOracle [
    "Adventurous Eater",
    "{2}{B}",
    "Creature — Human Warlock",
    "3/2",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Have a Bite",
    "{B}",
    "Sorcery",
    "Put a +1/+1 counter on target creature. You gain 1 life."
  ]

def ajanisResponse : CardDef :=
  fromOracle [
    "Ajani's Response",
    "{4}{W}",
    "Instant",
    "This spell costs {3} less to cast if it targets a tapped creature.",
    "Destroy target creature."
  ]

def ambitiousAugmenter : CardDef :=
  fromOracle [
    "Ambitious Augmenter",
    "{G}",
    "Creature — Turtle Wizard",
    "1/1",
    "Increment (Whenever you cast a spell, if the amount of mana you spent is greater than this creature's power or toughness, put a +1/+1 counter on this creature.)",
    "When this creature dies, if it had one or more counters on it, create a 0/0 green and blue Fractal creature token, then put this creature's counters on that token."
  ]

def ancestralAnger : CardDef :=
  fromOracle [
    "Ancestral Anger",
    "{R}",
    "Sorcery",
    "Target creature gains trample and gets +X/+0 until end of turn, where X is 1 plus the number of cards named Ancestral Anger in your graveyard.",
    "Draw a card."
  ]

def antiquitiesOnTheLoose : CardDef :=
  fromOracle [
    "Antiquities on the Loose",
    "{1}{W}{W}",
    "Sorcery",
    "Create two 2/2 red and white Spirit creature tokens. Then if this spell was cast from anywhere other than your hand, put a +1/+1 counter on each Spirit you control.",
    "Flashback {4}{W}{W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def appliedGeometry : CardDef :=
  fromOracle [
    "Applied Geometry",
    "{2}{G}{U}",
    "Sorcery",
    "Create a token that's a copy of target non-Aura permanent you control, except it's a 0/0 Fractal creature in addition to its other types. Put six +1/+1 counters on it."
  ]

def arcaneOmens : CardDef :=
  fromOracle [
    "Arcane Omens",
    "{4}{B}",
    "Sorcery",
    "Converge — Target player discards X cards, where X is the number of colors of mana spent to cast this spell."
  ]

def archaicsAgony : CardDef :=
  fromOracle [
    "Archaic's Agony",
    "{4}{R}",
    "Sorcery",
    "Converge — Archaic's Agony deals X damage to target creature, where X is the number of colors of mana spent to cast this spell. Exile cards from the top of your library equal to the excess damage dealt to that creature this way. You may play those cards until the end of your next turn."
  ]

def arkOfHunger : CardDef :=
  fromOracle [
    "Ark of Hunger",
    "{2}{R}{W}",
    "Artifact",
    "Whenever one or more cards leave your graveyard, this artifact deals 1 damage to each opponent and you gain 1 life.",
    "{T}: Mill a card. You may play that card this turn."
  ]

def arnynDeathbloomBotanist : CardDef :=
  fromOracle [
    "Arnyn, Deathbloom Botanist",
    "{2}{B}",
    "Legendary Creature — Vampire Druid",
    "2/2",
    "Deathtouch",
    "Whenever a creature you control with power or toughness 1 or less dies, target opponent loses 2 life and you gain 2 life."
  ]

def artisticProcess : CardDef :=
  fromOracle [
    "Artistic Process",
    "{3}{R}{R}",
    "Sorcery",
    "Choose one —",
    "• Artistic Process deals 6 damage to target creature.",
    "• Artistic Process deals 2 damage to each creature you don't control.",
    "• Create a 3/3 blue and red Elemental creature token with flying. It gains haste until end of turn."
  ]

def ascendantDustspeaker : CardDef :=
  fromOracle [
    "Ascendant Dustspeaker",
    "{4}{W}",
    "Creature — Orc Cleric",
    "3/4",
    "Flying",
    "When this creature enters, put a +1/+1 counter on another target creature you control.",
    "At the beginning of combat on your turn, exile up to one target card from a graveyard."
  ]

def azizaMageTowerCaptain : CardDef :=
  fromOracle [
    "Aziza, Mage Tower Captain",
    "{R}{W}",
    "Legendary Creature — Djinn Sorcerer",
    "2/2",
    "Whenever you cast an instant or sorcery spell, you may tap three untapped creatures you control. If you do, copy that spell. You may choose new targets for the copy."
  ]

def banishingBetrayal : CardDef :=
  fromOracle [
    "Banishing Betrayal",
    "{1}{U}",
    "Instant",
    "Return target nonland permanent to its owner's hand. Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def bertaWiseExtrapolator : CardDef :=
  fromOracle [
    "Berta, Wise Extrapolator",
    "{2}{G}{U}",
    "Legendary Creature — Frog Druid",
    "1/4",
    "Increment (Whenever you cast a spell, if the amount of mana you spent is greater than this creature's power or toughness, put a +1/+1 counter on this creature.)",
    "Whenever one or more +1/+1 counters are put on Berta, add one mana of any color.",
    "{X}, {T}: Create a 0/0 green and blue Fractal creature token and put X +1/+1 counters on it."
  ]

def biblioplexTomekeeper : CardDef :=
  fromOracle [
    "Biblioplex Tomekeeper",
    "{4}",
    "Artifact Creature — Construct",
    "3/4",
    "When this creature enters, choose up to one —",
    "• Target creature becomes prepared. (Only creatures with prepare spells can become prepared.)",
    "• Target creature becomes unprepared."
  ]

def blazingFiresinger : CardDef :=
  fromOracle [
    "Blazing Firesinger",
    "{2}{R}",
    "Creature — Dwarf Bard",
    "2/3",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Seething Song",
    "{2}{R}",
    "Instant",
    "Add {R}{R}{R}{R}{R}."
  ]

def blechLoafingPest : CardDef :=
  fromOracle [
    "Blech, Loafing Pest",
    "{1}{B}{G}",
    "Legendary Creature — Pest",
    "3/4",
    "Whenever you gain life, put a +1/+1 counter on each Pest, Bat, Insect, Snake, and Spider you control."
  ]

def bogwaterLumaret : CardDef :=
  fromOracle [
    "Bogwater Lumaret",
    "{B}{G}",
    "Creature — Spirit Frog",
    "2/2",
    "Whenever this creature or another creature you control enters, you gain 1 life."
  ]

def borrowedKnowledge : CardDef :=
  fromOracle [
    "Borrowed Knowledge",
    "{2}{R}{W}",
    "Sorcery",
    "Choose one —",
    "• Discard your hand, then draw cards equal to the number of cards in target opponent's hand.",
    "• Discard your hand, then draw cards equal to the number of cards discarded this way."
  ]

def brushOff : CardDef :=
  fromOracle [
    "Brush Off",
    "{2}{U}{U}",
    "Instant",
    "This spell costs {1}{U} less to cast if it targets an instant or sorcery spell.",
    "Counter target spell."
  ]

def burrogBanemaker : CardDef :=
  fromOracle [
    "Burrog Banemaker",
    "{B}",
    "Creature — Frog Warlock",
    "1/1",
    "Deathtouch",
    "{1}{B}: This creature gets +1/+1 until end of turn."
  ]

def burrogBarrage : CardDef :=
  fromOracle [
    "Burrog Barrage",
    "{1}{G}",
    "Instant",
    "Target creature you control gets +1/+0 until end of turn if you've cast another instant or sorcery spell this turn. Then it deals damage equal to its power to up to one target creature an opponent controls."
  ]

def campusComposer : CardDef :=
  fromOracle [
    "Campus Composer",
    "{3}{U}",
    "Creature — Merfolk Bard",
    "3/4",
    "Ward {2}",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Aqueous Aria",
    "{4}{U}",
    "Sorcery",
    "Create a 3/3 blue and red Elemental creature token with flying."
  ]

def cauldronOfEssence : CardDef :=
  fromOracle [
    "Cauldron of Essence",
    "{1}{B}{G}",
    "Artifact",
    "Whenever a creature you control dies, each opponent loses 1 life and you gain 1 life.",
    "{1}{B}{G}, {T}, Sacrifice a creature: Return target creature card from your graveyard to the battlefield. Activate only as a sorcery."
  ]

def chargingStrifeknight : CardDef :=
  fromOracle [
    "Charging Strifeknight",
    "{2}{R}",
    "Creature — Spirit Knight",
    "3/3",
    "Haste",
    "{T}, Discard a card: Draw a card."
  ]

def chaseInspiration : CardDef :=
  fromOracle [
    "Chase Inspiration",
    "{U}",
    "Instant",
    "Target creature you control gets +0/+3 and gains hexproof until end of turn. (It can't be the target of spells or abilities your opponents control.)"
  ]

def cheerfulOsteomancer : CardDef :=
  fromOracle [
    "Cheerful Osteomancer",
    "{3}{B}",
    "Creature — Orc Warlock",
    "4/2",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Raise Dead",
    "{B}",
    "Sorcery",
    "Return target creature card from your graveyard to your hand."
  ]

def chelonianTackle : CardDef :=
  fromOracle [
    "Chelonian Tackle",
    "{2}{G}",
    "Sorcery",
    "Target creature you control gets +0/+10 until end of turn. Then it fights up to one target creature an opponent controls. (Each deals damage equal to its power to the other.)"
  ]

def choreographedSparks : CardDef :=
  fromOracle [
    "Choreographed Sparks",
    "{R}{R}",
    "Instant",
    "This spell can't be copied.",
    "Choose one or both —",
    "• Copy target instant or sorcery spell you control. You may choose new targets for the copy.",
    "• Copy target creature spell you control. The copy gains haste and \"At the beginning of the end step, sacrifice this token.\""
  ]

def colorstormStallion : CardDef :=
  fromOracle [
    "Colorstorm Stallion",
    "{1}{U}{R}",
    "Creature — Elemental Horse",
    "3/3",
    "Ward {1}, haste",
    "Opus — Whenever you cast an instant or sorcery spell, this creature gets +1/+1 until end of turn. If five or more mana was spent to cast that spell, create a token that's a copy of this creature."
  ]

def colossusOfTheBloodAge : CardDef :=
  fromOracle [
    "Colossus of the Blood Age",
    "{4}{R}{W}",
    "Artifact Creature — Construct",
    "6/6",
    "When this creature enters, it deals 3 damage to each opponent and you gain 3 life.",
    "When this creature dies, discard any number of cards, then draw that many cards plus one."
  ]

def comfortingCounsel : CardDef :=
  fromOracle [
    "Comforting Counsel",
    "{1}{G}",
    "Enchantment",
    "Whenever you gain life, put a growth counter on this enchantment.",
    "As long as there are five or more growth counters on this enchantment, creatures you control get +3/+3."
  ]

def conciliatorsDuelist : CardDef :=
  fromOracle [
    "Conciliator's Duelist",
    "{W}{W}{B}{B}",
    "Creature — Kor Warlock",
    "4/3",
    "When this creature enters, draw a card. Each player loses 1 life.",
    "Repartee — Whenever you cast an instant or sorcery spell that targets a creature, exile up to one target creature. Return that card to the battlefield under its owner's control at the beginning of the next end step."
  ]

def costOfBrilliance : CardDef :=
  fromOracle [
    "Cost of Brilliance",
    "{2}{B}",
    "Sorcery",
    "Target player draws two cards and loses 2 life. Put a +1/+1 counter on up to one target creature."
  ]

def cuboidColony : CardDef :=
  fromOracle [
    "Cuboid Colony",
    "{G}{U}",
    "Creature — Insect",
    "1/1",
    "Flash",
    "Flying, trample",
    "Increment (Whenever you cast a spell, if the amount of mana you spent is greater than this creature's power or toughness, put a +1/+1 counter on this creature.)"
  ]

def daydream : CardDef :=
  fromOracle [
    "Daydream",
    "{W}",
    "Sorcery",
    "Exile target creature you control, then return that card to the battlefield under its owner's control with a +1/+1 counter on it.",
    "Flashback {2}{W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def deathcapGlade : CardDef :=
  fromOracle [
    "Deathcap Glade",
    "Land",
    "This land enters tapped unless you control two or more other lands.",
    "{T}: Add {B} or {G}."
  ]

def decorumDissertation : CardDef :=
  fromOracle [
    "Decorum Dissertation",
    "{3}{B}{B}",
    "Sorcery — Lesson",
    "Target player draws two cards and loses 2 life.",
    "Paradigm (Then exile this spell. After you first resolve a spell with this name, you may cast a copy of it from exile without paying its mana cost at the beginning of each of your first main phases.)"
  ]

def delugeVirtuoso : CardDef :=
  fromOracle [
    "Deluge Virtuoso",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/2",
    "When this creature enters, tap target creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Opus — Whenever you cast an instant or sorcery spell, this creature gets +1/+1 until end of turn. If five or more mana was spent to cast that spell, this creature gets +2/+2 until end of turn instead."
  ]

def diaryOfDreams : CardDef :=
  fromOracle [
    "Diary of Dreams",
    "{2}",
    "Artifact — Book",
    "Whenever you cast an instant or sorcery spell, put a page counter on this artifact.",
    "{5}, {T}: Draw a card. This ability costs {1} less to activate for each page counter on this artifact."
  ]

def digSiteInventory : CardDef :=
  fromOracle [
    "Dig Site Inventory",
    "{W}",
    "Sorcery",
    "Put a +1/+1 counter on target creature you control. It gains vigilance until end of turn.",
    "Flashback {W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def dinasGuidance : CardDef :=
  fromOracle [
    "Dina's Guidance",
    "{1}{B}{G}",
    "Instant",
    "Search your library for a creature card, reveal it, put it into your hand or graveyard, then shuffle."
  ]

def dissectionPractice : CardDef :=
  fromOracle [
    "Dissection Practice",
    "{B}",
    "Instant",
    "Target opponent loses 1 life and you gain 1 life.",
    "Up to one target creature gets +1/+1 until end of turn.",
    "Up to one target creature gets -1/-1 until end of turn."
  ]

def divergentEquation : CardDef :=
  fromOracle [
    "Divergent Equation",
    "{X}{X}{U}",
    "Instant",
    "Return up to X target instant and/or sorcery cards from your graveyard to your hand.",
    "Exile Divergent Equation."
  ]

def dreamrootCascade : CardDef :=
  fromOracle [
    "Dreamroot Cascade",
    "Land",
    "This land enters tapped unless you control two or more other lands.",
    "{T}: Add {G} or {U}."
  ]

def duelTactics : CardDef :=
  fromOracle [
    "Duel Tactics",
    "{R}",
    "Sorcery",
    "Duel Tactics deals 1 damage to target creature. It can't block this turn.",
    "Flashback {1}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def eagerGlyphmage : CardDef :=
  fromOracle [
    "Eager Glyphmage",
    "{3}{W}",
    "Creature — Cat Cleric",
    "3/3",
    "When this creature enters, create a 1/1 white and black Inkling creature token with flying."
  ]

def echocastingSymposium : CardDef :=
  fromOracle [
    "Echocasting Symposium",
    "{4}{U}{U}",
    "Sorcery — Lesson",
    "Target player creates a token that's a copy of target creature you control.",
    "Paradigm (Then exile this spell. After you first resolve a spell with this name, you may cast a copy of it from exile without paying its mana cost at the beginning of each of your first main phases.)"
  ]

def efflorescence : CardDef :=
  fromOracle [
    "Efflorescence",
    "{2}{G}",
    "Instant",
    "Put two +1/+1 counters on target creature.",
    "Infusion — If you gained life this turn, that creature also gains trample and indestructible until end of turn."
  ]

def elementalMascot : CardDef :=
  fromOracle [
    "Elemental Mascot",
    "{1}{U}{R}",
    "Creature — Elemental Bird",
    "1/4",
    "Flying, vigilance",
    "Opus — Whenever you cast an instant or sorcery spell, this creature gets +1/+0 until end of turn. If five or more mana was spent to cast that spell, exile the top card of your library. You may play that card until the end of your next turn."
  ]

def eliteInterceptor : CardDef :=
  fromOracle [
    "Elite Interceptor",
    "{W}",
    "Creature — Human Wizard",
    "1/2",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Rejoinder",
    "{1}{W}",
    "Sorcery",
    "You may tap or untap target creature.",
    "Draw a card."
  ]

def embraceTheParadox : CardDef :=
  fromOracle [
    "Embrace the Paradox",
    "{3}{G}{U}",
    "Instant",
    "Draw three cards. You may put a land card from your hand onto the battlefield tapped."
  ]

def emeritusOfAbundance : CardDef :=
  fromOracle [
    "Emeritus of Abundance",
    "{2}{G}",
    "Creature — Elf Druid",
    "3/4",
    "Vigilance",
    "This creature enters prepared.",
    "Whenever this creature attacks, if you control eight or more lands, this creature becomes prepared.",
    "//PREP//",
    "Regrowth",
    "{1}{G}",
    "Sorcery",
    "Return target card from your graveyard to your hand."
  ]

def emeritusOfConflict : CardDef :=
  fromOracle [
    "Emeritus of Conflict",
    "{1}{R}",
    "Creature — Human Wizard",
    "2/2",
    "First strike",
    "Whenever you cast your third spell each turn, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Lightning Bolt",
    "{R}",
    "Instant",
    "Lightning Bolt deals 3 damage to any target."
  ]

def emeritusOfIdeation : CardDef :=
  fromOracle [
    "Emeritus of Ideation",
    "{3}{U}{U}",
    "Creature — Human Wizard",
    "5/5",
    "Flying, ward {2}",
    "This creature enters prepared.",
    "Whenever this creature attacks, you may exile eight cards from your graveyard. If you do, this creature becomes prepared.",
    "//PREP//",
    "Ancestral Recall",
    "{U}",
    "Instant",
    "Target player draws three cards."
  ]

def emeritusOfTruce : CardDef :=
  fromOracle [
    "Emeritus of Truce",
    "{1}{W}{W}",
    "Creature — Cat Cleric",
    "3/3",
    "When this creature enters, target player creates a 1/1 white and black Inkling creature token with flying. Then if an opponent controls more creatures than you, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Swords to Plowshares",
    "{W}",
    "Instant",
    "Exile target creature. Its controller gains life equal to its power."
  ]

def emeritusOfWoe : CardDef :=
  fromOracle [
    "Emeritus of Woe",
    "{3}{B}",
    "Creature — Vampire Warlock",
    "5/4",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "At the beginning of your end step, if two or more creatures died this turn, this creature becomes prepared.",
    "//PREP//",
    "Demonic Tutor",
    "{1}{B}",
    "Sorcery",
    "Search your library for a card, put that card into your hand, then shuffle."
  ]

def emilVastlandsRoamer : CardDef :=
  fromOracle [
    "Emil, Vastlands Roamer",
    "{2}{G}",
    "Legendary Creature — Elf Druid",
    "3/3",
    "Creatures you control with +1/+1 counters on them have trample.",
    "{4}{G}, {T}: Create a 0/0 green and blue Fractal creature token. Put X +1/+1 counters on it, where X is the number of differently named lands you control."
  ]

def encouragingAviator : CardDef :=
  fromOracle [
    "Encouraging Aviator",
    "{2}{U}",
    "Creature — Bird Wizard",
    "2/3",
    "Flying",
    "Whenever this creature attacks, it becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Jump",
    "{U}",
    "Instant",
    "Target creature gains flying until end of turn."
  ]

def endOfTheHunt : CardDef :=
  fromOracle [
    "End of the Hunt",
    "{1}{B}",
    "Sorcery",
    "Target opponent exiles a creature or planeswalker they control with the greatest mana value among creatures and planeswalkers they control."
  ]

def ennisDebateModerator : CardDef :=
  fromOracle [
    "Ennis, Debate Moderator",
    "{1}{W}",
    "Legendary Creature — Human Cleric",
    "1/1",
    "When Ennis enters, exile up to one other target creature you control. Return that card to the battlefield under its owner's control at the beginning of the next end step.",
    "At the beginning of your end step, if one or more cards were put into exile this turn, put a +1/+1 counter on Ennis."
  ]

def environmentalScientist : CardDef :=
  fromOracle [
    "Environmental Scientist",
    "{1}{G}",
    "Creature — Human Druid",
    "2/2",
    "When this creature enters, you may search your library for a basic land card, reveal it, put it into your hand, then shuffle."
  ]

def erode : CardDef :=
  fromOracle [
    "Erode",
    "{W}",
    "Instant",
    "Destroy target creature or planeswalker. Its controller may search their library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def essenceScatter : CardDef :=
  fromOracle [
    "Essence Scatter",
    "{1}{U}",
    "Instant",
    "Counter target creature spell."
  ]

def essenceknitScholar : CardDef :=
  fromOracle [
    "Essenceknit Scholar",
    "{B}{B/G}{G}",
    "Creature — Dryad Warlock",
    "3/1",
    "When this creature enters, create a 1/1 black and green Pest creature token with \"Whenever this token attacks, you gain 1 life.\"",
    "At the beginning of your end step, if a creature died under your control this turn, draw a card."
  ]

def eternalStudent : CardDef :=
  fromOracle [
    "Eternal Student",
    "{3}{B}",
    "Creature — Zombie Warlock",
    "4/2",
    "{1}{B}, Exile this card from your graveyard: Create two 1/1 white and black Inkling creature tokens with flying."
  ]

def exhibitionTidecaller : CardDef :=
  fromOracle [
    "Exhibition Tidecaller",
    "{U}",
    "Creature — Djinn Wizard",
    "0/2",
    "Opus — Whenever you cast an instant or sorcery spell, target player mills three cards. If five or more mana was spent to cast that spell, that player mills ten cards instead."
  ]

def expressiveFiredancer : CardDef :=
  fromOracle [
    "Expressive Firedancer",
    "{1}{R}",
    "Creature — Human Sorcerer",
    "2/2",
    "Opus — Whenever you cast an instant or sorcery spell, this creature gets +1/+1 until end of turn. If five or more mana was spent to cast that spell, this creature also gains double strike until end of turn."
  ]

def fieldsOfStrife : CardDef :=
  fromOracle [
    "Fields of Strife",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R} or {W}.",
    "{2}{R}{W}, {T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def fixWhatsBroken : CardDef :=
  fromOracle [
    "Fix What's Broken",
    "{2}{W}{B}",
    "Sorcery",
    "As an additional cost to cast this spell, pay X life.",
    "Return each artifact and creature card with mana value X from your graveyard to the battlefield."
  ]

def flashback : CardDef :=
  fromOracle [
    "Flashback",
    "{R}",
    "Instant",
    "Target instant or sorcery card in your graveyard gains flashback until end of turn. The flashback cost is equal to its mana cost. (You may cast that card from your graveyard for its flashback cost. Then exile it.)"
  ]

def flowState : CardDef :=
  fromOracle [
    "Flow State",
    "{1}{U}",
    "Sorcery",
    "Look at the top three cards of your library. Put one of them into your hand and the rest on the bottom of your library in any order. If there is an instant card and a sorcery card in your graveyard, instead put two of them into your hand and the rest on the bottom of your library in any order."
  ]

def followTheLumarets : CardDef :=
  fromOracle [
    "Follow the Lumarets",
    "{1}{G}",
    "Sorcery",
    "Infusion — Look at the top four cards of your library. You may reveal a creature or land card from among them and put it into your hand. If you gained life this turn, you may instead reveal two creature and/or land cards from among them and put them into your hand. Put the rest on the bottom of your library in a random order."
  ]

def foolishFate : CardDef :=
  fromOracle [
    "Foolish Fate",
    "{2}{B}",
    "Instant",
    "Destroy target creature.",
    "Infusion — If you gained life this turn, that creature's controller loses 3 life."
  ]

def forumNecroscribe : CardDef :=
  fromOracle [
    "Forum Necroscribe",
    "{5}{B}",
    "Creature — Troll Warlock",
    "5/4",
    "Ward—Discard a card.",
    "Repartee — Whenever you cast an instant or sorcery spell that targets a creature, return target creature card from your graveyard to the battlefield."
  ]

def forumOfAmity : CardDef :=
  fromOracle [
    "Forum of Amity",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W} or {B}.",
    "{2}{W}{B}, {T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def fractalAnomaly : CardDef :=
  fromOracle [
    "Fractal Anomaly",
    "{U}",
    "Instant",
    "Create a 0/0 green and blue Fractal creature token and put X +1/+1 counters on it, where X is the number of cards you've drawn this turn."
  ]

def fractalMascot : CardDef :=
  fromOracle [
    "Fractal Mascot",
    "{4}{G}{U}",
    "Creature — Fractal Elk",
    "6/6",
    "Trample",
    "When this creature enters, tap target creature an opponent controls. Put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def fractalTender : CardDef :=
  fromOracle [
    "Fractal Tender",
    "{3}{G}{U}",
    "Creature — Elf Wizard",
    "3/3",
    "Ward {2}",
    "Increment (Whenever you cast a spell, if the amount of mana you spent is greater than this creature's power or toughness, put a +1/+1 counter on this creature.)",
    "At the beginning of each end step, if you put a counter on this creature this turn, create a 0/0 green and blue Fractal creature token and put three +1/+1 counters on it."
  ]

def fractalize : CardDef :=
  fromOracle [
    "Fractalize",
    "{X}{U}",
    "Instant",
    "Until end of turn, target creature becomes a green and blue Fractal with base power and toughness each equal to X plus 1. (It loses all other colors and creature types.)"
  ]

def garrisonExcavator : CardDef :=
  fromOracle [
    "Garrison Excavator",
    "{3}{R}",
    "Creature — Orc Sorcerer",
    "3/4",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever one or more cards leave your graveyard, create a 2/2 red and white Spirit creature token."
  ]

def geometersArthropod : CardDef :=
  fromOracle [
    "Geometer's Arthropod",
    "{G}{U}",
    "Creature — Fractal Crab",
    "1/4",
    "Whenever you cast a spell with {X} in its mana cost, look at the top X cards of your library. Put one of them into your hand and the rest on the bottom of your library in a random order."
  ]

def germinationPracticum : CardDef :=
  fromOracle [
    "Germination Practicum",
    "{3}{G}{G}",
    "Sorcery — Lesson",
    "Put two +1/+1 counters on each creature you control.",
    "Paradigm (Then exile this spell. After you first resolve a spell with this name, you may cast a copy of it from exile without paying its mana cost at the beginning of each of your first main phases.)"
  ]

def gloriousDecay : CardDef :=
  fromOracle [
    "Glorious Decay",
    "{1}{G}",
    "Instant",
    "Choose one —",
    "• Destroy target artifact.",
    "• Glorious Decay deals 4 damage to target creature with flying.",
    "• Exile target card from a graveyard. Draw a card."
  ]

def goblinGlasswright : CardDef :=
  fromOracle [
    "Goblin Glasswright",
    "{1}{R}",
    "Creature — Goblin Sorcerer",
    "2/2",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Craft with Pride",
    "{R}",
    "Sorcery",
    "Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def graduationDay : CardDef :=
  fromOracle [
    "Graduation Day",
    "{W}",
    "Enchantment",
    "Repartee — Whenever you cast an instant or sorcery spell that targets a creature, put a +1/+1 counter on target creature you control."
  ]

def grappleWithDeath : CardDef :=
  fromOracle [
    "Grapple with Death",
    "{1}{B}{G}",
    "Sorcery",
    "Destroy target artifact or creature. You gain 1 life."
  ]

def graveResearcher : CardDef :=
  fromOracle [
    "Grave Researcher",
    "{2}{B}",
    "Creature — Troll Warlock",
    "3/3",
    "At the beginning of your upkeep, surveil 1. Then if there are three or more creature cards in your graveyard, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Reanimate",
    "{B}",
    "Sorcery",
    "Put target creature card from a graveyard onto the battlefield under your control. You lose life equal to that card's mana value."
  ]

def greatHallOfTheBiblioplex : CardDef :=
  fromOracle [
    "Great Hall of the Biblioplex",
    "Land",
    "{T}: Add {C}.",
    "{T}, Pay 1 life: Add one mana of any color. Spend this mana only to cast an instant or sorcery spell.",
    "{5}: If this land isn't a creature, it becomes a 2/4 Wizard creature with \"Whenever you cast an instant or sorcery spell, this creature gets +1/+0 until end of turn.\" It's still a land."
  ]

def groupProject : CardDef :=
  fromOracle [
    "Group Project",
    "{1}{W}",
    "Sorcery",
    "Create a 2/2 red and white Spirit creature token.",
    "Flashback—Tap three untapped creatures you control. (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def growthCurve : CardDef :=
  fromOracle [
    "Growth Curve",
    "{G}{U}",
    "Sorcery",
    "Put a +1/+1 counter on target creature you control, then double the number of +1/+1 counters on that creature."
  ]

def hardenedAcademic : CardDef :=
  fromOracle [
    "Hardened Academic",
    "{R}{W}",
    "Creature — Bird Cleric",
    "2/1",
    "Flying, haste",
    "Discard a card: This creature gains lifelink until end of turn.",
    "Whenever one or more cards leave your graveyard, put a +1/+1 counter on target creature you control."
  ]

def harmonizedTrio : CardDef :=
  fromOracle [
    "Harmonized Trio",
    "{U}",
    "Creature — Merfolk Bard Wizard",
    "1/1",
    "{T}, Tap two untapped creatures you control: This creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Brainstorm",
    "{U}",
    "Instant",
    "Draw three cards, then put two cards from your hand on top of your library in any order."
  ]

def harshAnnotation : CardDef :=
  fromOracle [
    "Harsh Annotation",
    "{1}{W}",
    "Instant",
    "Destroy target creature. Its controller creates a 1/1 white and black Inkling creature token with flying."
  ]

def heatedArgument : CardDef :=
  fromOracle [
    "Heated Argument",
    "{4}{R}",
    "Instant",
    "Heated Argument deals 6 damage to target creature. You may exile a card from your graveyard. If you do, Heated Argument also deals 2 damage to that creature's controller."
  ]

def homesickness : CardDef :=
  fromOracle [
    "Homesickness",
    "{4}{U}{U}",
    "Instant",
    "Target player draws two cards. Tap up to two target creatures. Put a stun counter on each of them. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def honorboundPage : CardDef :=
  fromOracle [
    "Honorbound Page",
    "{3}{W}",
    "Creature — Cat Cleric",
    "3/3",
    "First strike",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Forum's Favor",
    "{W}",
    "Sorcery",
    "Target creature gets +1/+0 and gains flying until end of turn."
  ]

def hungryGraffalon : CardDef :=
  fromOracle [
    "Hungry Graffalon",
    "{3}{G}",
    "Creature — Giraffe",
    "3/4",
    "Reach",
    "Increment (Whenever you cast a spell, if the amount of mana you spent is greater than this creature's power or toughness, put a +1/+1 counter on this creature.)"
  ]

def hydroChanneler : CardDef :=
  fromOracle [
    "Hydro-Channeler",
    "{1}{U}",
    "Creature — Merfolk Wizard",
    "1/3",
    "{T}: Add {U}. Spend this mana only to cast an instant or sorcery spell.",
    "{1}, {T}: Add one mana of any color. Spend this mana only to cast an instant or sorcery spell."
  ]

def imperiousInkmage : CardDef :=
  fromOracle [
    "Imperious Inkmage",
    "{1}{W}{B}",
    "Creature — Orc Warlock",
    "3/3",
    "Vigilance",
    "When this creature enters, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def impracticalJoke : CardDef :=
  fromOracle [
    "Impractical Joke",
    "{R}",
    "Sorcery",
    "Damage can't be prevented this turn. Impractical Joke deals 3 damage to up to one target creature or planeswalker."
  ]

def improvisationCapstone : CardDef :=
  fromOracle [
    "Improvisation Capstone",
    "{5}{R}{R}",
    "Sorcery — Lesson",
    "Exile cards from the top of your library until you exile cards with total mana value 4 or greater. You may cast any number of spells from among them without paying their mana costs.",
    "Paradigm (Then exile this spell. After you first resolve a spell with this name, you may cast a copy of it from exile without paying its mana cost at the beginning of each of your first main phases.)"
  ]

def infirmaryHealer : CardDef :=
  fromOracle [
    "Infirmary Healer",
    "{1}{G}",
    "Creature — Cat Cleric",
    "2/3",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Stream of Life",
    "{X}{G}",
    "Sorcery",
    "Target player gains X life."
  ]

def informedInkwright : CardDef :=
  fromOracle [
    "Informed Inkwright",
    "{1}{W}",
    "Creature — Human Wizard",
    "2/2",
    "Vigilance",
    "Repartee — Whenever you cast an instant or sorcery spell that targets a creature, create a 1/1 white and black Inkling creature token with flying."
  ]

def inklingMascot : CardDef :=
  fromOracle [
    "Inkling Mascot",
    "{W}{B}",
    "Creature — Inkling Cat",
    "2/2",
    "Repartee — Whenever you cast an instant or sorcery spell that targets a creature, this creature gains flying until end of turn. Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def inkshapeDemonstrator : CardDef :=
  fromOracle [
    "Inkshape Demonstrator",
    "{3}{W}",
    "Creature — Elephant Cleric",
    "3/4",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "Repartee — Whenever you cast an instant or sorcery spell that targets a creature, this creature gets +1/+0 and gains lifelink until end of turn."
  ]

def interjection : CardDef :=
  fromOracle [
    "Interjection",
    "{W}",
    "Instant",
    "Target creature gets +2/+2 and gains first strike until end of turn."
  ]

def jadziStewardOfFate : CardDef :=
  fromOracle [
    "Jadzi, Steward of Fate",
    "{2}{U}",
    "Legendary Creature — Human Wizard",
    "2/4",
    "Jadzi enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "When Jadzi enters, draw two cards, then discard two cards.",
    "//PREP//",
    "Oracle's Gift",
    "{X}{X}{U}",
    "Sorcery",
    "Create X 0/0 green and blue Fractal creature tokens, then put X +1/+1 counters on each Fractal you control."
  ]

def joinedResearchers : CardDef :=
  fromOracle [
    "Joined Researchers",
    "{1}{W}",
    "Creature — Human Cleric Wizard",
    "2/2",
    "First strike",
    "At the beginning of each end step, if an opponent has more cards in hand than you, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Secret Rendezvous",
    "{1}{W}{W}",
    "Sorcery",
    "You and target opponent each draw three cards."
  ]

def killiansConfidence : CardDef :=
  fromOracle [
    "Killian's Confidence",
    "{W}{B}",
    "Sorcery",
    "Target creature gets +1/+1 until end of turn. Draw a card.",
    "Whenever one or more creatures you control deal combat damage to a player, you may pay {W/B}. If you do, return this card from your graveyard to your hand."
  ]

def kirolHistoryBuff : CardDef :=
  fromOracle [
    "Kirol, History Buff",
    "{R}{W}",
    "Legendary Creature — Vampire Cleric",
    "2/3",
    "Whenever one or more cards leave your graveyard, Kirol becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Pack a Punch",
    "{1}{R}{W}",
    "Sorcery",
    "Mill a card. Put two +1/+1 counters on target creature. It gains trample until end of turn."
  ]

def landscapePainter : CardDef :=
  fromOracle [
    "Landscape Painter",
    "{1}{U}",
    "Creature — Merfolk Wizard",
    "2/1",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Vibrant Idea",
    "{4}{U}",
    "Sorcery",
    "Draw two cards."
  ]

def lecturingScornmage : CardDef :=
  fromOracle [
    "Lecturing Scornmage",
    "{B}",
    "Creature — Human Warlock",
    "1/1",
    "Repartee — Whenever you cast an instant or sorcery spell that targets a creature, put a +1/+1 counter on this creature."
  ]

def leechCollector : CardDef :=
  fromOracle [
    "Leech Collector",
    "{1}{B}",
    "Creature — Human Warlock",
    "2/2",
    "Whenever you gain life for the first time each turn, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Bloodletting",
    "{B}",
    "Sorcery",
    "Each opponent loses 2 life."
  ]

def livingHistory : CardDef :=
  fromOracle [
    "Living History",
    "{1}{R}",
    "Enchantment",
    "When this enchantment enters, create a 2/2 red and white Spirit creature token.",
    "Whenever you attack, if a card left your graveyard this turn, target attacking creature gets +2/+0 until end of turn."
  ]

def lluwenExchangeStudent : CardDef :=
  fromOracle [
    "Lluwen, Exchange Student",
    "{2}{B}{G}",
    "Legendary Creature — Elf Druid",
    "3/4",
    "Lluwen enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "Exile a creature card from your graveyard: Lluwen becomes prepared. Activate only as a sorcery.",
    "//PREP//",
    "Pest Friend",
    "{B/G}",
    "Sorcery",
    "Create a 1/1 black and green Pest creature token with \"Whenever this token attacks, you gain 1 life.\""
  ]

def loreholdCharm : CardDef :=
  fromOracle [
    "Lorehold Charm",
    "{R}{W}",
    "Instant",
    "Choose one —",
    "• Each opponent sacrifices a nontoken artifact of their choice.",
    "• Return target artifact or creature card with mana value 2 or less from your graveyard to the battlefield.",
    "• Creatures you control get +1/+1 and gain trample until end of turn."
  ]

def loreholdTheHistorian : CardDef :=
  fromOracle [
    "Lorehold, the Historian",
    "{3}{R}{W}",
    "Legendary Creature — Elder Dragon",
    "5/5",
    "Flying, haste",
    "Each instant and sorcery card in your hand has miracle {2}. (You may cast a card for its miracle cost when you draw it if it's the first card you drew this turn.)",
    "At the beginning of each opponent's upkeep, you may discard a card. If you do, draw a card."
  ]

def lumaretsFavor : CardDef :=
  fromOracle [
    "Lumaret's Favor",
    "{1}{G}",
    "Instant",
    "Infusion — When you cast this spell, copy it if you gained life this turn. You may choose new targets for the copy.",
    "Target creature gets +2/+4 until end of turn."
  ]

def maelstromArtisan : CardDef :=
  fromOracle [
    "Maelstrom Artisan",
    "{1}{R}{R}",
    "Creature — Minotaur Sorcerer",
    "3/2",
    "Haste",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Rocket Volley",
    "{1}{R}",
    "Sorcery",
    "Destroy target nonbasic land."
  ]

def mageTowerReferee : CardDef :=
  fromOracle [
    "Mage Tower Referee",
    "{2}",
    "Artifact Creature — Construct",
    "2/1",
    "Whenever you cast a multicolored spell, put a +1/+1 counter on this creature."
  ]

def magmabloodArchaic : CardDef :=
  fromOracle [
    "Magmablood Archaic",
    "{2/R}{2/R}{2/R}",
    "Creature — Avatar",
    "2/2",
    "Reach, trample",
    "Converge — This creature enters with a +1/+1 counter on it for each color of mana spent to cast it.",
    "Whenever you cast an instant or sorcery spell, creatures you control get +1/+0 until end of turn for each color of mana spent to cast that spell."
  ]

def manaSculpt : CardDef :=
  fromOracle [
    "Mana Sculpt",
    "{1}{U}{U}",
    "Instant",
    "Counter target spell. If you control a Wizard, add an amount of {C} equal to the amount of mana spent to cast that spell at the beginning of your next main phase."
  ]

def masterfulFlourish : CardDef :=
  fromOracle [
    "Masterful Flourish",
    "{B}",
    "Instant",
    "Target creature you control gets +1/+0 and gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def mathemagics : CardDef :=
  fromOracle [
    "Mathemagics",
    "{X}{X}{U}{U}",
    "Sorcery",
    "Target player draws 2^X cards. (2^0 = 1, 2^1 = 2, 2^2 = 4, 2^3 = 8, 2^4 = 16, 2^5 = 32, and so on.)"
  ]

def matterbendingMage : CardDef :=
  fromOracle [
    "Matterbending Mage",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/2",
    "When this creature enters, return up to one other target creature to its owner's hand.",
    "Whenever you cast a spell with {X} in its mana cost, this creature can't be blocked this turn."
  ]

def melancholicPoet : CardDef :=
  fromOracle [
    "Melancholic Poet",
    "{1}{B}",
    "Creature — Elf Bard",
    "2/2",
    "Repartee — Whenever you cast an instant or sorcery spell that targets a creature, each opponent loses 1 life and you gain 1 life."
  ]

def micaReaderOfRuins : CardDef :=
  fromOracle [
    "Mica, Reader of Ruins",
    "{3}{R}",
    "Legendary Creature — Human Artificer",
    "4/4",
    "Ward—Pay 3 life. (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays 3 life.)",
    "Whenever you cast an instant or sorcery spell, you may sacrifice an artifact. If you do, copy that spell and you may choose new targets for the copy."
  ]

def mindIntoMatter : CardDef :=
  fromOracle [
    "Mind into Matter",
    "{X}{G}{U}",
    "Sorcery",
    "Draw X cards. Then you may put a permanent card with mana value X or less from your hand onto the battlefield tapped."
  ]

def mindRoots : CardDef :=
  fromOracle [
    "Mind Roots",
    "{1}{B}{G}",
    "Sorcery",
    "Target player discards two cards. Put up to one land card discarded this way onto the battlefield tapped under your control."
  ]

def mindfulBiomancer : CardDef :=
  fromOracle [
    "Mindful Biomancer",
    "{1}{G}",
    "Creature — Dryad Druid",
    "2/2",
    "When this creature enters, you gain 1 life.",
    "{2}{G}: This creature gets +2/+2 until end of turn. Activate only once each turn."
  ]

def moltenNote : CardDef :=
  fromOracle [
    "Molten Note",
    "{X}{R}{W}",
    "Sorcery",
    "Molten Note deals damage to target creature equal to the amount of mana spent to cast this spell. Untap all creatures you control.",
    "Flashback {6}{R}{W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def moltenCoreMaestro : CardDef :=
  fromOracle [
    "Molten-Core Maestro",
    "{1}{R}",
    "Creature — Goblin Bard",
    "2/2",
    "Menace",
    "Opus — Whenever you cast an instant or sorcery spell, put a +1/+1 counter on this creature. If five or more mana was spent to cast that spell, add an amount of {R} equal to this creature's power."
  ]

def momentOfReckoning : CardDef :=
  fromOracle [
    "Moment of Reckoning",
    "{3}{W}{W}{B}{B}",
    "Sorcery",
    "Choose up to four. You may choose the same mode more than once.",
    "• Destroy target nonland permanent.",
    "• Return target nonland permanent card from your graveyard to the battlefield."
  ]

def moseoVeinsNewDean : CardDef :=
  fromOracle [
    "Moseo, Vein's New Dean",
    "{2}{B}",
    "Legendary Creature — Bird Skeleton Warlock",
    "2/1",
    "Flying",
    "When Moseo enters, create a 1/1 black and green Pest creature token with \"Whenever this token attacks, you gain 1 life.\"",
    "Infusion — At the beginning of your end step, if you gained life this turn, return up to one target creature card with mana value X or less from your graveyard to the battlefield, where X is the amount of life you gained this turn."
  ]

def museSeeker : CardDef :=
  fromOracle [
    "Muse Seeker",
    "{1}{U}",
    "Creature — Elf Wizard",
    "1/2",
    "Opus — Whenever you cast an instant or sorcery spell, draw a card. Then discard a card unless five or more mana was spent to cast that spell."
  ]

def musesEncouragement : CardDef :=
  fromOracle [
    "Muse's Encouragement",
    "{4}{U}",
    "Instant",
    "Create a 3/3 blue and red Elemental creature token with flying.",
    "Surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def nitaForumConciliator : CardDef :=
  fromOracle [
    "Nita, Forum Conciliator",
    "{1}{W}{B}",
    "Legendary Creature — Human Advisor",
    "2/3",
    "Whenever you cast a spell you don't own, put a +1/+1 counter on each creature you control.",
    "{2}, Sacrifice another creature: Exile target instant or sorcery card from an opponent's graveyard. You may cast it this turn, and mana of any type can be spent to cast that spell. If that spell would be put into a graveyard, exile it instead. Activate only as a sorcery."
  ]

def noxiousNewt : CardDef :=
  fromOracle [
    "Noxious Newt",
    "{1}{G}",
    "Creature — Salamander",
    "1/2",
    "Deathtouch",
    "{T}: Add {G}."
  ]

def oldGrowthEducator : CardDef :=
  fromOracle [
    "Old-Growth Educator",
    "{2}{B}{G}",
    "Creature — Treefolk Druid",
    "4/4",
    "Reach, vigilance",
    "Infusion — When this creature enters, put two +1/+1 counters on it if you gained life this turn."
  ]

def oraclesRestoration : CardDef :=
  fromOracle [
    "Oracle's Restoration",
    "{G}",
    "Sorcery",
    "Target creature you control gets +1/+1 until end of turn. You draw a card and gain 1 life."
  ]

def orysaTideChoreographer : CardDef :=
  fromOracle [
    "Orysa, Tide Choreographer",
    "{4}{U}",
    "Legendary Creature — Merfolk Bard",
    "2/2",
    "This spell costs {3} less to cast if creatures you control have total toughness 10 or greater.",
    "When Orysa enters, draw two cards."
  ]

def owlinHistorian : CardDef :=
  fromOracle [
    "Owlin Historian",
    "{2}{W}",
    "Creature — Bird Cleric",
    "2/3",
    "Flying",
    "When this creature enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)",
    "Whenever one or more cards leave your graveyard, this creature gets +1/+1 until end of turn."
  ]

def pageLooseLeaf : CardDef :=
  fromOracle [
    "Page, Loose Leaf",
    "{2}",
    "Legendary Artifact Creature — Construct",
    "0/2",
    "{T}: Add {C}.",
    "Grandeur — Discard another card named Page, Loose Leaf: Reveal cards from the top of your library until you reveal an instant or sorcery card. Put that card into your hand and the rest on the bottom of your library in a random order."
  ]

def paradoxGardens : CardDef :=
  fromOracle [
    "Paradox Gardens",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G} or {U}.",
    "{2}{G}{U}, {T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def paradoxSurveyor : CardDef :=
  fromOracle [
    "Paradox Surveyor",
    "{G}{G/U}{U}",
    "Creature — Elf Druid",
    "3/3",
    "Reach",
    "When this creature enters, look at the top five cards of your library. You may reveal a land card or a card with {X} in its mana cost from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def pensiveProfessor : CardDef :=
  fromOracle [
    "Pensive Professor",
    "{1}{U}{U}",
    "Creature — Human Wizard",
    "0/2",
    "Increment (Whenever you cast a spell, if the amount of mana you spent is greater than this creature's power or toughness, put a +1/+1 counter on this creature.)",
    "Whenever one or more +1/+1 counters are put on this creature, draw a card."
  ]

def pestMascot : CardDef :=
  fromOracle [
    "Pest Mascot",
    "{1}{B}{G}",
    "Creature — Pest Ape",
    "2/3",
    "Trample",
    "Whenever you gain life, put a +1/+1 counter on this creature."
  ]

def pestbroodSloth : CardDef :=
  fromOracle [
    "Pestbrood Sloth",
    "{3}{G}",
    "Creature — Plant Sloth",
    "4/4",
    "Reach",
    "When this creature dies, create two 1/1 black and green Pest creature tokens with \"Whenever this token attacks, you gain 1 life.\""
  ]

def petrifiedHamlet : CardDef :=
  fromOracle [
    "Petrified Hamlet",
    "Land",
    "When this land enters, choose a land card name.",
    "Activated abilities of sources with the chosen name can't be activated unless they're mana abilities.",
    "Lands with the chosen name have \"{T}: Add {C}.\"",
    "{T}: Add {C}."
  ]

def pigmentWrangler : CardDef :=
  fromOracle [
    "Pigment Wrangler",
    "{4}{R}",
    "Creature — Orc Sorcerer",
    "4/4",
    "Flying",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Striking Palette",
    "{R}",
    "Sorcery",
    "When you next cast an instant or sorcery spell this turn, copy that spell. You may choose new targets for the copy."
  ]

def planarEngineering : CardDef :=
  fromOracle [
    "Planar Engineering",
    "{3}{G}",
    "Sorcery",
    "Sacrifice two lands. Search your library for four basic land cards, put them onto the battlefield tapped, then shuffle."
  ]

def poisonersApprentice : CardDef :=
  fromOracle [
    "Poisoner's Apprentice",
    "{2}{B}",
    "Creature — Orc Warlock",
    "2/2",
    "Infusion — When this creature enters, target creature an opponent controls gets -4/-4 until end of turn if you gained life this turn."
  ]

def postmortemProfessor : CardDef :=
  fromOracle [
    "Postmortem Professor",
    "{1}{B}",
    "Creature — Zombie Warlock",
    "2/2",
    "This creature can't block.",
    "Whenever this creature attacks, each opponent loses 1 life and you gain 1 life.",
    "{1}{B}, Exile an instant or sorcery card from your graveyard: Return this card from your graveyard to the battlefield."
  ]

def potionersTrove : CardDef :=
  fromOracle [
    "Potioner's Trove",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color.",
    "{T}: You gain 2 life. Activate only if you've cast an instant or sorcery spell this turn."
  ]

def poxPlague : CardDef :=
  fromOracle [
    "Pox Plague",
    "{B}{B}{B}{B}{B}",
    "Sorcery",
    "Each player loses half their life, then discards half the cards in their hand, then sacrifices half the permanents they control of their choice. Round down each time."
  ]

def practicedOffense : CardDef :=
  fromOracle [
    "Practiced Offense",
    "{2}{W}",
    "Sorcery",
    "Put a +1/+1 counter on each creature target player controls. Target creature gains your choice of double strike or lifelink until end of turn.",
    "Flashback {1}{W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def practicedScrollsmith : CardDef :=
  fromOracle [
    "Practiced Scrollsmith",
    "{R}{R/W}{W}",
    "Creature — Dwarf Cleric",
    "3/2",
    "First strike",
    "When this creature enters, exile target noncreature, nonland card from your graveyard. Until the end of your next turn, you may cast that card."
  ]

def primaryResearch : CardDef :=
  fromOracle [
    "Primary Research",
    "{4}{W}",
    "Enchantment",
    "When this enchantment enters, return target nonland permanent card with mana value 3 or less from your graveyard to the battlefield.",
    "At the beginning of your end step, if a card left your graveyard this turn, draw a card."
  ]

def prismariCharm : CardDef :=
  fromOracle [
    "Prismari Charm",
    "{U}{R}",
    "Instant",
    "Choose one —",
    "• Surveil 2, then draw a card.",
    "• Prismari Charm deals 1 damage to each of one or two targets.",
    "• Return target nonland permanent to its owner's hand."
  ]

def prismariTheInspiration : CardDef :=
  fromOracle [
    "Prismari, the Inspiration",
    "{5}{U}{R}",
    "Legendary Creature — Elder Dragon",
    "7/7",
    "Flying",
    "Ward—Pay 5 life.",
    "Instant and sorcery spells you cast have storm. (Whenever you cast an instant or sorcery spell, copy it for each spell cast before it this turn. You may choose new targets for the copies.)"
  ]

def procrastinate : CardDef :=
  fromOracle [
    "Procrastinate",
    "{X}{U}",
    "Sorcery",
    "Tap target creature. Put twice X stun counters on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def proctorsGaze : CardDef :=
  fromOracle [
    "Proctor's Gaze",
    "{2}{G}{U}",
    "Instant",
    "Return up to one target nonland permanent to its owner's hand. Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def professorDellianFel : CardDef :=
  fromOracle [
    "Professor Dellian Fel",
    "{2}{B}{G}",
    "Legendary Planeswalker — Dellian",
    "Loyalty: 5",
    "+2: You gain 3 life.",
    "0: You draw a card and lose 1 life.",
    "−3: Destroy target creature.",
    "−6: You get an emblem with \"Whenever you gain life, target opponent loses that much life.\""
  ]

def pterafractyl : CardDef :=
  fromOracle [
    "Pterafractyl",
    "{X}{G}{U}",
    "Creature — Dinosaur Fractal",
    "1/0",
    "Flying",
    "This creature enters with X +1/+1 counters on it.",
    "When this creature enters, you gain 2 life."
  ]

def pullFromTheGrave : CardDef :=
  fromOracle [
    "Pull from the Grave",
    "{2}{B}",
    "Sorcery",
    "Return up to two target creature cards from your graveyard to your hand. You gain 2 life."
  ]

def pursueThePast : CardDef :=
  fromOracle [
    "Pursue the Past",
    "{R}{W}",
    "Sorcery",
    "You gain 2 life. You may discard a card. If you do, draw two cards.",
    "Flashback {2}{R}{W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def quandrixCharm : CardDef :=
  fromOracle [
    "Quandrix Charm",
    "{G}{U}",
    "Instant",
    "Choose one —",
    "• Counter target spell unless its controller pays {2}.",
    "• Destroy target enchantment.",
    "• Target creature has base power and toughness 5/5 until end of turn."
  ]

def quandrixTheProof : CardDef :=
  fromOracle [
    "Quandrix, the Proof",
    "{4}{G}{U}",
    "Legendary Creature — Elder Dragon",
    "6/6",
    "Flying, trample",
    "Cascade (When you cast this spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)",
    "Instant and sorcery spells you cast from your hand have cascade."
  ]

def quickStudy : CardDef :=
  fromOracle [
    "Quick Study",
    "{2}{U}",
    "Instant",
    "Draw two cards."
  ]

def quillBladeLaureate : CardDef :=
  fromOracle [
    "Quill-Blade Laureate",
    "{1}{W}",
    "Creature — Human Cleric",
    "1/1",
    "Double strike",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Twofold Intent",
    "{1}{W}",
    "Sorcery",
    "Target creature gets +1/+0 and gains double strike until end of turn."
  ]

def rabidAttack : CardDef :=
  fromOracle [
    "Rabid Attack",
    "{1}{B}",
    "Instant",
    "Until end of turn, any number of target creatures you control each get +1/+0 and gain \"When this creature dies, draw a card.\""
  ]

def ralZarekGuestLecturer : CardDef :=
  fromOracle [
    "Ral Zarek, Guest Lecturer",
    "{1}{B}{B}",
    "Legendary Planeswalker — Ral",
    "Loyalty: 3",
    "+1: Surveil 2.",
    "−1: Any number of target players each discard a card.",
    "−2: Return target creature card with mana value 3 or less from your graveyard to the battlefield.",
    "−7: Flip five coins. Target opponent skips their next X turns, where X is the number of coins that came up heads."
  ]

def rancorousArchaic : CardDef :=
  fromOracle [
    "Rancorous Archaic",
    "{5}",
    "Creature — Avatar",
    "2/2",
    "Reach, trample",
    "Converge — This creature enters with a +1/+1 counter on it for each color of mana spent to cast it."
  ]

def rapierWit : CardDef :=
  fromOracle [
    "Rapier Wit",
    "{1}{W}",
    "Instant",
    "Tap target creature. If it's your turn, put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Draw a card."
  ]

def rapturousMoment : CardDef :=
  fromOracle [
    "Rapturous Moment",
    "{4}{U}{R}",
    "Sorcery",
    "Draw three cards, then discard two cards. Add {U}{U}{R}{R}{R}."
  ]

def rearingEmbermare : CardDef :=
  fromOracle [
    "Rearing Embermare",
    "{4}{R}",
    "Creature — Horse Beast",
    "4/5",
    "Reach, haste"
  ]

def rehearsedDebater : CardDef :=
  fromOracle [
    "Rehearsed Debater",
    "{2}{W}",
    "Creature — Djinn Bard",
    "3/3",
    "Vigilance",
    "Repartee — Whenever you cast an instant or sorcery spell that targets a creature, this creature gets +1/+1 until end of turn."
  ]

def renderSpeechless : CardDef :=
  fromOracle [
    "Render Speechless",
    "{2}{W}{B}",
    "Sorcery",
    "Target opponent reveals their hand. You choose a nonland card from it. That player discards that card.",
    "Put two +1/+1 counters on up to one target creature."
  ]

def resonatingLute : CardDef :=
  fromOracle [
    "Resonating Lute",
    "{2}{U}{R}",
    "Artifact",
    "Lands you control have \"{T}: Add two mana of any one color. Spend this mana only to cast instant and sorcery spells.\"",
    "{T}: Draw a card. Activate only if you have seven or more cards in your hand."
  ]

def restorationSeminar : CardDef :=
  fromOracle [
    "Restoration Seminar",
    "{5}{W}{W}",
    "Sorcery — Lesson",
    "Return target nonland permanent card from your graveyard to the battlefield.",
    "Paradigm (Then exile this spell. After you first resolve a spell with this name, you may cast a copy of it from exile without paying its mana cost at the beginning of each of your first main phases.)"
  ]

def rootManipulation : CardDef :=
  fromOracle [
    "Root Manipulation",
    "{3}{B}{G}",
    "Sorcery",
    "Until end of turn, creatures you control get +2/+2 and gain menace and \"Whenever this creature attacks, you gain 1 life.\" (A creature with menace can't be blocked except by two or more creatures.)"
  ]

def rubbleRouser : CardDef :=
  fromOracle [
    "Rubble Rouser",
    "{2}{R}",
    "Creature — Dwarf Sorcerer",
    "1/4",
    "When this creature enters, you may discard a card. If you do, draw a card.",
    "{T}, Exile a card from your graveyard: Add {R}. When you do, this creature deals 1 damage to each opponent."
  ]

def runBehind : CardDef :=
  fromOracle [
    "Run Behind",
    "{3}{U}",
    "Instant",
    "This spell costs {1} less to cast if it targets an attacking creature.",
    "Target creature's owner puts it on their choice of the top or bottom of their library."
  ]

def sanarUnfinishedGenius : CardDef :=
  fromOracle [
    "Sanar, Unfinished Genius",
    "{U}{R}",
    "Legendary Creature — Goblin Sorcerer",
    "0/4",
    "Sanar enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "{T}: Create a Treasure token. Activate only if you've cast an instant or sorcery spell this turn.",
    "//PREP//",
    "Wild Idea",
    "{3}{U}{R}",
    "Sorcery",
    "Search your library for an instant or sorcery card, reveal it, put it into your hand, then shuffle."
  ]

def scathingShadelock : CardDef :=
  fromOracle [
    "Scathing Shadelock",
    "{4}{B}",
    "Creature — Snake Warlock",
    "4/6",
    "At the beginning of your first main phase, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Venomous Words",
    "{B}",
    "Sorcery",
    "Target creature you control gets +2/+0 and gains deathtouch until end of turn."
  ]

def schemingSilvertongue : CardDef :=
  fromOracle [
    "Scheming Silvertongue",
    "{1}{B}",
    "Creature — Vampire Warlock",
    "1/3",
    "Flying, lifelink",
    "At the beginning of your second main phase, if you gained 2 or more life this turn, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Sign in Blood",
    "{B}{B}",
    "Sorcery",
    "Target player draws two cards and loses 2 life."
  ]

def scoldingAdministrator : CardDef :=
  fromOracle [
    "Scolding Administrator",
    "{W}{B}",
    "Creature — Dwarf Cleric",
    "2/2",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Repartee — Whenever you cast an instant or sorcery spell that targets a creature, put a +1/+1 counter on this creature.",
    "When this creature dies, if it had counters on it, put those counters on up to one target creature."
  ]

def seizeTheSpoils : CardDef :=
  fromOracle [
    "Seize the Spoils",
    "{2}{R}",
    "Sorcery",
    "As an additional cost to cast this spell, discard a card.",
    "Draw two cards and create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def sendInThePest : CardDef :=
  fromOracle [
    "Send in the Pest",
    "{1}{B}",
    "Sorcery",
    "Each opponent discards a card. You create a 1/1 black and green Pest creature token with \"Whenever this token attacks, you gain 1 life.\""
  ]

def shatteredAcolyte : CardDef :=
  fromOracle [
    "Shattered Acolyte",
    "{1}{W}",
    "Creature — Dwarf Warlock",
    "2/2",
    "Lifelink",
    "{1}, Sacrifice this creature: Destroy target artifact or enchantment."
  ]

def shatteredSanctum : CardDef :=
  fromOracle [
    "Shattered Sanctum",
    "Land",
    "This land enters tapped unless you control two or more other lands.",
    "{T}: Add {W} or {B}."
  ]

def shopkeepersBane : CardDef :=
  fromOracle [
    "Shopkeeper's Bane",
    "{2}{G}",
    "Creature — Badger Pest",
    "4/2",
    "Trample",
    "Whenever this creature attacks, you gain 2 life."
  ]

def silverquillCharm : CardDef :=
  fromOracle [
    "Silverquill Charm",
    "{W}{B}",
    "Instant",
    "Choose one —",
    "• Put two +1/+1 counters on target creature.",
    "• Exile target creature with power 2 or less.",
    "• Each opponent loses 3 life and you gain 3 life."
  ]

def silverquillTheDisputant : CardDef :=
  fromOracle [
    "Silverquill, the Disputant",
    "{2}{W}{B}",
    "Legendary Creature — Elder Dragon",
    "4/4",
    "Flying, vigilance",
    "Each instant and sorcery spell you cast has casualty 1. (As you cast that spell, you may sacrifice a creature with power 1 or greater. When you do, copy the spell and you may choose new targets for the copy.)"
  ]

def skycoachConductor : CardDef :=
  fromOracle [
    "Skycoach Conductor",
    "{2}{U}",
    "Creature — Bird Pilot",
    "2/3",
    "Flash",
    "Flying, vigilance",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "All Aboard",
    "{U}",
    "Instant",
    "Exile target non-Pilot creature you control, then return that card to the battlefield under its owner's control."
  ]

def skycoachWaypoint : CardDef :=
  fromOracle [
    "Skycoach Waypoint",
    "Land",
    "{T}: Add {C}.",
    "{3}, {T}: Target creature becomes prepared. (Only creatures with prepare spells can become prepared.)"
  ]

def slumberingTrudge : CardDef :=
  fromOracle [
    "Slumbering Trudge",
    "{X}{G}",
    "Creature — Plant Beast",
    "6/6",
    "This creature enters with a number of stun counters on it equal to three minus X. If X is 2 or less, it enters tapped. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def snarlSong : CardDef :=
  fromOracle [
    "Snarl Song",
    "{5}{G}",
    "Sorcery",
    "Converge — Create two 0/0 green and blue Fractal creature tokens. Put X +1/+1 counters on each of them and you gain X life, where X is the number of colors of mana spent to cast this spell."
  ]

def sneeringShadewriter : CardDef :=
  fromOracle [
    "Sneering Shadewriter",
    "{4}{B}",
    "Creature — Vampire Warlock",
    "3/3",
    "Flying",
    "When this creature enters, each opponent loses 2 life and you gain 2 life."
  ]

def snoopingPage : CardDef :=
  fromOracle [
    "Snooping Page",
    "{1}{W}{B}",
    "Creature — Human Cleric",
    "2/3",
    "Repartee — Whenever you cast an instant or sorcery spell that targets a creature, this creature can't be blocked this turn.",
    "Whenever this creature deals combat damage to a player, you draw a card and lose 1 life."
  ]

def soaringStoneglider : CardDef :=
  fromOracle [
    "Soaring Stoneglider",
    "{2}{W}",
    "Creature — Elephant Cleric",
    "4/3",
    "As an additional cost to cast this spell, exile two cards from your graveyard or pay {1}{W}.",
    "Flying, vigilance"
  ]

def socialSnub : CardDef :=
  fromOracle [
    "Social Snub",
    "{1}{W}{B}",
    "Sorcery",
    "When you cast this spell while you control a creature, you may copy this spell.",
    "Each player sacrifices a creature of their choice. Each opponent loses 1 life and you gain 1 life."
  ]

def spectacleSummit : CardDef :=
  fromOracle [
    "Spectacle Summit",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U} or {R}.",
    "{2}{U}{R}, {T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def spectacularSkywhale : CardDef :=
  fromOracle [
    "Spectacular Skywhale",
    "{2}{U}{R}",
    "Creature — Elemental Whale",
    "1/4",
    "Flying",
    "Opus — Whenever you cast an instant or sorcery spell, this creature gets +3/+0 until end of turn. If five or more mana was spent to cast that spell, put three +1/+1 counters on this creature instead."
  ]

def spellbookSeeker : CardDef :=
  fromOracle [
    "Spellbook Seeker",
    "{3}{U}",
    "Creature — Bird Wizard",
    "3/3",
    "Flying",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Careful Study",
    "{U}",
    "Sorcery",
    "Draw two cards, then discard two cards."
  ]

def spiritMascot : CardDef :=
  fromOracle [
    "Spirit Mascot",
    "{R}{W}",
    "Creature — Spirit Ox",
    "2/2",
    "Whenever one or more cards leave your graveyard, put a +1/+1 counter on this creature."
  ]

def spiritcallEnthusiast : CardDef :=
  fromOracle [
    "Spiritcall Enthusiast",
    "{2}{W}",
    "Creature — Cat Cleric",
    "3/3",
    "Whenever one or more tokens you control enter, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Scrollboost",
    "{1}{W}",
    "Sorcery",
    "One or two target creatures each get +2/+2 until end of turn."
  ]

def splatterTechnique : CardDef :=
  fromOracle [
    "Splatter Technique",
    "{1}{U}{U}{R}{R}",
    "Sorcery",
    "Choose one —",
    "• Draw four cards.",
    "• Splatter Technique deals 4 damage to each creature and planeswalker."
  ]

def stadiumTidalmage : CardDef :=
  fromOracle [
    "Stadium Tidalmage",
    "{2}{U}{R}",
    "Creature — Djinn Sorcerer",
    "4/4",
    "Whenever this creature enters or attacks, you may draw a card. If you do, discard a card."
  ]

def standUpForYourself : CardDef :=
  fromOracle [
    "Stand Up for Yourself",
    "{2}{W}",
    "Instant",
    "Destroy target creature with power 3 or greater."
  ]

def startledRelicSloth : CardDef :=
  fromOracle [
    "Startled Relic Sloth",
    "{2}{R}{W}",
    "Creature — Sloth Beast",
    "4/4",
    "Trample, lifelink",
    "At the beginning of combat on your turn, exile up to one target card from a graveyard."
  ]

def stealTheShow : CardDef :=
  fromOracle [
    "Steal the Show",
    "{2}{R}",
    "Sorcery",
    "Choose one or both —",
    "• Target player discards any number of cards, then draws that many cards.",
    "• Steal the Show deals damage equal to the number of instant and sorcery cards in your graveyard to target creature or planeswalker."
  ]

def stirringHonormancer : CardDef :=
  fromOracle [
    "Stirring Honormancer",
    "{2}{W}{W/B}{B}",
    "Creature — Rhino Bard",
    "4/5",
    "When this creature enters, look at the top X cards of your library, where X is the number of creatures you control. Put one of those cards into your hand and the rest into your graveyard."
  ]

def stirringHopesinger : CardDef :=
  fromOracle [
    "Stirring Hopesinger",
    "{2}{W}",
    "Creature — Bird Bard",
    "1/3",
    "Flying, lifelink",
    "Repartee — Whenever you cast an instant or sorcery spell that targets a creature, put a +1/+1 counter on each creature you control."
  ]

def stoneDocent : CardDef :=
  fromOracle [
    "Stone Docent",
    "{1}{W}",
    "Creature — Spirit Chimera",
    "3/1",
    "{W}, Exile this card from your graveyard: You gain 2 life. Surveil 1. Activate only as a sorcery. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def stormcarvedCoast : CardDef :=
  fromOracle [
    "Stormcarved Coast",
    "Land",
    "This land enters tapped unless you control two or more other lands.",
    "{T}: Add {U} or {R}."
  ]

def stressDream : CardDef :=
  fromOracle [
    "Stress Dream",
    "{3}{U}{R}",
    "Instant",
    "Stress Dream deals 5 damage to up to one target creature. Look at the top two cards of your library. Put one of those cards into your hand and the other on the bottom of your library."
  ]

def strifeScholar : CardDef :=
  fromOracle [
    "Strife Scholar",
    "{2}{R}",
    "Creature — Orc Sorcerer",
    "3/2",
    "Ward—Pay 2 life.",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Awaken the Ages",
    "{5}{R}",
    "Sorcery",
    "Create two 2/2 red and white Spirit creature tokens."
  ]

def strixhavenSkycoach : CardDef :=
  fromOracle [
    "Strixhaven Skycoach",
    "{3}",
    "Artifact — Vehicle",
    "3/2",
    "Flying",
    "When this Vehicle enters, you may search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def studiousFirstYear : CardDef :=
  fromOracle [
    "Studious First-Year",
    "{G}",
    "Creature — Bear Wizard",
    "1/1",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Rampant Growth",
    "{1}{G}",
    "Sorcery",
    "Search your library for a basic land card, put that card onto the battlefield tapped, then shuffle."
  ]

def summonedDromedary : CardDef :=
  fromOracle [
    "Summoned Dromedary",
    "{3}{W}",
    "Creature — Spirit Camel",
    "4/3",
    "Vigilance",
    "{1}{W}: Return this card from your graveyard to your hand. Activate only as a sorcery."
  ]

def sunderingArchaic : CardDef :=
  fromOracle [
    "Sundering Archaic",
    "{6}",
    "Creature — Avatar",
    "3/3",
    "Converge — When this creature enters, exile target nonland permanent an opponent controls with mana value less than or equal to the number of colors of mana spent to cast this creature.",
    "{2}: Put target card from a graveyard on the bottom of its owner's library."
  ]

def sundownPass : CardDef :=
  fromOracle [
    "Sundown Pass",
    "Land",
    "This land enters tapped unless you control two or more other lands.",
    "{T}: Add {R} or {W}."
  ]

def suspendAggression : CardDef :=
  fromOracle [
    "Suspend Aggression",
    "{1}{R}{W}",
    "Instant",
    "Exile target nonland permanent and the top card of your library. For each of those cards, its owner may play it until the end of their next turn."
  ]

def tabletOfDiscovery : CardDef :=
  fromOracle [
    "Tablet of Discovery",
    "{2}{R}",
    "Artifact",
    "When this artifact enters, mill a card. You may play that card this turn. (To mill a card, put the top card of your library into your graveyard.)",
    "{T}: Add {R}.",
    "{T}: Add {R}{R}. Spend this mana only to cast instant and sorcery spells."
  ]

def tackleArtist : CardDef :=
  fromOracle [
    "Tackle Artist",
    "{3}{R}",
    "Creature — Orc Sorcerer",
    "4/3",
    "Trample",
    "Opus — Whenever you cast an instant or sorcery spell, put a +1/+1 counter on this creature. If five or more mana was spent to cast that spell, put two +1/+1 counters on this creature instead."
  ]

def tamObservantSequencer : CardDef :=
  fromOracle [
    "Tam, Observant Sequencer",
    "{2}{G}{U}",
    "Legendary Creature — Gorgon Wizard",
    "4/3",
    "Landfall — Whenever a land you control enters, Tam becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Deep Sight",
    "{G}{U}",
    "Sorcery",
    "You draw a card and gain 1 life."
  ]

def teachersPest : CardDef :=
  fromOracle [
    "Teacher's Pest",
    "{B}{G}",
    "Creature — Skeleton Pest",
    "1/1",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever this creature attacks, you gain 1 life.",
    "{B}{G}: Return this card from your graveyard to the battlefield tapped."
  ]

def tenuredConcocter : CardDef :=
  fromOracle [
    "Tenured Concocter",
    "{4}{G}",
    "Creature — Troll Druid",
    "4/5",
    "Vigilance",
    "Whenever this creature becomes the target of a spell or ability an opponent controls, you may draw a card.",
    "Infusion — This creature gets +2/+0 as long as you gained life this turn."
  ]

def testerOfTheTangential : CardDef :=
  fromOracle [
    "Tester of the Tangential",
    "{1}{U}",
    "Creature — Djinn Wizard",
    "1/1",
    "Increment (Whenever you cast a spell, if the amount of mana you spent is greater than this creature's power or toughness, put a +1/+1 counter on this creature.)",
    "At the beginning of combat on your turn, you may pay {X}. When you do, move X +1/+1 counters from this creature onto another target creature."
  ]

def textbookTabulator : CardDef :=
  fromOracle [
    "Textbook Tabulator",
    "{2}{U}",
    "Creature — Frog Wizard",
    "0/3",
    "Increment (Whenever you cast a spell, if the amount of mana you spent is greater than this creature's power or toughness, put a +1/+1 counter on this creature.)",
    "When this creature enters, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def theDawningArchaic : CardDef :=
  fromOracle [
    "The Dawning Archaic",
    "{10}",
    "Legendary Creature — Avatar",
    "7/7",
    "This spell costs {1} less to cast for each instant and sorcery card in your graveyard.",
    "Reach",
    "Whenever The Dawning Archaic attacks, you may cast target instant or sorcery card from your graveyard without paying its mana cost. If that spell would be put into your graveyard, exile it instead."
  ]

def thornfistStriker : CardDef :=
  fromOracle [
    "Thornfist Striker",
    "{2}{G}",
    "Creature — Elf Druid",
    "3/3",
    "Ward {1} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {1}.)",
    "Infusion — Creatures you control get +1/+0 and have trample as long as you gained life this turn."
  ]

def thunderdrumSoloist : CardDef :=
  fromOracle [
    "Thunderdrum Soloist",
    "{1}{R}",
    "Creature — Dwarf Bard",
    "1/3",
    "Reach",
    "Opus — Whenever you cast an instant or sorcery spell, this creature deals 1 damage to each opponent. If five or more mana was spent to cast that spell, this creature deals 3 damage to each opponent instead."
  ]

def titansGrave : CardDef :=
  fromOracle [
    "Titan's Grave",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B} or {G}.",
    "{2}{B}{G}, {T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def togetherAsOne : CardDef :=
  fromOracle [
    "Together as One",
    "{6}",
    "Sorcery",
    "Converge — Target player draws X cards, Together as One deals X damage to any target, and you gain X life, where X is the number of colors of mana spent to cast this spell."
  ]

def tomeBlast : CardDef :=
  fromOracle [
    "Tome Blast",
    "{1}{R}",
    "Sorcery",
    "Tome Blast deals 2 damage to any target.",
    "Flashback {4}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def topiaryLecturer : CardDef :=
  fromOracle [
    "Topiary Lecturer",
    "{2}{G}",
    "Creature — Elf Druid",
    "1/2",
    "Increment (Whenever you cast a spell, if the amount of mana you spent is greater than this creature's power or toughness, put a +1/+1 counter on this creature.)",
    "{T}: Add an amount of {G} equal to this creature's power."
  ]

def tragedyFeaster : CardDef :=
  fromOracle [
    "Tragedy Feaster",
    "{2}{B}{B}",
    "Creature — Demon",
    "7/6",
    "Trample",
    "Ward—Discard a card.",
    "Infusion — At the beginning of your end step, sacrifice a permanent unless you gained life this turn."
  ]

def transcendentArchaic : CardDef :=
  fromOracle [
    "Transcendent Archaic",
    "{7}",
    "Creature — Avatar",
    "6/6",
    "Vigilance",
    "Converge — When this creature enters, you may draw X cards, where X is the number of colors of mana spent to cast this spell. If you draw one or more cards this way, discard two cards."
  ]

def traumaticCritique : CardDef :=
  fromOracle [
    "Traumatic Critique",
    "{X}{U}{R}",
    "Instant",
    "Traumatic Critique deals X damage to any target. Draw two cards, then discard a card."
  ]

def ulnaAlleyShopkeep : CardDef :=
  fromOracle [
    "Ulna Alley Shopkeep",
    "{2}{B}",
    "Creature — Goblin Warlock",
    "2/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Infusion — This creature gets +2/+0 as long as you gained life this turn."
  ]

def unsubtleMockery : CardDef :=
  fromOracle [
    "Unsubtle Mockery",
    "{2}{R}",
    "Instant",
    "Unsubtle Mockery deals 4 damage to target creature. Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def vastlandsScavenger : CardDef :=
  fromOracle [
    "Vastlands Scavenger",
    "{1}{G}{G}",
    "Creature — Bear Druid",
    "4/4",
    "Deathtouch",
    "This creature enters prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Bind to Life",
    "{4}{G}",
    "Instant",
    "Mill seven cards. Then put a creature card from among them onto the battlefield."
  ]

def vibrantOutburst : CardDef :=
  fromOracle [
    "Vibrant Outburst",
    "{U}{R}",
    "Instant",
    "Vibrant Outburst deals 3 damage to any target. Tap up to one target creature."
  ]

def viciousRivalry : CardDef :=
  fromOracle [
    "Vicious Rivalry",
    "{2}{B}{G}",
    "Sorcery",
    "As an additional cost to cast this spell, pay X life.",
    "Destroy all artifacts and creatures with mana value X or less."
  ]

def visionarysDance : CardDef :=
  fromOracle [
    "Visionary's Dance",
    "{5}{U}{R}",
    "Sorcery",
    "Create two 3/3 blue and red Elemental creature tokens with flying.",
    "{2}, Discard this card: Look at the top two cards of your library. Put one of them into your hand and the other into your graveyard."
  ]

def wanderOff : CardDef :=
  fromOracle [
    "Wander Off",
    "{3}{B}",
    "Instant",
    "Exile target creature."
  ]

def wildHypothesis : CardDef :=
  fromOracle [
    "Wild Hypothesis",
    "{X}{G}",
    "Sorcery",
    "Create a 0/0 green and blue Fractal creature token. Put X +1/+1 counters on it.",
    "Surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def wildgrowthArchaic : CardDef :=
  fromOracle [
    "Wildgrowth Archaic",
    "{2/G}{2/G}",
    "Creature — Avatar",
    "0/0",
    "Reach, trample",
    "Converge — This creature enters with a +1/+1 counter on it for each color of mana spent to cast it.",
    "Whenever you cast a creature spell, that creature enters with X additional +1/+1 counters on it, where X is the number of colors of mana spent to cast it."
  ]

def wiltInTheHeat : CardDef :=
  fromOracle [
    "Wilt in the Heat",
    "{2}{R}{W}",
    "Instant",
    "This spell costs {2} less to cast if one or more cards left your graveyard this turn.",
    "Wilt in the Heat deals 5 damage to target creature. If that creature would die this turn, exile it instead."
  ]

def wisdomOfAges : CardDef :=
  fromOracle [
    "Wisdom of Ages",
    "{4}{U}{U}{U}",
    "Sorcery",
    "Return all instant and sorcery cards from your graveyard to your hand. You have no maximum hand size for the rest of the game.",
    "Exile Wisdom of Ages."
  ]

def witherbloomCharm : CardDef :=
  fromOracle [
    "Witherbloom Charm",
    "{B}{G}",
    "Instant",
    "Choose one —",
    "• You may sacrifice a permanent. If you do, draw two cards.",
    "• You gain 5 life.",
    "• Destroy target nonland permanent with mana value 2 or less."
  ]

def witherbloomTheBalancer : CardDef :=
  fromOracle [
    "Witherbloom, the Balancer",
    "{6}{B}{G}",
    "Legendary Creature — Elder Dragon",
    "5/5",
    "Affinity for creatures (This spell costs {1} less to cast for each creature you control.)",
    "Flying, deathtouch",
    "Instant and sorcery spells you cast have affinity for creatures."
  ]

def witheringCurse : CardDef :=
  fromOracle [
    "Withering Curse",
    "{1}{B}{B}",
    "Sorcery",
    "All creatures get -2/-2 until end of turn.",
    "Infusion — If you gained life this turn, destroy all creatures instead."
  ]

def zaffaiAndTheTempests : CardDef :=
  fromOracle [
    "Zaffai and the Tempests",
    "{5}{U}{R}",
    "Legendary Creature — Human Bard Sorcerer",
    "5/7",
    "Once during each of your turns, you may cast an instant or sorcery spell from your hand without paying its mana cost."
  ]

def zealousLorecaster : CardDef :=
  fromOracle [
    "Zealous Lorecaster",
    "{5}{R}",
    "Creature — Giant Sorcerer",
    "4/4",
    "When this creature enters, return target instant or sorcery card from your graveyard to your hand."
  ]

def zimonesExperiment : CardDef :=
  fromOracle [
    "Zimone's Experiment",
    "{3}{G}",
    "Sorcery",
    "Look at the top five cards of your library. You may reveal up to two creature and/or land cards from among them, then put the rest on the bottom of your library in a random order. Put all land cards revealed this way onto the battlefield tapped and put all creature cards revealed this way into your hand."
  ]

/-- Every unique card in Secrets of Strixhaven (SOS). -/
@[irreducible, noinline] def secretsOfStrixhavenCards : Array CardDef := #[
  aberrantManawurm,
  abigalePoetLaureate,
  abstractPaintmage,
  additiveEvolution,
  adventurousEater,
  ajanisResponse,
  ambitiousAugmenter,
  ancestralAnger,
  antiquitiesOnTheLoose,
  appliedGeometry,
  arcaneOmens,
  archaicsAgony,
  arkOfHunger,
  arnynDeathbloomBotanist,
  artisticProcess,
  ascendantDustspeaker,
  azizaMageTowerCaptain,
  banishingBetrayal,
  bertaWiseExtrapolator,
  biblioplexTomekeeper,
  blazingFiresinger,
  blechLoafingPest,
  bogwaterLumaret,
  borrowedKnowledge,
  brushOff,
  burrogBanemaker,
  burrogBarrage,
  campusComposer,
  cauldronOfEssence,
  chargingStrifeknight,
  chaseInspiration,
  cheerfulOsteomancer,
  chelonianTackle,
  choreographedSparks,
  colorstormStallion,
  colossusOfTheBloodAge,
  comfortingCounsel,
  conciliatorsDuelist,
  costOfBrilliance,
  cuboidColony,
  daydream,
  deathcapGlade,
  decorumDissertation,
  delugeVirtuoso,
  diaryOfDreams,
  digSiteInventory,
  dinasGuidance,
  dissectionPractice,
  divergentEquation,
  dreamrootCascade,
  duelTactics,
  eagerGlyphmage,
  echocastingSymposium,
  efflorescence,
  elementalMascot,
  eliteInterceptor,
  embraceTheParadox,
  emeritusOfAbundance,
  emeritusOfConflict,
  emeritusOfIdeation,
  emeritusOfTruce,
  emeritusOfWoe,
  emilVastlandsRoamer,
  encouragingAviator,
  endOfTheHunt,
  ennisDebateModerator,
  environmentalScientist,
  erode,
  essenceScatter,
  essenceknitScholar,
  eternalStudent,
  exhibitionTidecaller,
  expressiveFiredancer,
  fieldsOfStrife,
  fixWhatsBroken,
  flashback,
  flowState,
  followTheLumarets,
  foolishFate,
  forest,
  forumNecroscribe,
  forumOfAmity,
  fractalAnomaly,
  fractalMascot,
  fractalTender,
  fractalize,
  garrisonExcavator,
  geometersArthropod,
  germinationPracticum,
  gloriousDecay,
  goblinGlasswright,
  graduationDay,
  grappleWithDeath,
  graveResearcher,
  greatHallOfTheBiblioplex,
  groupProject,
  growthCurve,
  hardenedAcademic,
  harmonizedTrio,
  harshAnnotation,
  heatedArgument,
  homesickness,
  honorboundPage,
  hungryGraffalon,
  hydroChanneler,
  imperiousInkmage,
  impracticalJoke,
  improvisationCapstone,
  infirmaryHealer,
  informedInkwright,
  inklingMascot,
  inkshapeDemonstrator,
  interjection,
  island,
  jadziStewardOfFate,
  joinedResearchers,
  killiansConfidence,
  kirolHistoryBuff,
  landscapePainter,
  lastGasp,
  lecturingScornmage,
  leechCollector,
  livingHistory,
  lluwenExchangeStudent,
  loreholdCharm,
  loreholdTheHistorian,
  lumaretsFavor,
  maelstromArtisan,
  mageTowerReferee,
  magmabloodArchaic,
  manaSculpt,
  masterfulFlourish,
  mathemagics,
  matterbendingMage,
  melancholicPoet,
  micaReaderOfRuins,
  mindIntoMatter,
  mindRoots,
  mindfulBiomancer,
  moltenNote,
  moltenCoreMaestro,
  momentOfReckoning,
  moseoVeinsNewDean,
  mountain,
  museSeeker,
  musesEncouragement,
  nitaForumConciliator,
  noxiousNewt,
  oldGrowthEducator,
  oraclesRestoration,
  orysaTideChoreographer,
  owlinHistorian,
  pageLooseLeaf,
  paradoxGardens,
  paradoxSurveyor,
  pensiveProfessor,
  pestMascot,
  pestbroodSloth,
  petrifiedHamlet,
  pigmentWrangler,
  plains,
  planarEngineering,
  poisonersApprentice,
  postmortemProfessor,
  potionersTrove,
  poxPlague,
  practicedOffense,
  practicedScrollsmith,
  primaryResearch,
  prismariCharm,
  prismariTheInspiration,
  procrastinate,
  proctorsGaze,
  professorDellianFel,
  pterafractyl,
  pullFromTheGrave,
  pursueThePast,
  quandrixCharm,
  quandrixTheProof,
  quickStudy,
  quillBladeLaureate,
  rabidAttack,
  ralZarekGuestLecturer,
  rancorousArchaic,
  rapierWit,
  rapturousMoment,
  rearingEmbermare,
  rehearsedDebater,
  renderSpeechless,
  resonatingLute,
  restorationSeminar,
  rootManipulation,
  rubbleRouser,
  runBehind,
  sanarUnfinishedGenius,
  scathingShadelock,
  schemingSilvertongue,
  scoldingAdministrator,
  seizeTheSpoils,
  sendInThePest,
  shatteredAcolyte,
  shatteredSanctum,
  shopkeepersBane,
  silverquillCharm,
  silverquillTheDisputant,
  skycoachConductor,
  skycoachWaypoint,
  slumberingTrudge,
  snarlSong,
  sneeringShadewriter,
  snoopingPage,
  soaringStoneglider,
  socialSnub,
  spectacleSummit,
  spectacularSkywhale,
  spellbookSeeker,
  spiritMascot,
  spiritcallEnthusiast,
  splatterTechnique,
  stadiumTidalmage,
  standUpForYourself,
  startledRelicSloth,
  stealTheShow,
  stirringHonormancer,
  stirringHopesinger,
  stoneDocent,
  stormcarvedCoast,
  stressDream,
  strifeScholar,
  strixhavenSkycoach,
  studiousFirstYear,
  summonedDromedary,
  sunderingArchaic,
  sundownPass,
  suspendAggression,
  swamp,
  tabletOfDiscovery,
  tackleArtist,
  tamObservantSequencer,
  teachersPest,
  tenuredConcocter,
  terramorphicExpanse,
  testerOfTheTangential,
  textbookTabulator,
  theDawningArchaic,
  thornfistStriker,
  thunderdrumSoloist,
  titansGrave,
  togetherAsOne,
  tomeBlast,
  topiaryLecturer,
  tragedyFeaster,
  transcendentArchaic,
  traumaticCritique,
  ulnaAlleyShopkeep,
  unsubtleMockery,
  vastlandsScavenger,
  vibrantOutburst,
  viciousRivalry,
  visionarysDance,
  wanderOff,
  wildHypothesis,
  wildgrowthArchaic,
  wiltInTheHeat,
  wisdomOfAges,
  witherbloomCharm,
  witherbloomTheBalancer,
  witheringCurse,
  zaffaiAndTheTempests,
  zealousLorecaster,
  zimonesExperiment
]

end Mtg.Engine.Catalog
