import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.Fallout
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.MurdersAtKarlovManor
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionBreakingNews
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RavnicaClueEdition
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Ravnica Remastered catalog

Oracle characteristics for every unique playable card in *Ravnica Remastered*
(RVR). Each new card is defined by its official Gatherer Oracle text, and
every rules line is modeled: no card keeps a line as printed text. Reprints
already defined in earlier catalog modules are reused directly.

Source: Gatherer set `RVR` (https://gatherer.wizards.com/sets/RVR; 477 English entries
deduplicating to 313 unique playable Oracle cards: 188 new cards including 7 Split cards,
plus 125 reprints including 3 Split cards). When Scryfall does not match
Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def actOfTreason : CardDef :=
  fromOracle [
    "Act of Treason",
    "{2}{R}",
    "Sorcery",
    "Gain control of target creature until end of turn. Untap that creature. It gains haste until end of turn. (It can attack and {T} this turn.)"
  ]

def aetherplasm : CardDef :=
  fromOracle [
    "Aetherplasm",
    "{2}{U}{U}",
    "Creature — Illusion",
    "1/1",
    "Whenever this creature blocks a creature, you may return this creature to its owner's hand. If you do, you may put a creature card from your hand onto the battlefield blocking that creature."
  ]

def angelicExaltation : CardDef :=
  fromOracle [
    "Angelic Exaltation",
    "{3}{W}",
    "Enchantment",
    "Whenever a creature you control attacks alone, it gets +X/+X until end of turn, where X is the number of creatures you control."
  ]

def arclightPhoenix : CardDef :=
  fromOracle [
    "Arclight Phoenix",
    "{3}{R}",
    "Creature — Phoenix",
    "3/2",
    "Flying, haste",
    "At the beginning of combat on your turn, if you've cast three or more instant and sorcery spells this turn, return this card from your graveyard to the battlefield."
  ]

def armoryGuard : CardDef :=
  fromOracle [
    "Armory Guard",
    "{3}{W}",
    "Creature — Giant Soldier",
    "2/5",
    "This creature has vigilance as long as you control a Gate."
  ]

def arrestersZeal : CardDef :=
  fromOracle [
    "Arrester's Zeal",
    "{W}",
    "Instant",
    "Target creature gets +2/+2 until end of turn.",
    "Addendum — If you cast this spell during your main phase, that creature gains flying until end of turn."
  ]

def assureAssemble : CardDef :=
  fromOracle [
    "Assure",
    "{G/W}{G/W}",
    "Instant",
    "Put a +1/+1 counter on target creature. That creature gains indestructible until end of turn.",
    "//SPLIT//",
    "Assemble",
    "{4}{G}{W}",
    "Instant",
    "Create three 2/2 green and white Elf Knight creature tokens with vigilance."
  ]

def aureliaExemplarOfJustice : CardDef :=
  fromOracle [
    "Aurelia, Exemplar of Justice",
    "{2}{R}{W}",
    "Legendary Creature — Angel",
    "2/5",
    "Flying",
    "Mentor (Whenever this creature attacks, put a +1/+1 counter on target attacking creature with lesser power.)",
    "At the beginning of combat on your turn, choose up to one target creature you control. Until end of turn, that creature gets +2/+0, gains trample if it's red, and gains vigilance if it's white."
  ]

def azoriusGuildmage : CardDef :=
  fromOracle [
    "Azorius Guildmage",
    "{W/U}{W/U}",
    "Creature — Vedalken Wizard",
    "2/2",
    "{2}{W}: Tap target creature.",
    "{2}{U}: Counter target activated ability. (Mana abilities can't be targeted.)"
  ]

def basilicaGuards : CardDef :=
  fromOracle [
    "Basilica Guards",
    "{2}{W}",
    "Creature — Human Soldier",
    "1/4",
    "Defender",
    "Extort (Whenever you cast a spell, you may pay {W/B}. If you do, each opponent loses 1 life and you gain that much life.)"
  ]

def bedeckBedazzle : CardDef :=
  fromOracle [
    "Bedeck",
    "{B/R}{B/R}",
    "Instant",
    "Target creature gets +3/-3 until end of turn.",
    "//SPLIT//",
    "Bedazzle",
    "{4}{B}{R}",
    "Instant",
    "Destroy target nonbasic land. Bedazzle deals 2 damage to target opponent or planeswalker."
  ]

def bladebrand : CardDef :=
  fromOracle [
    "Bladebrand",
    "{1}{B}",
    "Instant",
    "Target creature gains deathtouch until end of turn.",
    "Draw a card."
  ]

def blazingArchon : CardDef :=
  fromOracle [
    "Blazing Archon",
    "{6}{W}{W}{W}",
    "Creature — Archon",
    "5/6",
    "Flying",
    "Creatures can't attack you."
  ]

def blindHunter : CardDef :=
  fromOracle [
    "Blind Hunter",
    "{2}{W}{B}",
    "Creature — Bat",
    "2/2",
    "Flying",
    "Haunt (When this creature dies, exile it haunting target creature.)",
    "When this creature enters or the creature it haunts dies, target player loses 2 life and you gain 2 life."
  ]

def blindObedience : CardDef :=
  fromOracle [
    "Blind Obedience",
    "{1}{W}",
    "Enchantment",
    "Extort (Whenever you cast a spell, you may pay {W/B}. If you do, each opponent loses 1 life and you gain that much life.)",
    "Artifacts and creatures your opponents control enter tapped."
  ]

def bloodfrayGiant : CardDef :=
  fromOracle [
    "Bloodfray Giant",
    "{2}{R}{R}",
    "Creature — Giant",
    "4/3",
    "Trample",
    "Unleash (You may have this creature enter with a +1/+1 counter on it. It can't block as long as it has a +1/+1 counter on it.)"
  ]

def bomberCorps : CardDef :=
  fromOracle [
    "Bomber Corps",
    "{1}{R}",
    "Creature — Human Soldier",
    "1/2",
    "Battalion — Whenever this creature and at least two other creatures attack, this creature deals 1 damage to any target."
  ]

def borborygmosEnraged : CardDef :=
  fromOracle [
    "Borborygmos Enraged",
    "{4}{R}{R}{G}{G}",
    "Legendary Creature — Cyclops",
    "7/6",
    "Trample",
    "Whenever Borborygmos Enraged deals combat damage to a player, reveal the top three cards of your library. Put all land cards revealed this way into your hand and the rest into your graveyard.",
    "Discard a land card: Borborygmos Enraged deals 3 damage to any target."
  ]

def borosElite : CardDef :=
  fromOracle [
    "Boros Elite",
    "{W}",
    "Creature — Human Soldier",
    "1/1",
    "Battalion — Whenever this creature and at least two other creatures attack, this creature gets +2/+2 until end of turn."
  ]

def borosGuildmage : CardDef :=
  fromOracle [
    "Boros Guildmage",
    "{R/W}{R/W}",
    "Creature — Human Wizard",
    "2/2",
    "{1}{R}: Target creature gains haste until end of turn.",
    "{1}{W}: Target creature gains first strike until end of turn."
  ]

def bottledCloister : CardDef :=
  fromOracle [
    "Bottled Cloister",
    "{4}",
    "Artifact",
    "At the beginning of each opponent's upkeep, exile all cards from your hand face down.",
    "At the beginning of your upkeep, return all cards you own exiled with this artifact to your hand, then draw a card."
  ]

def bulwarkGiant : CardDef :=
  fromOracle [
    "Bulwark Giant",
    "{5}{W}",
    "Creature — Giant Soldier",
    "3/6",
    "When this creature enters, you gain 5 life."
  ]

def burnBright : CardDef :=
  fromOracle [
    "Burn Bright",
    "{2}{R}",
    "Instant",
    "Creatures you control get +2/+0 until end of turn."
  ]

def burningProphet : CardDef :=
  fromOracle [
    "Burning Prophet",
    "{1}{R}",
    "Creature — Human Wizard",
    "1/3",
    "Whenever you cast a noncreature spell, this creature gets +1/+0 until end of turn, then scry 1."
  ]

def burningTreeVandal : CardDef :=
  fromOracle [
    "Burning-Tree Vandal",
    "{2}{R}",
    "Creature — Human Rogue",
    "2/1",
    "Riot (This creature enters with your choice of a +1/+1 counter or haste.)",
    "Whenever this creature attacks, you may discard a card. If you do, draw a card."
  ]

def callOfTheConclave : CardDef :=
  fromOracle [
    "Call of the Conclave",
    "{G}{W}",
    "Sorcery",
    "Create a 3/3 green Centaur creature token."
  ]

def carom : CardDef :=
  fromOracle [
    "Carom",
    "{1}{W}",
    "Instant",
    "The next 1 damage that would be dealt to target creature this turn is dealt to another target creature instead.",
    "Draw a card."
  ]

def cartelAristocrat : CardDef :=
  fromOracle [
    "Cartel Aristocrat",
    "{W}{B}",
    "Creature — Human Advisor",
    "2/2",
    "Sacrifice another creature: This creature gains protection from the color of your choice until end of turn."
  ]

def ceruleanSphinx : CardDef :=
  fromOracle [
    "Cerulean Sphinx",
    "{4}{U}{U}",
    "Creature — Sphinx",
    "5/5",
    "Flying",
    "{U}: This creature's owner shuffles it into their library."
  ]

def chordOfCalling : CardDef :=
  fromOracle [
    "Chord of Calling",
    "{X}{G}{G}{G}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Search your library for a creature card with mana value X or less, put it onto the battlefield, then shuffle."
  ]

def cindervines : CardDef :=
  fromOracle [
    "Cindervines",
    "{R}{G}",
    "Enchantment",
    "Whenever an opponent casts a noncreature spell, this enchantment deals 1 damage to that player.",
    "{1}, Sacrifice this enchantment: Destroy target artifact or enchantment. This enchantment deals 2 damage to that permanent's controller."
  ]

def civicSaber : CardDef :=
  fromOracle [
    "Civic Saber",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+0 for each of its colors.",
    "Equip {1}"
  ]

def cloudfinRaptor : CardDef :=
  fromOracle [
    "Cloudfin Raptor",
    "{U}",
    "Creature — Bird Mutant",
    "0/1",
    "Flying",
    "Evolve (Whenever a creature you control enters, if that creature has greater power or toughness than this creature, put a +1/+1 counter on this creature.)"
  ]

def cloudstoneCurio : CardDef :=
  fromOracle [
    "Cloudstone Curio",
    "{3}",
    "Artifact",
    "Whenever a nonartifact permanent you control enters, you may return another permanent you control that shares a permanent type with it to its owner's hand."
  ]

def conclaveCavalier : CardDef :=
  fromOracle [
    "Conclave Cavalier",
    "{G}{G}{W}{W}",
    "Creature — Centaur Knight",
    "4/4",
    "Vigilance",
    "When this creature dies, create two 2/2 green and white Elf Knight creature tokens with vigilance."
  ]

def conclaveEquenaut : CardDef :=
  fromOracle [
    "Conclave Equenaut",
    "{4}{W}{W}",
    "Creature — Human Soldier",
    "3/3",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Flying"
  ]

def copyEnchantment : CardDef :=
  fromOracle [
    "Copy Enchantment",
    "{2}{U}",
    "Enchantment",
    "You may have this enchantment enter as a copy of any enchantment on the battlefield."
  ]

def cracklingDrake : CardDef :=
  fromOracle [
    "Crackling Drake",
    "{U}{U}{R}{R}",
    "Creature — Drake",
    "*/4",
    "Flying",
    "Crackling Drake's power is equal to the total number of instant and sorcery cards you own in exile and in your graveyard.",
    "When this creature enters, draw a card."
  ]

def creepingChill : CardDef :=
  fromOracle [
    "Creeping Chill",
    "{3}{B}",
    "Sorcery",
    "Creeping Chill deals 3 damage to each opponent and you gain 3 life.",
    "When Creeping Chill is put into your graveyard from your library, you may exile it. If you do, Creeping Chill deals 3 damage to each opponent and you gain 3 life."
  ]

def crocanura : CardDef :=
  fromOracle [
    "Crocanura",
    "{2}{G}",
    "Creature — Crocodile Frog",
    "1/3",
    "Reach (This creature can block creatures with flying.)",
    "Evolve (Whenever a creature you control enters, if that creature has greater power or toughness than this creature, put a +1/+1 counter on this creature.)"
  ]

def darkblast : CardDef :=
  fromOracle [
    "Darkblast",
    "{B}",
    "Instant",
    "Target creature gets -1/-1 until end of turn.",
    "Dredge 3 (If you would draw a card, you may mill three cards instead. If you do, return this card from your graveyard to your hand.)"
  ]

def debtToTheDeathless : CardDef :=
  fromOracle [
    "Debt to the Deathless",
    "{X}{W}{W}{B}{B}",
    "Sorcery",
    "Each opponent loses two times X life. You gain life equal to the life lost this way."
  ]

def debtorsTransport : CardDef :=
  fromOracle [
    "Debtors' Transport",
    "{5}{B}",
    "Creature — Thrull",
    "5/3",
    "Afterlife 2 (When this creature dies, create two 1/1 white and black Spirit creature tokens with flying.)"
  ]

def demolish : CardDef :=
  fromOracle [
    "Demolish",
    "{3}{R}",
    "Sorcery",
    "Destroy target artifact or land."
  ]

def demonfire : CardDef :=
  fromOracle [
    "Demonfire",
    "{X}{R}",
    "Sorcery",
    "Demonfire deals X damage to any target. If a creature dealt damage this way would die this turn, exile it instead.",
    "Hellbent — If you have no cards in hand, this spell can't be countered and the damage can't be prevented."
  ]

def deputyOfAcquittals : CardDef :=
  fromOracle [
    "Deputy of Acquittals",
    "{W}{U}",
    "Creature — Human Wizard",
    "2/2",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "When this creature enters, you may return another target creature you control to its owner's hand."
  ]

def devouringLight : CardDef :=
  fromOracle [
    "Devouring Light",
    "{1}{W}{W}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Exile target attacking or blocking creature."
  ]

def dimirHouseGuard : CardDef :=
  fromOracle [
    "Dimir House Guard",
    "{3}{B}",
    "Creature — Skeleton",
    "2/3",
    "Fear (This creature can't be blocked except by artifact creatures and/or black creatures.)",
    "Sacrifice a creature: Regenerate this creature.",
    "Transmute {1}{B}{B} ({1}{B}{B}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

def disembowel : CardDef :=
  fromOracle [
    "Disembowel",
    "{X}{B}",
    "Instant",
    "Destroy target creature with mana value X."
  ]

def dogpile : CardDef :=
  fromOracle [
    "Dogpile",
    "{3}{R}",
    "Instant",
    "Dogpile deals damage to any target equal to the number of attacking creatures you control."
  ]

def domriRade : CardDef :=
  fromOracle [
    "Domri Rade",
    "{1}{R}{G}",
    "Legendary Planeswalker — Domri",
    "Loyalty: 3",
    "+1: Look at the top card of your library. If it's a creature card, you may reveal it and put it into your hand.",
    "−2: Target creature you control fights another target creature.",
    "−7: You get an emblem with \"Creatures you control have double strike, trample, hexproof, and haste.\""
  ]

def downsize : CardDef :=
  fromOracle [
    "Downsize",
    "{U}",
    "Instant",
    "Target creature you don't control gets -4/-0 until end of turn.",
    "Overload {2}{U} (You may cast this spell for its overload cost. If you do, change \"target\" in its text to \"each.\")"
  ]

def dreadbore : CardDef :=
  fromOracle [
    "Dreadbore",
    "{B}{R}",
    "Sorcery",
    "Destroy target creature or planeswalker."
  ]

def dreadmalkin : CardDef :=
  fromOracle [
    "Dreadmalkin",
    "{B}",
    "Creature — Zombie Cat",
    "1/1",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "{2}{B}, Sacrifice another creature or planeswalker: Put two +1/+1 counters on this creature."
  ]

def driftOfPhantasms : CardDef :=
  fromOracle [
    "Drift of Phantasms",
    "{2}{U}",
    "Creature — Spirit",
    "0/5",
    "Defender (This creature can't attack.)",
    "Flying",
    "Transmute {1}{U}{U} ({1}{U}{U}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

def drudgeBeetle : CardDef :=
  fromOracle [
    "Drudge Beetle",
    "{1}{G}",
    "Creature — Insect",
    "2/2",
    "Scavenge {5}{G} ({5}{G}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Scavenge only as a sorcery.)"
  ]

def enterTheInfinite : CardDef :=
  fromOracle [
    "Enter the Infinite",
    "{8}{U}{U}{U}{U}",
    "Sorcery",
    "Draw cards equal to the number of cards in your library, then put a card from your hand on top of your library. You have no maximum hand size until your next turn."
  ]

def experimentOne : CardDef :=
  fromOracle [
    "Experiment One",
    "{G}",
    "Creature — Human Ooze",
    "1/1",
    "Evolve (Whenever a creature you control enters, if that creature has greater power or toughness than this creature, put a +1/+1 counter on this creature.)",
    "Remove two +1/+1 counters from this creature: Regenerate it. (The next time this creature would be destroyed this turn, instead tap it, remove it from combat, and heal all damage on it.)"
  ]

def eyesEverywhere : CardDef :=
  fromOracle [
    "Eyes Everywhere",
    "{2}{U}",
    "Enchantment",
    "At the beginning of your upkeep, scry 1.",
    "{5}{U}: Exchange control of this enchantment and target nonland permanent. Activate only as a sorcery."
  ]

def eyesInTheSkies : CardDef :=
  fromOracle [
    "Eyes in the Skies",
    "{3}{W}",
    "Instant",
    "Create a 1/1 white Bird creature token with flying, then populate. (Create a token that's a copy of a creature token you control.)"
  ]

def fblthpTheLost : CardDef :=
  fromOracle [
    "Fblthp, the Lost",
    "{1}{U}",
    "Legendary Creature — Homunculus",
    "1/1",
    "When Fblthp enters, draw a card. If it entered from your library or was cast from your library, draw two cards instead.",
    "When Fblthp becomes the target of a spell, shuffle Fblthp into its owner's library."
  ]

def fistsOfIronwood : CardDef :=
  fromOracle [
    "Fists of Ironwood",
    "{1}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, create two 1/1 green Saproling creature tokens.",
    "Enchanted creature has trample."
  ]

def forcedAdaptation : CardDef :=
  fromOracle [
    "Forced Adaptation",
    "{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "At the beginning of your upkeep, put a +1/+1 counter on enchanted creature."
  ]

def forcedLanding : CardDef :=
  fromOracle [
    "Forced Landing",
    "{1}{G}",
    "Instant",
    "Put target creature with flying on the bottom of its owner's library."
  ]

def frilledMystic : CardDef :=
  fromOracle [
    "Frilled Mystic",
    "{G}{G}{U}{U}",
    "Creature — Elf Lizard Wizard",
    "3/2",
    "Flash",
    "When this creature enters, you may counter target spell."
  ]

def gatherCourage : CardDef :=
  fromOracle [
    "Gather Courage",
    "{G}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Target creature gets +2/+2 until end of turn."
  ]

def ghostway : CardDef :=
  fromOracle [
    "Ghostway",
    "{2}{W}",
    "Instant",
    "Exile each creature you control. Return those cards to the battlefield under their owner's control at the beginning of the next end step."
  ]

def gideonBlackblade : CardDef :=
  fromOracle [
    "Gideon Blackblade",
    "{1}{W}{W}",
    "Legendary Planeswalker — Gideon",
    "Loyalty: 4",
    "During your turn, Gideon Blackblade is a 4/4 Human Soldier creature with indestructible that's still a planeswalker.",
    "Prevent all damage that would be dealt to Gideon Blackblade during your turn.",
    "+1: Up to one other target creature you control gains your choice of vigilance, lifelink, or indestructible until end of turn.",
    "−6: Exile target nonland permanent."
  ]

def gigantoplasm : CardDef :=
  fromOracle [
    "Gigantoplasm",
    "{3}{U}",
    "Creature — Shapeshifter",
    "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield, except it has \"{X}: This creature has base power and toughness X/X.\""
  ]

def glowsporeShaman : CardDef :=
  fromOracle [
    "Glowspore Shaman",
    "{B}{G}",
    "Creature — Elf Shaman",
    "3/1",
    "When this creature enters, mill three cards. You may put a land card from your graveyard on top of your library. (To mill a card, put the top card of your library into your graveyard.)"
  ]

def gobhobblerRats : CardDef :=
  fromOracle [
    "Gobhobbler Rats",
    "{B}{R}",
    "Creature — Rat",
    "2/2",
    "Hellbent — As long as you have no cards in hand, this creature gets +1/+0 and has \"{B}: Regenerate this creature.\" (The next time it would be destroyed this turn, instead tap it, remove it from combat, and heal all damage on it.)"
  ]

def golgariFindbroker : CardDef :=
  fromOracle [
    "Golgari Findbroker",
    "{B}{B}{G}{G}",
    "Creature — Elf Shaman",
    "3/4",
    "When this creature enters, return target permanent card from your graveyard to your hand."
  ]

def golgariGraveTroll : CardDef :=
  fromOracle [
    "Golgari Grave-Troll",
    "{4}{G}",
    "Creature — Troll Skeleton",
    "0/0",
    "This creature enters with a +1/+1 counter on it for each creature card in your graveyard.",
    "{1}, Remove a +1/+1 counter from this creature: Regenerate this creature.",
    "Dredge 6 (If you would draw a card, you may mill six cards instead. If you do, return this card from your graveyard to your hand.)"
  ]

def golgariThug : CardDef :=
  fromOracle [
    "Golgari Thug",
    "{1}{B}",
    "Creature — Human Warrior",
    "1/1",
    "When this creature dies, put target creature card from your graveyard on top of your library.",
    "Dredge 4 (If you would draw a card, you may mill four cards instead. If you do, return this card from your graveyard to your hand.)"
  ]

def greaterForgeling : CardDef :=
  fromOracle [
    "Greater Forgeling",
    "{3}{R}{R}",
    "Creature — Elemental",
    "3/4",
    "{1}{R}: This creature gets +3/-3 until end of turn."
  ]

def greaterMossdog : CardDef :=
  fromOracle [
    "Greater Mossdog",
    "{3}{G}",
    "Creature — Plant Dog",
    "3/3",
    "Dredge 3 (If you would draw a card, you may mill three cards instead. If you do, return this card from your graveyard to your hand.)"
  ]

def gruulGuildmage : CardDef :=
  fromOracle [
    "Gruul Guildmage",
    "{R/G}{R/G}",
    "Creature — Human Shaman",
    "2/2",
    "({R/G} can be paid with either {R} or {G}.)",
    "{3}{R}, Sacrifice a land: This creature deals 2 damage to target player or planeswalker.",
    "{3}{G}: Target creature gets +2/+2 until end of turn."
  ]

def homingLightning : CardDef :=
  fromOracle [
    "Homing Lightning",
    "{2}{R}{R}",
    "Instant",
    "Homing Lightning deals 4 damage to target creature and each other creature with the same name as that creature."
  ]

def horncallersChant : CardDef :=
  fromOracle [
    "Horncaller's Chant",
    "{7}{G}",
    "Sorcery",
    "Create a 4/4 green Rhino creature token with trample, then populate. (Create a token that's a copy of a creature token you control.)"
  ]

def ilhargTheRazeBoar : CardDef :=
  fromOracle [
    "Ilharg, the Raze-Boar",
    "{3}{R}{R}",
    "Legendary Creature — Boar God",
    "6/6",
    "Trample",
    "Whenever Ilharg attacks, you may put a creature card from your hand onto the battlefield tapped and attacking. Return that creature to your hand at the beginning of the next end step.",
    "When Ilharg dies or is put into exile from the battlefield, you may put it into its owner's library third from the top."
  ]

def illGottenInheritance : CardDef :=
  fromOracle [
    "Ill-Gotten Inheritance",
    "{3}{B}",
    "Enchantment",
    "At the beginning of your upkeep, this enchantment deals 1 damage to each opponent and you gain 1 life.",
    "{5}{B}, Sacrifice this enchantment: It deals 4 damage to target opponent and you gain 4 life."
  ]

def illusionistsBracers : CardDef :=
  fromOracle [
    "Illusionist's Bracers",
    "{2}",
    "Artifact — Equipment",
    "Whenever an ability of equipped creature is activated, if it isn't a mana ability, copy that ability. You may choose new targets for the copy.",
    "Equip {3}"
  ]

def infernalTutor : CardDef :=
  fromOracle [
    "Infernal Tutor",
    "{1}{B}",
    "Sorcery",
    "Reveal a card from your hand. Search your library for a card with the same name as that card, reveal it, put it into your hand, then shuffle.",
    "Hellbent — If you have no cards in hand, instead search your library for a card, put it into your hand, then shuffle."
  ]

def izzetCharm : CardDef :=
  fromOracle [
    "Izzet Charm",
    "{U}{R}",
    "Instant",
    "Choose one —",
    "• Counter target noncreature spell unless its controller pays {2}.",
    "• Izzet Charm deals 2 damage to target creature.",
    "• Draw two cards, then discard two cards."
  ]

def izzetGuildmage : CardDef :=
  fromOracle [
    "Izzet Guildmage",
    "{U/R}{U/R}",
    "Creature — Human Wizard",
    "2/2",
    "({U/R} can be paid with either {U} or {R}.)",
    "{2}{U}: Copy target instant spell you control with mana value 2 or less. You may choose new targets for the copy.",
    "{2}{R}: Copy target sorcery spell you control with mana value 2 or less. You may choose new targets for the copy."
  ]

def judgesFamiliar : CardDef :=
  fromOracle [
    "Judge's Familiar",
    "{W/U}",
    "Creature — Bird",
    "1/1",
    "Flying",
    "Sacrifice this creature: Counter target instant or sorcery spell unless its controller pays {1}."
  ]

def junktroller : CardDef :=
  fromOracle [
    "Junktroller",
    "{4}",
    "Artifact Creature — Golem",
    "0/6",
    "Defender",
    "{T}: Put target card from a graveyard on the bottom of its owner's library."
  ]

def karlovOfTheGhostCouncil : CardDef :=
  fromOracle [
    "Karlov of the Ghost Council",
    "{W}{B}",
    "Legendary Creature — Spirit Advisor",
    "2/2",
    "Whenever you gain life, put two +1/+1 counters on Karlov.",
    "{W}{B}, Remove six +1/+1 counters from Karlov: Exile target creature."
  ]

def kasminasTransmutation : CardDef :=
  fromOracle [
    "Kasmina's Transmutation",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature loses all abilities and has base power and toughness 1/1."
  ]

def kayaOrzhovUsurper : CardDef :=
  fromOracle [
    "Kaya, Orzhov Usurper",
    "{1}{W}{B}",
    "Legendary Planeswalker — Kaya",
    "Loyalty: 3",
    "+1: Exile up to two target cards from a single graveyard. You gain 2 life if at least one creature card was exiled this way.",
    "−1: Exile target nonland permanent with mana value 1 or less.",
    "−5: Kaya deals damage to target player equal to the number of cards that player owns in exile and you gain that much life."
  ]

def keeningApparition : CardDef :=
  fromOracle [
    "Keening Apparition",
    "{1}{W}",
    "Creature — Spirit",
    "2/2",
    "Sacrifice this creature: Destroy target enchantment."
  ]

def keymasterRogue : CardDef :=
  fromOracle [
    "Keymaster Rogue",
    "{3}{U}",
    "Creature — Human Rogue",
    "3/2",
    "This creature can't be blocked.",
    "When this creature enters, return a creature you control to its owner's hand."
  ]

def kiorasDambreaker : CardDef :=
  fromOracle [
    "Kiora's Dambreaker",
    "{5}{U}",
    "Creature — Leviathan",
    "5/6",
    "When this creature enters, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def loamingShaman : CardDef :=
  fromOracle [
    "Loaming Shaman",
    "{2}{G}",
    "Creature — Centaur Shaman",
    "3/2",
    "When this creature enters, target player shuffles any number of target cards from their graveyard into their library."
  ]

def lordOfTheVoid : CardDef :=
  fromOracle [
    "Lord of the Void",
    "{4}{B}{B}{B}",
    "Creature — Demon",
    "7/7",
    "Flying",
    "Whenever this creature deals combat damage to a player, exile the top seven cards of that player's library, then put a creature card from among them onto the battlefield under your control."
  ]

def magewrightsStone : CardDef :=
  fromOracle [
    "Magewright's Stone",
    "{2}",
    "Artifact",
    "{1}, {T}: Untap target creature that has an activated ability with {T} in its cost."
  ]

def makeshiftBattalion : CardDef :=
  fromOracle [
    "Makeshift Battalion",
    "{2}{W}",
    "Creature — Human Soldier",
    "3/2",
    "Battalion — Whenever this creature and at least two other creatures attack, put a +1/+1 counter on this creature."
  ]

def masterOfCruelties : CardDef :=
  fromOracle [
    "Master of Cruelties",
    "{3}{B}{R}",
    "Creature — Demon",
    "1/4",
    "First strike, deathtouch",
    "This creature can only attack alone.",
    "Whenever this creature attacks a player and isn't blocked, that player's life total becomes 1. This creature assigns no combat damage this combat."
  ]

def mephiticVapors : CardDef :=
  fromOracle [
    "Mephitic Vapors",
    "{2}{B}",
    "Sorcery",
    "All creatures get -1/-1 until end of turn.",
    "Surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def merfolkOfTheDepths : CardDef :=
  fromOracle [
    "Merfolk of the Depths",
    "{4}{G/U}{G/U}",
    "Creature — Merfolk Soldier",
    "4/2",
    "Flash (You may cast this spell any time you could cast an instant.)"
  ]

def mindleechMass : CardDef :=
  fromOracle [
    "Mindleech Mass",
    "{5}{U}{B}{B}",
    "Creature — Horror",
    "6/6",
    "Trample",
    "Whenever this creature deals combat damage to a player, you may look at that player's hand. If you do, you may cast a spell from among those cards without paying its mana cost."
  ]

def ministrantOfObligation : CardDef :=
  fromOracle [
    "Ministrant of Obligation",
    "{2}{W}",
    "Creature — Human Cleric",
    "2/1",
    "Afterlife 2 (When this creature dies, create two 1/1 white and black Spirit creature tokens with flying.)"
  ]

def mistralCharger : CardDef :=
  fromOracle [
    "Mistral Charger",
    "{1}{W}",
    "Creature — Pegasus",
    "2/1",
    "Flying"
  ]

def moldervineCloak : CardDef :=
  fromOracle [
    "Moldervine Cloak",
    "{2}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +3/+3.",
    "Dredge 2 (If you would draw a card, you may mill two cards instead. If you do, return this card from your graveyard to your hand.)"
  ]

def moroii : CardDef :=
  fromOracle [
    "Moroii",
    "{2}{U}{B}",
    "Creature — Vampire",
    "4/4",
    "Flying",
    "At the beginning of your upkeep, you lose 1 life."
  ]

def mortusStrider : CardDef :=
  fromOracle [
    "Mortus Strider",
    "{1}{U}{B}",
    "Creature — Skeleton",
    "1/1",
    "When this creature dies, return it to its owner's hand."
  ]

def mourningThrull : CardDef :=
  fromOracle [
    "Mourning Thrull",
    "{1}{W/B}",
    "Creature — Thrull",
    "1/1",
    "({W/B} can be paid with either {W} or {B}.)",
    "Flying",
    "Whenever this creature deals damage, you gain that much life."
  ]

def muddleTheMixture : CardDef :=
  fromOracle [
    "Muddle the Mixture",
    "{U}{U}",
    "Instant",
    "Counter target instant or sorcery spell.",
    "Transmute {1}{U}{U} ({1}{U}{U}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

def mugging : CardDef :=
  fromOracle [
    "Mugging",
    "{R}",
    "Sorcery",
    "Mugging deals 2 damage to target creature. That creature can't block this turn."
  ]

def nicolBolasDragonGod : CardDef :=
  fromOracle [
    "Nicol Bolas, Dragon-God",
    "{U}{B}{B}{B}{R}",
    "Legendary Planeswalker — Bolas",
    "Loyalty: 4",
    "Nicol Bolas has all loyalty abilities of all other planeswalkers on the battlefield.",
    "+1: You draw a card. Each opponent exiles a card from their hand or a permanent they control.",
    "−3: Destroy target creature or planeswalker.",
    "−8: Each opponent who doesn't control a legendary creature or planeswalker loses the game."
  ]

def nightveilPredator : CardDef :=
  fromOracle [
    "Nightveil Predator",
    "{U}{U}{B}{B}",
    "Creature — Vampire",
    "3/3",
    "Flying, deathtouch",
    "Hexproof (This creature can't be the target of spells or abilities your opponents control.)"
  ]

def nivMizzetReborn : CardDef :=
  fromOracle [
    "Niv-Mizzet Reborn",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Dragon Avatar",
    "6/6",
    "Flying",
    "When Niv-Mizzet enters, reveal the top ten cards of your library. For each color pair, choose a card that's exactly those colors from among them. Put the chosen cards into your hand and the rest on the bottom of your library in a random order."
  ]

def nivMizzetTheFiremind : CardDef :=
  fromOracle [
    "Niv-Mizzet, the Firemind",
    "{2}{U}{U}{R}{R}",
    "Legendary Creature — Dragon Wizard",
    "4/4",
    "Flying",
    "Whenever you draw a card, Niv-Mizzet deals 1 damage to any target.",
    "{T}: Draw a card."
  ]

def openTheGates : CardDef :=
  fromOracle [
    "Open the Gates",
    "{G}",
    "Sorcery",
    "Search your library for a basic land card or Gate card, reveal it, put it into your hand, then shuffle."
  ]

def orzhovEnforcer : CardDef :=
  fromOracle [
    "Orzhov Enforcer",
    "{1}{B}",
    "Creature — Human Rogue",
    "1/2",
    "Deathtouch",
    "Afterlife 1 (When this creature dies, create a 1/1 white and black Spirit creature token with flying.)"
  ]

def orzhovEuthanist : CardDef :=
  fromOracle [
    "Orzhov Euthanist",
    "{2}{B}",
    "Creature — Human Assassin",
    "2/2",
    "Haunt (When this creature dies, exile it haunting target creature.)",
    "When this creature enters or the creature it haunts dies, destroy target creature that was dealt damage this turn."
  ]

def packRat : CardDef :=
  fromOracle [
    "Pack Rat",
    "{1}{B}",
    "Creature — Rat",
    "*/*",
    "Pack Rat's power and toughness are each equal to the number of Rats you control.",
    "{2}{B}, Discard a card: Create a token that's a copy of this creature."
  ]

def pariahsShield : CardDef :=
  fromOracle [
    "Pariah's Shield",
    "{5}",
    "Artifact — Equipment",
    "All damage that would be dealt to you is dealt to equipped creature instead.",
    "Equip {3}"
  ]

def perilousForays : CardDef :=
  fromOracle [
    "Perilous Forays",
    "{3}{G}{G}",
    "Enchantment",
    "{1}, Sacrifice a creature: Search your library for a land card with a basic land type, put it onto the battlefield tapped, then shuffle."
  ]

def persistentPetitioners : CardDef :=
  fromOracle [
    "Persistent Petitioners",
    "{1}{U}",
    "Creature — Human Advisor",
    "1/3",
    "{1}, {T}: Target player mills a card. (They put the top card of their library into their graveyard.)",
    "Tap four untapped Advisors you control: Target player mills twelve cards.",
    "A deck can have any number of cards named Persistent Petitioners."
  ]

def petrahydrox : CardDef :=
  fromOracle [
    "Petrahydrox",
    "{3}{U/R}",
    "Creature — Weird",
    "3/3",
    "({U/R} can be paid with either {U} or {R}.)",
    "When this creature becomes the target of a spell or ability, return this creature to its owner's hand."
  ]

def phytohydra : CardDef :=
  fromOracle [
    "Phytohydra",
    "{2}{G}{W}{W}",
    "Creature — Plant Hydra",
    "1/1",
    "If damage would be dealt to this creature, put that many +1/+1 counters on it instead."
  ]

def pithingNeedle : CardDef :=
  fromOracle [
    "Pithing Needle",
    "{1}",
    "Artifact",
    "As this artifact enters, choose a card name.",
    "Activated abilities of sources with the chosen name can't be activated unless they're mana abilities."
  ]

def proteanHulk : CardDef :=
  fromOracle [
    "Protean Hulk",
    "{5}{G}{G}",
    "Creature — Beast",
    "6/6",
    "When this creature dies, search your library for any number of creature cards with total mana value 6 or less, put them onto the battlefield, then shuffle."
  ]

def quasiduplicate : CardDef :=
  fromOracle [
    "Quasiduplicate",
    "{1}{U}{U}",
    "Sorcery",
    "Create a token that's a copy of target creature you control.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

def quench : CardDef :=
  fromOracle [
    "Quench",
    "{1}{U}",
    "Instant",
    "Counter target spell unless its controller pays {2}."
  ]

def quicken : CardDef :=
  fromOracle [
    "Quicken",
    "{U}",
    "Instant",
    "The next sorcery spell you cast this turn can be cast as though it had flash. (It can be cast any time you could cast an instant.)",
    "Draw a card."
  ]

def rakdosFirewheeler : CardDef :=
  fromOracle [
    "Rakdos Firewheeler",
    "{B}{B}{R}{R}",
    "Creature — Human Rogue",
    "4/3",
    "When this creature enters, it deals 2 damage to target opponent and 2 damage to up to one target creature or planeswalker."
  ]

def rakdosGuildmage : CardDef :=
  fromOracle [
    "Rakdos Guildmage",
    "{B/R}{B/R}",
    "Creature — Zombie Shaman",
    "2/2",
    "({B/R} can be paid with either {B} or {R}.)",
    "{3}{B}, Discard a card: Target creature gets -2/-2 until end of turn.",
    "{3}{R}: Create a 2/1 red Goblin creature token with haste. Exile it at the beginning of the next end step."
  ]

def rakdosPitDragon : CardDef :=
  fromOracle [
    "Rakdos Pit Dragon",
    "{2}{R}{R}",
    "Creature — Dragon",
    "3/3",
    "{R}{R}: This creature gains flying until end of turn.",
    "{R}: This creature gets +1/+0 until end of turn.",
    "Hellbent — This creature has double strike as long as you have no cards in hand."
  ]

def ralZarek : CardDef :=
  fromOracle [
    "Ral Zarek",
    "{2}{U}{R}",
    "Legendary Planeswalker — Ral",
    "Loyalty: 4",
    "+1: Tap target permanent, then untap another target permanent.",
    "−2: Ral Zarek deals 3 damage to any target.",
    "−7: Flip five coins. Take an extra turn after this one for each coin that comes up heads."
  ]

def rampagingRendhorn : CardDef :=
  fromOracle [
    "Rampaging Rendhorn",
    "{4}{G}",
    "Creature — Beast",
    "4/4",
    "Riot (This creature enters with your choice of a +1/+1 counter or haste.)"
  ]

def repudiateReplicate : CardDef :=
  fromOracle [
    "Repudiate",
    "{G/U}{G/U}",
    "Instant",
    "Counter target activated or triggered ability. (Mana abilities can't be targeted.)",
    "//SPLIT//",
    "Replicate",
    "{1}{G}{U}",
    "Sorcery",
    "Create a token that's a copy of target creature you control."
  ]

def responseResurgence : CardDef :=
  fromOracle [
    "Response",
    "{R/W}{R/W}",
    "Instant",
    "Response deals 5 damage to target attacking or blocking creature.",
    "//SPLIT//",
    "Resurgence",
    "{3}{R}{W}",
    "Sorcery",
    "Creatures you control gain first strike and vigilance until end of turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

def revivalRevenge : CardDef :=
  fromOracle [
    "Revival",
    "{W/B}{W/B}",
    "Sorcery",
    "Return target creature card with mana value 3 or less from your graveyard to the battlefield.",
    "//SPLIT//",
    "Revenge",
    "{4}{W}{B}",
    "Sorcery",
    "Double your life total. Target opponent loses half their life, rounded up."
  ]

def risingPopulace : CardDef :=
  fromOracle [
    "Rising Populace",
    "{2}{W}",
    "Creature — Human",
    "2/2",
    "Whenever another creature or planeswalker you control dies, put a +1/+1 counter on this creature."
  ]

def rubblebeltMaaka : CardDef :=
  fromOracle [
    "Rubblebelt Maaka",
    "{3}{R}",
    "Creature — Cat",
    "3/3",
    "Bloodrush — {R}, Discard this card: Target attacking creature gets +3/+3 until end of turn."
  ]

def savraQueenOfTheGolgari : CardDef :=
  fromOracle [
    "Savra, Queen of the Golgari",
    "{2}{B}{G}",
    "Legendary Creature — Elf Shaman",
    "2/2",
    "Whenever you sacrifice a black creature, you may pay 2 life. If you do, each other player sacrifices a creature of their choice.",
    "Whenever you sacrifice a green creature, you may gain 2 life."
  ]

def scabClanMauler : CardDef :=
  fromOracle [
    "Scab-Clan Mauler",
    "{R}{G}",
    "Creature — Human Berserker",
    "1/1",
    "Bloodthirst 2 (If an opponent was dealt damage this turn, this creature enters with two +1/+1 counters on it.)",
    "Trample"
  ]

def scorchedRusalka : CardDef :=
  fromOracle [
    "Scorched Rusalka",
    "{R}",
    "Creature — Spirit",
    "1/1",
    "{R}, Sacrifice a creature: This creature deals 1 damage to target player or planeswalker."
  ]

def sealOfTheGuildpact : CardDef :=
  fromOracle [
    "Seal of the Guildpact",
    "{5}",
    "Artifact",
    "As this artifact enters, choose two colors.",
    "Each spell you cast costs {1} less to cast for each of the chosen colors it is."
  ]

def selesnyaEvangel : CardDef :=
  fromOracle [
    "Selesnya Evangel",
    "{G}{W}",
    "Creature — Elf Shaman",
    "1/2",
    "{1}, {T}, Tap an untapped creature you control: Create a 1/1 green Saproling creature token."
  ]

def sewerShambler : CardDef :=
  fromOracle [
    "Sewer Shambler",
    "{2}{B}",
    "Creature — Zombie",
    "2/1",
    "Swampwalk (This creature can't be blocked as long as defending player controls a Swamp.)",
    "Scavenge {2}{B} ({2}{B}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Scavenge only as a sorcery.)"
  ]

def shadowAlleyDenizen : CardDef :=
  fromOracle [
    "Shadow Alley Denizen",
    "{B}",
    "Creature — Vampire Rogue",
    "1/1",
    "Whenever another black creature you control enters, target creature gains intimidate until end of turn. (It can't be blocked except by artifact creatures and/or creatures that share a color with it.)"
  ]

def shamblingShell : CardDef :=
  fromOracle [
    "Shambling Shell",
    "{1}{B}{G}",
    "Creature — Plant Zombie",
    "3/1",
    "Sacrifice this creature: Put a +1/+1 counter on target creature.",
    "Dredge 3 (If you would draw a card, you may mill three cards instead. If you do, return this card from your graveyard to your hand.)"
  ]

def sharktocrab : CardDef :=
  fromOracle [
    "Sharktocrab",
    "{2}{G}{U}",
    "Creature — Shark Octopus Crab",
    "4/4",
    "{2}{G}{U}: Adapt 1. (If this creature has no +1/+1 counters on it, put a +1/+1 counter on it.)",
    "Whenever one or more +1/+1 counters are put on this creature, tap target creature an opponent controls. That creature doesn't untap during its controller's next untap step."
  ]

def siegeWurm : CardDef :=
  fromOracle [
    "Siege Wurm",
    "{5}{G}{G}",
    "Creature — Wurm",
    "5/5",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Trample"
  ]

def siegeOfTowers : CardDef :=
  fromOracle [
    "Siege of Towers",
    "{1}{R}",
    "Sorcery",
    "Replicate {1}{R} (When you cast this spell, copy it for each time you paid its replicate cost. You may choose new targets for the copies.)",
    "Target Mountain becomes a 3/1 creature. It's still a land."
  ]

def silentDart : CardDef :=
  fromOracle [
    "Silent Dart",
    "{1}",
    "Artifact",
    "{4}, {T}, Sacrifice this artifact: It deals 3 damage to target creature."
  ]

def simicGuildmage : CardDef :=
  fromOracle [
    "Simic Guildmage",
    "{G/U}{G/U}",
    "Creature — Elf Wizard",
    "2/2",
    "({G/U} can be paid with either {G} or {U}.)",
    "{1}{G}: Move a +1/+1 counter from target creature onto another target creature with the same controller.",
    "{1}{U}: Attach target Aura attached to a permanent to another permanent with the same controller."
  ]

def sinisterSabotage : CardDef :=
  fromOracle [
    "Sinister Sabotage",
    "{1}{U}{U}",
    "Instant",
    "Counter target spell.",
    "Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def skyHussar : CardDef :=
  fromOracle [
    "Sky Hussar",
    "{3}{W}{U}",
    "Creature — Human Knight",
    "4/3",
    "Flying",
    "When this creature enters, untap all creatures you control.",
    "Forecast — Tap two untapped white and/or blue creatures you control, Reveal this card from your hand: Draw a card. (Activate only during your upkeep and only once each turn.)"
  ]

def skyknightLegionnaire : CardDef :=
  fromOracle [
    "Skyknight Legionnaire",
    "{1}{R}{W}",
    "Creature — Human Knight",
    "2/2",
    "Flying, haste"
  ]

def slitherhead : CardDef :=
  fromOracle [
    "Slitherhead",
    "{B/G}",
    "Creature — Plant Zombie",
    "1/1",
    "Scavenge {0} ({0}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Scavenge only as a sorcery.)"
  ]

def sphinxOfNewPrahv : CardDef :=
  fromOracle [
    "Sphinx of New Prahv",
    "{W}{W}{U}{U}",
    "Creature — Sphinx",
    "4/3",
    "Flying, vigilance",
    "Spells your opponents cast that target this creature cost {2} more to cast."
  ]

def sphinxsRevelation : CardDef :=
  fromOracle [
    "Sphinx's Revelation",
    "{X}{W}{U}{U}",
    "Instant",
    "You gain X life and draw X cards."
  ]

def sproutingRenewal : CardDef :=
  fromOracle [
    "Sprouting Renewal",
    "{2}{G}",
    "Sorcery",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Choose one —",
    "• Create a 2/2 green and white Elf Knight creature token with vigilance.",
    "• Destroy target artifact or enchantment."
  ]

def stabWound : CardDef :=
  fromOracle [
    "Stab Wound",
    "{2}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets -2/-2.",
    "At the beginning of the upkeep of enchanted creature's controller, that player loses 2 life."
  ]

def stalkingVengeance : CardDef :=
  fromOracle [
    "Stalking Vengeance",
    "{5}{R}{R}",
    "Creature — Avatar",
    "5/5",
    "Haste",
    "Whenever another creature you control dies, it deals damage equal to its power to target player or planeswalker."
  ]

def stitchInTime : CardDef :=
  fromOracle [
    "Stitch in Time",
    "{1}{U}{R}",
    "Sorcery",
    "Flip a coin. If you win the flip, take an extra turn after this one."
  ]

def summaryJudgment : CardDef :=
  fromOracle [
    "Summary Judgment",
    "{1}{W}",
    "Instant",
    "Summary Judgment deals 3 damage to target tapped creature.",
    "Addendum — If you cast this spell during your main phase, it deals 5 damage instead."
  ]

def sunderShaman : CardDef :=
  fromOracle [
    "Sunder Shaman",
    "{R}{R}{G}{G}",
    "Creature — Giant Shaman",
    "5/5",
    "This creature can't be blocked by more than one creature.",
    "Whenever this creature deals combat damage to a player, destroy target artifact or enchantment that player controls."
  ]

def swordOfTheParuns : CardDef :=
  fromOracle [
    "Sword of the Paruns",
    "{4}",
    "Artifact — Equipment",
    "As long as equipped creature is tapped, tapped creatures you control get +2/+0.",
    "As long as equipped creature is untapped, untapped creatures you control get +0/+2.",
    "{3}: You may tap or untap equipped creature.",
    "Equip {3}"
  ]

def tajicLegionsEdge : CardDef :=
  fromOracle [
    "Tajic, Legion's Edge",
    "{1}{R}{W}",
    "Legendary Creature — Human Soldier",
    "3/2",
    "Haste",
    "Mentor (Whenever this creature attacks, put a +1/+1 counter on target attacking creature with lesser power.)",
    "Prevent all noncombat damage that would be dealt to other creatures you control.",
    "{R}{W}: Tajic gains first strike until end of turn."
  ]

def tasteForMayhem : CardDef :=
  fromOracle [
    "Taste for Mayhem",
    "{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+0.",
    "Hellbent — Enchanted creature gets an additional +2/+0 as long as you have no cards in hand."
  ]

def teysaOrzhovScion : CardDef :=
  fromOracle [
    "Teysa, Orzhov Scion",
    "{1}{W}{B}",
    "Legendary Creature — Human Advisor",
    "2/3",
    "Sacrifice three white creatures: Exile target creature.",
    "Whenever another black creature you control dies, create a 1/1 white Spirit creature token with flying."
  ]

def thrashThreat : CardDef :=
  fromOracle [
    "Thrash",
    "{R/G}{R/G}",
    "Instant",
    "Target creature you control deals damage equal to its power to target creature or planeswalker you don't control.",
    "//SPLIT//",
    "Threat",
    "{2}{R}{G}",
    "Sorcery",
    "Create a 4/4 red and green Beast creature token with trample."
  ]

def thrillKillAssassin : CardDef :=
  fromOracle [
    "Thrill-Kill Assassin",
    "{1}{B}",
    "Creature — Human Assassin",
    "1/2",
    "Deathtouch",
    "Unleash (You may have this creature enter with a +1/+1 counter on it. It can't block as long as it has a +1/+1 counter on it.)"
  ]

def tidespoutTyrant : CardDef :=
  fromOracle [
    "Tidespout Tyrant",
    "{5}{U}{U}{U}",
    "Creature — Djinn",
    "5/5",
    "Flying",
    "Whenever you cast a spell, return target permanent to its owner's hand."
  ]

def tinStreetDodger : CardDef :=
  fromOracle [
    "Tin Street Dodger",
    "{R}",
    "Creature — Goblin Rogue",
    "1/1",
    "Haste",
    "{R}: This creature can't be blocked this turn except by creatures with defender."
  ]

def titanicBrawl : CardDef :=
  fromOracle [
    "Titanic Brawl",
    "{1}{G}",
    "Instant",
    "This spell costs {1} less to cast if it targets a creature you control with a +1/+1 counter on it.",
    "Target creature you control fights target creature you don't control. (Each deals damage equal to its power to the other.)"
  ]

def toArms : CardDef :=
  fromOracle [
    "To Arms!",
    "{1}{W}",
    "Instant",
    "Untap all creatures you control.",
    "Draw a card."
  ]

def tolsimirWolfblood : CardDef :=
  fromOracle [
    "Tolsimir Wolfblood",
    "{4}{G}{W}",
    "Legendary Creature — Elf Warrior",
    "3/4",
    "Other green creatures you control get +1/+1.",
    "Other white creatures you control get +1/+1.",
    "{T}: Create Voja, a legendary 2/2 green and white Wolf creature token."
  ]

def tomikDistinguishedAdvokist : CardDef :=
  fromOracle [
    "Tomik, Distinguished Advokist",
    "{W}{W}",
    "Legendary Creature — Human Advisor",
    "2/3",
    "Flying",
    "Lands on the battlefield and land cards in graveyards can't be the targets of spells or abilities your opponents control.",
    "Your opponents can't play land cards from graveyards."
  ]

def totallyLost : CardDef :=
  fromOracle [
    "Totally Lost",
    "{4}{U}",
    "Instant",
    "Put target nonland permanent on top of its owner's library."
  ]

def truefireCaptain : CardDef :=
  fromOracle [
    "Truefire Captain",
    "{R}{R}{W}{W}",
    "Creature — Human Knight",
    "4/3",
    "Mentor (Whenever this creature attacks, put a +1/+1 counter on target attacking creature with lesser power.)",
    "Whenever this creature is dealt damage, it deals that much damage to target player."
  ]

def turnabout : CardDef :=
  fromOracle [
    "Turnabout",
    "{2}{U}{U}",
    "Instant",
    "Choose artifact, creature, or land. Tap all untapped permanents of the chosen type target player controls, or untap all tapped permanents of that type that player controls."
  ]

def ultimatePrice : CardDef :=
  fromOracle [
    "Ultimate Price",
    "{1}{B}",
    "Instant",
    "Destroy target monocolored creature."
  ]

def unbreakableFormation : CardDef :=
  fromOracle [
    "Unbreakable Formation",
    "{2}{W}",
    "Instant",
    "Creatures you control gain indestructible until end of turn.",
    "Addendum — If you cast this spell during your main phase, put a +1/+1 counter on each of those creatures and they gain vigilance until end of turn."
  ]

def undercitysEmbrace : CardDef :=
  fromOracle [
    "Undercity's Embrace",
    "{2}{B}",
    "Instant",
    "Target opponent sacrifices a creature of their choice. If you control a creature with power 4 or greater, you gain 4 life."
  ]

def utopiaSprawl : CardDef :=
  fromOracle [
    "Utopia Sprawl",
    "{G}",
    "Enchantment — Aura",
    "Enchant Forest",
    "As this Aura enters, choose a color.",
    "Whenever enchanted Forest is tapped for mana, its controller adds an additional one mana of the chosen color."
  ]

def vedalkenMesmerist : CardDef :=
  fromOracle [
    "Vedalken Mesmerist",
    "{1}{U}",
    "Creature — Vedalken Wizard",
    "2/1",
    "Whenever this creature attacks, target creature an opponent controls gets -2/-0 until end of turn."
  ]

def voyagerStaff : CardDef :=
  fromOracle [
    "Voyager Staff",
    "{1}",
    "Artifact",
    "{2}, Sacrifice this artifact: Exile target creature. Return the exiled card to the battlefield under its owner's control at the beginning of the next end step."
  ]

def warrantWarden : CardDef :=
  fromOracle [
    "Warrant",
    "{W/U}{W/U}",
    "Instant",
    "Put target attacking or blocking creature on top of its owner's library.",
    "//SPLIT//",
    "Warden",
    "{3}{W}{U}",
    "Sorcery",
    "Create a 4/4 white and blue Sphinx creature token with flying and vigilance."
  ]

def wastelandViper : CardDef :=
  fromOracle [
    "Wasteland Viper",
    "{G}",
    "Creature — Snake",
    "1/2",
    "Deathtouch",
    "Bloodrush — {G}, Discard this card: Target attacking creature gets +1/+2 and gains deathtouch until end of turn."
  ]

def wildCantor : CardDef :=
  fromOracle [
    "Wild Cantor",
    "{R/G}",
    "Creature — Human Druid",
    "1/1",
    "({R/G} can be paid with either {R} or {G}.)",
    "Sacrifice this creature: Add one mana of any color."
  ]

def woebringerDemon : CardDef :=
  fromOracle [
    "Woebringer Demon",
    "{3}{B}{B}",
    "Creature — Demon",
    "4/4",
    "Flying",
    "At the beginning of each player's upkeep, that player sacrifices a creature of their choice. If the player can't, sacrifice this creature."
  ]

def wurmweaverCoil : CardDef :=
  fromOracle [
    "Wurmweaver Coil",
    "{4}{G}{G}",
    "Enchantment — Aura",
    "Enchant green creature",
    "Enchanted creature gets +6/+6.",
    "{G}{G}{G}, Sacrifice this Aura: Create a 6/6 green Wurm creature token."
  ]

/-- All unique playable cards in *Ravnica Remastered* (RVR), in alphabetical order. -/
def ravnicaRemasteredCards : Array CardDef := #[
  actOfTreason, aetherize, aetherplasm, angelicExaltation,
  arborealGrazer, arclightPhoenix, armoryGuard, arrestersZeal,
  assembleTheLegion, assureAssemble, aureliaExemplarOfJustice, azoriusArrester,
  azoriusGuildgate, azoriusGuildmage, azoriusJusticiar, azoriusSignet,
  balustradeSpy, bandTogether, basilicaGuards, bedeckBedazzle,
  birdsOfParadise, bladeJuggler, bladebrand, blazingArchon,
  blindHunter, blindObedience, bloodCrypt, bloodfrayGiant,
  bomberCorps, borborygmosEnraged, borosElite, borosGuildgate,
  borosGuildmage, borosSignet, bottledCloister, breedingPool,
  bruvacTheGrandiloquent, bulwarkGiant, burglarRat, burnBright,
  burningProphet, burningTreeVandal, callOfTheConclave, carom,
  cartelAristocrat, ceruleanSphinx, chordOfCalling, chromaticLantern,
  cindervines, civicSaber, cloudfinRaptor, cloudstoneCurio,
  coilingOracle, compulsiveResearch, conclaveCavalier, conclaveEquenaut,
  condemn, conniveConcoct, copyEnchantment, cracklingDrake,
  creepingChill, crocanura, cryptGhast, cyclonicRift,
  darkConfidant, darkblast, deathriteShaman, debtToTheDeathless,
  debtorsTransport, demolish, demonfire, deputyOfAcquittals,
  devouringLight, dimirGuildgate, dimirGuildmage, dimirHouseGuard,
  dimirSignet, disembowel, divineVisitation, dogpile,
  domriRade, downsize, dreadbore, dreadmalkin,
  driftOfPhantasms, drudgeBeetle, enterTheInfinite, expansionExplosion,
  experimentOne, eyesEverywhere, eyesInTheSkies, faithsFetters,
  farseek, fblthpTheLost, findFinality, fistsOfIronwood,
  footlightFiend, forcedAdaptation, forcedLanding, freshFacedRecruit,
  frilledMystic, fungalRebirth, gateColossus, gatherCourage,
  ghostway, gideonBlackblade, gigantoplasm, glowsporeShaman,
  gobhobblerRats, goblinElectromancer, godlessShrine, golgariFindbroker,
  golgariGraveTroll, golgariGuildgate, golgariGuildmage, golgariSignet,
  golgariThug, greaterForgeling, greaterMossdog, gruulGuildgate,
  gruulGuildmage, gruulSignet, guardianProject, guttersnipe,
  hallowedFountain, heliumSquirter, hellkiteTyrant, homingLightning,
  horncallersChant, ilhargTheRazeBoar, illGottenInheritance, illusionistsBracers,
  infernalTutor, izzetCharm, izzetGuildgate, izzetGuildmage,
  izzetSignet, judgesFamiliar, junktroller, karlovOfTheGhostCouncil,
  karnsBastion, karnTheGreatCreator, kasminasTransmutation, kayaOrzhovUsurper,
  keeningApparition, keymasterRogue, kiorasDambreaker, krenkosCommand,
  krenkoMobBoss, lastGasp, laviniaAzoriusRenegade, lazavTheMultifarious,
  leapfrog, legionWarboss, lifeFromTheLoam, lightUpTheStage,
  lightningHelix, lilianaDreadhordeGeneral, loamingShaman, lordOfTheVoid,
  macabreWaltz, magewrightsStone, makeshiftBattalion, massacreGirl,
  masterOfCruelties, mausoleumTurnkey, mayhemDevil, mazesEnd,
  mephiticVapors, merfolkOfTheDepths, midnightReaper, mindleechMass,
  ministrantOfObligation, mistralCharger, mizzixsMastery, moldervineCloak,
  moroii, mortusStrider, mourningThrull, muddleTheMixture,
  mugging, murmuringMystic, narcomoeba, nicolBolasDragonGod,
  nightveilPredator, nightveilSprite, nivMizzetReborn, nivMizzetParun,
  nivMizzetTheFiremind, openTheGates, orzhovEnforcer, orzhovEuthanist,
  orzhovGuildgate, orzhovGuildmage, orzhovSignet, overgrownTomb,
  overwhelm, packRat, pariahsShield, perilousForays,
  persistentPetitioners, petrahydrox, phytohydra, pithingNeedle,
  plaguecrafter, priestOfForgottenGods, primeSpeakerZegana, proteanHulk,
  pteramander, putrefy, quasiduplicate, quench,
  quicken, radicalIdea, rakdosFirewheeler, rakdosGuildgate,
  rakdosGuildmage, rakdosPitDragon, rakdosSignet, rakdosLordOfRiots,
  ralZarek, rampagingRendhorn, remand, repeal,
  repudiateReplicate, responseResurgence, restInPeace, revivalRevenge,
  rhythmOfTheWild, risingPopulace, rootbornDefenses, rubblebeltMaaka,
  sacredFoundry, savraQueenOfTheGolgari, scabClanMauler, scorchedRusalka,
  sealOfTheGuildpact, selesnyaEvangel, selesnyaGuildgate, selesnyaGuildmage,
  selesnyaSignet, sewerShambler, shadowAlleyDenizen, shamblingShell,
  sharktocrab, shatteringSpree, siegeWurm, siegeOfTowers,
  silentDart, silhanaLedgewalker, simicGuildgate, simicGuildmage,
  simicSignet, sinisterSabotage, skewerTheCritics, skullcrack,
  skyHussar, skyknightLegionnaire, slitherhead, sparkDouble,
  sphereOfSafety, sphinxOfNewPrahv, sphinxsRevelation, sproutingRenewal,
  stabWound, stalkingVengeance, steamVents, stitchInTime,
  stompingGround, summaryJudgment, sunderShaman, sunhomeStalwart,
  supremeVerdict, swordOfTheParuns, syndicateMessenger, tajicLegionsEdge,
  tasteForMayhem, teferiTimeRaveler, templeGarden, teysaOrzhovScion,
  thespiansStage, thrashThreat, thrillKillAssassin, tidespoutTyrant,
  tinStreetDodger, titanicBrawl, toArms, tolsimirWolfblood,
  tomikDistinguishedAdvokist, totallyLost, truefireCaptain, turnabout,
  ultimatePrice, unbreakableFormation, undercitysEmbrace, urbisProtector,
  utopiaSprawl, utvaraHellkite, vedalkenMesmerist, vernadiShieldmate,
  vindictiveVampire, voidslime, voyagerStaff, warrantWarden,
  wastelandViper, wateryGrave, whisperAgent, wildCantor,
  wildernessReclamation, woebringerDemon, wojekBodyguard, wurmweaverCoil,
  yevaNaturesHerald
]

end Mtg.Engine.Catalog
