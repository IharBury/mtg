import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Final Fantasy Commander catalog

Oracle characteristics for every unique playable card in
*Magic: The Gathering—FINAL FANTASY Commander* (FIC). Each new card is defined
by its official Gatherer Oracle text, and every rules line is modeled: no card
keeps a line as printed text. Reprints already defined in earlier catalog
modules are reused directly.

Source: Gatherer set `FIC` (https://gatherer.wizards.com/sets/FIC; 490 English
printings deduplicating to 339 unique playable Oracle cards: 143 reprints and
196 new cards). When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aerithLastAncient : CardDef :=
  fromOracle [
    "Aerith, Last Ancient",
    "{2}{G}{W}",
    "Legendary Creature — Human Cleric Druid",
    "3/5",
    "Lifelink",
    "Raise — At the beginning of your end step, if you gained life this turn, return target creature card from your graveyard to your hand. If you gained 7 or more life this turn, return that card to the battlefield instead."
  ]

def alisaieLeveilleur : CardDef :=
  fromOracle [
    "Alisaie Leveilleur",
    "{2}{W}",
    "Legendary Creature — Elf Wizard",
    "3/2",
    "Partner with Alphinaud Leveilleur (When this creature enters, target player may put Alphinaud Leveilleur into their hand from their library, then shuffle.)",
    "First strike",
    "Dualcast — The second spell you cast each turn costs {2} less to cast."
  ]

def alphinaudLeveilleur : CardDef :=
  fromOracle [
    "Alphinaud Leveilleur",
    "{3}{U}",
    "Legendary Creature — Elf Wizard",
    "2/4",
    "Partner with Alisaie Leveilleur (When this creature enters, target player may put Alisaie Leveilleur into their hand from their library, then shuffle.)",
    "Vigilance",
    "Eukrasia — Whenever you cast your second spell each turn, draw a card."
  ]

def amarantCoral : CardDef :=
  fromOracle [
    "Amarant Coral",
    "{2}{R}{G}",
    "Legendary Creature — Human Monk",
    "5/4",
    "Trample",
    "Amarant Coral attacks each combat if able.",
    "No Mercy — Whenever Amarant Coral deals combat damage to an opponent, it deals that much damage to each other opponent."
  ]

def archfiendOfDepravity : CardDef :=
  fromOracle [
    "Archfiend of Depravity",
    "{3}{B}{B}",
    "Creature — Demon",
    "5/4",
    "Flying",
    "At the beginning of each opponent's end step, that player chooses up to two creatures they control, then sacrifices the rest."
  ]

def ardbertWarriorOfDarkness : CardDef :=
  fromOracle [
    "Ardbert, Warrior of Darkness",
    "{1}{W}{B}",
    "Legendary Creature — Spirit Warrior",
    "2/2",
    "Whenever you cast a white spell, put a +1/+1 counter on each legendary creature you control. They gain vigilance until end of turn.",
    "Whenever you cast a black spell, put a +1/+1 counter on each legendary creature you control. They gain menace until end of turn."
  ]

def armoryAutomaton : CardDef :=
  fromOracle [
    "Armory Automaton",
    "{3}",
    "Artifact Creature — Construct",
    "2/2",
    "Whenever this creature enters or attacks, you may attach any number of target Equipment to it. (Control of the Equipment doesn't change.)"
  ]

def auronVeneratedGuardian : CardDef :=
  fromOracle [
    "Auron, Venerated Guardian",
    "{3}{W}",
    "Legendary Creature — Human Spirit Samurai",
    "2/5",
    "Vigilance",
    "Shooting Star — Whenever Auron attacks, put a +1/+1 counter on it. When you do, exile target creature defending player controls with power less than Auron's power until Auron leaves the battlefield."
  ]

def authorityOfTheConsuls : CardDef :=
  fromOracle [
    "Authority of the Consuls",
    "{W}",
    "Enchantment",
    "Creatures your opponents control enter tapped.",
    "Whenever a creature an opponent controls enters, you gain 1 life."
  ]

def avalancheOfSector7 : CardDef :=
  fromOracle [
    "Avalanche of Sector 7",
    "{2}{R}",
    "Legendary Creature — Human Rebel",
    "*/3",
    "Menace",
    "Avalanche of Sector 7's power is equal to the number of artifacts your opponents control.",
    "Whenever an opponent activates an ability of an artifact they control, Avalanche of Sector 7 deals 1 damage to that player."
  ]

def banonTheReturnersLeader : CardDef :=
  fromOracle [
    "Banon, the Returners' Leader",
    "{R}{W}",
    "Legendary Creature — Human Cleric Rebel",
    "1/3",
    "Pray — Once during each of your turns, you may cast a creature spell from among cards in your graveyard that were put there from anywhere other than the battlefield this turn.",
    "Whenever you attack, you may pay {1} and discard a card. If you do, draw a card."
  ]

def barretAvalancheLeader : CardDef :=
  fromOracle [
    "Barret, Avalanche Leader",
    "{2}{R}{G}",
    "Legendary Creature — Human Rebel",
    "4/4",
    "Reach",
    "Avalanche! — Whenever an Equipment you control enters, create a 2/2 red Rebel creature token.",
    "At the beginning of combat on your turn, attach up to one target Equipment you control to target Rebel you control."
  ]

def behemothSledge : CardDef :=
  fromOracle [
    "Behemoth Sledge",
    "{1}{G}{W}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and has trample and lifelink.",
    "Equip {3}"
  ]

def blitzballStadium : CardDef :=
  fromOracle [
    "Blitzball Stadium",
    "{X}{U}",
    "Artifact",
    "When this artifact enters, support X. (Put a +1/+1 counter on each of up to X target creatures.)",
    "Go for the Goal! — {3}, {T}: Until end of turn, target creature gains \"Whenever this creature deals combat damage to a player, draw a card for each kind of counter on it\" and it can't be blocked this turn."
  ]

def blueMagesCane : CardDef :=
  fromOracle [
    "Blue Mage's Cane",
    "{2}{U}",
    "Artifact — Equipment",
    "Job select",
    "Equipped creature gets +0/+2, is a Wizard in addition to its other types, and has \"Whenever this creature attacks, exile up to one target instant or sorcery card from defending player's graveyard. If you do, copy it. You may cast the copy by paying {3} rather than paying its mana cost.\"",
    "Spirit of the Whalaqee — Equip {2}"
  ]

def bredForTheHunt : CardDef :=
  fromOracle [
    "Bred for the Hunt",
    "{1}{G}{U}",
    "Enchantment",
    "Whenever a creature you control with a +1/+1 counter on it deals combat damage to a player, you may draw a card."
  ]

def brilliantWings : CardDef :=
  fromOracle [
    "Brilliant Wings",
    "{1}{W}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature you control",
    "Enchanted creature has flying and hexproof.",
    "Whenever a creature you control enters, you may pay {1}. If you do, attach this Aura to that creature."
  ]

def bronzeGuardian : CardDef :=
  fromOracle [
    "Bronze Guardian",
    "{4}{W}",
    "Artifact Creature — Golem",
    "*/5",
    "Double strike",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "Other artifacts you control have ward {2}.",
    "Bronze Guardian's power is equal to the number of artifacts you control."
  ]

def brushland : CardDef :=
  fromOracle [
    "Brushland",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {G} or {W}. This land deals 1 damage to you."
  ]

def bugenhagenWiseElder : CardDef :=
  fromOracle [
    "Bugenhagen, Wise Elder",
    "{1}{G}",
    "Legendary Creature — Human Shaman",
    "1/3",
    "Reach",
    "At the beginning of your upkeep, if you control a creature with power 7 or greater, draw a card.",
    "{T}: Add one mana of any color."
  ]

def caitSithFortuneTeller : CardDef :=
  fromOracle [
    "Cait Sith, Fortune Teller",
    "{3}{R}",
    "Legendary Artifact Creature — Cat Moogle",
    "3/3",
    "Lucky Slots — At the beginning of combat on your turn, scry 1, then exile the top card of your library. You may play that card this turn. When you exile a card this way, target creature you control gets +X/+0 until end of turn, where X is that card's mana value."
  ]

def campsiteCuisine : CardDef :=
  fromOracle [
    "Campsite Cuisine",
    "{1}{G}",
    "Enchantment",
    "Whenever this enchantment or a legendary creature you control enters, create a Food token.",
    "Whenever you attack, you may sacrifice X Foods. When you do, up to X target attacking creatures each get +3/+3 and gain trample and indestructible until end of turn."
  ]

def celesRuneKnight : CardDef :=
  fromOracle [
    "Celes, Rune Knight",
    "{1}{R}{W}{B}",
    "Legendary Creature — Human Wizard Knight",
    "4/4",
    "When Celes enters, discard any number of cards, then draw that many cards plus one.",
    "Whenever one or more other creatures you control enter, if one or more of them entered from a graveyard or was cast from a graveyard, put a +1/+1 counter on each creature you control."
  ]

def championsHelm : CardDef :=
  fromOracle [
    "Champion's Helm",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2.",
    "As long as equipped creature is legendary, it has hexproof. (It can't be the target of spells or abilities your opponents control.)",
    "Equip {1}"
  ]

def championsFromBeyond : CardDef :=
  fromOracle [
    "Champions from Beyond",
    "{X}{W}{W}",
    "Enchantment",
    "When this enchantment enters, create X 1/1 colorless Hero creature tokens.",
    "Light Party — Whenever you attack with four or more creatures, scry 2, then draw a card.",
    "Full Party — Whenever you attack with eight or more creatures, those creatures get +4/+4 until end of turn."
  ]

def chaosShrinesBlackCrystal : CardDef :=
  fromOracle [
    "Chaos Shrine's Black Crystal",
    "{3}{B}",
    "Legendary Artifact",
    "Whenever a nontoken creature you control dies, exile it.",
    "At the beginning of your upkeep, you may put a creature card exiled with Chaos Shrine's Black Crystal onto the battlefield under your control with a finality counter on it."
  ]

def chasmSkulker : CardDef :=
  fromOracle [
    "Chasm Skulker",
    "{2}{U}",
    "Creature — Squid Horror",
    "1/1",
    "Whenever you draw a card, put a +1/+1 counter on this creature.",
    "When this creature dies, create X 1/1 blue Squid creature tokens with islandwalk, where X is the number of +1/+1 counters on this creature. (They can't be blocked as long as defending player controls an Island.)"
  ]

def chocoboCamp : CardDef :=
  fromOracle [
    "Chocobo Camp",
    "Land",
    "This land enters tapped unless you control a legendary creature.",
    "{T}: Add {G}. When you next cast a Bird creature spell this turn, it enters with an additional +1/+1 counter on it.",
    "{2}{G}{G}, {T}: Create a 2/2 green Bird creature token with \"Whenever a land you control enters, this token gets +1/+0 until end of turn.\""
  ]

def chocoboKnights : CardDef :=
  fromOracle [
    "Chocobo Knights",
    "{3}{W}",
    "Creature — Human Knight",
    "3/3",
    "Whenever you attack, creatures you control with counters on them gain double strike until end of turn."
  ]

def cidFreeflierPilot : CardDef :=
  fromOracle [
    "Cid, Freeflier Pilot",
    "{1}{W}",
    "Legendary Creature — Human Warrior Pilot",
    "2/2",
    "Equipment and Vehicle spells you cast cost {1} less to cast.",
    "Jump — During your turn, Cid has flying.",
    "{2}, {T}: Return target Equipment or Vehicle card from your graveyard to your hand."
  ]

def cloudsLimitBreak : CardDef :=
  fromOracle [
    "Cloud's Limit Break",
    "{1}{W}",
    "Instant",
    "Tiered (Choose one additional cost.)",
    "• Cross-Slash — {0} — Destroy target tapped creature.",
    "• Blade Beam — {1} — Destroy any number of target tapped creatures with different controllers.",
    "• Omnislash — {3}{W} — Destroy all tapped creatures."
  ]

def cloudExSOLDIER : CardDef :=
  fromOracle [
    "Cloud, Ex-SOLDIER",
    "{2}{R}{G}{W}",
    "Legendary Creature — Human Soldier Mercenary",
    "4/4",
    "Haste",
    "When Cloud enters, attach up to one target Equipment you control to it.",
    "Whenever Cloud attacks, draw a card for each equipped attacking creature you control. Then if Cloud has power 7 or greater, create two Treasure tokens."
  ]

def coinOfFate : CardDef :=
  fromOracle [
    "Coin of Fate",
    "{1}{W}",
    "Artifact",
    "When this artifact enters, surveil 1.",
    "{3}{W}, {T}, Exile two creature cards from your graveyard, Sacrifice this artifact: An opponent chooses one of the exiled cards. You put that card on the bottom of your library and return the other to the battlefield tapped. You become the monarch."
  ]

def colossusHammer : CardDef :=
  fromOracle [
    "Colossus Hammer",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +10/+10 and loses flying.",
    "Equip {8} ({8}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def combustibleGearhulk : CardDef :=
  fromOracle [
    "Combustible Gearhulk",
    "{4}{R}{R}",
    "Artifact Creature — Construct",
    "6/6",
    "First strike",
    "When this creature enters, target opponent may have you draw three cards. If the player doesn't, you mill three cards, then this creature deals damage to that player equal to the total mana value of those cards."
  ]

def conformerShuriken : CardDef :=
  fromOracle [
    "Conformer Shuriken",
    "{2}",
    "Legendary Artifact — Equipment",
    "Equipped creature has \"Whenever this creature attacks, tap target creature defending player controls. If that creature has greater power than this creature, put a number of +1/+1 counters on this creature equal to the difference.\"",
    "Equip {2}"
  ]

def contaminatedAquifer : CardDef :=
  fromOracle [
    "Contaminated Aquifer",
    "Land — Island Swamp",
    "({T}: Add {U} or {B}.)",
    "This land enters tapped."
  ]

def cracklingDoom : CardDef :=
  fromOracle [
    "Crackling Doom",
    "{R}{W}{B}",
    "Instant",
    "Crackling Doom deals 2 damage to each opponent. Each opponent sacrifices a creature with the greatest power among creatures that player controls."
  ]

def cruxOfFate : CardDef :=
  fromOracle [
    "Crux of Fate",
    "{3}{B}{B}",
    "Sorcery",
    "Choose one —",
    "• Destroy all Dragon creatures.",
    "• Destroy all non-Dragon creatures."
  ]

def cyanVengefulSamurai : CardDef :=
  fromOracle [
    "Cyan, Vengeful Samurai",
    "{6}{W}",
    "Legendary Creature — Human Samurai",
    "3/3",
    "This spell costs {1} less to cast for each creature card in your graveyard.",
    "Double strike",
    "Whenever one or more creature cards leave your graveyard, put a +1/+1 counter on Cyan."
  ]

def damningVerdict : CardDef :=
  fromOracle [
    "Damning Verdict",
    "{3}{W}{W}",
    "Sorcery",
    "Destroy all creatures with no counters on them."
  ]

def dancersChakrams : CardDef :=
  fromOracle [
    "Dancer's Chakrams",
    "{3}{W}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature gets +2/+2, has lifelink and \"Other commanders you control get +2/+2 and have lifelink,\" and is a Performer in addition to its other types.",
    "Krishna — Equip {3}"
  ]

def darkwaterCatacombs : CardDef :=
  fromOracle [
    "Darkwater Catacombs",
    "Land",
    "{1}, {T}: Add {U}{B}."
  ]

def decimate : CardDef :=
  fromOracle [
    "Decimate",
    "{2}{R}{G}",
    "Sorcery",
    "Destroy target artifact, target creature, target enchantment, and target land. (You can't cast this spell unless you have legal choices for all its targets.)"
  ]

def demolitionField : CardDef :=
  fromOracle [
    "Demolition Field",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}, Sacrifice this land: Destroy target nonbasic land an opponent controls. That land's controller may search their library for a basic land card, put it onto the battlefield, then shuffle. You may search your library for a basic land card, put it onto the battlefield, then shuffle."
  ]

def duelistsFlame : CardDef :=
  fromOracle [
    "Duelist's Flame",
    "{X}{R}{R}",
    "Instant",
    "Until end of turn, target blocked creature you control gets +X/+0 and gains trample and \"Whenever this creature deals combat damage to a player, look at that many cards from the top of your library. Exile up to one nonland card from among them and put the rest on the bottom of your library in a random order. You may cast the exiled card without paying its mana cost.\""
  ]

def duskshellCrawler : CardDef :=
  fromOracle [
    "Duskshell Crawler",
    "{1}{G}",
    "Creature — Insect",
    "0/3",
    "When this creature enters, put a +1/+1 counter on target creature.",
    "Each creature you control with a +1/+1 counter on it has trample. (It can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def edeaPossessedSorceress : CardDef :=
  fromOracle [
    "Edea, Possessed Sorceress",
    "{2}{U}{B}{R}",
    "Legendary Creature — Human Warlock",
    "2/5",
    "Ward {2}",
    "At the beginning of combat on your turn, gain control of target creature an opponent controls until end of turn. Untap that creature. It gains haste until end of turn.",
    "Whenever a creature you control but don't own dies, return it to the battlefield under its owner's control and you draw a card."
  ]

def edgarMasterMachinist : CardDef :=
  fromOracle [
    "Edgar, Master Machinist",
    "{2}{R}{W}",
    "Legendary Creature — Human Artificer Noble",
    "2/4",
    "Once during each of your turns, you may cast an artifact spell from your graveyard. If you cast a spell this way, that artifact enters tapped.",
    "Tools — Whenever Edgar attacks, it gets +X/+0 until end of turn, where X is the greatest mana value among artifacts you control."
  ]

def elenaTurkRecruit : CardDef :=
  fromOracle [
    "Elena, Turk Recruit",
    "{2}{W}",
    "Legendary Creature — Human Assassin",
    "1/4",
    "When Elena enters, return target non-Assassin historic card from your graveyard to your hand. (Artifacts, legendaries, and Sagas are historic.)",
    "Whenever you cast a historic spell, put a +1/+1 counter on Elena."
  ]

def emetSelchOfTheThirdSeat : CardDef :=
  fromOracle [
    "Emet-Selch of the Third Seat",
    "{2}{U}{B}",
    "Legendary Creature — Elder Wizard",
    "3/4",
    "Spells you cast from your graveyard cost {2} less to cast.",
    "Whenever one or more opponents lose life, you may cast target instant or sorcery card from your graveyard. If that spell would be put into your graveyard, exile it instead. Do this only once each turn."
  ]

def endlessDetour : CardDef :=
  fromOracle [
    "Endless Detour",
    "{G}{W}{U}",
    "Instant",
    "The owner of target spell, nonland permanent, or card in a graveyard puts it on their choice of the top or bottom of their library."
  ]

def espersToMagicite : CardDef :=
  fromOracle [
    "Espers to Magicite",
    "{3}{B}",
    "Instant",
    "Exile each opponent's graveyard. When you do, choose up to one target creature card exiled this way. Create a token that's a copy of that card, except it's an artifact and it loses all other card types."
  ]

def estinienVarlineau : CardDef :=
  fromOracle [
    "Estinien Varlineau",
    "{2}{W}{B}",
    "Legendary Creature — Elf Warrior",
    "3/3",
    "Whenever you cast a noncreature spell, put a +1/+1 counter on Estinien Varlineau. It gains flying until end of turn.",
    "At the beginning of your second main phase, you draw X cards and lose X life, where X is the number of your opponents who were dealt combat damage by Estinien Varlineau or a Dragon this turn."
  ]

def explorersScope : CardDef :=
  fromOracle [
    "Explorer's Scope",
    "{1}",
    "Artifact — Equipment",
    "Whenever equipped creature attacks, look at the top card of your library. If it's a land card, you may put it onto the battlefield tapped.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def exsanguinate : CardDef :=
  fromOracle [
    "Exsanguinate",
    "{X}{B}{B}",
    "Sorcery",
    "Each opponent loses X life. You gain life equal to the life lost this way."
  ]

def eyeOfNidhogg : CardDef :=
  fromOracle [
    "Eye of Nidhogg",
    "{2}{B}",
    "Legendary Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature is a black Dragon with base power and toughness 4/2, has flying and deathtouch, and is goaded. (It attacks each combat if able and attacks a player other than you if able.)",
    "When Eye of Nidhogg is put into a graveyard from the battlefield, return it to its owner's hand."
  ]

def fandanielTelophoroiAscian : CardDef :=
  fromOracle [
    "Fandaniel, Telophoroi Ascian",
    "{4}{B}",
    "Legendary Creature — Elder Wizard",
    "4/5",
    "Whenever you cast an instant or sorcery spell, surveil 1.",
    "At the beginning of your end step, each opponent may sacrifice a nontoken creature of their choice. Each opponent who doesn't loses 2 life for each instant and sorcery card in your graveyard."
  ]

def farewell : CardDef :=
  fromOracle [
    "Farewell",
    "{4}{W}{W}",
    "Sorcery",
    "Choose one or more —",
    "• Exile all artifacts.",
    "• Exile all creatures.",
    "• Exile all enchantments.",
    "• Exile all graveyards."
  ]

def fatedClash : CardDef :=
  fromOracle [
    "Fated Clash",
    "{3}{W}{W}",
    "Sorcery",
    "You may cast this spell as though it had flash if a creature is attacking and a creature is blocking.",
    "Target creature you control and target creature an opponent controls each gain indestructible until end of turn. Then destroy all creatures."
  ]

def fathomMage : CardDef :=
  fromOracle [
    "Fathom Mage",
    "{2}{G}{U}",
    "Creature — Human Wizard",
    "1/1",
    "Evolve (Whenever a creature you control enters, if that creature has greater power or toughness than this creature, put a +1/+1 counter on this creature.)",
    "Whenever a +1/+1 counter is put on this creature, you may draw a card."
  ]

def fightRigging : CardDef :=
  fromOracle [
    "Fight Rigging",
    "{2}{G}",
    "Enchantment",
    "Hideaway 5 (When this enchantment enters, look at the top five cards of your library, exile one face down, then put the rest on the bottom in a random order.)",
    "At the beginning of combat on your turn, put a +1/+1 counter on target creature you control. Then if you control a creature with power 7 or greater, you may play the exiled card without paying its mana cost."
  ]

def finalJudgment : CardDef :=
  fromOracle [
    "Final Judgment",
    "{4}{W}{W}",
    "Sorcery",
    "Exile all creatures."
  ]

def fireLitThicket : CardDef :=
  fromOracle [
    "Fire-Lit Thicket",
    "Land",
    "{T}: Add {C}.",
    "{R/G}, {T}: Add {R}{R}, {R}{G}, or {G}{G}."
  ]

def fishingGear : CardDef :=
  fromOracle [
    "Fishing Gear",
    "{3}",
    "Artifact — Equipment",
    "Whenever equipped creature deals combat damage to a player, exile the top card of that player's library. If it's a permanent card, you may put it onto the battlefield under your control. If you don't, create a 1/1 blue Fish creature token.",
    "Equip {2}"
  ]

def flashPhotography : CardDef :=
  fromOracle [
    "Flash Photography",
    "{2}{U}{U}",
    "Sorcery",
    "You may cast this spell as though it had flash if it targets a permanent you control.",
    "Create a token that's a copy of target permanent.",
    "Flashback {4}{U}{U}"
  ]

def flayerOfTheHatebound : CardDef :=
  fromOracle [
    "Flayer of the Hatebound",
    "{5}{R}",
    "Creature — Devil",
    "4/2",
    "Undying (When this creature dies, if it had no +1/+1 counters on it, return it to the battlefield under its owner's control with a +1/+1 counter on it.)",
    "Whenever this creature or another creature enters from your graveyard, that creature deals damage equal to its power to any target."
  ]

def forgeOfHeroes : CardDef :=
  fromOracle [
    "Forge of Heroes",
    "Land",
    "{T}: Add {C}.",
    "{T}: Choose target commander that entered this turn. Put a +1/+1 counter on it if it's a creature and a loyalty counter on it if it's a planeswalker."
  ]

def furiousRise : CardDef :=
  fromOracle [
    "Furious Rise",
    "{2}{R}",
    "Enchantment",
    "At the beginning of your end step, if you control a creature with power 4 or greater, exile the top card of your library. You may play that card until you exile another card with this enchantment."
  ]

def grahaTiaScionReborn : CardDef :=
  fromOracle [
    "G'raha Tia, Scion Reborn",
    "{W}{U}{B}",
    "Legendary Creature — Cat Wizard",
    "2/3",
    "Lifelink",
    "Throw Wide the Gates — Whenever you cast a noncreature spell, you may pay X life, where X is that spell's mana value. If you do, create a 1/1 colorless Hero creature token and put X +1/+1 counters on it. Do this only once each turn."
  ]

def gameTrail : CardDef :=
  fromOracle [
    "Game Trail",
    "Land",
    "As this land enters, you may reveal a Mountain or Forest card from your hand. If you don't, this land enters tapped.",
    "{T}: Add {R} or {G}."
  ]

def garlandRoyalKidnapper : CardDef :=
  fromOracle [
    "Garland, Royal Kidnapper",
    "{2}{U}{B}",
    "Legendary Creature — Human Knight",
    "3/4",
    "When Garland enters, target opponent becomes the monarch.",
    "Whenever an opponent becomes the monarch, gain control of target creature that player controls for as long as they're the monarch.",
    "Creatures you control but don't own get +2/+2 and can't be sacrificed."
  ]

def gattaAndLuzzu : CardDef :=
  fromOracle [
    "Gatta and Luzzu",
    "{2}{W}",
    "Legendary Creature — Human Soldier",
    "1/1",
    "Flash",
    "When Gatta and Luzzu enters, choose target creature you control. If damage would be dealt to that creature this turn, prevent that damage and put that many +1/+1 counters on it."
  ]

def gauFeralYouth : CardDef :=
  fromOracle [
    "Gau, Feral Youth",
    "{1}{R}",
    "Legendary Creature — Human Berserker",
    "2/2",
    "Rage — Whenever Gau attacks, put a +1/+1 counter on it.",
    "At the beginning of each end step, if a card left your graveyard this turn, Gau deals damage equal to its power to each opponent."
  ]

def generalLeoCristophe : CardDef :=
  fromOracle [
    "General Leo Cristophe",
    "{4}{W}",
    "Legendary Creature — Human Soldier",
    "2/2",
    "When General Leo Cristophe enters, return up to one target creature card with mana value 3 or less from your graveyard to the battlefield. Then put a +1/+1 counter on General Leo Cristophe for each creature you control."
  ]

def generousPatron : CardDef :=
  fromOracle [
    "Generous Patron",
    "{2}{G}",
    "Creature — Elf Advisor",
    "1/4",
    "When this creature enters, support 2. (Put a +1/+1 counter on each of up to two other target creatures.)",
    "Whenever you put one or more counters on a creature you don't control, draw a card."
  ]

def geothermalBog : CardDef :=
  fromOracle [
    "Geothermal Bog",
    "Land — Swamp Mountain",
    "({T}: Add {B} or {R}.)",
    "This land enters tapped."
  ]

def gogoMysteriousMime : CardDef :=
  fromOracle [
    "Gogo, Mysterious Mime",
    "{3}{R}",
    "Legendary Creature — Wizard",
    "2/2",
    "At the beginning of combat on your turn, you may have Gogo become a copy of another target creature you control until end of turn, except its name is Gogo, Mysterious Mime. If you do, Gogo and that creature each get +2/+0 and gain haste until end of turn and attack this turn if able."
  ]

def gratefulApparition : CardDef :=
  fromOracle [
    "Grateful Apparition",
    "{1}{W}",
    "Creature — Spirit",
    "1/1",
    "Flying",
    "Whenever this creature deals combat damage to a player or planeswalker, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def gravenCairns : CardDef :=
  fromOracle [
    "Graven Cairns",
    "Land",
    "{T}: Add {C}.",
    "{B/R}, {T}: Add {B}{B}, {B}{R}, or {R}{R}."
  ]

def gyreSage : CardDef :=
  fromOracle [
    "Gyre Sage",
    "{1}{G}",
    "Creature — Elf Druid",
    "1/2",
    "Evolve (Whenever a creature you control enters, if that creature has greater power or toughness than this creature, put a +1/+1 counter on this creature.)",
    "{T}: Add {G} for each +1/+1 counter on this creature."
  ]

def heideggerShinraExecutive : CardDef :=
  fromOracle [
    "Heidegger, Shinra Executive",
    "{3}{W}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "At the beginning of combat on your turn, target creature you control gets +X/+0 until end of turn, where X is the number of Soldiers you control.",
    "At the beginning of your end step, create a number of 1/1 white Soldier creature tokens equal to the number of opponents who control more creatures than you."
  ]

def helitrooper : CardDef :=
  fromOracle [
    "Helitrooper",
    "{1}{W}",
    "Creature — Human Soldier",
    "1/2",
    "Flying",
    "Whenever this creature attacks, another target attacking creature gains flying until end of turn.",
    "Equip abilities you activate that target this creature cost {2} less to activate."
  ]

def hellkiteTyrant : CardDef :=
  fromOracle [
    "Hellkite Tyrant",
    "{4}{R}{R}",
    "Creature — Dragon",
    "6/5",
    "Flying, trample",
    "Whenever this creature deals combat damage to a player, gain control of all artifacts that player controls.",
    "At the beginning of your upkeep, if you control twenty or more artifacts, you win the game."
  ]

def hermesOverseerOfElpis : CardDef :=
  fromOracle [
    "Hermes, Overseer of Elpis",
    "{3}{U}",
    "Legendary Creature — Elder Wizard",
    "2/4",
    "Whenever you cast a noncreature spell, create a 1/1 blue Bird creature token with flying and vigilance.",
    "Whenever you attack with one or more Birds, scry 2."
  ]

def herosHeirloom : CardDef :=
  fromOracle [
    "Hero's Heirloom",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+1.",
    "As long as equipped creature is legendary, it has trample and haste.",
    "Equip {2}"
  ]

def hildibrandManderville : CardDef :=
  fromOracle [
    "Hildibrand Manderville",
    "{1}{W}",
    "Legendary Creature — Human Detective",
    "2/2",
    "Creature tokens you control get +1/+1.",
    "When Hildibrand Manderville dies, you may cast it from your graveyard as an Adventure until the end of your next turn.",
    "//ADV//",
    "Gentleman's Rise",
    "{2}{B}",
    "Instant — Adventure",
    "Create a 2/2 black Zombie creature token. (Then exile this card. You may cast the creature later from exile.)"
  ]

def hraesvelgrOfTheFirstBrood : CardDef :=
  fromOracle [
    "Hraesvelgr of the First Brood",
    "{4}{U}",
    "Legendary Creature — Elder Dragon",
    "5/5",
    "Flying, vigilance, ward {2}",
    "Shiva's Aid — When Hraesvelgr enters and whenever you cast a noncreature spell, target creature gets +1/+0 until end of turn and can't be blocked this turn."
  ]

def hypnoticSprite : CardDef :=
  fromOracle [
    "Hypnotic Sprite",
    "{U}{U}",
    "Creature — Faerie",
    "2/1",
    "Flying",
    "//ADV//",
    "Mesmeric Glare",
    "{2}{U}",
    "Instant — Adventure",
    "Counter target spell with mana value 3 or less. (Then exile this card. You may cast the creature later from exile.)"
  ]

def idyllicBeachfront : CardDef :=
  fromOracle [
    "Idyllic Beachfront",
    "Land — Plains Island",
    "({T}: Add {W} or {U}.)",
    "This land enters tapped."
  ]

def incubationDruid : CardDef :=
  fromOracle [
    "Incubation Druid",
    "{1}{G}",
    "Creature — Elf Druid",
    "0/2",
    "{T}: Add one mana of any type that a land you control could produce. If this creature has a +1/+1 counter on it, add three mana of that type instead.",
    "{3}{G}{G}: Adapt 3. (If this creature has no +1/+1 counters on it, put three +1/+1 counters on it.)"
  ]

def inexorableTide : CardDef :=
  fromOracle [
    "Inexorable Tide",
    "{3}{U}{U}",
    "Enchantment",
    "Whenever you cast a spell, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def inspiringStatuary : CardDef :=
  fromOracle [
    "Inspiring Statuary",
    "{3}",
    "Artifact",
    "Nonartifact spells you cast have improvise. (Your artifacts can help cast those spells. Each artifact you tap after you're done activating mana abilities pays for {1}.)"
  ]

def interceptorShadowsHound : CardDef :=
  fromOracle [
    "Interceptor, Shadow's Hound",
    "{2}{B}{B}",
    "Legendary Creature — Dog",
    "4/3",
    "Menace",
    "Assassins you control have menace.",
    "Whenever you attack with one or more legendary creatures, you may pay {2}{B}. If you do, return this card from your graveyard to the battlefield tapped and attacking."
  ]

def intoTheStory : CardDef :=
  fromOracle [
    "Into the Story",
    "{5}{U}{U}",
    "Instant",
    "This spell costs {3} less to cast if an opponent has seven or more cards in their graveyard.",
    "Draw four cards."
  ]

def judgmentOfAlexander : CardDef :=
  fromOracle [
    "Judgment of Alexander",
    "{2}{W}",
    "Instant",
    "Prevent all damage that would be dealt to you this turn by sources your opponents control. Whenever damage from a creature is prevented this way, each commander creature you control deals damage equal to its power to that creature."
  ]

def kefkaDancingMad : CardDef :=
  fromOracle [
    "Kefka, Dancing Mad",
    "{5}{B}{R}",
    "Legendary Creature — Human Wizard",
    "6/6",
    "During your turn, Kefka has indestructible.",
    "At the beginning of your end step, exile a card at random from each opponent's graveyard. You may cast any number of spells from among cards exiled this way without paying their mana costs. Then each player who owns a spell you cast this way loses life equal to its mana value."
  ]

def keyToTheCity : CardDef :=
  fromOracle [
    "Key to the City",
    "{2}",
    "Artifact",
    "{T}, Discard a card: Up to one target creature can't be blocked this turn.",
    "Whenever this artifact becomes untapped, you may pay {2}. If you do, draw a card."
  ]

def kimahriValiantGuardian : CardDef :=
  fromOracle [
    "Kimahri, Valiant Guardian",
    "{2}{G}{U}",
    "Legendary Creature — Cat Warrior",
    "3/3",
    "Vigilance",
    "Ronso Rage — At the beginning of combat on your turn, put a +1/+1 counter on Kimahri and tap target creature an opponent controls. Then you may have Kimahri become a copy of that creature, except its name is Kimahri, Valiant Guardian and it has vigilance and this ability."
  ]

def krileBaldesion : CardDef :=
  fromOracle [
    "Krile Baldesion",
    "{W}{U}",
    "Legendary Creature — Dwarf Wizard",
    "2/1",
    "Lifelink",
    "Trace Aether — Whenever you cast a noncreature spell, you may return target creature card with mana value equal to that spell's mana value from your graveyard to your hand. Do this only once each turn."
  ]

def legionsToAshes : CardDef :=
  fromOracle [
    "Legions to Ashes",
    "{1}{W}{B}",
    "Sorcery",
    "Exile target nonland permanent an opponent controls and all tokens that player controls with the same name as that permanent."
  ]

def lifestreamsBlessing : CardDef :=
  fromOracle [
    "Lifestream's Blessing",
    "{4}{G}{G}",
    "Instant",
    "Draw X cards, where X is the greatest power among creatures you controlled as you cast this spell. If this spell was cast from exile, you gain twice X life.",
    "Foretell {4}{G} (During your turn, you may pay {2} and exile this card from your hand face down. Cast it on a later turn for its foretell cost.)"
  ]

def lockeTreasureHunter : CardDef :=
  fromOracle [
    "Locke, Treasure Hunter",
    "{1}{B}{R}",
    "Legendary Creature — Human Rogue",
    "2/3",
    "Locke can't be blocked by creatures with greater power.",
    "Mug — Whenever Locke attacks, each player mills a card. If a land card was milled this way, create a Treasure token. Until end of turn, you may cast a spell from among those cards."
  ]

def lordJyscalGuado : CardDef :=
  fromOracle [
    "Lord Jyscal Guado",
    "{1}{W}",
    "Legendary Creature — Spirit Cleric",
    "2/1",
    "Flying",
    "At the beginning of each end step, if you put a counter on a creature this turn, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def luluSternGuardian : CardDef :=
  fromOracle [
    "Lulu, Stern Guardian",
    "{2}{U}",
    "Legendary Creature — Human Wizard",
    "2/3",
    "Whenever an opponent attacks you, choose target creature attacking you. Put a stun counter on that creature.",
    "{3}{U}: Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def luminousBroodmoth : CardDef :=
  fromOracle [
    "Luminous Broodmoth",
    "{2}{W}{W}",
    "Creature — Insect",
    "3/4",
    "Flying",
    "Whenever a creature you control without flying dies, return it to the battlefield under its owner's control with a flying counter on it."
  ]

def lyseHext : CardDef :=
  fromOracle [
    "Lyse Hext",
    "{1}{W}{U}",
    "Legendary Creature — Human Rebel Monk",
    "2/2",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Noncreature spells you cast cost {1} less to cast.",
    "As long as you've cast two or more noncreature spells this turn, Lyse Hext has double strike."
  ]

def maesterSeymour : CardDef :=
  fromOracle [
    "Maester Seymour",
    "{2}{G}",
    "Legendary Creature — Human Elf Cleric",
    "1/3",
    "At the beginning of combat on your turn, put a number of +1/+1 counters equal to Maester Seymour's power on another target creature you control.",
    "{3}{G}{G}: Monstrosity X, where X is the number of counters among creatures you control. (If this creature isn't monstrous, put X +1/+1 counters on it and it becomes monstrous.)"
  ]

def maskOfMemory : CardDef :=
  fromOracle [
    "Mask of Memory",
    "{2}",
    "Artifact — Equipment",
    "Whenever equipped creature deals combat damage to a player, you may draw two cards. If you do, discard a card.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def megaFlare : CardDef :=
  fromOracle [
    "Mega Flare",
    "{2}{R}",
    "Sorcery",
    "Kicker {3}{R}{R}",
    "If this spell was kicked, create a 6/6 red Dragon creature token with flying.",
    "For each opponent, choose up to one target creature that player controls. Mega Flare deals damage equal to the greatest power among creatures you control to each of the chosen creatures."
  ]

def mogMoogleWarrior : CardDef :=
  fromOracle [
    "Mog, Moogle Warrior",
    "{1}{R}{W}",
    "Legendary Creature — Moogle Warrior",
    "1/2",
    "Lifelink",
    "Dance — At the beginning of your end step, each player may discard a card. Each player who discarded a card this way draws a card. If a creature card was discarded this way, you create a 1/2 white Moogle creature token with lifelink. Then if a noncreature card was discarded this way, put a +1/+1 counter on each Moogle you control."
  ]

def mortify : CardDef :=
  fromOracle [
    "Mortify",
    "{1}{W}{B}",
    "Instant",
    "Destroy target creature or enchantment."
  ]

def mossfireValley : CardDef :=
  fromOracle [
    "Mossfire Valley",
    "Land",
    "{1}, {T}: Add {R}{G}."
  ]

def murderousRider : CardDef :=
  fromOracle [
    "Murderous Rider",
    "{1}{B}{B}",
    "Creature — Zombie Knight",
    "2/3",
    "Lifelink",
    "When this creature dies, put it on the bottom of its owner's library.",
    "//ADV//",
    "Swift End",
    "{1}{B}{B}",
    "Instant — Adventure",
    "Destroy target creature or planeswalker. You lose 2 life. (Then exile this card. You may cast the creature later from exile.)"
  ]

def noctisHeirApparent : CardDef :=
  fromOracle [
    "Noctis, Heir Apparent",
    "{W}{U}{B}",
    "Legendary Creature — Human Noble",
    "2/3",
    "Whenever a creature you control enters during combat, you may attach target Equipment you control to target creature you control.",
    "Warp-Strike — {3}: Exile Noctis. Return it to the battlefield under its owner's control tapped and attacking at the beginning of that player's next declare attackers step. It can't be blocked that combat."
  ]

def oakaTravelingMerchant : CardDef :=
  fromOracle [
    "O'aka, Traveling Merchant",
    "{1}{U}",
    "Legendary Creature — Human Citizen",
    "1/2",
    "{T}, Remove a counter from a nonland permanent you control: Draw a card."
  ]

def observedStasis : CardDef :=
  fromOracle [
    "Observed Stasis",
    "{3}{U}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature an opponent controls",
    "When this Aura enters, remove enchanted creature from combat. Then draw a card for each tapped creature its controller controls.",
    "Enchanted creature loses all abilities and can't attack or block."
  ]

def papalymoTotolymo : CardDef :=
  fromOracle [
    "Papalymo Totolymo",
    "{W}{B}",
    "Legendary Creature — Dwarf Wizard",
    "1/2",
    "Whenever you cast a noncreature spell, Papalymo Totolymo deals 1 damage to each opponent and you gain 1 life.",
    "{4}, {T}, Sacrifice Papalymo Totolymo: Each opponent who lost life this turn sacrifices a creature with the greatest power among creatures they control."
  ]

def priestOfFellRites : CardDef :=
  fromOracle [
    "Priest of Fell Rites",
    "{W}{B}",
    "Creature — Human Warlock",
    "2/2",
    "{T}, Pay 3 life, Sacrifice this creature: Return target creature card from your graveyard to the battlefield. Activate only as a sorcery.",
    "Unearth {3}{W}{B} ({3}{W}{B}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def professorHojo : CardDef :=
  fromOracle [
    "Professor Hojo",
    "{1}{G}",
    "Legendary Creature — Human Scientist",
    "2/2",
    "The first activated ability you activate during your turn that targets a creature you control costs {2} less to activate.",
    "Whenever one or more creatures you control become the target of an activated ability, draw a card. This ability triggers only once each turn."
  ]

def protectionMagic : CardDef :=
  fromOracle [
    "Protection Magic",
    "{1}{W}",
    "Instant",
    "Put a shield counter on each of up to three target creatures. (If a creature with a shield counter would be dealt damage or destroyed, remove a shield counter from it instead.)"
  ]

def puresteelPaladin : CardDef :=
  fromOracle [
    "Puresteel Paladin",
    "{W}{W}",
    "Creature — Human Knight",
    "2/2",
    "Whenever an Equipment you control enters, you may draw a card.",
    "Metalcraft — Equipment you control have equip {0} as long as you control three or more artifacts."
  ]

def radiantGrove : CardDef :=
  fromOracle [
    "Radiant Grove",
    "Land — Forest Plains",
    "({T}: Add {G} or {W}.)",
    "This land enters tapped."
  ]

def rampantRejuvenator : CardDef :=
  fromOracle [
    "Rampant Rejuvenator",
    "{3}{G}",
    "Creature — Plant Hydra",
    "0/0",
    "This creature enters with two +1/+1 counters on it.",
    "When this creature dies, search your library for up to X basic land cards, where X is this creature's power, put them onto the battlefield, then shuffle."
  ]

def reapersScythe : CardDef :=
  fromOracle [
    "Reaper's Scythe",
    "{2}{B}",
    "Artifact — Equipment",
    "Job select",
    "At the beginning of your end step, put a soul counter on this Equipment for each player who lost life this turn.",
    "Equipped creature gets +1/+1 for each soul counter on this Equipment and is an Assassin in addition to its other types.",
    "Death Sickle — Equip {2}"
  ]

def redXIIIProudWarrior : CardDef :=
  fromOracle [
    "Red XIII, Proud Warrior",
    "{1}{R}{G}",
    "Legendary Creature — Beast Warrior",
    "3/3",
    "Vigilance, trample",
    "Other modified creatures you control have vigilance and trample. (Equipment, Auras you control, and counters are modifications.)",
    "Cosmo Memory — When Red XIII enters, return target Aura or Equipment card from your graveyard to your hand."
  ]

def rejoinTheFight : CardDef :=
  fromOracle [
    "Rejoin the Fight",
    "{5}{B}",
    "Sorcery",
    "Mill three cards. Then starting with the next opponent in turn order, each opponent chooses a creature card in your graveyard that hasn't been chosen. Return each card chosen this way to the battlefield under your control."
  ]

def rikkuResourcefulGuardian : CardDef :=
  fromOracle [
    "Rikku, Resourceful Guardian",
    "{2}{U}",
    "Legendary Creature — Human Artificer",
    "2/3",
    "Whenever you put one or more counters on a creature, until end of turn, that creature can't be blocked by creatures your opponents control.",
    "Steal — {1}, {T}: Move a counter from target creature an opponent controls onto target creature you control. Activate only as a sorcery."
  ]

def rinoaAngelWing : CardDef :=
  fromOracle [
    "Rinoa, Angel Wing",
    "{2}{W}",
    "Legendary Creature — Human Rebel Warlock",
    "2/4",
    "At the beginning of combat on your turn, creatures you control with flying get +1/+1 and gain vigilance until end of turn.",
    "Whenever one or more attacking creatures you control die, you may return one of them to the battlefield tapped under its owner's control with a flying counter on it. Do this only once each turn."
  ]

def riseOfTheDarkRealms : CardDef :=
  fromOracle [
    "Rise of the Dark Realms",
    "{7}{B}{B}",
    "Sorcery",
    "Put all creature cards from all graveyards onto the battlefield under your control."
  ]

def ruinGrinder : CardDef :=
  fromOracle [
    "Ruin Grinder",
    "{5}{R}",
    "Artifact Creature — Construct",
    "7/4",
    "Menace",
    "When this creature dies, each player may discard their hand and draw seven cards.",
    "Mountaincycling {2} ({2}, Discard this card: Search your library for a Mountain card, reveal it, put it into your hand, then shuffle.)"
  ]

def soldierMilitaryProgram : CardDef :=
  fromOracle [
    "SOLDIER Military Program",
    "{2}{W}",
    "Enchantment",
    "At the beginning of combat on your turn, choose one. If you control a commander, you may choose both instead.",
    "• Create a 1/1 white Soldier creature token.",
    "• Put a +1/+1 counter on each of up to two Soldiers you control."
  ]

def sabinMasterMonk : CardDef :=
  fromOracle [
    "Sabin, Master Monk",
    "{4}{R}",
    "Legendary Creature — Human Noble Monk",
    "4/3",
    "Double strike",
    "Blitz—{2}{R}{R}, Discard a card. (If you cast this spell for its blitz cost, it gains haste and \"When this creature dies, draw a card.\" Sacrifice it at the beginning of the next end step.)",
    "You may cast this card from your graveyard using its blitz ability."
  ]

def scholarOfNewHorizons : CardDef :=
  fromOracle [
    "Scholar of New Horizons",
    "{1}{W}",
    "Creature — Human Scout",
    "1/1",
    "This creature enters with a +1/+1 counter on it.",
    "{T}, Remove a counter from a permanent you control: Search your library for a Plains card and reveal it. If an opponent controls more lands than you, you may put that card onto the battlefield tapped. If you don't put the card onto the battlefield, put it into your hand. Then shuffle."
  ]

def searchForDagger : CardDef :=
  fromOracle [
    "Search for Dagger",
    "{1}{W}",
    "Enchantment",
    "Whenever your commander enters or attacks, look at the top six cards of your library. You may reveal a legendary creature card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def seiferBalambRival : CardDef :=
  fromOracle [
    "Seifer, Balamb Rival",
    "{2}{B}{R}",
    "Legendary Creature — Human Mercenary",
    "4/3",
    "First strike",
    "Whenever you attack a player, goad target creature that player controls.",
    "Whenever a creature attacking one of your opponents becomes blocked by two or more creatures, that attacking creature gains deathtouch until end of turn."
  ]

def sephirothFallenHero : CardDef :=
  fromOracle [
    "Sephiroth, Fallen Hero",
    "{3}{R}{W}",
    "Legendary Creature — Human Avatar Soldier",
    "7/5",
    "Jenova Cells — Whenever Sephiroth attacks, you may put a cell counter on target creature. Until end of turn, each modified creature you control has base power and toughness 7/5. (Equipment, Auras you control, and counters are modifications.)",
    "The Reunion — {3}, Sacrifice a modified creature: Return this card from your graveyard to the battlefield tapped."
  ]

def sepulchralPrimordial : CardDef :=
  fromOracle [
    "Sepulchral Primordial",
    "{5}{B}{B}",
    "Creature — Avatar",
    "5/4",
    "Intimidate (This creature can't be blocked except by artifact creatures and/or creatures that share a color with it.)",
    "When this creature enters, for each opponent, you may put up to one target creature card from that player's graveyard onto the battlefield under your control."
  ]

def setzerWanderingGambler : CardDef :=
  fromOracle [
    "Setzer, Wandering Gambler",
    "{1}{B}{R}",
    "Legendary Creature — Human Rogue Pilot",
    "2/2",
    "When Setzer enters, create The Blackjack, a legendary 3/3 colorless Vehicle artifact token with flying and crew 2.",
    "Whenever a Vehicle you control deals combat damage to a player, flip a coin.",
    "Whenever you win a coin flip, create two tapped Treasure tokens."
  ]

def shadowMysteriousAssassin : CardDef :=
  fromOracle [
    "Shadow, Mysterious Assassin",
    "{2}{B}",
    "Legendary Creature — Human Assassin",
    "3/3",
    "Deathtouch",
    "Throw — Whenever Shadow deals combat damage to a player, you may sacrifice another nonland permanent. If you do, draw two cards and each opponent loses life equal to the mana value of the sacrificed permanent."
  ]

def shadowbloodRidge : CardDef :=
  fromOracle [
    "Shadowblood Ridge",
    "Land",
    "{1}, {T}: Add {B}{R}."
  ]

def shelindaYevonAcolyte : CardDef :=
  fromOracle [
    "Shelinda, Yevon Acolyte",
    "{G}{W}",
    "Legendary Creature — Human Cleric",
    "2/2",
    "Lifelink",
    "Whenever another creature you control enters, put a +1/+1 counter on that creature if its power is less than Shelinda's power. Otherwise, put a +1/+1 counter on Shelinda."
  ]

def siegfriedFamedSwordsman : CardDef :=
  fromOracle [
    "Siegfried, Famed Swordsman",
    "{3}{B}",
    "Legendary Creature — Human Warrior Rogue",
    "2/2",
    "Menace",
    "When Siegfried enters, mill three cards. Then put X +1/+1 counters on Siegfried, where X is twice the number of creature cards in your graveyard."
  ]

def sinUnendingCataclysm : CardDef :=
  fromOracle [
    "Sin, Unending Cataclysm",
    "{5}{G}{U}",
    "Legendary Creature — Leviathan Avatar",
    "5/5",
    "Flying, trample",
    "As Sin enters, remove all counters from any number of artifacts, creatures, and enchantments. Sin enters with X +1/+1 counters on it, where X is twice the number of counters removed this way.",
    "When Sin dies, put its counters on target creature you control, then shuffle this card into its owner's library."
  ]

def slayersStronghold : CardDef :=
  fromOracle [
    "Slayers' Stronghold",
    "Land",
    "{T}: Add {C}.",
    "{R}{W}, {T}: Target creature gets +2/+0 and gains vigilance and haste until end of turn."
  ]

def snapcasterMage : CardDef :=
  fromOracle [
    "Snapcaster Mage",
    "{1}{U}",
    "Creature — Human Wizard",
    "2/1",
    "Flash",
    "When this creature enters, target instant or sorcery card in your graveyard gains flashback until end of turn. The flashback cost is equal to its mana cost. (You may cast that card from your graveyard for its flashback cost. Then exile it.)"
  ]

def snort : CardDef :=
  fromOracle [
    "Snort",
    "{3}{R}",
    "Sorcery",
    "Each player may discard their hand and draw five cards. Then Snort deals 5 damage to each opponent who discarded their hand this way.",
    "Flashback {5}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def snuffOut : CardDef :=
  fromOracle [
    "Snuff Out",
    "{3}{B}",
    "Instant",
    "If you control a Swamp, you may pay 4 life rather than pay this spell's mana cost.",
    "Destroy target nonblack creature. It can't be regenerated."
  ]

def sphereGrid : CardDef :=
  fromOracle [
    "Sphere Grid",
    "{1}{G}",
    "Enchantment",
    "Whenever a creature you control deals combat damage to a player, put a +1/+1 counter on that creature.",
    "Unlock Ability — Creatures you control with +1/+1 counters on them have reach and trample."
  ]

def squallGunbladeDuelist : CardDef :=
  fromOracle [
    "Squall, Gunblade Duelist",
    "{R}{W}{B}",
    "Legendary Creature — Human Mercenary",
    "3/2",
    "First strike",
    "As Squall enters, choose a number.",
    "Whenever one or more creatures attack one of your opponents, if any of those creatures have power or toughness equal to the chosen number, Squall deals damage equal to its power to defending player."
  ]

def stitchTogether : CardDef :=
  fromOracle [
    "Stitch Together",
    "{B}{B}",
    "Sorcery",
    "Return target creature card from your graveyard to your hand.",
    "Threshold — Return that card from your graveyard to the battlefield instead if there are seven or more cards in your graveyard."
  ]

def stitchersSupplier : CardDef :=
  fromOracle [
    "Stitcher's Supplier",
    "{B}",
    "Creature — Zombie",
    "1/1",
    "When this creature enters or dies, mill three cards. (Put the top three cards of your library into your graveyard.)"
  ]

def stragoAndRelm : CardDef :=
  fromOracle [
    "Strago and Relm",
    "{2}{R}",
    "Legendary Creature — Human Wizard",
    "1/3",
    "Sketch and Lore — {2}{R}, {T}: Target opponent exiles cards from the top of their library until they exile an instant, sorcery, or creature card. You may cast that card without paying its mana cost. If you cast a creature spell this way, it gains haste and \"At the beginning of the end step, sacrifice this creature.\" Activate only as a sorcery."
  ]

def summonEsperValigarmanda : CardDef :=
  fromOracle [
    "Summon: Esper Valigarmanda",
    "{3}{R}",
    "Enchantment Creature — Saga Drake",
    "3/3",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I — Exile an instant or sorcery card from each graveyard.",
    "II, III, IV — Add {R} for each lore counter on this Saga. You may cast an instant or sorcery card exiled with this Saga, and mana of any type can be spent to cast that spell.",
    "Flying, haste"
  ]

def summonGoodKingMogXII : CardDef :=
  fromOracle [
    "Summon: Good King Mog XII",
    "{4}{W}",
    "Enchantment Creature — Saga Moogle",
    "4/4",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I — Create two 1/2 white Moogle creature tokens with lifelink.",
    "II, III — Whenever you cast a noncreature spell this turn, create a token that's a copy of a non-Saga token you control.",
    "IV — Put two +1/+1 counters on each other Moogle you control.",
    "Flying, lifelink"
  ]

def summonIxion : CardDef :=
  fromOracle [
    "Summon: Ixion",
    "{2}{W}",
    "Enchantment Creature — Saga Unicorn",
    "3/3",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Aerospark — Exile target creature an opponent controls until this Saga leaves the battlefield.",
    "II, III — Put a +1/+1 counter on each of up to two target creatures you control. You gain 2 life.",
    "First strike"
  ]

def summonKujata : CardDef :=
  fromOracle [
    "Summon: Kujata",
    "{5}{R}",
    "Enchantment Creature — Saga Ox",
    "7/5",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Lightning — This creature deals 3 damage to each of up to two target creatures.",
    "II — Ice — Up to three target creatures can't block this turn.",
    "III — Fire — Discard a card, then draw two cards. When you discard a card this way, this creature deals damage equal to that card's mana value to each opponent.",
    "Trample, haste"
  ]

def summonMagusSisters : CardDef :=
  fromOracle [
    "Summon: Magus Sisters",
    "{4}{G}",
    "Enchantment Creature — Saga Faerie",
    "5/5",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II, III — Choose one at random —",
    "• Combine Powers! — Put three +1/+1 counters on target creature.",
    "• Defense! — Put a shield counter on target creature. You gain 3 life.",
    "• Fight! — This creature fights up to one target creature an opponent controls.",
    "Haste"
  ]

def summonValefor : CardDef :=
  fromOracle [
    "Summon: Valefor",
    "{4}{U}",
    "Enchantment Creature — Saga Drake",
    "5/4",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I — Sonic Wings — Each opponent chooses a creature with the greatest mana value among creatures they control. Return those creatures to their owners' hands.",
    "II, III, IV — Tap up to one target creature and put a stun counter on it.",
    "Flying"
  ]

def summonYojimbo : CardDef :=
  fromOracle [
    "Summon: Yojimbo",
    "{3}{W}",
    "Enchantment Creature — Saga Samurai",
    "5/5",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I — Exile target artifact, enchantment, or tapped creature an opponent controls.",
    "II, III — Until your next turn, creatures can't attack you unless their controller pays {2} for each of those creatures.",
    "IV — Create X Treasure tokens, where X is the number of opponents who control a creature with power 4 or greater.",
    "Vigilance"
  ]

def summonersSending : CardDef :=
  fromOracle [
    "Summoner's Sending",
    "{1}{W}",
    "Enchantment",
    "At the beginning of your end step, you may exile target creature card from a graveyard. If you do, create a 1/1 white Spirit creature token with flying. Put a +1/+1 counter on it if the exiled card's mana value is 4 or greater."
  ]

def summoningMateria : CardDef :=
  fromOracle [
    "Summoning Materia",
    "{2}{G}",
    "Artifact — Equipment",
    "You may look at the top card of your library any time.",
    "As long as this Equipment is attached to a creature, you may cast creature spells from the top of your library.",
    "Equipped creature gets +2/+2 and has vigilance and \"{T}: Add {G}.\"",
    "Equip {2}"
  ]

def sunscorchRegent : CardDef :=
  fromOracle [
    "Sunscorch Regent",
    "{3}{W}{W}",
    "Creature — Dragon",
    "4/3",
    "Flying",
    "Whenever an opponent casts a spell, put a +1/+1 counter on this creature and you gain 1 life."
  ]

def tataruTaru : CardDef :=
  fromOracle [
    "Tataru Taru",
    "{1}{W}",
    "Legendary Creature — Dwarf Advisor",
    "0/3",
    "When Tataru Taru enters, you draw a card and target opponent may draw a card.",
    "Scions' Secretary — Whenever an opponent draws a card, if it isn't that player's turn, create a tapped Treasure token. This ability triggers only once each turn."
  ]

def terraHeraldOfHope : CardDef :=
  fromOracle [
    "Terra, Herald of Hope",
    "{R}{W}{B}",
    "Legendary Creature — Human Wizard Warrior",
    "3/3",
    "Trance — At the beginning of combat on your turn, mill two cards. Terra gains flying until end of turn.",
    "Whenever Terra deals combat damage to a player, you may pay {2}. When you do, return target creature card with power 3 or less from your graveyard to the battlefield tapped."
  ]

def thancredWaters : CardDef :=
  fromOracle [
    "Thancred Waters",
    "{4}{W}",
    "Legendary Creature — Human Warrior",
    "3/5",
    "Flash",
    "Royal Guard — When Thancred Waters enters, another target legendary permanent you control gains indestructible for as long as you control Thancred Waters.",
    "Whenever you cast a noncreature spell, Thancred Waters gains indestructible until end of turn."
  ]

def theDestinedBlackMage : CardDef :=
  fromOracle [
    "The Destined Black Mage",
    "{2}{B}",
    "Legendary Creature — Human Wizard",
    "3/2",
    "Deathtouch",
    "{B}, {T}: Another target creature you control gains deathtouch until end of turn.",
    "Whenever you cast a noncreature spell, The Destined Black Mage deals 1 damage to each opponent. If you have a full party, it deals 3 damage to each opponent instead."
  ]

def theDestinedThief : CardDef :=
  fromOracle [
    "The Destined Thief",
    "{2}{U}",
    "Legendary Creature — Human Rogue",
    "2/2",
    "The Destined Thief can't be blocked.",
    "{U}, {T}: Another target creature you control can't be blocked this turn.",
    "Whenever one or more creatures you control deal combat damage to one or more players, draw a card, then discard a card. If you have a full party, instead draw three cards."
  ]

def theDestinedWarrior : CardDef :=
  fromOracle [
    "The Destined Warrior",
    "{1}{W}{U}{B}",
    "Legendary Creature — Human Warrior",
    "3/3",
    "First strike, vigilance, menace",
    "Cleric, Rogue, Warrior, and Wizard spells you cast cost {1} less to cast.",
    "At the beginning of combat on your turn, creatures you control get +1/+0 until end of turn. If you have a full party, creatures you control get +3/+0 until end of turn instead."
  ]

def theDestinedWhiteMage : CardDef :=
  fromOracle [
    "The Destined White Mage",
    "{2}{W}",
    "Legendary Creature — Human Cleric",
    "2/3",
    "Lifelink",
    "{W}, {T}: Another target creature you control gains lifelink until end of turn.",
    "Whenever you gain life, put a +1/+1 counter on target creature you control. If you have a full party, put three +1/+1 counters on that creature instead."
  ]

def theFalconAirshipRestored : CardDef :=
  fromOracle [
    "The Falcon, Airship Restored",
    "{2}{B}",
    "Legendary Artifact — Vehicle",
    "4/3",
    "Flying",
    "Whenever The Falcon deals combat damage to a player, you may sacrifice it. When you do, return target creature card from your graveyard to the battlefield.",
    "{4}{B}: Return this card from your graveyard to the battlefield tapped.",
    "Crew 2"
  ]

def theWarringTriad : CardDef :=
  fromOracle [
    "The Warring Triad",
    "{3}",
    "Legendary Artifact Creature — God",
    "5/5",
    "Flying, trample, haste",
    "As long as there are fewer than eight cards in your graveyard, The Warring Triad isn't a creature.",
    "{T}, Mill a card: Target player adds one mana of any color. (Activate only as an instant.)"
  ]

def tidusYunasGuardian : CardDef :=
  fromOracle [
    "Tidus, Yuna's Guardian",
    "{G}{W}{U}",
    "Legendary Creature — Human Warrior",
    "3/3",
    "At the beginning of combat on your turn, you may move a counter from target creature you control onto a second target creature you control.",
    "Cheer — Whenever one or more creatures you control with counters on them deal combat damage to a player, you may draw a card and proliferate. Do this only once each turn."
  ]

def tifaMartialArtist : CardDef :=
  fromOracle [
    "Tifa, Martial Artist",
    "{1}{R}{G}{W}",
    "Legendary Creature — Human Monk",
    "4/4",
    "Melee (Whenever this creature attacks, it gets +1/+1 until end of turn for each opponent you attacked this combat.)",
    "Whenever one or more creatures you control with power 7 or greater deal combat damage to a player, untap all creatures you control. If it's the first combat phase of your turn, there is an additional combat phase after this phase."
  ]

def torrentialGearhulk : CardDef :=
  fromOracle [
    "Torrential Gearhulk",
    "{4}{U}{U}",
    "Artifact Creature — Construct",
    "5/6",
    "Flash",
    "When this creature enters, you may cast target instant card from your graveyard without paying its mana cost. If that spell would be put into your graveyard, exile it instead."
  ]

def trailblazersBoots : CardDef :=
  fromOracle [
    "Trailblazer's Boots",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature has nonbasic landwalk. (It can't be blocked as long as defending player controls a nonbasic land.)",
    "Equip {2}"
  ]

def transpose : CardDef :=
  fromOracle [
    "Transpose",
    "{2}{B}",
    "Instant",
    "Draw a card, then discard a card. You lose 1 life. If this spell was cast from your hand, create a 0/1 black Wizard creature token with \"Whenever you cast a noncreature spell, this token deals 1 damage to each opponent.\"",
    "Rebound (If you cast this spell from your hand, exile it as it resolves. At the beginning of your next upkeep, you may cast this card from exile without paying its mana cost.)"
  ]

def tromellSeymoursButler : CardDef :=
  fromOracle [
    "Tromell, Seymour's Butler",
    "{2}{G}",
    "Legendary Creature — Elf Advisor",
    "2/3",
    "Each other nontoken creature you control enters with an additional +1/+1 counter on it.",
    "{1}, {T}: Proliferate X times, where X is the number of nontoken creatures you control that entered this turn. (To proliferate, choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def ultimateMagicHoly : CardDef :=
  fromOracle [
    "Ultimate Magic: Holy",
    "{2}{W}",
    "Instant",
    "Permanents you control gain indestructible until end of turn. If this spell was cast from exile, prevent all damage that would be dealt to you this turn.",
    "Foretell {2}{W} (During your turn, you may pay {2} and exile this card from your hand face down. Cast it on a later turn for its foretell cost.)"
  ]

def ultimateMagicMeteor : CardDef :=
  fromOracle [
    "Ultimate Magic: Meteor",
    "{5}{R}",
    "Sorcery",
    "Ultimate Magic: Meteor deals 7 damage to each creature. If this spell was cast from exile, for each opponent, choose an artifact or land that player controls. Destroy the chosen permanents.",
    "Foretell {5}{R} (During your turn, you may pay {2} and exile this card from your hand face down. Cast it on a later turn for its foretell cost.)"
  ]

def umaroRagingYeti : CardDef :=
  fromOracle [
    "Umaro, Raging Yeti",
    "{5}{R}",
    "Legendary Creature — Yeti Berserker",
    "6/6",
    "Trample",
    "At the beginning of combat on your turn, choose one at random —",
    "• Other creatures you control get +3/+0 and gain trample until end of turn.",
    "• Discard your hand, then draw four cards.",
    "• Umaro deals 5 damage to any target."
  ]

def unfinishedBusiness : CardDef :=
  fromOracle [
    "Unfinished Business",
    "{3}{W}{W}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield, then return up to two target Aura and/or Equipment cards from your graveyard to the battlefield attached to that creature. (If the Auras can't enchant that creature, they remain in your graveyard.)"
  ]

def uriangerAugurelt : CardDef :=
  fromOracle [
    "Urianger Augurelt",
    "{W}{U}",
    "Legendary Creature — Elf Advisor",
    "1/3",
    "Whenever you play a land from exile or cast a spell from exile, you gain 2 life.",
    "Draw Arcanum — {T}: Look at the top card of your library. You may exile it face down.",
    "Play Arcanum — {T}: Until end of turn, you may play cards exiled with Urianger Augurelt. Spells you cast this way cost {2} less to cast."
  ]

def vincentVengefulAtoner : CardDef :=
  fromOracle [
    "Vincent, Vengeful Atoner",
    "{2}{R}",
    "Legendary Creature — Assassin",
    "3/3",
    "Menace",
    "Whenever one or more creatures you control deal combat damage to a player, put a +1/+1 counter on Vincent.",
    "Chaos — Whenever Vincent deals combat damage to an opponent, it deals that much damage to each other opponent if Vincent's power is 7 or greater."
  ]

def vivisPersistence : CardDef :=
  fromOracle [
    "Vivi's Persistence",
    "{1}{R}",
    "Instant",
    "Create a 0/1 black Wizard creature token with \"Whenever you cast a noncreature spell, this token deals 1 damage to each opponent.\"",
    "Whenever your commander enters or attacks, you may pay {2}. If you do, return this card from your graveyard to your hand."
  ]

def voidRend : CardDef :=
  fromOracle [
    "Void Rend",
    "{W}{U}{B}",
    "Instant",
    "This spell can't be countered.",
    "Destroy target nonland permanent."
  ]

def wakkaDevotedGuardian : CardDef :=
  fromOracle [
    "Wakka, Devoted Guardian",
    "{2}{G}{W}",
    "Legendary Creature — Human Warrior",
    "4/4",
    "Reach, trample",
    "Whenever Wakka deals combat damage to a player, destroy up to one target artifact that player controls and put a +1/+1 counter on Wakka.",
    "Blitzball Captain — At the beginning of your end step, if a counter was put on Wakka this turn, put a +1/+1 counter on each other creature you control."
  ]

def walkingBallista : CardDef :=
  fromOracle [
    "Walking Ballista",
    "{X}{X}",
    "Artifact Creature — Construct",
    "0/0",
    "This creature enters with X +1/+1 counters on it.",
    "{4}: Put a +1/+1 counter on this creature.",
    "Remove a +1/+1 counter from this creature: It deals 1 damage to any target."
  ]

def warriorsResolve : CardDef :=
  fromOracle [
    "Warrior's Resolve",
    "{2}{W}",
    "Enchantment",
    "Creatures you control have training. (Whenever a creature you control attacks with another creature with greater power, put a +1/+1 counter on the creature with lesser power.)",
    "At the beginning of your end step, if you control a creature with a +1/+1 counter on it that attacked this turn, draw a card."
  ]

def woodedRidgeline : CardDef :=
  fromOracle [
    "Wooded Ridgeline",
    "Land — Mountain Forest",
    "({T}: Add {R} or {G}.)",
    "This land enters tapped."
  ]

def wreckingBallArm : CardDef :=
  fromOracle [
    "Wrecking Ball Arm",
    "{2}",
    "Legendary Artifact — Equipment",
    "Equipped creature has base power and toughness 7/7 and can't be blocked by creatures with power 2 or less.",
    "Equip legendary creature {3}",
    "Equip {7}"
  ]

def yshtolaNightsBlessed : CardDef :=
  fromOracle [
    "Y'shtola, Night's Blessed",
    "{1}{W}{U}{B}",
    "Legendary Creature — Cat Warlock",
    "2/4",
    "Vigilance",
    "At the beginning of each end step, if a player lost 4 or more life this turn, you draw a card.",
    "Whenever you cast a noncreature spell with mana value 3 or greater, Y'shtola deals 2 damage to each opponent and you gain 2 life."
  ]

def yuffieMateriaHunter : CardDef :=
  fromOracle [
    "Yuffie, Materia Hunter",
    "{2}{R}",
    "Legendary Creature — Human Ninja",
    "3/3",
    "Ninjutsu {1}{R} ({1}{R}, Return an unblocked attacker you control to hand: Put this card onto the battlefield from your hand tapped and attacking.)",
    "When Yuffie enters, gain control of target noncreature artifact for as long as you control Yuffie. Then you may attach an Equipment you control to Yuffie."
  ]

def yunasDecision : CardDef :=
  fromOracle [
    "Yuna's Decision",
    "{3}{G}",
    "Sorcery",
    "Choose one —",
    "• Continue the Pilgrimage — Sacrifice a creature. If you do, draw a card, then you may put a creature card and/or a land card from your hand onto the battlefield.",
    "• Find Another Way — Return one or two target permanent cards from your graveyard to your hand."
  ]

def yunasWhistle : CardDef :=
  fromOracle [
    "Yuna's Whistle",
    "{1}{G}{G}",
    "Instant",
    "Reveal cards from the top of your library until you reveal a creature card. Put that card into your hand and the rest on the bottom of your library in a random order. When you reveal a creature card this way, put X +1/+1 counters on target creature you control, where X is the mana value of that card."
  ]

def yunaGrandSummoner : CardDef :=
  fromOracle [
    "Yuna, Grand Summoner",
    "{1}{G}{W}{U}",
    "Legendary Creature — Human Cleric",
    "1/5",
    "Grand Summon — {T}: Add one mana of any color. When you next cast a creature spell this turn, that creature enters with two additional +1/+1 counters on it.",
    "Whenever another permanent you control is put into a graveyard from the battlefield, if it had one or more counters on it, you may put that number of +1/+1 counters on target creature."
  ]

/-- Every unique playable card in *Magic: The Gathering—FINAL FANTASY Commander* (FIC). -/
@[irreducible, noinline] def finalFantasyCommanderCards : Array CardDef := #[
  aerithLastAncient,
  alisaieLeveilleur,
  alphinaudLeveilleur,
  alteredEgo,
  amarantCoral,
  anOfferYouCantRefuse,
  angelOfTheRuins,
  anger,
  arcaneSanctum,
  arcaneSignet,
  archaeomancersMap,
  archfiendOfDepravity,
  archmageEmeritus,
  ardbertWarriorOfDarkness,
  armoryAutomaton,
  ashBarrens,
  auronVeneratedGuardian,
  austereCommand,
  authorityOfTheConsuls,
  avalancheOfSector7,
  balefulStrix,
  baneOfProgress,
  banonTheReturnersLeader,
  barretAvalancheLeader,
  bastionProtector,
  bastionOfRemembrance,
  battlefieldForge,
  bedevil,
  behemothSledge,
  bigScore,
  birdsOfParadise,
  blitzballStadium,
  blueMagesCane,
  bondersEnclave,
  bredForTheHunt,
  brilliantWings,
  bronzeGuardian,
  brushland,
  bugenhagenWiseElder,
  caitSithFortuneTeller,
  campsiteCuisine,
  canopyVista,
  celesRuneKnight,
  championsHelm,
  championsFromBeyond,
  chaosShrinesBlackCrystal,
  chaosWarp,
  chasmSkulker,
  chocoboCamp,
  chocoboKnights,
  chokedEstuary,
  cidFreeflierPilot,
  cinderGlade,
  cleansingNova,
  cleverConcealment,
  clifftopRetreat,
  cloudsLimitBreak,
  cloudExSOLDIER,
  coinOfFate,
  collectiveEffort,
  colossusHammer,
  combustibleGearhulk,
  commandTower,
  commandersSphere,
  conformerShuriken,
  conquerorsFlail,
  contaminatedAquifer,
  covetedJewel,
  cracklingDoom,
  cruxOfFate,
  cultivate,
  cutADeal,
  cyanVengefulSamurai,
  damningVerdict,
  dancersChakrams,
  darksteelPlate,
  darkwaterCatacombs,
  decimate,
  demolitionField,
  desolateMire,
  destroyEvil,
  digThroughTime,
  dispatch,
  dragonskullSummit,
  drownedCatacomb,
  duelistsFlame,
  duskshellCrawler,
  edeaPossessedSorceress,
  edgarMasterMachinist,
  elenaTurkRecruit,
  emetSelchOfTheThirdSeat,
  endlessDetour,
  espersToMagicite,
  estinienVarlineau,
  everflowingChalice,
  evolvingWilds,
  exoticOrchard,
  explorersScope,
  exsanguinate,
  eyeOfNidhogg,
  fandanielTelophoroiAscian,
  farewell,
  farseek,
  fatedClash,
  fathomMage,
  fetidHeath,
  fightRigging,
  finalJudgment,
  fireLitThicket,
  fishingGear,
  flashPhotography,
  flayerOfTheHatebound,
  floodedGrove,
  forebodingRuins,
  forest,
  forgeOfHeroes,
  forgottenAncient,
  fortifiedVillage,
  furiousRise,
  furycalmSnarl,
  grahaTiaScionReborn,
  gameTrail,
  garlandRoyalKidnapper,
  gattaAndLuzzu,
  gauFeralYouth,
  generalLeoCristophe,
  generousPatron,
  geothermalBog,
  glacialFortress,
  gogoMysteriousMime,
  gratefulApparition,
  gravenCairns,
  gyreSage,
  hardenedScales,
  harmonize,
  heideggerShinraExecutive,
  helitrooper,
  hellkiteTyrant,
  heraldsHorn,
  hermesOverseerOfElpis,
  herosBlade,
  herosHeirloom,
  highMarket,
  hildibrandManderville,
  hinterlandHarbor,
  hraesvelgrOfTheFirstBrood,
  hypnoticSprite,
  idyllicBeachfront,
  incubationDruid,
  inexorableTide,
  inspiringCall,
  inspiringStatuary,
  interceptorShadowsHound,
  intoTheStory,
  island,
  isolatedChapel,
  judgmentOfAlexander,
  jungleShrine,
  kefkaDancingMad,
  keyToTheCity,
  kimahriValiantGuardian,
  krileBaldesion,
  legionsToAshes,
  lethalScheme,
  lifestreamsBlessing,
  lightningGreaves,
  lingeringSouls,
  lockeTreasureHunter,
  lordJyscalGuado,
  luluSternGuardian,
  luminousBroodmoth,
  lyseHext,
  maesterSeymour,
  maskOfMemory,
  megaFlare,
  meteorGolem,
  millikin,
  mindStone,
  mogMoogleWarrior,
  morbidOpportunist,
  mortify,
  mossfireValley,
  mountain,
  murderousRider,
  naturesLore,
  nestingGrounds,
  nightsWhisper,
  noctisHeirApparent,
  nomadOutpost,
  oakaTravelingMerchant,
  observedStasis,
  overflowingBasin,
  palaceJailer,
  papalymoTotolymo,
  pathOfAncestry,
  pathOfDiscovery,
  pathToExile,
  pitilessPlunderer,
  plains,
  portTown,
  prairieStream,
  priestOfFellRites,
  professionalFaceBreaker,
  professorHojo,
  promiseOfLoyalty,
  propaganda,
  protectionMagic,
  pullFromTomorrow,
  puresteelPaladin,
  radiantGrove,
  rampantGrowth,
  rampantRejuvenator,
  reanimate,
  reapersScythe,
  redXIIIProudWarrior,
  rejoinTheFight,
  relicOfLegends,
  resourcefulDefense,
  rikkuResourcefulGuardian,
  rinoaAngelWing,
  riseOfTheDarkRealms,
  riteOfReplication,
  roguesPassage,
  rootboundCrag,
  ruggedPrairie,
  ruinGrinder,
  ruinousUltimatum,
  soldierMilitaryProgram,
  sabinMasterMonk,
  sacredPeaks,
  scavengerGrounds,
  scholarOfNewHorizons,
  searchForDagger,
  seasideCitadel,
  secretRendezvous,
  seiferBalambRival,
  sephirothFallenHero,
  sepulchralPrimordial,
  setzerWanderingGambler,
  shadowMysteriousAssassin,
  shadowbloodRidge,
  shelindaYevonAcolyte,
  shineshadowSnarl,
  siegfriedFamedSwordsman,
  sinUnendingCataclysm,
  skullclamp,
  skycloudExpanse,
  slayersStronghold,
  smolderingMarsh,
  snapcasterMage,
  snort,
  snuffOut,
  solRing,
  solemnSimulacrum,
  sphereGrid,
  spireOfIndustry,
  squallGunbladeDuelist,
  stitchTogether,
  stitchersSupplier,
  stragoAndRelm,
  sublimeEpiphany,
  sulfurousSprings,
  summonEsperValigarmanda,
  summonGoodKingMogXII,
  summonIxion,
  summonKujata,
  summonMagusSisters,
  summonValefor,
  summonYojimbo,
  summonersSending,
  summoningMateria,
  sunTitan,
  sungrassPrairie,
  sunkenHollow,
  sunkenRuins,
  sunlitMarsh,
  sunpetalGrove,
  sunscorchRegent,
  sunscorchedDivide,
  swamp,
  swiftfootBoots,
  swordOfTheAnimist,
  swordsToPlowshares,
  syphonMind,
  talismanOfConviction,
  talismanOfDominance,
  talismanOfHierarchy,
  talismanOfIndulgence,
  talismanOfProgress,
  tangledIslet,
  tataruTaru,
  templeOfEnlightenment,
  templeOfMystery,
  templeOfPlenty,
  templeOfTheFalseGod,
  terraHeraldOfHope,
  thancredWaters,
  theDestinedBlackMage,
  theDestinedThief,
  theDestinedWarrior,
  theDestinedWhiteMage,
  theFalconAirshipRestored,
  theWarringTriad,
  thoughtVessel,
  threeVisits,
  tidusYunasGuardian,
  tifaMartialArtist,
  tirelessTracker,
  togetherForever,
  tomeOfLegends,
  torrentialGearhulk,
  tragicArrogance,
  trailblazersBoots,
  transpose,
  tromellSeymoursButler,
  ultimateMagicHoly,
  ultimateMagicMeteor,
  umaroRagingYeti,
  undergroundRiver,
  unfinishedBusiness,
  uriangerAugurelt,
  vandalblast,
  vanquishTheHorde,
  vincentVengefulAtoner,
  vindicate,
  vineglimmerSnarl,
  vivisPersistence,
  voidRend,
  wakkaDevotedGuardian,
  walkingBallista,
  warriorsResolve,
  wayfarersBauble,
  woodedRidgeline,
  wreckingBallArm,
  yshtolaNightsBlessed,
  yuffieMateriaHunter,
  yunasDecision,
  yunasWhistle,
  yunaGrandSummoner
]

end Mtg.Engine.Catalog
