import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander

/-!
# Final Fantasy catalog

Oracle characteristics for every unique playable card in
*Magic: The Gathering—FINAL FANTASY* (FIN). Each new card is defined by its
official Gatherer Oracle text, and every rules line is modeled: no card keeps a
line as printed text. Reprints already defined in earlier catalog modules
(the five basic lands and `Wastes`) are reused directly. The combined melded
back face `Ragnarok, Divine Deliverance` lives in `NamedMeldCard` in
`Mtg.Engine.Card.NamedCards`.

Source: Gatherer set `FIN` (https://gatherer.wizards.com/sets/FIN; 681 English
printings deduplicating to 311 unique playable Oracle cards plus the melded
back face `Ragnarok, Divine Deliverance`). When Scryfall does not match
Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aRealmReborn : CardDef :=
  fromOracle [
    "A Realm Reborn",
    "{4}{G}{G}",
    "Enchantment",
    "Other permanents you control have \"{T}: Add one mana of any color.\""
  ]

def absoluteVirtue : CardDef :=
  fromOracle [
    "Absolute Virtue",
    "{6}{W}{U}",
    "Legendary Creature — Avatar Warrior",
    "8/8",
    "This spell can't be countered.",
    "Flying",
    "You have protection from each of your opponents. (You can't be dealt damage, enchanted, or targeted by anything controlled by your opponents.)"
  ]

def adelbertSteiner : CardDef :=
  fromOracle [
    "Adelbert Steiner",
    "{1}{W}",
    "Legendary Creature — Human Knight",
    "2/1",
    "Lifelink",
    "Adelbert Steiner gets +1/+1 for each Equipment you control."
  ]

def adventurersAirship : CardDef :=
  fromOracle [
    "Adventurer's Airship",
    "{3}",
    "Artifact — Vehicle",
    "3/2",
    "Flying",
    "Whenever this Vehicle attacks, draw a card, then discard a card.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def adventurersInn : CardDef :=
  fromOracle [
    "Adventurer's Inn",
    "Land — Town",
    "When this land enters, you gain 2 life.",
    "{T}: Add {C}."
  ]

def aerithGainsborough : CardDef :=
  fromOracle [
    "Aerith Gainsborough",
    "{2}{W}",
    "Legendary Creature — Human Cleric",
    "2/2",
    "Lifelink",
    "Whenever you gain life, put a +1/+1 counter on Aerith Gainsborough.",
    "When Aerith Gainsborough dies, put X +1/+1 counters on each legendary creature you control, where X is the number of +1/+1 counters on Aerith Gainsborough."
  ]

def aerithRescueMission : CardDef :=
  fromOracle [
    "Aerith Rescue Mission",
    "{3}{W}",
    "Sorcery",
    "Choose one —",
    "• Take the Elevator — Create three 1/1 colorless Hero creature tokens.",
    "• Take 59 Flights of Stairs — Tap up to three target creatures. Put a stun counter on one of them. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def aettirAndPriwen : CardDef :=
  fromOracle [
    "Aettir and Priwen",
    "{6}",
    "Legendary Artifact — Equipment",
    "Equipped creature has base power and toughness X/X, where X is your life total.",
    "Equip {5}"
  ]

def ahriman : CardDef :=
  fromOracle [
    "Ahriman",
    "{2}{B}",
    "Creature — Eye Horror",
    "2/2",
    "Flying, deathtouch",
    "{3}, Sacrifice another creature or artifact: Draw a card."
  ]

def airshipCrash : CardDef :=
  fromOracle [
    "Airship Crash",
    "{2}{G}",
    "Instant",
    "Destroy target artifact, enchantment, or creature with flying.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def alBhedSalvagers : CardDef :=
  fromOracle [
    "Al Bhed Salvagers",
    "{2}{B}",
    "Creature — Human Artificer Warrior",
    "2/3",
    "Whenever this creature or another creature or artifact you control dies, target opponent loses 1 life and you gain 1 life."
  ]

def ambrosiaWhiteheart : CardDef :=
  fromOracle [
    "Ambrosia Whiteheart",
    "{1}{W}",
    "Legendary Creature — Bird",
    "2/2",
    "Flash",
    "When Ambrosia Whiteheart enters, you may return another permanent you control to its owner's hand.",
    "Landfall — Whenever a land you control enters, Ambrosia Whiteheart gets +1/+0 until end of turn."
  ]

def ancientAdamantoise : CardDef :=
  fromOracle [
    "Ancient Adamantoise",
    "{5}{G}{G}{G}",
    "Creature — Turtle",
    "8/20",
    "Vigilance, ward {3}",
    "Damage isn't removed from this creature during cleanup steps.",
    "All damage that would be dealt to you and other permanents you control is dealt to this creature instead.",
    "When this creature dies, exile it and create ten tapped Treasure tokens."
  ]

def ardynTheUsurper : CardDef :=
  fromOracle [
    "Ardyn, the Usurper",
    "{5}{B}{B}{B}",
    "Legendary Creature — Elder Human Noble",
    "4/4",
    "Demons you control have menace, lifelink, and haste.",
    "Starscourge — At the beginning of combat on your turn, exile up to one target creature card from a graveyard. If you exiled a card this way, create a token that's a copy of that card, except it's a 5/5 black Demon."
  ]

def ashePrincessOfDalmasca : CardDef :=
  fromOracle [
    "Ashe, Princess of Dalmasca",
    "{2}{W}",
    "Legendary Creature — Human Rebel Noble",
    "3/2",
    "Whenever Ashe attacks, look at the top five cards of your library. You may reveal an artifact card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def astrologiansPlanisphere : CardDef :=
  fromOracle [
    "Astrologian's Planisphere",
    "{1}{U}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature is a Wizard in addition to its other types and has \"Whenever you cast a noncreature spell and whenever you draw your third card each turn, put a +1/+1 counter on this creature.\"",
    "Diana — Equip {2}"
  ]

def auronsInspiration : CardDef :=
  fromOracle [
    "Auron's Inspiration",
    "{2}{W}",
    "Instant",
    "Attacking creatures get +2/+0 until end of turn.",
    "Flashback {2}{W}{W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def balambGardenSeeDAcademy : CardDef :=
  fromOracle [
    "Balamb Garden, SeeD Academy",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {G} or {U}.",
    "{5}{G}{U}, {T}: Transform this land. This ability costs {1} less to activate for each other Town you control.",
    "//",
    "Balamb Garden, Airborne",
    "Legendary Artifact — Vehicle",
    "5/4",
    "Flying",
    "Whenever Balamb Garden attacks, draw a card.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def balambTRexaur : CardDef :=
  fromOracle [
    "Balamb T-Rexaur",
    "{4}{G}{G}",
    "Creature — Dinosaur",
    "6/6",
    "Trample",
    "When this creature enters, you gain 3 life.",
    "Forestcycling {2} ({2}, Discard this card: Search your library for a Forest card, reveal it, put it into your hand, then shuffle.)"
  ]

def balthierAndFran : CardDef :=
  fromOracle [
    "Balthier and Fran",
    "{1}{R}{G}",
    "Legendary Creature — Human Rabbit",
    "4/3",
    "Reach",
    "Vehicles you control get +1/+1 and have reach and vigilance.",
    "Whenever a Vehicle crewed by Balthier and Fran this turn attacks, if it's the first combat phase of the turn, you may pay {1}{R}{G}. If you do, after this phase, there is an additional combat phase."
  ]

def bardsBow : CardDef :=
  fromOracle [
    "Bard's Bow",
    "{2}{G}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature gets +2/+2, has reach, and is a Bard in addition to its other types.",
    "Perseus's Bow — Equip {6} ({6}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def baronAirshipKingdom : CardDef :=
  fromOracle [
    "Baron, Airship Kingdom",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {U} or {R}."
  ]

def barretWallace : CardDef :=
  fromOracle [
    "Barret Wallace",
    "{3}{R}",
    "Legendary Creature — Human Rebel",
    "4/4",
    "Reach",
    "Whenever Barret Wallace attacks, it deals damage equal to the number of equipped creatures you control to defending player."
  ]

def bartzAndBoko : CardDef :=
  fromOracle [
    "Bartz and Boko",
    "{3}{G}{G}",
    "Legendary Creature — Human Bird",
    "4/3",
    "Affinity for Birds (This spell costs {1} less to cast for each Bird you control.)",
    "When Bartz and Boko enters, each other Bird you control deals damage equal to its power to target creature an opponent controls."
  ]

def battleMenu : CardDef :=
  fromOracle [
    "Battle Menu",
    "{1}{W}",
    "Instant",
    "Choose one —",
    "• Attack — Create a 2/2 white Knight creature token.",
    "• Ability — Target creature gets +0/+4 until end of turn.",
    "• Magic — Destroy target creature with power 4 or greater.",
    "• Item — You gain 4 life."
  ]

def beatrixLoyalGeneral : CardDef :=
  fromOracle [
    "Beatrix, Loyal General",
    "{4}{W}{W}",
    "Legendary Creature — Human Soldier",
    "4/4",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "At the beginning of combat on your turn, you may attach any number of Equipment you control to target creature you control."
  ]

def blackMagesRod : CardDef :=
  fromOracle [
    "Black Mage's Rod",
    "{1}{B}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature gets +1/+0, has \"Whenever you cast a noncreature spell, this creature deals 1 damage to each opponent,\" and is a Wizard in addition to its other types.",
    "Equip {3}"
  ]

def blackWaltzNo3 : CardDef :=
  fromOracle [
    "Black Waltz No. 3",
    "{2}{B}{R}",
    "Legendary Creature — Wizard",
    "2/2",
    "Flying, deathtouch",
    "Whenever you cast a noncreature spell, Black Waltz No. 3 deals 2 damage to each opponent."
  ]

def blazingBomb : CardDef :=
  fromOracle [
    "Blazing Bomb",
    "{R}",
    "Creature — Elemental",
    "1/1",
    "Whenever you cast a noncreature spell, if at least four mana was spent to cast it, put a +1/+1 counter on this creature.",
    "Blow Up — {T}, Sacrifice this creature: It deals damage equal to its power to target creature. Activate only as a sorcery."
  ]

def blitzball : CardDef :=
  fromOracle [
    "Blitzball",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color.",
    "GOOOOAAAALLL! — {T}, Sacrifice this artifact: Draw two cards. Activate only if an opponent was dealt combat damage by a legendary creature this turn."
  ]

def blitzballShot : CardDef :=
  fromOracle [
    "Blitzball Shot",
    "{1}{G}",
    "Instant",
    "Target creature gets +3/+3 and gains trample until end of turn."
  ]

def busterSword : CardDef :=
  fromOracle [
    "Buster Sword",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+2.",
    "Whenever equipped creature deals combat damage to a player, draw a card, then you may cast a spell from your hand with mana value less than or equal to that damage without paying its mana cost.",
    "Equip {2}"
  ]

def cactuar : CardDef :=
  fromOracle [
    "Cactuar",
    "{G}",
    "Creature — Plant",
    "3/3",
    "Trample",
    "At the beginning of your end step, if this creature didn't enter the battlefield this turn, return it to its owner's hand."
  ]

def callTheMountainChocobo : CardDef :=
  fromOracle [
    "Call the Mountain Chocobo",
    "{3}{R}",
    "Sorcery",
    "Search your library for a Mountain card, reveal it, put it into your hand, then shuffle. Create a 2/2 green Bird creature token with \"Whenever a land you control enters, this token gets +1/+0 until end of turn.\"",
    "Flashback {5}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def capitalCity : CardDef :=
  fromOracle [
    "Capital City",
    "Land — Town",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def cargoShip : CardDef :=
  fromOracle [
    "Cargo Ship",
    "{1}{U}",
    "Artifact — Vehicle",
    "2/3",
    "Flying, vigilance",
    "{T}: Add {C}. Spend this mana only to cast an artifact spell or activate an ability of an artifact source.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def cecilDarkKnight : CardDef :=
  fromOracle [
    "Cecil, Dark Knight",
    "{B}",
    "Legendary Creature — Human Knight",
    "2/3",
    "Deathtouch",
    "Darkness — Whenever Cecil deals damage, you lose that much life. Then if your life total is less than or equal to half your starting life total, untap Cecil and transform it.",
    "//",
    "Cecil, Redeemed Paladin",
    "Legendary Creature — Human Knight",
    "4/4",
    "Color indicator: White",
    "Lifelink",
    "Protect — Whenever Cecil attacks, other attacking creatures gain indestructible until end of turn."
  ]

def chocoSeekerOfParadise : CardDef :=
  fromOracle [
    "Choco, Seeker of Paradise",
    "{1}{G}{W}{U}",
    "Legendary Creature — Bird",
    "3/5",
    "Whenever one or more Birds you control attack, look at that many cards from the top of your library. You may put one of them into your hand. Then put any number of land cards from among them onto the battlefield tapped and the rest into your graveyard.",
    "Landfall — Whenever a land you control enters, Choco gets +1/+0 until end of turn."
  ]

def chocoComet : CardDef :=
  fromOracle [
    "Choco-Comet",
    "{X}{R}{R}",
    "Sorcery",
    "Choco-Comet deals X damage to any target.",
    "Create a 2/2 green Bird creature token with \"Whenever a land you control enters, this token gets +1/+0 until end of turn.\""
  ]

def chocoboKick : CardDef :=
  fromOracle [
    "Chocobo Kick",
    "{1}{G}",
    "Sorcery",
    "Kicker—Return a land you control to its owner's hand. (You may return a land you control to its owner's hand in addition to any other costs as you cast this spell.)",
    "Target creature you control deals damage equal to its power to target creature an opponent controls. If this spell was kicked, the creature you control deals twice that much damage instead."
  ]

def chocoboRacetrack : CardDef :=
  fromOracle [
    "Chocobo Racetrack",
    "{3}{G}{G}",
    "Artifact",
    "Landfall — Whenever a land you control enters, create a 2/2 green Bird creature token with \"Whenever a land you control enters, this token gets +1/+0 until end of turn.\""
  ]

def cidTimelessArtificer : CardDef :=
  fromOracle [
    "Cid, Timeless Artificer",
    "{2}{W}{U}",
    "Legendary Creature — Human Artificer",
    "4/4",
    "Artifact creatures and Heroes you control get +1/+1 for each Artificer you control and each Artificer card in your graveyard.",
    "A deck can have any number of cards named Cid, Timeless Artificer.",
    "Cycling {W}{U} ({W}{U}, Discard this card: Draw a card.)"
  ]

def circleOfPower : CardDef :=
  fromOracle [
    "Circle of Power",
    "{3}{B}",
    "Sorcery",
    "You draw two cards and you lose 2 life. Create a 0/1 black Wizard creature token with \"Whenever you cast a noncreature spell, this token deals 1 damage to each opponent.\"",
    "Wizards you control get +1/+0 and gain lifelink until end of turn."
  ]

def clashOfTheEikons : CardDef :=
  fromOracle [
    "Clash of the Eikons",
    "{G}",
    "Sorcery",
    "Choose one or more —",
    "• Target creature you control fights target creature an opponent controls.",
    "• Remove a lore counter from target Saga you control. (Removing lore counters doesn't cause chapter abilities to trigger.)",
    "• Put a lore counter on target Saga you control."
  ]

def clivesHideaway : CardDef :=
  fromOracle [
    "Clive's Hideaway",
    "Land — Town",
    "Hideaway 4 (When this land enters, look at the top four cards of your library, exile one face down, then put the rest on the bottom in a random order.)",
    "{T}: Add {C}.",
    "{2}, {T}: You may play the exiled card without paying its mana cost if you control four or more legendary creatures."
  ]

def cliveIfritsDominant : CardDef :=
  fromOracle [
    "Clive, Ifrit's Dominant",
    "{4}{R}{R}",
    "Legendary Creature — Human Noble Warrior",
    "5/5",
    "When Clive enters, you may discard your hand, then draw cards equal to your devotion to red. (Each {R} in the mana costs of permanents you control counts toward your devotion to red.)",
    "{4}{R}{R}, {T}: Exile Clive, then return it to the battlefield transformed under its owner's control. Activate only as a sorcery.",
    "//",
    "Ifrit, Warden of Inferno",
    "Legendary Enchantment Creature — Saga Demon",
    "9/9",
    "Color indicator: Red",
    "(As this Saga enters and after your draw step, add a lore counter.)",
    "I — Lunge — Ifrit fights up to one other target creature.",
    "II, III — Brimstone — Add {R}{R}{R}{R}. If Ifrit has three or more lore counters on it, exile it, then return it to the battlefield (front face up)."
  ]

def cloudOfDarkness : CardDef :=
  fromOracle [
    "Cloud of Darkness",
    "{2}{B}{G}{G}",
    "Legendary Creature — Avatar",
    "3/3",
    "Flying",
    "Particle Beam — When Cloud of Darkness enters, target creature an opponent controls gets -X/-X until end of turn, where X is the number of permanent cards in your graveyard."
  ]

def cloudMidgarMercenary : CardDef :=
  fromOracle [
    "Cloud, Midgar Mercenary",
    "{W}{W}",
    "Legendary Creature — Human Soldier Mercenary",
    "2/1",
    "When Cloud enters, search your library for an Equipment card, reveal it, put it into your hand, then shuffle.",
    "As long as Cloud is equipped, if a triggered ability of Cloud or an Equipment attached to it triggers, that ability triggers an additional time."
  ]

def cloudPlanetsChampion : CardDef :=
  fromOracle [
    "Cloud, Planet's Champion",
    "{3}{R}{W}",
    "Legendary Creature — Human Soldier Mercenary",
    "4/4",
    "During your turn, as long as Cloud is equipped, it has double strike and indestructible. (This creature deals both first-strike and regular combat damage. Damage and effects that say \"destroy\" don't destroy this creature.)",
    "Equip abilities you activate that target Cloud cost {2} less to activate."
  ]

def cloudboundMoogle : CardDef :=
  fromOracle [
    "Cloudbound Moogle",
    "{3}{W}{W}",
    "Creature — Moogle",
    "2/3",
    "Flying",
    "When this creature enters, put a +1/+1 counter on target creature.",
    "Plainscycling {2} ({2}, Discard this card: Search your library for a Plains card, reveal it, put it into your hand, then shuffle.)"
  ]

def coeurl : CardDef :=
  fromOracle [
    "Coeurl",
    "{1}{W}",
    "Creature — Cat Beast",
    "2/2",
    "{1}{W}, {T}: Tap target nonenchantment creature."
  ]

def coliseumBehemoth : CardDef :=
  fromOracle [
    "Coliseum Behemoth",
    "{5}{G}{G}",
    "Creature — Beast",
    "7/7",
    "Trample",
    "When this creature enters, choose one —",
    "• Destroy target artifact or enchantment.",
    "• Draw a card."
  ]

def combatTutorial : CardDef :=
  fromOracle [
    "Combat Tutorial",
    "{2}{U}",
    "Sorcery",
    "Target player draws two cards. Put a +1/+1 counter on up to one target creature you control."
  ]

def communeWithBeavers : CardDef :=
  fromOracle [
    "Commune with Beavers",
    "{G}",
    "Sorcery",
    "Look at the top three cards of your library. You may reveal an artifact, creature, or land card from among them and put it into your hand. Put the rest on the bottom of your library in any order."
  ]

def coralSword : CardDef :=
  fromOracle [
    "Coral Sword",
    "{R}",
    "Artifact — Equipment",
    "Flash",
    "When this Equipment enters, attach it to target creature you control. That creature gains first strike until end of turn.",
    "Equipped creature gets +1/+0.",
    "Equip {1}"
  ]

def corneredByBlackMages : CardDef :=
  fromOracle [
    "Cornered by Black Mages",
    "{1}{B}{B}",
    "Sorcery",
    "Target opponent sacrifices a creature of their choice.",
    "Create a 0/1 black Wizard creature token with \"Whenever you cast a noncreature spell, this token deals 1 damage to each opponent.\""
  ]

def crossroadsVillage : CardDef :=
  fromOracle [
    "Crossroads Village",
    "Land — Town",
    "This land enters tapped. As it enters, choose a color.",
    "{T}: Add one mana of the chosen color."
  ]

def crystalFragments : CardDef :=
  fromOracle [
    "Crystal Fragments",
    "{W}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "{5}{W}{W}: Exile this Equipment, then return it to the battlefield transformed under its owner's control. Activate only as a sorcery.",
    "Equip {1}",
    "//",
    "Summon: Alexander",
    "Enchantment Creature — Saga Construct",
    "4/3",
    "Color indicator: White",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Prevent all damage that would be dealt to creatures you control this turn.",
    "III — Tap all creatures your opponents control.",
    "Flying"
  ]

def darkConfidant : CardDef :=
  fromOracle [
    "Dark Confidant",
    "{1}{B}",
    "Creature — Human Wizard",
    "2/1",
    "At the beginning of your upkeep, reveal the top card of your library and put that card into your hand. You lose life equal to its mana value."
  ]

def darkKnightsGreatsword : CardDef :=
  fromOracle [
    "Dark Knight's Greatsword",
    "{2}{B}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature gets +3/+0 and is a Knight in addition to its other types.",
    "Chaosbringer — Equip—Pay 3 life. Activate only once each turn."
  ]

def deadlyEmbrace : CardDef :=
  fromOracle [
    "Deadly Embrace",
    "{3}{B}{B}",
    "Sorcery",
    "Destroy target creature an opponent controls. Then draw a card for each creature that died this turn."
  ]

def deliveryMoogle : CardDef :=
  fromOracle [
    "Delivery Moogle",
    "{3}{W}",
    "Creature — Moogle",
    "3/2",
    "Flying",
    "When this creature enters, search your library and/or graveyard for an artifact card with mana value 2 or less, reveal it, and put it into your hand. If you search your library this way, shuffle."
  ]

def demonWall : CardDef :=
  fromOracle [
    "Demon Wall",
    "{1}{B}",
    "Artifact Creature — Demon Wall",
    "3/3",
    "Defender",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "As long as this creature has a counter on it, it can attack as though it didn't have defender.",
    "{5}{B}: Put two +1/+1 counters on this creature."
  ]

def diamondWeapon : CardDef :=
  fromOracle [
    "Diamond Weapon",
    "{7}{G}{G}",
    "Legendary Artifact Creature — Elemental",
    "8/8",
    "This spell costs {1} less to cast for each permanent card in your graveyard.",
    "Reach",
    "Immune — Prevent all combat damage that would be dealt to Diamond Weapon."
  ]

def dionBahamutsDominant : CardDef :=
  fromOracle [
    "Dion, Bahamut's Dominant",
    "{3}{W}",
    "Legendary Creature — Human Noble Knight",
    "3/3",
    "Dragonfire Dive — During your turn, Dion and other Knights you control have flying.",
    "When Dion enters, create a 2/2 white Knight creature token.",
    "{4}{W}{W}, {T}: Exile Dion, then return it to the battlefield transformed under its owner's control. Activate only as a sorcery.",
    "//",
    "Bahamut, Warden of Light",
    "Legendary Enchantment Creature — Saga Dragon",
    "5/5",
    "Color indicator: White",
    "(As this Saga enters and after your draw step, add a lore counter.)",
    "I, II — Wings of Light — Put a +1/+1 counter on each other creature you control. Those creatures gain flying until end of turn.",
    "III — Gigaflare — Destroy target permanent. Exile Bahamut, then return it to the battlefield (front face up).",
    "Flying"
  ]

def dragoonsLance : CardDef :=
  fromOracle [
    "Dragoon's Lance",
    "{1}{W}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature gets +1/+0 and is a Knight in addition to its other types.",
    "During your turn, equipped creature has flying.",
    "Gae Bolg — Equip {4}"
  ]

def dragoonsWyvern : CardDef :=
  fromOracle [
    "Dragoon's Wyvern",
    "{2}{U}",
    "Creature — Drake",
    "2/1",
    "Flying",
    "When this creature enters, create a 1/1 colorless Hero creature token."
  ]

def dreamsOfLaguna : CardDef :=
  fromOracle [
    "Dreams of Laguna",
    "{1}{U}",
    "Instant",
    "Surveil 1, then draw a card. (To surveil 1, look at the top card of your library. You may put it into your graveyard.)",
    "Flashback {3}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def dwarvenCastleGuard : CardDef :=
  fromOracle [
    "Dwarven Castle Guard",
    "{1}{W}",
    "Creature — Dwarf Soldier",
    "2/1",
    "When this creature dies, create a 1/1 colorless Hero creature token."
  ]

def edenSeatOfTheSanctum : CardDef :=
  fromOracle [
    "Eden, Seat of the Sanctum",
    "Land — Town",
    "{T}: Add {C}.",
    "{5}, {T}: Mill two cards. Then you may sacrifice this land. When you do, return another target permanent card from your graveyard to your hand."
  ]

def edgarKingOfFigaro : CardDef :=
  fromOracle [
    "Edgar, King of Figaro",
    "{4}{U}{U}",
    "Legendary Creature — Human Artificer Noble",
    "4/5",
    "When Edgar enters, draw a card for each artifact you control.",
    "Two-Headed Coin — The first time you flip one or more coins each turn, those coins come up heads and you win those flips."
  ]

def eject : CardDef :=
  fromOracle [
    "Eject",
    "{3}{U}",
    "Instant",
    "This spell can't be countered.",
    "Return target nonland permanent to its owner's hand.",
    "Draw a card."
  ]

def elixir : CardDef :=
  fromOracle [
    "Elixir",
    "{1}",
    "Artifact",
    "This artifact enters tapped.",
    "{5}, {T}, Exile this artifact: Shuffle all nonland cards from your graveyard into your library. You gain life equal to the number of cards shuffled into your library this way."
  ]

def emetSelchUnsundered : CardDef :=
  fromOracle [
    "Emet-Selch, Unsundered",
    "{1}{U}{B}",
    "Legendary Creature — Elder Wizard",
    "2/4",
    "Vigilance",
    "Whenever Emet-Selch enters or attacks, draw a card, then discard a card.",
    "At the beginning of your upkeep, if there are fourteen or more cards in your graveyard, you may transform Emet-Selch.",
    "//",
    "Hades, Sorcerer of Eld",
    "Legendary Creature — Avatar",
    "6/6",
    "Color indicator: Blue, Black",
    "Vigilance",
    "Echo of the Lost — During your turn, you may play cards from your graveyard.",
    "If a card or token would be put into your graveyard from anywhere, exile it instead."
  ]

def esperOrigins : CardDef :=
  fromOracle [
    "Esper Origins",
    "{1}{G}",
    "Sorcery",
    "Surveil 2. You gain 2 life. If this spell was cast from a graveyard, exile it, then put it onto the battlefield transformed under its owner's control with a finality counter on it. (If a creature with a finality counter on it would die, exile it instead.)",
    "Flashback {3}{G} (You may cast this card from your graveyard for its flashback cost. Then exile it.)",
    "//",
    "Summon: Esper Maduin",
    "Enchantment Creature — Saga Elemental",
    "4/4",
    "Color indicator: Green",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Reveal the top card of your library. If it's a permanent card, put it into your hand.",
    "II — Add {G}{G}.",
    "III — Other creatures you control get +2/+2 and gain trample until end of turn."
  ]

def ether : CardDef :=
  fromOracle [
    "Ether",
    "{3}{U}",
    "Artifact",
    "{T}, Exile this artifact: Add {U}. When you next cast an instant or sorcery spell this turn, copy that spell. You may choose new targets for the copy."
  ]

def evilReawakened : CardDef :=
  fromOracle [
    "Evil Reawakened",
    "{4}{B}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield with two additional +1/+1 counters on it."
  ]

def excaliburII : CardDef :=
  fromOracle [
    "Excalibur II",
    "{1}",
    "Legendary Artifact — Equipment",
    "Whenever you gain life, put a charge counter on Excalibur II.",
    "Equipped creature gets +1/+1 for each charge counter on Excalibur II.",
    "Equip {3}"
  ]

def exdeathVoidWarlock : CardDef :=
  fromOracle [
    "Exdeath, Void Warlock",
    "{1}{B}{G}",
    "Legendary Creature — Spirit Warlock",
    "3/3",
    "When Exdeath enters, you gain 3 life.",
    "At the beginning of your end step, if there are six or more permanent cards in your graveyard, transform Exdeath.",
    "//",
    "Neo Exdeath, Dimension's End",
    "Legendary Creature — Spirit Avatar",
    "*/3",
    "Color indicator: Black, Green",
    "Trample",
    "Neo Exdeath's power is equal to the number of permanent cards in your graveyard."
  ]

def fangFearlessLCie : CardDef :=
  fromOracle [
    "Fang, Fearless l'Cie",
    "{2}{B}",
    "Legendary Creature — Human Warrior",
    "2/3",
    "Whenever one or more cards leave your graveyard, you draw a card and you lose 1 life. This ability triggers only once each turn.",
    "(Melds with Vanille, Cheerful l'Cie.)"
  ]

def fateOfTheSunCryst : CardDef :=
  fromOracle [
    "Fate of the Sun-Cryst",
    "{4}{W}",
    "Instant",
    "This spell costs {2} less to cast if it targets a tapped creature.",
    "Destroy target nonland permanent."
  ]

def fightOn : CardDef :=
  fromOracle [
    "Fight On!",
    "{2}{B}",
    "Instant",
    "Return up to two target creature cards from your graveyard to your hand."
  ]

def fireMagic : CardDef :=
  fromOracle [
    "Fire Magic",
    "{R}",
    "Instant",
    "Tiered (Choose one additional cost.)",
    "• Fire — {0} — Fire Magic deals 1 damage to each creature.",
    "• Fira — {2} — Fire Magic deals 2 damage to each creature.",
    "• Firaga — {5} — Fire Magic deals 3 damage to each creature."
  ]

def firionWildRoseWarrior : CardDef :=
  fromOracle [
    "Firion, Wild Rose Warrior",
    "{2}{R}",
    "Legendary Creature — Human Rebel Warrior",
    "3/3",
    "Equipped creatures you control have haste.",
    "Whenever a nontoken Equipment you control enters, create a token that's a copy of it, except it has \"This Equipment's equip abilities cost {2} less to activate.\" Sacrifice that token at the beginning of the next upkeep."
  ]

def freyaCrescent : CardDef :=
  fromOracle [
    "Freya Crescent",
    "{R}",
    "Legendary Creature — Rat Knight",
    "1/1",
    "Jump — During your turn, Freya Crescent has flying.",
    "{T}: Add {R}. Spend this mana only to cast an Equipment spell or activate an equip ability."
  ]

def fromFatherToSon : CardDef :=
  fromOracle [
    "From Father to Son",
    "{1}{W}",
    "Sorcery",
    "Search your library for a Vehicle card, reveal it, and put it into your hand. If this spell was cast from a graveyard, put that card onto the battlefield instead. Then shuffle.",
    "Flashback {4}{W}{W}{W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def grahaTia : CardDef :=
  fromOracle [
    "G'raha Tia",
    "{4}{W}",
    "Legendary Creature — Cat Archer",
    "3/5",
    "Reach",
    "The Allagan Eye — Whenever one or more other creatures and/or artifacts you control die, draw a card. This ability triggers only once each turn."
  ]

def gaelicat : CardDef :=
  fromOracle [
    "Gaelicat",
    "{2}{W}",
    "Creature — Cat",
    "1/3",
    "Flying, vigilance",
    "As long as you control two or more artifacts, this creature gets +2/+0."
  ]

def gaiusVanBaelsar : CardDef :=
  fromOracle [
    "Gaius van Baelsar",
    "{2}{B}{B}",
    "Legendary Creature — Human Soldier",
    "3/2",
    "When Gaius van Baelsar enters, choose one —",
    "• Each player sacrifices a creature token of their choice.",
    "• Each player sacrifices a nontoken creature of their choice.",
    "• Each player sacrifices an enchantment of their choice."
  ]

def galufsFinalAct : CardDef :=
  fromOracle [
    "Galuf's Final Act",
    "{1}{G}",
    "Instant",
    "Until end of turn, target creature gets +1/+0 and gains \"When this creature dies, put a number of +1/+1 counters equal to its power on up to one target creature.\""
  ]

def garlandKnightOfCornelia : CardDef :=
  fromOracle [
    "Garland, Knight of Cornelia",
    "{B}{R}",
    "Legendary Creature — Human Knight",
    "3/2",
    "Whenever you cast a noncreature spell, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)",
    "{3}{B}{B}{R}{R}: Return this card from your graveyard to the battlefield transformed. Activate only as a sorcery.",
    "//",
    "Chaos, the Endless",
    "Legendary Creature — Demon",
    "5/5",
    "Color indicator: Black, Red",
    "Flying",
    "When Chaos dies, put it on the bottom of its owner's library."
  ]

def garnetPrincessOfAlexandria : CardDef :=
  fromOracle [
    "Garnet, Princess of Alexandria",
    "{G}{W}",
    "Legendary Creature — Human Noble Cleric",
    "2/2",
    "Lifelink",
    "Whenever Garnet attacks, you may remove a lore counter from each of any number of Sagas you control. Put a +1/+1 counter on Garnet for each lore counter removed this way."
  ]

def genjiGlove : CardDef :=
  fromOracle [
    "Genji Glove",
    "{5}",
    "Artifact — Equipment",
    "Equipped creature has double strike.",
    "Whenever equipped creature attacks, if it's the first combat phase of the turn, untap it. After this phase, there is an additional combat phase.",
    "Equip {3}"
  ]

def gigantoad : CardDef :=
  fromOracle [
    "Gigantoad",
    "{3}{G}",
    "Creature — Frog",
    "4/4",
    "As long as you control seven or more lands, this creature gets +2/+2."
  ]

def gilgameshMasterAtArms : CardDef :=
  fromOracle [
    "Gilgamesh, Master-at-Arms",
    "{4}{R}{R}",
    "Legendary Creature — Human Samurai",
    "6/6",
    "Whenever Gilgamesh enters or attacks, look at the top six cards of your library. You may put any number of Equipment cards from among them onto the battlefield. Put the rest on the bottom of your library in a random order. When you put one or more Equipment onto the battlefield this way, you may attach one of them to a Samurai you control."
  ]

def giottKingOfTheDwarves : CardDef :=
  fromOracle [
    "Giott, King of the Dwarves",
    "{R}{W}",
    "Legendary Creature — Dwarf Noble",
    "1/1",
    "Double strike",
    "Whenever Giott or another Dwarf you control enters and whenever an Equipment you control enters, you may discard a card. If you do, draw a card."
  ]

def gladiolusAmicitia : CardDef :=
  fromOracle [
    "Gladiolus Amicitia",
    "{4}{R}{G}",
    "Legendary Creature — Human Warrior",
    "6/6",
    "When Gladiolus Amicitia enters, search your library for a land card, put it onto the battlefield tapped, then shuffle.",
    "Landfall — Whenever a land you control enters, another target creature you control gets +2/+2 and gains trample until end of turn."
  ]

def gogoMasterOfMimicry : CardDef :=
  fromOracle [
    "Gogo, Master of Mimicry",
    "{2}{U}",
    "Legendary Creature — Wizard",
    "2/4",
    "{X}{X}, {T}: Copy target activated or triggered ability you control X times. You may choose new targets for the copies. This ability can't be copied and X can't be 0. (Mana abilities can't be targeted.)"
  ]

def gohnTownOfRuin : CardDef :=
  fromOracle [
    "Gohn, Town of Ruin",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {B} or {G}."
  ]

def golbezCrystalCollector : CardDef :=
  fromOracle [
    "Golbez, Crystal Collector",
    "{U}{B}",
    "Legendary Creature — Human Wizard",
    "1/4",
    "Whenever an artifact you control enters, surveil 1.",
    "At the beginning of your end step, if you control four or more artifacts, return target creature card from your graveyard to your hand. Then if you control eight or more artifacts, each opponent loses life equal to that card's power."
  ]

def gongagaReactorTown : CardDef :=
  fromOracle [
    "Gongaga, Reactor Town",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {R} or {G}."
  ]

def goobbueGardener : CardDef :=
  fromOracle [
    "Goobbue Gardener",
    "{1}{G}",
    "Creature — Plant Beast",
    "1/3",
    "{T}: Add {G}."
  ]

def granPulseOchu : CardDef :=
  fromOracle [
    "Gran Pulse Ochu",
    "{G}",
    "Creature — Plant Beast",
    "1/1",
    "Deathtouch",
    "{8}: Until end of turn, this creature gets +1/+1 for each permanent card in your graveyard."
  ]

def guadosalamFarplaneGateway : CardDef :=
  fromOracle [
    "Guadosalam, Farplane Gateway",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {G} or {U}."
  ]

def gysahlGreens : CardDef :=
  fromOracle [
    "Gysahl Greens",
    "{1}{G}",
    "Sorcery",
    "Create a 2/2 green Bird creature token with \"Whenever a land you control enters, this token gets +1/+0 until end of turn.\"",
    "Flashback {6}{G} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def hasteMagic : CardDef :=
  fromOracle [
    "Haste Magic",
    "{1}{R}",
    "Instant",
    "Target creature gets +3/+1 and gains haste until end of turn. Exile the top card of your library. You may play it until your next end step."
  ]

def hecteyes : CardDef :=
  fromOracle [
    "Hecteyes",
    "{1}{B}",
    "Creature — Ooze Horror",
    "1/1",
    "When this creature enters, each opponent discards a card."
  ]

def hillGigas : CardDef :=
  fromOracle [
    "Hill Gigas",
    "{4}{R}{R}",
    "Creature — Giant",
    "5/4",
    "Trample, haste",
    "Mountaincycling {2} ({2}, Discard this card: Search your library for a Mountain card, reveal it, put it into your hand, then shuffle.)"
  ]

def hopeEstheim : CardDef :=
  fromOracle [
    "Hope Estheim",
    "{W}{U}",
    "Legendary Creature — Human Wizard",
    "2/2",
    "Lifelink",
    "At the beginning of your end step, each opponent mills X cards, where X is the amount of life you gained this turn."
  ]

def iceFlan : CardDef :=
  fromOracle [
    "Ice Flan",
    "{4}{U}{U}",
    "Creature — Elemental Ooze",
    "5/4",
    "When this creature enters, tap target artifact or creature an opponent controls. Put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Islandcycling {2} ({2}, Discard this card: Search your library for an Island card, reveal it, put it into your hand, then shuffle.)"
  ]

def iceMagic : CardDef :=
  fromOracle [
    "Ice Magic",
    "{1}{U}",
    "Instant",
    "Tiered (Choose one additional cost.)",
    "• Blizzard — {0} — Return target creature to its owner's hand.",
    "• Blizzara — {2} — Target creature's owner puts it on their choice of the top or bottom of their library.",
    "• Blizzaga — {5}{U} — Target creature's owner shuffles it into their library."
  ]

def ignisScientia : CardDef :=
  fromOracle [
    "Ignis Scientia",
    "{1}{G}{U}",
    "Legendary Creature — Human Advisor",
    "2/2",
    "When Ignis Scientia enters, look at the top six cards of your library. You may put a land card from among them onto the battlefield tapped. Put the rest on the bottom of your library in a random order.",
    "I've Come Up with a New Recipe! — {1}{G}{U}, {T}: Exile target card from a graveyard. If a creature card was exiled this way, create a Food token."
  ]

def ilMhegPixie : CardDef :=
  fromOracle [
    "Il Mheg Pixie",
    "{1}{U}",
    "Creature — Faerie",
    "2/1",
    "Flying",
    "Whenever this creature attacks, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def insomniaCrownCity : CardDef :=
  fromOracle [
    "Insomnia, Crown City",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {W} or {B}."
  ]

def instantRamen : CardDef :=
  fromOracle [
    "Instant Ramen",
    "{2}",
    "Artifact — Food",
    "Flash",
    "When this artifact enters, draw a card.",
    "{2}, {T}, Sacrifice this artifact: You gain 3 life."
  ]

def ironGiant : CardDef :=
  fromOracle [
    "Iron Giant",
    "{7}",
    "Artifact Creature — Demon",
    "6/6",
    "Reach, vigilance, trample"
  ]

def ishgardTheHolySee : CardDef :=
  fromOracle [
    "Ishgard, the Holy See",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {W}.",
    "//ADV//",
    "Faith & Grief",
    "{3}{W}{W}",
    "Sorcery — Adventure",
    "Return up to two target artifact and/or enchantment cards from your graveyard to your hand. (Then exile this card. You may play the land later from exile.)"
  ]

def itemShopkeep : CardDef :=
  fromOracle [
    "Item Shopkeep",
    "{1}{R}",
    "Creature — Human Citizen",
    "2/2",
    "Whenever you attack, target attacking equipped creature gains menace until end of turn. (It can't be blocked except by two or more creatures.)"
  ]

def jechtReluctantGuardian : CardDef :=
  fromOracle [
    "Jecht, Reluctant Guardian",
    "{3}{B}",
    "Legendary Creature — Human Warrior",
    "4/3",
    "Menace",
    "Whenever Jecht deals combat damage to a player, you may exile it, then return it to the battlefield transformed under its owner's control.",
    "//",
    "Braska's Final Aeon",
    "Legendary Enchantment Creature — Saga Nightmare",
    "7/7",
    "Color indicator: Black",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Jecht Beam — Each opponent discards a card and you draw a card.",
    "III — Ultimate Jecht Shot — Each opponent sacrifices two creatures of their choice.",
    "Menace"
  ]

def jenovaAncientCalamity : CardDef :=
  fromOracle [
    "Jenova, Ancient Calamity",
    "{2}{B}{G}",
    "Legendary Creature — Alien",
    "1/5",
    "At the beginning of combat on your turn, put a number of +1/+1 counters equal to Jenova's power on up to one other target creature. That creature becomes a Mutant in addition to its other types.",
    "Whenever a Mutant you control dies during your turn, you draw cards equal to its power."
  ]

def jidoorAristocraticCapital : CardDef :=
  fromOracle [
    "Jidoor, Aristocratic Capital",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {U}.",
    "//ADV//",
    "Overture",
    "{4}{U}{U}",
    "Sorcery — Adventure",
    "Target opponent mills half their library, rounded down. (Then exile this card. You may play the land later from exile.)"
  ]

def jillShivasDominant : CardDef :=
  fromOracle [
    "Jill, Shiva's Dominant",
    "{2}{U}",
    "Legendary Creature — Human Noble Warrior",
    "2/2",
    "When Jill enters, return up to one other target nonland permanent to its owner's hand.",
    "{3}{U}{U}, {T}: Exile Jill, then return it to the battlefield transformed under its owner's control. Activate only as a sorcery.",
    "//",
    "Shiva, Warden of Ice",
    "Legendary Enchantment Creature — Saga Elemental",
    "4/5",
    "Color indicator: Blue",
    "(As this Saga enters and after your draw step, add a lore counter.)",
    "I, II — Mesmerize — Target creature can't be blocked this turn.",
    "III — Cold Snap — Tap all lands your opponents control. Exile Shiva, then return it to the battlefield (front face up)."
  ]

def joshuaPhoenixsDominant : CardDef :=
  fromOracle [
    "Joshua, Phoenix's Dominant",
    "{1}{R}{W}",
    "Legendary Creature — Human Noble Wizard",
    "3/4",
    "When Joshua enters, discard up to two cards, then draw that many cards.",
    "{3}{R}{W}, {T}: Exile Joshua, then return it to the battlefield transformed under its owner's control. Activate only as a sorcery.",
    "//",
    "Phoenix, Warden of Fire",
    "Legendary Enchantment Creature — Saga Phoenix",
    "4/4",
    "Color indicator: White, Red",
    "(As this Saga enters and after your draw step, add a lore counter.)",
    "I, II — Rising Flames — Phoenix deals 2 damage to each opponent.",
    "III — Flames of Rebirth — Return any number of target creature cards with total mana value 6 or less from your graveyard to the battlefield. Exile Phoenix, then return it to the battlefield (front face up).",
    "Flying, lifelink"
  ]

def judgeMagisterGabranth : CardDef :=
  fromOracle [
    "Judge Magister Gabranth",
    "{W}{B}",
    "Legendary Creature — Human Advisor Knight",
    "2/2",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever another creature or artifact you control dies, put a +1/+1 counter on Judge Magister Gabranth."
  ]

def judgmentBolt : CardDef :=
  fromOracle [
    "Judgment Bolt",
    "{3}{R}",
    "Instant",
    "Judgment Bolt deals 5 damage to target creature and X damage to that creature's controller, where X is the number of Equipment you control."
  ]

def jumboCactuar : CardDef :=
  fromOracle [
    "Jumbo Cactuar",
    "{5}{G}{G}",
    "Creature — Plant",
    "1/7",
    "10,000 Needles — Whenever this creature attacks, it gets +9999/+0 until end of turn."
  ]

def kainTraitorousDragoon : CardDef :=
  fromOracle [
    "Kain, Traitorous Dragoon",
    "{2}{B}",
    "Legendary Creature — Human Knight",
    "2/4",
    "Jump — During your turn, Kain has flying.",
    "Whenever Kain deals combat damage to a player, that player gains control of Kain. If they do, you draw that many cards, create that many tapped Treasure tokens, then lose that much life."
  ]

def kefkaCourtMage : CardDef :=
  fromOracle [
    "Kefka, Court Mage",
    "{2}{U}{B}{R}",
    "Legendary Creature — Human Wizard",
    "4/5",
    "Whenever Kefka enters or attacks, each player discards a card. Then you draw a card for each card type among cards discarded this way.",
    "{8}: Each opponent sacrifices a permanent of their choice. Transform Kefka. Activate only as a sorcery.",
    "//",
    "Kefka, Ruler of Ruin",
    "Legendary Creature — Avatar Wizard",
    "5/7",
    "Color indicator: Blue, Black, Red",
    "Flying",
    "Whenever an opponent loses life during your turn, you draw that many cards."
  ]

def kujaGenomeSorcerer : CardDef :=
  fromOracle [
    "Kuja, Genome Sorcerer",
    "{2}{B}{R}",
    "Legendary Creature — Human Mutant Wizard",
    "3/4",
    "At the beginning of your end step, create a tapped 0/1 black Wizard creature token with \"Whenever you cast a noncreature spell, this token deals 1 damage to each opponent.\" Then if you control four or more Wizards, transform Kuja.",
    "//",
    "Trance Kuja, Fate Defied",
    "Legendary Creature — Avatar Wizard",
    "4/6",
    "Color indicator: Black, Red",
    "Flare Star — If a Wizard you control would deal damage to a permanent or player, it deals double that damage instead."
  ]

def laughingMad : CardDef :=
  fromOracle [
    "Laughing Mad",
    "{2}{R}",
    "Instant",
    "As an additional cost to cast this spell, discard a card.",
    "Draw two cards.",
    "Flashback {3}{R} (You may cast this card from your graveyard for its flashback cost and any additional costs. Then exile it.)"
  ]

def lightOfJudgment : CardDef :=
  fromOracle [
    "Light of Judgment",
    "{4}{R}",
    "Instant",
    "Light of Judgment deals 6 damage to target creature. Destroy up to one Equipment attached to that creature."
  ]

def lightningArmyOfOne : CardDef :=
  fromOracle [
    "Lightning, Army of One",
    "{1}{R}{W}",
    "Legendary Creature — Human Soldier",
    "3/2",
    "First strike, trample, lifelink",
    "Stagger — Whenever Lightning deals combat damage to a player, until your next turn, if a source would deal damage to that player or a permanent that player controls, it deals double that damage instead."
  ]

def lightningSecuritySergeant : CardDef :=
  fromOracle [
    "Lightning, Security Sergeant",
    "{2}{R}",
    "Legendary Creature — Human Soldier",
    "2/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever Lightning deals combat damage to a player, exile the top card of your library. You may play that card for as long as you control Lightning."
  ]

def lindblumIndustrialRegency : CardDef :=
  fromOracle [
    "Lindblum, Industrial Regency",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {R}.",
    "//ADV//",
    "Mage Siege",
    "{2}{R}",
    "Instant — Adventure",
    "Create a 0/1 black Wizard creature token with \"Whenever you cast a noncreature spell, this token deals 1 damage to each opponent.\""
  ]

def lionHeart : CardDef :=
  fromOracle [
    "Lion Heart",
    "{4}",
    "Artifact — Equipment",
    "When this Equipment enters, it deals 2 damage to any target.",
    "Equipped creature gets +2/+1.",
    "Equip {2}"
  ]

def lockeCole : CardDef :=
  fromOracle [
    "Locke Cole",
    "{1}{U}{B}",
    "Legendary Creature — Human Rogue",
    "2/3",
    "Deathtouch, lifelink",
    "Whenever Locke Cole deals combat damage to a player, draw a card, then discard a card."
  ]

def loporritScout : CardDef :=
  fromOracle [
    "Loporrit Scout",
    "{2}{G}",
    "Creature — Rabbit Scout",
    "3/2",
    "Whenever another creature you control enters, this creature gets +1/+1 until end of turn."
  ]

def louisoixsSacrifice : CardDef :=
  fromOracle [
    "Louisoix's Sacrifice",
    "{U}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice a legendary creature or pay {2}.",
    "Counter target activated ability, triggered ability, or noncreature spell."
  ]

def lunaticPandora : CardDef :=
  fromOracle [
    "Lunatic Pandora",
    "{1}",
    "Legendary Artifact",
    "{2}, {T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)",
    "{6}, {T}, Sacrifice Lunatic Pandora: Destroy target nonland permanent."
  ]

def machinistsArsenal : CardDef :=
  fromOracle [
    "Machinist's Arsenal",
    "{4}{W}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature gets +2/+2 for each artifact you control and is an Artificer in addition to its other types.",
    "Machina — Equip {4} ({4}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def magicDamper : CardDef :=
  fromOracle [
    "Magic Damper",
    "{U}",
    "Instant",
    "Target creature you control gets +1/+1 and gains hexproof until end of turn. Untap it."
  ]

def magicPot : CardDef :=
  fromOracle [
    "Magic Pot",
    "{3}",
    "Artifact Creature — Goblin Construct",
    "1/4",
    "When this creature dies, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "{2}, {T}: Exile target card from a graveyard."
  ]

def magitekArmor : CardDef :=
  fromOracle [
    "Magitek Armor",
    "{3}{W}",
    "Artifact — Vehicle",
    "4/4",
    "When this Vehicle enters, create a 1/1 colorless Hero creature token.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def magitekInfantry : CardDef :=
  fromOracle [
    "Magitek Infantry",
    "{W}",
    "Artifact Creature — Robot Soldier",
    "1/1",
    "This creature gets +1/+0 as long as you control another artifact.",
    "{2}{W}: Search your library for a card named Magitek Infantry, put it onto the battlefield tapped, then shuffle."
  ]

def magitekScythe : CardDef :=
  fromOracle [
    "Magitek Scythe",
    "{4}",
    "Artifact — Equipment",
    "A Test of Your Reflexes! — When this Equipment enters, you may attach it to target creature you control. If you do, that creature gains first strike until end of turn and must be blocked this turn if able.",
    "Equipped creature gets +2/+1.",
    "Equip {2}"
  ]

def malboro : CardDef :=
  fromOracle [
    "Malboro",
    "{4}{B}{B}",
    "Creature — Plant Horror",
    "4/4",
    "Bad Breath — When this creature enters, each opponent discards a card, loses 2 life, and exiles the top three cards of their library.",
    "Swampcycling {2} ({2}, Discard this card: Search your library for a Swamp card, reveal it, put it into your hand, then shuffle.)"
  ]

def matoyaArchonElder : CardDef :=
  fromOracle [
    "Matoya, Archon Elder",
    "{2}{U}",
    "Legendary Creature — Human Warlock",
    "1/4",
    "Whenever you scry or surveil, draw a card. (Draw after you scry or surveil.)"
  ]

def memoriesReturning : CardDef :=
  fromOracle [
    "Memories Returning",
    "{2}{U}{U}",
    "Sorcery",
    "Reveal the top five cards of your library. Put one of them into your hand. Then choose an opponent. They put one on the bottom of your library. Then you put one into your hand. Then they put one on the bottom of your library. Put the other into your hand.",
    "Flashback {7}{U}{U}"
  ]

def midgarCityOfMako : CardDef :=
  fromOracle [
    "Midgar, City of Mako",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {B}.",
    "//ADV//",
    "Reactor Raid",
    "{2}{B}",
    "Sorcery — Adventure",
    "You may sacrifice an artifact or creature. If you do, draw two cards. (Then exile this card. You may play the land later from exile.)"
  ]

def minwuWhiteMage : CardDef :=
  fromOracle [
    "Minwu, White Mage",
    "{3}{W}{W}",
    "Legendary Creature — Human Cleric",
    "3/3",
    "Vigilance, lifelink",
    "Whenever you gain life, put a +1/+1 counter on each Cleric you control."
  ]

def monksFist : CardDef :=
  fromOracle [
    "Monk's Fist",
    "{2}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature gets +1/+0 and is a Monk in addition to its other types.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def mooglesValor : CardDef :=
  fromOracle [
    "Moogles' Valor",
    "{3}{W}{W}",
    "Instant",
    "For each creature you control, create a 1/2 white Moogle creature token with lifelink. Then creatures you control gain indestructible until end of turn."
  ]

def mysidianElder : CardDef :=
  fromOracle [
    "Mysidian Elder",
    "{2}{R}",
    "Creature — Human Wizard",
    "1/3",
    "When this creature enters, create a 0/1 black Wizard creature token with \"Whenever you cast a noncreature spell, this token deals 1 damage to each opponent.\""
  ]

def namazuTrader : CardDef :=
  fromOracle [
    "Namazu Trader",
    "{3}{B}",
    "Creature — Fish Citizen",
    "3/4",
    "When this creature enters, you lose 1 life and create a Treasure token.",
    "Whenever this creature attacks, you may sacrifice another creature or artifact. If you do, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def nibelheimAflame : CardDef :=
  fromOracle [
    "Nibelheim Aflame",
    "{2}{R}{R}",
    "Sorcery",
    "Choose target creature you control. It deals damage equal to its power to each other creature. If this spell was cast from a graveyard, discard your hand and draw four cards.",
    "Flashback {5}{R}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def ninjasBlades : CardDef :=
  fromOracle [
    "Ninja's Blades",
    "{2}{B}",
    "Artifact — Equipment",
    "Job select",
    "Equipped creature gets +1/+1, is a Ninja in addition to its other types, and has \"Whenever this creature deals combat damage to a player, draw a card, then discard a card. That player loses life equal to the discarded card's mana value.\"",
    "Mutsunokami — Equip {2}"
  ]

def noctisPrinceOfLucis : CardDef :=
  fromOracle [
    "Noctis, Prince of Lucis",
    "{1}{W}{U}{B}",
    "Legendary Creature — Human Noble",
    "4/3",
    "Lifelink",
    "You may cast artifact spells from your graveyard by paying 3 life in addition to paying their other costs. If you cast a spell this way, that artifact enters with a finality counter on it."
  ]

def omegaHeartlessEvolution : CardDef :=
  fromOracle [
    "Omega, Heartless Evolution",
    "{5}{G}{U}",
    "Legendary Artifact Creature — Robot",
    "8/8",
    "Wave Cannon — When Omega enters, for each opponent, tap up to one target nonland permanent that opponent controls. Put X stun counters on each of those permanents and you gain X life, where X is the number of nonbasic lands you control. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def operaLoveSong : CardDef :=
  fromOracle [
    "Opera Love Song",
    "{1}{R}",
    "Instant",
    "Choose one —",
    "• Exile the top two cards of your library. You may play those cards until your next end step.",
    "• One or two target creatures each get +2/+0 until end of turn."
  ]

def overkill : CardDef :=
  fromOracle [
    "Overkill",
    "{2}{B}",
    "Instant",
    "Target creature gets -0/-9999 until end of turn."
  ]

def paladinsArms : CardDef :=
  fromOracle [
    "Paladin's Arms",
    "{2}{W}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature gets +2/+1, has ward {1}, and is a Knight in addition to its other types.",
    "Lightbringer and Hero's Shield — Equip {4} ({4}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def phantomTrain : CardDef :=
  fromOracle [
    "Phantom Train",
    "{3}{B}",
    "Artifact — Vehicle",
    "4/4",
    "Trample",
    "Sacrifice another artifact or creature: Put a +1/+1 counter on this Vehicle. It becomes a Spirit artifact creature in addition to its other types until end of turn."
  ]

def phoenixDown : CardDef :=
  fromOracle [
    "Phoenix Down",
    "{W}",
    "Artifact",
    "{1}{W}, {T}, Exile this artifact: Choose one —",
    "• Return target creature card with mana value 4 or less from your graveyard to the battlefield tapped.",
    "• Exile target Skeleton, Spirit, or Zombie."
  ]

def poisonTheWaters : CardDef :=
  fromOracle [
    "Poison the Waters",
    "{1}{B}",
    "Sorcery",
    "Choose one —",
    "• All creatures get -1/-1 until end of turn.",
    "• Target player reveals their hand. You choose an artifact or creature card from it. That player discards that card."
  ]

def prishesWanderings : CardDef :=
  fromOracle [
    "Prishe's Wanderings",
    "{2}{G}",
    "Instant",
    "Search your library for a basic land card or Town card, put it onto the battlefield tapped, then shuffle. When you search your library this way, put a +1/+1 counter on target creature you control."
  ]

def promptoArgentum : CardDef :=
  fromOracle [
    "Prompto Argentum",
    "{1}{R}",
    "Legendary Creature — Human Scout",
    "2/2",
    "Haste",
    "Selfie Shot — Whenever you cast a noncreature spell, if at least four mana was spent to cast it, create a Treasure token."
  ]

def pupuUFO : CardDef :=
  fromOracle [
    "PuPu UFO",
    "{2}",
    "Artifact Creature — Construct Alien",
    "0/4",
    "Flying",
    "{T}: You may put a land card from your hand onto the battlefield.",
    "{3}: Until end of turn, this creature's base power becomes equal to the number of Towns you control."
  ]

def qiqirnMerchant : CardDef :=
  fromOracle [
    "Qiqirn Merchant",
    "{2}{U}",
    "Creature — Beast Citizen",
    "1/4",
    "{1}, {T}: Draw a card, then discard a card.",
    "{7}, {T}, Sacrifice this creature: Draw three cards. This ability costs {1} less to activate for each Town you control."
  ]

def queenBrahne : CardDef :=
  fromOracle [
    "Queen Brahne",
    "{2}{R}",
    "Legendary Creature — Human Noble",
    "2/1",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Whenever Queen Brahne attacks, create a 0/1 black Wizard creature token with \"Whenever you cast a noncreature spell, this token deals 1 damage to each opponent.\""
  ]

def quinaQuGourmet : CardDef :=
  fromOracle [
    "Quina, Qu Gourmet",
    "{2}{G}",
    "Legendary Creature — Qu",
    "2/3",
    "If one or more tokens would be created under your control, those tokens plus a 1/1 green Frog creature token are created instead.",
    "{2}, Sacrifice a Frog: Put a +1/+1 counter on Quina."
  ]

def quistisTrepe : CardDef :=
  fromOracle [
    "Quistis Trepe",
    "{2}{U}",
    "Legendary Creature — Human Wizard",
    "2/2",
    "Blue Magic — When Quistis Trepe enters, you may cast target instant or sorcery card from a graveyard, and mana of any type can be spent to cast that spell. If that spell would be put into a graveyard, exile it instead."
  ]

def qutrubForayer : CardDef :=
  fromOracle [
    "Qutrub Forayer",
    "{2}{B}",
    "Creature — Zombie Horror",
    "3/2",
    "When this creature enters, choose one —",
    "• Destroy target creature that was dealt damage this turn.",
    "• Exile up to two target cards from a single graveyard."
  ]

def rabanastreRoyalCity : CardDef :=
  fromOracle [
    "Rabanastre, Royal City",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {R} or {W}."
  ]

def randomEncounter : CardDef :=
  fromOracle [
    "Random Encounter",
    "{4}{R}{R}",
    "Sorcery",
    "Shuffle your library, then mill four cards. Put each creature card milled this way onto the battlefield. They gain haste. At the beginning of the next end step, return those creatures to their owner's hand.",
    "Flashback {6}{R}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def raubahnBullOfAlaMhigo : CardDef :=
  fromOracle [
    "Raubahn, Bull of Ala Mhigo",
    "{1}{R}",
    "Legendary Creature — Human Warrior",
    "2/2",
    "Ward—Pay life equal to Raubahn's power.",
    "Whenever Raubahn attacks, attach up to one target Equipment you control to target attacking creature."
  ]

def reachTheHorizon : CardDef :=
  fromOracle [
    "Reach the Horizon",
    "{3}{G}",
    "Sorcery",
    "Search your library for up to two basic land cards and/or Town cards with different names, put them onto the battlefield tapped, then shuffle."
  ]

def redMagesRapier : CardDef :=
  fromOracle [
    "Red Mage's Rapier",
    "{1}{R}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature has \"Whenever you cast a noncreature spell, this creature gets +2/+0 until end of turn\" and is a Wizard in addition to its other types.",
    "Equip {3}"
  ]

def relentlessXATM092 : CardDef :=
  fromOracle [
    "Relentless X-ATM092",
    "{6}",
    "Artifact Creature — Robot Spider",
    "6/5",
    "This creature can't be blocked except by three or more creatures.",
    "{8}: Return this card from your graveyard to the battlefield tapped with a finality counter on it. (If a creature with a finality counter on it would die, exile it instead.)"
  ]

def relmsSketching : CardDef :=
  fromOracle [
    "Relm's Sketching",
    "{2}{U}{U}",
    "Sorcery",
    "Create a token that's a copy of target artifact, creature, or land."
  ]

def renoAndRude : CardDef :=
  fromOracle [
    "Reno and Rude",
    "{1}{B}",
    "Legendary Creature — Human Assassin",
    "2/1",
    "Menace",
    "Whenever Reno and Rude deals combat damage to a player, exile the top card of that player's library. Then you may sacrifice another creature or artifact. If you do, you may play the exiled card this turn, and mana of any type can be spent to cast it."
  ]

def resentfulRevelation : CardDef :=
  fromOracle [
    "Resentful Revelation",
    "{1}{B}",
    "Sorcery",
    "Look at the top three cards of your library. Put one of them into your hand and the rest into your graveyard.",
    "Flashback {6}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def restorationMagic : CardDef :=
  fromOracle [
    "Restoration Magic",
    "{W}",
    "Instant",
    "Tiered (Choose one additional cost.)",
    "• Cure — {0} — Target permanent gains hexproof and indestructible until end of turn.",
    "• Cura — {1} — Target permanent gains hexproof and indestructible until end of turn. You gain 3 life.",
    "• Curaga — {3}{W} — Permanents you control gain hexproof and indestructible until end of turn. You gain 6 life."
  ]

def retrieveTheEsper : CardDef :=
  fromOracle [
    "Retrieve the Esper",
    "{3}{U}",
    "Sorcery",
    "Create a 3/3 blue Robot Warrior artifact creature token. Then if this spell was cast from a graveyard, put two +1/+1 counters on that token.",
    "Flashback {5}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def rideTheShoopuf : CardDef :=
  fromOracle [
    "Ride the Shoopuf",
    "{1}{G}",
    "Enchantment",
    "Landfall — Whenever a land you control enters, put a +1/+1 counter on target creature you control.",
    "{5}{G}{G}: This enchantment becomes a 7/7 Beast creature in addition to its other types."
  ]

def ringOfTheLucii : CardDef :=
  fromOracle [
    "Ring of the Lucii",
    "{4}",
    "Legendary Artifact",
    "{T}: Add {C}{C}.",
    "{2}, {T}, Pay 1 life: Tap target nonland permanent."
  ]

def rinoaHeartilly : CardDef :=
  fromOracle [
    "Rinoa Heartilly",
    "{3}{G}{W}",
    "Legendary Creature — Human Rebel Warlock",
    "4/4",
    "When Rinoa Heartilly enters, create Angelo, a legendary 1/1 green and white Dog creature token.",
    "Angelo Cannon — Whenever Rinoa Heartilly attacks, another target creature you control gets +1/+1 until end of turn for each creature you control."
  ]

def rookTurret : CardDef :=
  fromOracle [
    "Rook Turret",
    "{3}{U}",
    "Artifact Creature — Construct",
    "3/3",
    "Flying",
    "Whenever another artifact you control enters, you may draw a card. If you do, discard a card."
  ]

def rosaResoluteWhiteMage : CardDef :=
  fromOracle [
    "Rosa, Resolute White Mage",
    "{3}{W}",
    "Legendary Creature — Human Noble Cleric",
    "2/3",
    "Reach (This creature can block creatures with flying.)",
    "At the beginning of combat on your turn, put a +1/+1 counter on target creature you control. It gains lifelink until end of turn. (Damage dealt by the creature also causes you to gain that much life.)"
  ]

def rufusShinra : CardDef :=
  fromOracle [
    "Rufus Shinra",
    "{1}{W}{B}",
    "Legendary Creature — Human Noble",
    "2/4",
    "Whenever Rufus Shinra attacks, if you don't control a creature named Darkstar, create Darkstar, a legendary 2/2 white and black Dog creature token."
  ]

def rydiasReturn : CardDef :=
  fromOracle [
    "Rydia's Return",
    "{3}{G}{G}",
    "Sorcery",
    "Choose one —",
    "• Creatures you control get +3/+3 until end of turn.",
    "• Return up to two target permanent cards from your graveyard to your hand."
  ]

def rydiaSummonerOfMist : CardDef :=
  fromOracle [
    "Rydia, Summoner of Mist",
    "{R}{G}",
    "Legendary Creature — Human Shaman",
    "1/2",
    "Landfall — Whenever a land you control enters, you may discard a card. If you do, draw a card.",
    "Summon — {X}, {T}: Return target Saga card with mana value X from your graveyard to the battlefield with a finality counter on it. It gains haste until end of turn. Activate only as a sorcery."
  ]

def sabotender : CardDef :=
  fromOracle [
    "Sabotender",
    "{1}{R}",
    "Creature — Plant",
    "2/1",
    "Reach",
    "Landfall — Whenever a land you control enters, this creature deals 1 damage to each opponent."
  ]

def sagesNouliths : CardDef :=
  fromOracle [
    "Sage's Nouliths",
    "{1}{U}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature gets +1/+0, has \"Whenever this creature attacks, untap target attacking creature,\" and is a Cleric in addition to its other types.",
    "Hagneia — Equip {3}"
  ]

def sahagin : CardDef :=
  fromOracle [
    "Sahagin",
    "{1}{U}",
    "Creature — Merfolk Warrior",
    "1/3",
    "Whenever you cast a noncreature spell, if at least four mana was spent to cast it, put a +1/+1 counter on this creature and it can't be blocked this turn."
  ]

def samuraisKatana : CardDef :=
  fromOracle [
    "Samurai's Katana",
    "{2}{R}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature gets +2/+2, has trample and haste, and is a Samurai in addition to its other types.",
    "Murasame — Equip {5}"
  ]

def sandworm : CardDef :=
  fromOracle [
    "Sandworm",
    "{4}{R}",
    "Creature — Worm",
    "5/4",
    "Haste",
    "When this creature enters, destroy target land. Its controller may search their library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def sazhKatzroy : CardDef :=
  fromOracle [
    "Sazh Katzroy",
    "{3}{G}",
    "Legendary Creature — Human Pilot",
    "3/3",
    "When Sazh Katzroy enters, you may search your library for a Bird or basic land card, reveal it, put it into your hand, then shuffle.",
    "Whenever Sazh Katzroy attacks, put a +1/+1 counter on target creature, then double the number of +1/+1 counters on that creature."
  ]

def sazhsChocobo : CardDef :=
  fromOracle [
    "Sazh's Chocobo",
    "{G}",
    "Creature — Bird",
    "0/1",
    "Landfall — Whenever a land you control enters, put a +1/+1 counter on this creature."
  ]

def scorpionSentinel : CardDef :=
  fromOracle [
    "Scorpion Sentinel",
    "{1}{U}",
    "Artifact Creature — Robot Scorpion",
    "1/4",
    "As long as you control seven or more lands, this creature gets +3/+0."
  ]

def seiferAlmasy : CardDef :=
  fromOracle [
    "Seifer Almasy",
    "{3}{R}",
    "Legendary Creature — Human Knight",
    "3/4",
    "Whenever a creature you control attacks alone, it gains double strike until end of turn.",
    "Fire Cross — Whenever Seifer Almasy deals combat damage to a player, you may cast target instant or sorcery card with mana value 3 or less from your graveyard without paying its mana cost. If that spell would be put into your graveyard, exile it instead."
  ]

def selfDestruct : CardDef :=
  fromOracle [
    "Self-Destruct",
    "{1}{R}",
    "Instant",
    "Target creature you control deals X damage to any other target and X damage to itself, where X is its power."
  ]

def sephirothsIntervention : CardDef :=
  fromOracle [
    "Sephiroth's Intervention",
    "{3}{B}",
    "Instant",
    "Destroy target creature. You gain 2 life."
  ]

def sephirothFabledSOLDIER : CardDef :=
  fromOracle [
    "Sephiroth, Fabled SOLDIER",
    "{2}{B}",
    "Legendary Creature — Human Avatar Soldier",
    "3/3",
    "Whenever Sephiroth enters or attacks, you may sacrifice another creature. If you do, draw a card.",
    "Whenever another creature dies, target opponent loses 1 life and you gain 1 life. If this is the fourth time this ability has resolved this turn, transform Sephiroth.",
    "//",
    "Sephiroth, One-Winged Angel",
    "Legendary Creature — Angel Nightmare Avatar",
    "5/5",
    "Color indicator: Black",
    "Flying",
    "Super Nova — As this creature transforms into Sephiroth, One-Winged Angel, you get an emblem with \"Whenever a creature dies, target opponent loses 1 life and you gain 1 life.\"",
    "Whenever Sephiroth attacks, you may sacrifice any number of other creatures. If you do, draw that many cards."
  ]

def sephirothPlanetsHeir : CardDef :=
  fromOracle [
    "Sephiroth, Planet's Heir",
    "{4}{U}{B}",
    "Legendary Creature — Human Avatar Soldier",
    "4/4",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "When Sephiroth enters, creatures your opponents control get -2/-2 until end of turn.",
    "Whenever a creature an opponent controls dies, put a +1/+1 counter on Sephiroth."
  ]

def serahFarron : CardDef :=
  fromOracle [
    "Serah Farron",
    "{1}{G}{W}",
    "Legendary Creature — Human Citizen",
    "2/2",
    "The first legendary creature spell you cast each turn costs {2} less to cast.",
    "At the beginning of combat on your turn, if you control two or more other legendary creatures, you may transform Serah Farron.",
    "//",
    "Crystallized Serah",
    "Legendary Artifact",
    "Color indicator: White, Green",
    "The first legendary creature spell you cast each turn costs {2} less to cast.",
    "Legendary creatures you control get +2/+2."
  ]

def seymourFlux : CardDef :=
  fromOracle [
    "Seymour Flux",
    "{4}{B}",
    "Legendary Creature — Spirit Avatar",
    "5/5",
    "At the beginning of your upkeep, you may pay 1 life. If you do, draw a card and put a +1/+1 counter on Seymour Flux."
  ]

def shamblingCieth : CardDef :=
  fromOracle [
    "Shambling Cie'th",
    "{2}{B}",
    "Creature — Mutant Horror",
    "3/3",
    "This creature enters tapped.",
    "Whenever you cast a noncreature spell, you may pay {B}. If you do, return this card from your graveyard to your hand."
  ]

def shantottoTacticianMagician : CardDef :=
  fromOracle [
    "Shantotto, Tactician Magician",
    "{1}{U}{R}",
    "Legendary Creature — Dwarf Wizard",
    "0/4",
    "Whenever you cast a noncreature spell, Shantotto gets +X/+0 until end of turn, where X is the amount of mana spent to cast that spell. If X is 4 or more, draw a card."
  ]

def sharlayanNationOfScholars : CardDef :=
  fromOracle [
    "Sharlayan, Nation of Scholars",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {W} or {U}."
  ]

def shinraReinforcements : CardDef :=
  fromOracle [
    "Shinra Reinforcements",
    "{2}{B}",
    "Creature — Human Soldier",
    "2/3",
    "When this creature enters, mill three cards and you gain 3 life. (To mill three cards, put the top three cards of your library into your graveyard.)"
  ]

def sidequestCardCollection : CardDef :=
  fromOracle [
    "Sidequest: Card Collection",
    "{3}{U}",
    "Enchantment",
    "When this enchantment enters, draw three cards, then discard two cards.",
    "At the beginning of your end step, if eight or more cards are in your graveyard, transform this enchantment.",
    "//",
    "Magicked Card",
    "Artifact — Vehicle",
    "4/4",
    "Color indicator: Blue",
    "Flying",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def sidequestCatchAFish : CardDef :=
  fromOracle [
    "Sidequest: Catch a Fish",
    "{2}{W}",
    "Enchantment",
    "At the beginning of your upkeep, look at the top card of your library. If it's an artifact or creature card, you may reveal it and put it into your hand. If you put a card into your hand this way, create a Food token and transform this enchantment.",
    "//",
    "Cooking Campsite",
    "Land",
    "{T}: Add {W}.",
    "{3}, {T}, Sacrifice an artifact: Put a +1/+1 counter on each creature you control. Activate only as a sorcery."
  ]

def sidequestHuntTheMark : CardDef :=
  fromOracle [
    "Sidequest: Hunt the Mark",
    "{3}{B}{B}",
    "Enchantment",
    "When this enchantment enters, destroy up to one target creature.",
    "At the beginning of your end step, if a creature died under an opponent's control this turn, create a Treasure token. Then if you control three or more Treasures, transform this enchantment.",
    "//",
    "Yiazmat, Ultimate Mark",
    "Legendary Creature — Dragon",
    "5/6",
    "Color indicator: Black",
    "{1}{B}, Sacrifice another creature or artifact: Yiazmat gains indestructible until end of turn. Tap it."
  ]

def sidequestPlayBlitzball : CardDef :=
  fromOracle [
    "Sidequest: Play Blitzball",
    "{2}{R}",
    "Enchantment",
    "At the beginning of combat on your turn, target creature you control gets +2/+0 until end of turn.",
    "At the end of combat on your turn, if a player was dealt 6 or more combat damage this turn, transform this enchantment, then attach it to a creature you control.",
    "//",
    "World Champion, Celestial Weapon",
    "Legendary Artifact — Equipment",
    "Color indicator: Red",
    "Double Overdrive — Equipped creature gets +2/+0 and has double strike.",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def sidequestRaiseAChocobo : CardDef :=
  fromOracle [
    "Sidequest: Raise a Chocobo",
    "{1}{G}",
    "Enchantment",
    "When this enchantment enters, create a 2/2 green Bird creature token with \"Whenever a land you control enters, this token gets +1/+0 until end of turn.\"",
    "At the beginning of your first main phase, if you control four or more Birds, transform this enchantment.",
    "//",
    "Black Chocobo",
    "Creature — Bird",
    "2/2",
    "Color indicator: Green",
    "When this permanent transforms into Black Chocobo, search your library for a land card, put it onto the battlefield tapped, then shuffle.",
    "Landfall — Whenever a land you control enters, Birds you control get +1/+0 until end of turn."
  ]

def sinSpirasPunishment : CardDef :=
  fromOracle [
    "Sin, Spira's Punishment",
    "{4}{B}{G}{U}",
    "Legendary Creature — Leviathan Avatar",
    "7/7",
    "Flying",
    "Whenever Sin enters or attacks, exile a permanent card from your graveyard at random, then create a tapped token that's a copy of that card. If the exiled card is a land card, repeat this process."
  ]

def slashOfLight : CardDef :=
  fromOracle [
    "Slash of Light",
    "{1}{W}",
    "Instant",
    "Slash of Light deals damage equal to the number of creatures you control plus the number of Equipment you control to target creature."
  ]

def sleepMagic : CardDef :=
  fromOracle [
    "Sleep Magic",
    "{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature.",
    "Enchanted creature doesn't untap during its controller's untap step.",
    "When enchanted creature is dealt damage, sacrifice this Aura."
  ]

def snowVilliers : CardDef :=
  fromOracle [
    "Snow Villiers",
    "{2}{W}",
    "Legendary Creature — Human Rebel Monk",
    "*/3",
    "Vigilance",
    "Snow Villiers's power is equal to the number of creatures you control."
  ]

def sorceresssSchemes : CardDef :=
  fromOracle [
    "Sorceress's Schemes",
    "{3}{R}",
    "Sorcery",
    "Return target instant or sorcery card from your graveyard or exiled card with flashback you own to your hand. Add {R}.",
    "Flashback {4}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def squallSeeDMercenary : CardDef :=
  fromOracle [
    "Squall, SeeD Mercenary",
    "{2}{W}{B}",
    "Legendary Creature — Human Knight Mercenary",
    "3/4",
    "Rough Divide — Whenever a creature you control attacks alone, it gains double strike until end of turn.",
    "Whenever Squall deals combat damage to a player, return target permanent card with mana value 3 or less from your graveyard to the battlefield."
  ]

def startingTown : CardDef :=
  fromOracle [
    "Starting Town",
    "Land — Town",
    "This land enters tapped unless it's your first, second, or third turn of the game.",
    "{T}: Add {C}.",
    "{T}, Pay 1 life: Add one mana of any color."
  ]

def stiltzkinMoogleMerchant : CardDef :=
  fromOracle [
    "Stiltzkin, Moogle Merchant",
    "{W}",
    "Legendary Creature — Moogle",
    "1/2",
    "Lifelink",
    "{2}, {T}: Target opponent gains control of another target permanent you control. If they do, you draw a card."
  ]

def stolenUniform : CardDef :=
  fromOracle [
    "Stolen Uniform",
    "{U}",
    "Instant",
    "Choose target creature you control and target Equipment. Gain control of that Equipment until end of turn. Attach it to the chosen creature. When you lose control of that Equipment this turn, if it's attached to a creature you control, unattach it."
  ]

def stuckInSummonersSanctum : CardDef :=
  fromOracle [
    "Stuck in Summoner's Sanctum",
    "{2}{U}",
    "Enchantment — Aura",
    "Flash",
    "Enchant artifact or creature",
    "When this Aura enters, tap enchanted permanent.",
    "Enchanted permanent doesn't untap during its controller's untap step and its activated abilities can't be activated."
  ]

def summonAnima : CardDef :=
  fromOracle [
    "Summon: Anima",
    "{4}{B}{B}",
    "Enchantment Creature — Saga Horror",
    "4/4",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I, II, III — Pain — You draw a card and you lose 1 life.",
    "IV — Oblivion — Each opponent sacrifices a creature of their choice and loses 3 life.",
    "Menace"
  ]

def summonBahamut : CardDef :=
  fromOracle [
    "Summon: Bahamut",
    "{9}",
    "Enchantment Creature — Saga Dragon",
    "9/9",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I, II — Destroy up to one target nonland permanent.",
    "III — Draw two cards.",
    "IV — Mega Flare — This creature deals damage equal to the total mana value of other permanents you control to each opponent.",
    "Flying"
  ]

def summonBrynhildr : CardDef :=
  fromOracle [
    "Summon: Brynhildr",
    "{1}{R}",
    "Enchantment Creature — Saga Knight",
    "2/1",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Chain — Exile the top card of your library. During any turn you put a lore counter on this Saga, you may play that card.",
    "II, III — Gestalt Mode — When you next cast a creature spell this turn, it gains haste until end of turn."
  ]

def summonChocoMog : CardDef :=
  fromOracle [
    "Summon: Choco/Mog",
    "{2}{W}",
    "Enchantment Creature — Saga Bird Moogle",
    "3/3",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I, II, III, IV — Stampede! — Other creatures you control get +1/+0 until end of turn."
  ]

def summonEsperRamuh : CardDef :=
  fromOracle [
    "Summon: Esper Ramuh",
    "{2}{R}{R}",
    "Enchantment Creature — Saga Wizard",
    "3/3",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Judgment Bolt — This creature deals damage equal to the number of noncreature, nonland cards in your graveyard to target creature an opponent controls.",
    "II, III — Wizards you control get +1/+0 until end of turn."
  ]

def summonFatChocobo : CardDef :=
  fromOracle [
    "Summon: Fat Chocobo",
    "{4}{G}",
    "Enchantment Creature — Saga Bird",
    "4/4",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I — Wark — Create a 2/2 green Bird creature token with \"Whenever a land you control enters, this token gets +1/+0 until end of turn.\"",
    "II, III, IV — Kerplunk — Creatures you control gain trample until end of turn."
  ]

def summonFenrir : CardDef :=
  fromOracle [
    "Summon: Fenrir",
    "{2}{G}",
    "Enchantment Creature — Saga Wolf",
    "3/2",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Crescent Fang — Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "II — Heavenward Howl — When you next cast a creature spell this turn, that creature enters with an additional +1/+1 counter on it.",
    "III — Ecliptic Growl — Draw a card if you control the creature with the greatest power or tied for the greatest power."
  ]

def summonGFCerberus : CardDef :=
  fromOracle [
    "Summon: G.F. Cerberus",
    "{2}{R}{R}",
    "Enchantment Creature — Saga Dog",
    "3/3",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)",
    "II — Double — When you next cast an instant or sorcery spell this turn, copy it. You may choose new targets for the copy.",
    "III — Triple — When you next cast an instant or sorcery spell this turn, copy it twice. You may choose new targets for the copies."
  ]

def summonGFIfrit : CardDef :=
  fromOracle [
    "Summon: G.F. Ifrit",
    "{2}{R}",
    "Enchantment Creature — Saga Demon",
    "3/2",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I, II — You may discard a card. If you do, draw a card.",
    "III, IV — Add {R}."
  ]

def summonKnightsOfRound : CardDef :=
  fromOracle [
    "Summon: Knights of Round",
    "{6}{W}{W}",
    "Enchantment Creature — Saga Knight",
    "3/3",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after V.)",
    "I, II, III, IV — Create three 2/2 white Knight creature tokens.",
    "V — Ultimate End — Other creatures you control get +2/+2 until end of turn. Put an indestructible counter on each of them.",
    "Indestructible"
  ]

def summonLeviathan : CardDef :=
  fromOracle [
    "Summon: Leviathan",
    "{4}{U}{U}",
    "Enchantment Creature — Saga Leviathan",
    "6/6",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Return each creature that isn't a Kraken, Leviathan, Merfolk, Octopus, or Serpent to its owner's hand.",
    "II, III — Until end of turn, whenever a Kraken, Leviathan, Merfolk, Octopus, or Serpent attacks, draw a card.",
    "Ward {2}"
  ]

def summonPrimalGaruda : CardDef :=
  fromOracle [
    "Summon: Primal Garuda",
    "{3}{W}",
    "Enchantment Creature — Saga Harpy",
    "3/3",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Aerial Blast — This creature deals 4 damage to target tapped creature an opponent controls.",
    "II, III — Slipstream — Another target creature you control gets +1/+0 and gains flying until end of turn.",
    "Flying"
  ]

def summonPrimalOdin : CardDef :=
  fromOracle [
    "Summon: Primal Odin",
    "{4}{B}{B}",
    "Enchantment Creature — Saga Knight",
    "5/3",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Gungnir — Destroy target creature an opponent controls.",
    "II — Zantetsuken — This creature gains \"Whenever this creature deals combat damage to a player, that player loses the game.\"",
    "III — Hall of Sorrow — Draw two cards. Each player loses 2 life."
  ]

def summonShiva : CardDef :=
  fromOracle [
    "Summon: Shiva",
    "{3}{U}{U}",
    "Enchantment Creature — Saga Elemental",
    "4/5",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Heavenly Strike — Tap target creature an opponent controls. Put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "III — Diamond Dust — Draw a card for each tapped creature your opponents control."
  ]

def summonTitan : CardDef :=
  fromOracle [
    "Summon: Titan",
    "{3}{G}{G}",
    "Enchantment Creature — Saga Giant",
    "7/7",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Mill five cards.",
    "II — Return all land cards from your graveyard to the battlefield tapped.",
    "III — Until end of turn, another target creature you control gains trample and gets +X/+X, where X is the number of lands you control.",
    "Reach, trample"
  ]

def summonersGrimoire : CardDef :=
  fromOracle [
    "Summoner's Grimoire",
    "{3}{G}",
    "Artifact — Book Equipment",
    "Job select",
    "Equipped creature is a Shaman in addition to its other types and has \"Whenever this creature attacks, you may put a creature card from your hand onto the battlefield. If that card is an enchantment card, it enters tapped and attacking.\"",
    "Abraxas — Equip {3}"
  ]

def suplex : CardDef :=
  fromOracle [
    "Suplex",
    "{1}{R}",
    "Sorcery",
    "Choose one —",
    "• Suplex deals 3 damage to target creature. If that creature would die this turn, exile it instead.",
    "• Exile target artifact."
  ]

def swallowedByLeviathan : CardDef :=
  fromOracle [
    "Swallowed by Leviathan",
    "{2}{U}",
    "Instant",
    "Choose target spell. Surveil 2, then counter the chosen spell unless its controller pays {1} for each card in your graveyard. (To surveil 2, look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def syncopate : CardDef :=
  fromOracle [
    "Syncopate",
    "{X}{U}",
    "Instant",
    "Counter target spell unless its controller pays {X}. If that spell is countered this way, exile it instead of putting it into its owner's graveyard."
  ]

def tellahGreatSage : CardDef :=
  fromOracle [
    "Tellah, Great Sage",
    "{3}{U}{R}",
    "Legendary Creature — Human Wizard",
    "3/3",
    "Whenever you cast a noncreature spell, create a 1/1 colorless Hero creature token. If four or more mana was spent to cast that spell, draw two cards. If eight or more mana was spent to cast that spell, sacrifice Tellah and it deals that much damage to each opponent."
  ]

def terraMagicalAdept : CardDef :=
  fromOracle [
    "Terra, Magical Adept",
    "{1}{R}{G}",
    "Legendary Creature — Human Wizard Warrior",
    "4/2",
    "When Terra enters, mill five cards. Put up to one enchantment card milled this way into your hand.",
    "Trance — {4}{R}{G}, {T}: Exile Terra, then return it to the battlefield transformed under its owner's control. Activate only as a sorcery.",
    "//",
    "Esper Terra",
    "Legendary Enchantment Creature — Saga Wizard",
    "6/6",
    "Color indicator: Red, Green",
    "(As this Saga enters and after your draw step, add a lore counter.)",
    "I, II, III — Create a token that's a copy of target nonlegendary enchantment you control. It gains haste. If it's a Saga, put up to three lore counters on it. Sacrifice it at the beginning of your next end step.",
    "IV — Add {W}{W}, {U}{U}, {B}{B}, {R}{R}, and {G}{G}. Exile Esper Terra, then return it to the battlefield (front face up).",
    "Flying"
  ]

def theCrystalsChosen : CardDef :=
  fromOracle [
    "The Crystal's Chosen",
    "{5}{W}{W}",
    "Sorcery",
    "Create four 1/1 colorless Hero creature tokens. Then put a +1/+1 counter on each creature you control."
  ]

def theDarknessCrystal : CardDef :=
  fromOracle [
    "The Darkness Crystal",
    "{2}{B}{B}",
    "Legendary Artifact",
    "Black spells you cast cost {1} less to cast.",
    "If a nontoken creature an opponent controls would die, instead exile it and you gain 2 life.",
    "{4}{B}{B}, {T}: Put target creature card exiled with The Darkness Crystal onto the battlefield tapped under your control with two additional +1/+1 counters on it."
  ]

def theEarthCrystal : CardDef :=
  fromOracle [
    "The Earth Crystal",
    "{2}{G}{G}",
    "Legendary Artifact",
    "Green spells you cast cost {1} less to cast.",
    "If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on that creature instead.",
    "{4}{G}{G}, {T}: Distribute two +1/+1 counters among one or two target creatures you control."
  ]

def theEmperorOfPalamecia : CardDef :=
  fromOracle [
    "The Emperor of Palamecia",
    "{U}{R}",
    "Legendary Creature — Human Noble Wizard",
    "2/2",
    "{T}: Add {U} or {R}. Spend this mana only to cast a noncreature spell.",
    "Whenever you cast a noncreature spell, if at least four mana was spent to cast it, put a +1/+1 counter on The Emperor of Palamecia. Then if it has three or more +1/+1 counters on it, transform it.",
    "//",
    "The Lord Master of Hell",
    "Legendary Creature — Demon Noble Wizard",
    "3/3",
    "Color indicator: Blue, Red",
    "Starfall — Whenever The Lord Master of Hell attacks, it deals X damage to each opponent, where X is the number of noncreature, nonland cards in your graveyard."
  ]

def theFinalDays : CardDef :=
  fromOracle [
    "The Final Days",
    "{2}{B}{B}",
    "Sorcery",
    "Create two tapped 2/2 black Horror creature tokens. If this spell was cast from a graveyard, instead create X of those tokens, where X is the number of creature cards in your graveyard.",
    "Flashback {4}{B}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def theFireCrystal : CardDef :=
  fromOracle [
    "The Fire Crystal",
    "{2}{R}{R}",
    "Legendary Artifact",
    "Red spells you cast cost {1} less to cast.",
    "Creatures you control have haste.",
    "{4}{R}{R}, {T}: Create a token that's a copy of target creature you control. Sacrifice it at the beginning of the next end step."
  ]

def theGoldSaucer : CardDef :=
  fromOracle [
    "The Gold Saucer",
    "Land — Town",
    "{T}: Add {C}.",
    "{2}, {T}: Flip a coin. If you win the flip, create a Treasure token.",
    "{3}, {T}, Sacrifice two artifacts: Draw a card."
  ]

def theLunarWhale : CardDef :=
  fromOracle [
    "The Lunar Whale",
    "{3}{U}",
    "Legendary Artifact — Vehicle",
    "3/5",
    "Flying",
    "You may look at the top card of your library any time.",
    "As long as The Lunar Whale attacked this turn, you may play the top card of your library.",
    "Crew 1"
  ]

def theMasamune : CardDef :=
  fromOracle [
    "The Masamune",
    "{3}",
    "Legendary Artifact — Equipment",
    "As long as equipped creature is attacking, it has first strike and must be blocked if able.",
    "Equipped creature has \"If a creature dying causes a triggered ability of this creature or an emblem you own to trigger, that ability triggers an additional time.\"",
    "Equip {2}"
  ]

def thePrimaVista : CardDef :=
  fromOracle [
    "The Prima Vista",
    "{4}{U}",
    "Legendary Artifact — Vehicle",
    "5/3",
    "Flying",
    "Whenever you cast a noncreature spell, if at least four mana was spent to cast it, The Prima Vista becomes an artifact creature until end of turn.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def theRegalia : CardDef :=
  fromOracle [
    "The Regalia",
    "{4}",
    "Legendary Artifact — Vehicle",
    "4/4",
    "Haste",
    "Whenever The Regalia attacks, reveal cards from the top of your library until you reveal a land card. Put that card onto the battlefield tapped and the rest on the bottom of your library in a random order.",
    "Crew 1"
  ]

def theWanderingMinstrel : CardDef :=
  fromOracle [
    "The Wandering Minstrel",
    "{G}{U}",
    "Legendary Creature — Human Bard",
    "1/3",
    "Lands you control enter untapped.",
    "The Minstrel's Ballad — At the beginning of combat on your turn, if you control five or more Towns, create a 2/2 Elemental creature token that's all colors.",
    "{3}{W}{U}{B}{R}{G}: Other creatures you control get +X/+X until end of turn, where X is the number of Towns you control."
  ]

def theWaterCrystal : CardDef :=
  fromOracle [
    "The Water Crystal",
    "{2}{U}{U}",
    "Legendary Artifact",
    "Blue spells you cast cost {1} less to cast.",
    "If an opponent would mill one or more cards, they mill that many cards plus four instead.",
    "{4}{U}{U}, {T}: Each opponent mills cards equal to the number of cards in your hand."
  ]

def theWindCrystal : CardDef :=
  fromOracle [
    "The Wind Crystal",
    "{2}{W}{W}",
    "Legendary Artifact",
    "White spells you cast cost {1} less to cast.",
    "If you would gain life, you gain twice that much life instead.",
    "{4}{W}{W}, {T}: Creatures you control gain flying and lifelink until end of turn."
  ]

def thiefsKnife : CardDef :=
  fromOracle [
    "Thief's Knife",
    "{2}{U}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature gets +1/+1, has \"Whenever this creature deals combat damage to a player, draw a card,\" and is a Rogue in addition to its other types.",
    "Equip {4}"
  ]

def thunderMagic : CardDef :=
  fromOracle [
    "Thunder Magic",
    "{R}",
    "Instant",
    "Tiered (Choose one additional cost.)",
    "• Thunder — {0} — Thunder Magic deals 2 damage to target creature.",
    "• Thundara — {3} — Thunder Magic deals 4 damage to target creature.",
    "• Thundaga — {5}{R} — Thunder Magic deals 8 damage to target creature."
  ]

def tidusBlitzballStar : CardDef :=
  fromOracle [
    "Tidus, Blitzball Star",
    "{1}{W}{U}",
    "Legendary Creature — Human Warrior",
    "2/1",
    "Whenever an artifact you control enters, put a +1/+1 counter on Tidus.",
    "Whenever Tidus attacks, tap target creature an opponent controls."
  ]

def tifaLockhart : CardDef :=
  fromOracle [
    "Tifa Lockhart",
    "{1}{G}",
    "Legendary Creature — Human Monk",
    "1/2",
    "Trample",
    "Landfall — Whenever a land you control enters, double Tifa Lockhart's power until end of turn."
  ]

def tifasLimitBreak : CardDef :=
  fromOracle [
    "Tifa's Limit Break",
    "{G}",
    "Instant",
    "Tiered (Choose one additional cost.)",
    "• Somersault — {0} — Target creature gets +2/+2 until end of turn.",
    "• Meteor Strikes — {2} — Double target creature's power and toughness until end of turn.",
    "• Final Heaven — {6}{G} — Triple target creature's power and toughness until end of turn."
  ]

def tonberry : CardDef :=
  fromOracle [
    "Tonberry",
    "{B}",
    "Creature — Salamander Horror",
    "2/1",
    "This creature enters tapped with a stun counter on it. (If it would become untapped, remove a stun counter from it instead.)",
    "Chef's Knife — During your turn, this creature has first strike and deathtouch."
  ]

def torgalAFineHound : CardDef :=
  fromOracle [
    "Torgal, A Fine Hound",
    "{1}{G}",
    "Legendary Creature — Wolf",
    "2/2",
    "Whenever you cast your first Human creature spell each turn, that creature enters with an additional +1/+1 counter on it for each Dog and/or Wolf you control.",
    "{T}: Add one mana of any color."
  ]

def townGreeter : CardDef :=
  fromOracle [
    "Town Greeter",
    "{1}{G}",
    "Creature — Human Citizen",
    "1/1",
    "When this creature enters, mill four cards. You may put a land card from among them into your hand. If you put a Town card into your hand this way, you gain 2 life. (To mill four cards, a player puts the top four cards of their library into their graveyard.)"
  ]

def travelTheOverworld : CardDef :=
  fromOracle [
    "Travel the Overworld",
    "{5}{U}{U}",
    "Sorcery",
    "Affinity for Towns (This spell costs {1} less to cast for each Town you control.)",
    "Draw four cards."
  ]

def travelingChocobo : CardDef :=
  fromOracle [
    "Traveling Chocobo",
    "{2}{G}",
    "Creature — Bird",
    "3/2",
    "You may look at the top card of your library any time.",
    "You may play lands and cast Bird spells from the top of your library.",
    "If a land or Bird you control entering the battlefield causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

def trenoDarkCity : CardDef :=
  fromOracle [
    "Treno, Dark City",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {U} or {B}."
  ]

def tripleTriad : CardDef :=
  fromOracle [
    "Triple Triad",
    "{3}{R}{R}{R}",
    "Enchantment",
    "At the beginning of your upkeep, each player exiles the top card of their library. Until end of turn, you may play the card you own exiled this way and each other card exiled this way with lesser mana value than it without paying their mana costs."
  ]

def ultima : CardDef :=
  fromOracle [
    "Ultima",
    "{3}{W}{W}",
    "Sorcery",
    "Destroy all artifacts and creatures. End the turn. (Exile all spells and abilities from the stack, including this card. The player whose turn it is discards down to their maximum hand size. Damage wears off, and \"this turn\" and \"until end of turn\" effects end.)"
  ]

def ultimaWeapon : CardDef :=
  fromOracle [
    "Ultima Weapon",
    "{7}",
    "Legendary Artifact — Equipment",
    "Whenever equipped creature attacks, destroy target creature an opponent controls.",
    "Equipped creature gets +7/+7.",
    "Equip {7}"
  ]

def ultimaOriginOfOblivion : CardDef :=
  fromOracle [
    "Ultima, Origin of Oblivion",
    "{5}",
    "Legendary Creature — God",
    "4/4",
    "Flying",
    "Whenever Ultima attacks, put a blight counter on target land. For as long as that land has a blight counter on it, it loses all land types and abilities and has \"{T}: Add {C}.\"",
    "Whenever you tap a land for {C}, add an additional {C}."
  ]

def ultimeciaTemporalThreat : CardDef :=
  fromOracle [
    "Ultimecia, Temporal Threat",
    "{4}{U}{U}",
    "Legendary Creature — Human Warlock",
    "4/4",
    "When Ultimecia enters, tap all creatures your opponents control.",
    "Whenever a creature you control deals combat damage to a player, draw a card."
  ]

def ultimeciaTimeSorceress : CardDef :=
  fromOracle [
    "Ultimecia, Time Sorceress",
    "{3}{U}{B}",
    "Legendary Creature — Human Warlock",
    "4/5",
    "Whenever Ultimecia enters or attacks, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "At the beginning of your end step, you may pay {4}{U}{U}{B}{B} and exile eight cards from your graveyard. If you do, transform Ultimecia.",
    "//",
    "Ultimecia, Omnipotent",
    "Legendary Creature — Nightmare Warlock",
    "7/7",
    "Color indicator: Blue, Black",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Time Compression — When this creature transforms into Ultimecia, Omnipotent, take an extra turn after this one."
  ]

def ultrosObnoxiousOctopus : CardDef :=
  fromOracle [
    "Ultros, Obnoxious Octopus",
    "{1}{U}",
    "Legendary Creature — Octopus",
    "2/1",
    "Whenever you cast a noncreature spell, if at least four mana was spent to cast it, tap target creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Whenever you cast a noncreature spell, if at least eight mana was spent to cast it, put eight +1/+1 counters on Ultros."
  ]

def undercityDireRat : CardDef :=
  fromOracle [
    "Undercity Dire Rat",
    "{1}{B}",
    "Creature — Rat",
    "2/2",
    "Rat Tail — When this creature dies, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def unexpectedRequest : CardDef :=
  fromOracle [
    "Unexpected Request",
    "{2}{R}",
    "Sorcery",
    "Gain control of target creature until end of turn. Untap that creature. It gains haste until end of turn. You may attach an Equipment you control to that creature. If you do, unattach it at the beginning of the next end step."
  ]

def vaanStreetThief : CardDef :=
  fromOracle [
    "Vaan, Street Thief",
    "{2}{R}",
    "Legendary Creature — Human Scout",
    "2/2",
    "Whenever one or more Scouts, Pirates, and/or Rogues you control deal combat damage to a player, exile the top card of that player's library. You may cast it. If you don't, create a Treasure token.",
    "Whenever you cast a spell you don't own, put a +1/+1 counter on each Scout, Pirate, and Rogue you control."
  ]

def valkyrieAerialUnit : CardDef :=
  fromOracle [
    "Valkyrie Aerial Unit",
    "{5}{U}{U}",
    "Artifact Creature — Construct",
    "5/4",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "Flying",
    "When this creature enters, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def vanilleCheerfulLCie : CardDef :=
  fromOracle [
    "Vanille, Cheerful l'Cie",
    "{3}{G}",
    "Legendary Creature — Human Cleric",
    "3/2",
    "When Vanille enters, mill two cards, then return a permanent card from your graveyard to your hand.",
    "At the beginning of your first main phase, if you both own and control Vanille and a creature named Fang, Fearless l'Cie, you may pay {3}{B}{G}. If you do, exile them, then meld them into Ragnarok, Divine Deliverance."
  ]

def vaynesTreachery : CardDef :=
  fromOracle [
    "Vayne's Treachery",
    "{1}{B}",
    "Instant",
    "Kicker—Sacrifice an artifact or creature. (You may sacrifice an artifact or creature in addition to any other costs as you cast this spell.)",
    "Target creature gets -2/-2 until end of turn. If this spell was kicked, that creature gets -6/-6 until end of turn instead."
  ]

def vectorImperialCapital : CardDef :=
  fromOracle [
    "Vector, Imperial Capital",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {B} or {R}."
  ]

def venatHeartOfHydaelyn : CardDef :=
  fromOracle [
    "Venat, Heart of Hydaelyn",
    "{1}{W}{W}",
    "Legendary Creature — Elder Wizard",
    "3/3",
    "Whenever you cast a legendary spell, draw a card. This ability triggers only once each turn.",
    "Hero's Sundering — {7}, {T}: Exile target nonland permanent. Transform Venat. Activate only as a sorcery.",
    "//",
    "Hydaelyn, the Mothercrystal",
    "Legendary Creature — God",
    "4/4",
    "Color indicator: White",
    "Indestructible",
    "Blessing of Light — At the beginning of combat on your turn, put a +1/+1 counter on another target creature you control. Until your next turn, it gains indestructible. If that creature is legendary, draw a card."
  ]

def vincentValentine : CardDef :=
  fromOracle [
    "Vincent Valentine",
    "{2}{B}{B}",
    "Legendary Creature — Assassin",
    "2/2",
    "Whenever a creature an opponent controls dies, put a number of +1/+1 counters on Vincent Valentine equal to that creature's power.",
    "Whenever Vincent Valentine attacks, you may transform it.",
    "//",
    "Galian Beast",
    "Legendary Creature — Werewolf Beast",
    "3/2",
    "Color indicator: Black",
    "Trample, lifelink",
    "When Galian Beast dies, return it to the battlefield tapped (front face up)."
  ]

def vincentsLimitBreak : CardDef :=
  fromOracle [
    "Vincent's Limit Break",
    "{1}{B}",
    "Instant",
    "Tiered (Choose one additional cost.)",
    "Until end of turn, target creature you control gains \"When this creature dies, return it to the battlefield tapped under its owner's control\" and has the chosen base power and toughness.",
    "• Galian Beast — {0} — 3/2.",
    "• Death Gigas — {1} — 5/2.",
    "• Hellmasker — {3} — 7/2."
  ]

def viviOrnitier : CardDef :=
  fromOracle [
    "Vivi Ornitier",
    "{1}{U}{R}",
    "Legendary Creature — Wizard",
    "0/3",
    "{0}: Add X mana in any combination of {U} and/or {R}, where X is Vivi Ornitier's power. Activate only during your turn and only once each turn.",
    "Whenever you cast a noncreature spell, put a +1/+1 counter on Vivi Ornitier and it deals 1 damage to each opponent."
  ]

def warriorsSword : CardDef :=
  fromOracle [
    "Warrior's Sword",
    "{3}{R}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature gets +3/+2 and is a Warrior in addition to its other types.",
    "Equip {5} ({5}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def weaponsVendor : CardDef :=
  fromOracle [
    "Weapons Vendor",
    "{3}{W}",
    "Creature — Human Artificer",
    "2/2",
    "When this creature enters, draw a card.",
    "At the beginning of combat on your turn, if you control an Equipment, you may pay {1}. When you do, attach target Equipment you control to target creature you control."
  ]

def whiteAuracite : CardDef :=
  fromOracle [
    "White Auracite",
    "{2}{W}{W}",
    "Artifact",
    "When this artifact enters, exile target nonland permanent an opponent controls until this artifact leaves the battlefield.",
    "{T}: Add {W}."
  ]

def whiteMagesStaff : CardDef :=
  fromOracle [
    "White Mage's Staff",
    "{1}{W}",
    "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this to it.)",
    "Equipped creature gets +1/+1, has \"Whenever this creature attacks, you gain 1 life,\" and is a Cleric in addition to its other types.",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def windurstFederationCenter : CardDef :=
  fromOracle [
    "Windurst, Federation Center",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {G} or {W}."
  ]

def worldMap : CardDef :=
  fromOracle [
    "World Map",
    "{1}",
    "Artifact",
    "{1}, {T}, Sacrifice this artifact: Search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "{3}, {T}, Sacrifice this artifact: Search your library for a land card, reveal it, put it into your hand, then shuffle."
  ]

def xandeDarkMage : CardDef :=
  fromOracle [
    "Xande, Dark Mage",
    "{2}{U}{B}",
    "Legendary Creature — Human Wizard",
    "3/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Xande gets +1/+1 for each noncreature, nonland card in your graveyard."
  ]

def yshtolaRhul : CardDef :=
  fromOracle [
    "Y'shtola Rhul",
    "{4}{U}{U}",
    "Legendary Creature — Cat Druid",
    "3/5",
    "At the beginning of your end step, exile target creature you control, then return it to the battlefield under its owner's control. Then if it's the first end step of the turn, there is an additional end step after this step."
  ]

def youreNotAlone : CardDef :=
  fromOracle [
    "You're Not Alone",
    "{W}",
    "Instant",
    "Target creature gets +2/+2 until end of turn. If you control three or more creatures, it gets +4/+4 until end of turn instead."
  ]

def yunaHopeOfSpira : CardDef :=
  fromOracle [
    "Yuna, Hope of Spira",
    "{3}{G}{W}",
    "Legendary Creature — Human Cleric",
    "3/5",
    "During your turn, Yuna and enchantment creatures you control have trample, lifelink, and ward {2}.",
    "At the beginning of your end step, return up to one target enchantment card from your graveyard to the battlefield with a finality counter on it. (If a permanent with a finality counter on it would be put into a graveyard from the battlefield, exile it instead.)"
  ]

def zackFair : CardDef :=
  fromOracle [
    "Zack Fair",
    "{W}",
    "Legendary Creature — Human Soldier",
    "0/1",
    "Zack Fair enters with a +1/+1 counter on it.",
    "{1}, Sacrifice Zack Fair: Target creature you control gains indestructible until end of turn. Put Zack Fair's counters on that creature and attach an Equipment that was attached to Zack Fair to that creature."
  ]

def zanarkandAncientMetropolis : CardDef :=
  fromOracle [
    "Zanarkand, Ancient Metropolis",
    "Land — Town",
    "This land enters tapped.",
    "{T}: Add {G}.",
    "//ADV//",
    "Lasting Fayth",
    "{4}{G}{G}",
    "Sorcery — Adventure",
    "Create a 1/1 colorless Hero creature token. Put a +1/+1 counter on it for each land you control. (Then exile this card. You may play the land later from exile.)"
  ]

def zellDincht : CardDef :=
  fromOracle [
    "Zell Dincht",
    "{2}{R}",
    "Legendary Creature — Human Monk",
    "0/3",
    "You may play an additional land on each of your turns.",
    "Zell Dincht gets +1/+0 for each land you control.",
    "At the beginning of your end step, return a land you control to its owner's hand."
  ]

def zenosYaeGalvus : CardDef :=
  fromOracle [
    "Zenos yae Galvus",
    "{3}{B}{B}",
    "Legendary Creature — Human Noble Warrior",
    "4/4",
    "My First Friend — When Zenos yae Galvus enters, choose a creature an opponent controls. Until end of turn, creatures other than Zenos yae Galvus and the chosen creature get -2/-2.",
    "When the chosen creature leaves the battlefield, transform Zenos yae Galvus.",
    "//",
    "Shinryu, Transcendent Rival",
    "Legendary Creature — Dragon",
    "8/8",
    "Color indicator: Black",
    "Flying",
    "As this creature transforms into Shinryu, choose an opponent.",
    "Burning Chains — When the chosen player loses the game, you win the game."
  ]

def zidaneTantalusThief : CardDef :=
  fromOracle [
    "Zidane, Tantalus Thief",
    "{3}{R}{W}",
    "Legendary Creature — Human Mutant Scout",
    "3/3",
    "When Zidane enters, gain control of target creature an opponent controls until end of turn. Untap it. It gains lifelink and haste until end of turn.",
    "Whenever an opponent gains control of a permanent from you, you create a Treasure token."
  ]

def zodiarkUmbralGod : CardDef :=
  fromOracle [
    "Zodiark, Umbral God",
    "{B}{B}{B}{B}{B}",
    "Legendary Creature — God",
    "5/5",
    "Indestructible",
    "When Zodiark enters, each player sacrifices half the non-God creatures they control of their choice, rounded down.",
    "Whenever a player sacrifices another creature, put a +1/+1 counter on Zodiark."
  ]

/-- Every unique playable card in *Magic: The Gathering—FINAL FANTASY* (FIN),
in alphabetical order. -/
@[irreducible, noinline] def finalFantasyCards : Array CardDef := #[
  aRealmReborn,
  absoluteVirtue,
  adelbertSteiner,
  adventurersAirship,
  adventurersInn,
  aerithGainsborough,
  aerithRescueMission,
  aettirAndPriwen,
  ahriman,
  airshipCrash,
  alBhedSalvagers,
  ambrosiaWhiteheart,
  ancientAdamantoise,
  ardynTheUsurper,
  ashePrincessOfDalmasca,
  astrologiansPlanisphere,
  auronsInspiration,
  balambGardenSeeDAcademy,
  balambTRexaur,
  balthierAndFran,
  bardsBow,
  baronAirshipKingdom,
  barretWallace,
  bartzAndBoko,
  battleMenu,
  beatrixLoyalGeneral,
  blackMagesRod,
  blackWaltzNo3,
  blazingBomb,
  blitzball,
  blitzballShot,
  busterSword,
  cactuar,
  callTheMountainChocobo,
  capitalCity,
  cargoShip,
  cecilDarkKnight,
  chocoSeekerOfParadise,
  chocoComet,
  chocoboKick,
  chocoboRacetrack,
  cidTimelessArtificer,
  circleOfPower,
  clashOfTheEikons,
  clivesHideaway,
  cliveIfritsDominant,
  cloudOfDarkness,
  cloudMidgarMercenary,
  cloudPlanetsChampion,
  cloudboundMoogle,
  coeurl,
  coliseumBehemoth,
  combatTutorial,
  communeWithBeavers,
  coralSword,
  corneredByBlackMages,
  crossroadsVillage,
  crystalFragments,
  darkConfidant,
  darkKnightsGreatsword,
  deadlyEmbrace,
  deliveryMoogle,
  demonWall,
  diamondWeapon,
  dionBahamutsDominant,
  dragoonsLance,
  dragoonsWyvern,
  dreamsOfLaguna,
  dwarvenCastleGuard,
  edenSeatOfTheSanctum,
  edgarKingOfFigaro,
  eject,
  elixir,
  emetSelchUnsundered,
  esperOrigins,
  ether,
  evilReawakened,
  excaliburII,
  exdeathVoidWarlock,
  fangFearlessLCie,
  fateOfTheSunCryst,
  fightOn,
  fireMagic,
  firionWildRoseWarrior,
  forest,
  freyaCrescent,
  fromFatherToSon,
  grahaTia,
  gaelicat,
  gaiusVanBaelsar,
  galufsFinalAct,
  garlandKnightOfCornelia,
  garnetPrincessOfAlexandria,
  genjiGlove,
  gigantoad,
  gilgameshMasterAtArms,
  giottKingOfTheDwarves,
  gladiolusAmicitia,
  gogoMasterOfMimicry,
  gohnTownOfRuin,
  golbezCrystalCollector,
  gongagaReactorTown,
  goobbueGardener,
  granPulseOchu,
  guadosalamFarplaneGateway,
  gysahlGreens,
  hasteMagic,
  hecteyes,
  hillGigas,
  hopeEstheim,
  iceFlan,
  iceMagic,
  ignisScientia,
  ilMhegPixie,
  insomniaCrownCity,
  instantRamen,
  ironGiant,
  ishgardTheHolySee,
  island,
  itemShopkeep,
  jechtReluctantGuardian,
  jenovaAncientCalamity,
  jidoorAristocraticCapital,
  jillShivasDominant,
  joshuaPhoenixsDominant,
  judgeMagisterGabranth,
  judgmentBolt,
  jumboCactuar,
  kainTraitorousDragoon,
  kefkaCourtMage,
  kujaGenomeSorcerer,
  laughingMad,
  lightOfJudgment,
  lightningArmyOfOne,
  lightningSecuritySergeant,
  lindblumIndustrialRegency,
  lionHeart,
  lockeCole,
  loporritScout,
  louisoixsSacrifice,
  lunaticPandora,
  machinistsArsenal,
  magicDamper,
  magicPot,
  magitekArmor,
  magitekInfantry,
  magitekScythe,
  malboro,
  matoyaArchonElder,
  memoriesReturning,
  midgarCityOfMako,
  minwuWhiteMage,
  monksFist,
  mooglesValor,
  mountain,
  mysidianElder,
  namazuTrader,
  nibelheimAflame,
  ninjasBlades,
  noctisPrinceOfLucis,
  omegaHeartlessEvolution,
  operaLoveSong,
  overkill,
  paladinsArms,
  phantomTrain,
  phoenixDown,
  plains,
  poisonTheWaters,
  prishesWanderings,
  promptoArgentum,
  pupuUFO,
  qiqirnMerchant,
  queenBrahne,
  quinaQuGourmet,
  quistisTrepe,
  qutrubForayer,
  rabanastreRoyalCity,
  randomEncounter,
  raubahnBullOfAlaMhigo,
  reachTheHorizon,
  redMagesRapier,
  relentlessXATM092,
  relmsSketching,
  renoAndRude,
  resentfulRevelation,
  restorationMagic,
  retrieveTheEsper,
  rideTheShoopuf,
  ringOfTheLucii,
  rinoaHeartilly,
  rookTurret,
  rosaResoluteWhiteMage,
  rufusShinra,
  rydiasReturn,
  rydiaSummonerOfMist,
  sabotender,
  sagesNouliths,
  sahagin,
  samuraisKatana,
  sandworm,
  sazhKatzroy,
  sazhsChocobo,
  scorpionSentinel,
  seiferAlmasy,
  selfDestruct,
  sephirothsIntervention,
  sephirothFabledSOLDIER,
  sephirothPlanetsHeir,
  serahFarron,
  seymourFlux,
  shamblingCieth,
  shantottoTacticianMagician,
  sharlayanNationOfScholars,
  shinraReinforcements,
  sidequestCardCollection,
  sidequestCatchAFish,
  sidequestHuntTheMark,
  sidequestPlayBlitzball,
  sidequestRaiseAChocobo,
  sinSpirasPunishment,
  slashOfLight,
  sleepMagic,
  snowVilliers,
  sorceresssSchemes,
  squallSeeDMercenary,
  startingTown,
  stiltzkinMoogleMerchant,
  stolenUniform,
  stuckInSummonersSanctum,
  summonAnima,
  summonBahamut,
  summonBrynhildr,
  summonChocoMog,
  summonEsperRamuh,
  summonFatChocobo,
  summonFenrir,
  summonGFCerberus,
  summonGFIfrit,
  summonKnightsOfRound,
  summonLeviathan,
  summonPrimalGaruda,
  summonPrimalOdin,
  summonShiva,
  summonTitan,
  summonersGrimoire,
  suplex,
  swallowedByLeviathan,
  swamp,
  syncopate,
  tellahGreatSage,
  terraMagicalAdept,
  theCrystalsChosen,
  theDarknessCrystal,
  theEarthCrystal,
  theEmperorOfPalamecia,
  theFinalDays,
  theFireCrystal,
  theGoldSaucer,
  theLunarWhale,
  theMasamune,
  thePrimaVista,
  theRegalia,
  theWanderingMinstrel,
  theWaterCrystal,
  theWindCrystal,
  thiefsKnife,
  thunderMagic,
  tidusBlitzballStar,
  tifaLockhart,
  tifasLimitBreak,
  tonberry,
  torgalAFineHound,
  townGreeter,
  travelTheOverworld,
  travelingChocobo,
  trenoDarkCity,
  tripleTriad,
  ultima,
  ultimaWeapon,
  ultimaOriginOfOblivion,
  ultimeciaTemporalThreat,
  ultimeciaTimeSorceress,
  ultrosObnoxiousOctopus,
  undercityDireRat,
  unexpectedRequest,
  vaanStreetThief,
  valkyrieAerialUnit,
  vanilleCheerfulLCie,
  vaynesTreachery,
  vectorImperialCapital,
  venatHeartOfHydaelyn,
  vincentValentine,
  vincentsLimitBreak,
  viviOrnitier,
  warriorsSword,
  wastes,
  weaponsVendor,
  whiteAuracite,
  whiteMagesStaff,
  windurstFederationCenter,
  worldMap,
  xandeDarkMage,
  yshtolaRhul,
  youreNotAlone,
  yunaHopeOfSpira,
  zackFair,
  zanarkandAncientMetropolis,
  zellDincht,
  zenosYaeGalvus,
  zidaneTantalusThief,
  zodiarkUmbralGod
]

end Mtg.Engine.Catalog
