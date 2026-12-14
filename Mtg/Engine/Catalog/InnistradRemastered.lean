import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Innistrad Remastered catalog

Oracle characteristics for every unique playable card in
*Innistrad Remastered* (INR). Each new card is defined by its official
Gatherer Oracle text, and every rules line is modeled: no card keeps a line as
printed text. Reprints already defined in earlier catalog modules are reused
directly.

Source: Gatherer set `INR` (https://gatherer.wizards.com/sets/INR; 567 English
entries deduplicating to 297 unique playable Oracle cards: 50 reprints and 247
new cards, plus 41 transforming DFC back faces and 3 melded back faces in
`NamedMeldCard`). When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aberrantResearcher : CardDef :=
  fromOracle [
    "Aberrant Researcher",
    "{3}{U}",
    "Creature — Human Insect",
    "3/2",
    "Flying",
    "At the beginning of your upkeep, mill a card. If an instant or sorcery card was milled this way, transform this creature. (To mill a card, put the top card of your library into your graveyard.)",
    "//",
    "Perfected Form",
    "Creature — Insect Horror",
    "5/4",
    "Color indicator: Blue",
    "Flying"
  ]

def abundantMaw : CardDef :=
  fromOracle [
    "Abundant Maw",
    "{8}",
    "Creature — Eldrazi Leech",
    "6/4",
    "Emerge {6}{B} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, target opponent loses 3 life and you gain 3 life."
  ]

def aimHigh : CardDef :=
  fromOracle [
    "Aim High",
    "{1}{G}",
    "Instant",
    "Untap target creature. It gets +2/+2 and gains reach until end of turn."
  ]

def alchemistsGreeting : CardDef :=
  fromOracle [
    "Alchemist's Greeting",
    "{4}{R}",
    "Sorcery",
    "Alchemist's Greeting deals 4 damage to target creature.",
    "Madness {1}{R} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def ambitiousFarmhand : CardDef :=
  fromOracle [
    "Ambitious Farmhand",
    "{1}{W}",
    "Creature — Human Peasant",
    "1/1",
    "When this creature enters, you may search your library for a basic Plains card, reveal it, put it into your hand, then shuffle.",
    "Coven — {1}{W}{W}: Transform this creature. Activate only if you control three or more creatures with different powers.",
    "//",
    "Seasoned Cathar",
    "Creature — Human Knight",
    "3/3",
    "Color indicator: White",
    "Lifelink"
  ]

def ambushViper : CardDef :=
  fromOracle [
    "Ambush Viper",
    "{1}{G}",
    "Creature — Snake",
    "2/1",
    "Flash",
    "Deathtouch"
  ]

def angelsTomb : CardDef :=
  fromOracle [
    "Angel's Tomb",
    "{3}",
    "Artifact",
    "Whenever a creature you control enters, you may have this artifact become a 3/3 white Angel artifact creature with flying until end of turn."
  ]

def angelfireIgnition : CardDef :=
  fromOracle [
    "Angelfire Ignition",
    "{1}{R}{W}",
    "Sorcery",
    "Put two +1/+1 counters on target creature. It gains vigilance, trample, lifelink, indestructible, and haste until end of turn.",
    "Flashback {2}{R}{W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def angelicPurge : CardDef :=
  fromOracle [
    "Angelic Purge",
    "{2}{W}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a permanent.",
    "Exile target artifact, creature, or enchantment."
  ]

def apothecaryGeist : CardDef :=
  fromOracle [
    "Apothecary Geist",
    "{3}{W}",
    "Creature — Spirit",
    "2/3",
    "Flying",
    "When this creature enters, if you control another Spirit, you gain 3 life."
  ]

def archangelAvacyn : CardDef :=
  fromOracle [
    "Archangel Avacyn",
    "{3}{W}{W}",
    "Legendary Creature — Angel",
    "4/4",
    "Flash",
    "Flying, vigilance",
    "When Archangel Avacyn enters, creatures you control gain indestructible until end of turn.",
    "When a non-Angel creature you control dies, transform Archangel Avacyn at the beginning of the next upkeep.",
    "//",
    "Avacyn, the Purifier",
    "Legendary Creature — Angel",
    "6/5",
    "Color indicator: Red",
    "Flying",
    "When this creature transforms into Avacyn, the Purifier, it deals 3 damage to each other creature and each opponent."
  ]

def archghoulOfThraben : CardDef :=
  fromOracle [
    "Archghoul of Thraben",
    "{2}{B}",
    "Creature — Zombie Cleric",
    "3/2",
    "Whenever this creature or another Zombie you control dies, look at the top card of your library. If it's a Zombie card, you may reveal it and put it into your hand. If you don't put the card into your hand, you may put it into your graveyard."
  ]

def arlinnKord : CardDef :=
  fromOracle [
    "Arlinn Kord",
    "{2}{R}{G}",
    "Legendary Planeswalker — Arlinn",
    "Loyalty: 3",
    "+1: Until end of turn, up to one target creature gets +2/+2 and gains vigilance and haste.",
    "0: Create a 2/2 green Wolf creature token. Transform Arlinn Kord.",
    "//",
    "Arlinn, Embraced by the Moon",
    "Legendary Planeswalker — Arlinn",
    "Color indicator: Red, Green",
    "+1: Creatures you control get +1/+1 and gain trample until end of turn.",
    "−1: Arlinn deals 3 damage to any target. Transform Arlinn.",
    "−6: You get an emblem with \"Creatures you control have haste and '{T}: This creature deals damage equal to its power to any target.'\""
  ]

def asylumVisitor : CardDef :=
  fromOracle [
    "Asylum Visitor",
    "{1}{B}",
    "Creature — Vampire Wizard",
    "3/1",
    "At the beginning of each player's upkeep, if that player has no cards in hand, you draw a card and you lose 1 life.",
    "Madness {1}{B} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def avacynAngelOfHope : CardDef :=
  fromOracle [
    "Avacyn, Angel of Hope",
    "{5}{W}{W}{W}",
    "Legendary Creature — Angel",
    "8/8",
    "Flying, vigilance, indestructible",
    "Other permanents you control have indestructible."
  ]

def avacynianPriest : CardDef :=
  fromOracle [
    "Avacynian Priest",
    "{1}{W}",
    "Creature — Human Cleric",
    "1/2",
    "{1}, {T}: Tap target non-Human creature."
  ]

def balefireDragon : CardDef :=
  fromOracle [
    "Balefire Dragon",
    "{5}{R}{R}",
    "Creature — Dragon",
    "6/6",
    "Flying",
    "Whenever this creature deals combat damage to a player, it deals that much damage to each creature that player controls."
  ]

def battlegroundGeist : CardDef :=
  fromOracle [
    "Battleground Geist",
    "{4}{U}",
    "Creature — Spirit",
    "3/3",
    "Flying",
    "Other Spirit creatures you control get +1/+0."
  ]

def bedlamReveler : CardDef :=
  fromOracle [
    "Bedlam Reveler",
    "{6}{R}{R}",
    "Creature — Devil Horror",
    "3/4",
    "This spell costs {1} less to cast for each instant and sorcery card in your graveyard.",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "When this creature enters, discard your hand, then draw three cards."
  ]

def biolumeEgg : CardDef :=
  fromOracle [
    "Biolume Egg",
    "{2}{U}",
    "Creature — Serpent Egg",
    "0/4",
    "Defender",
    "When this creature enters, scry 2.",
    "When you sacrifice this creature, return it to the battlefield transformed under its owner's control at the beginning of the next end step.",
    "//",
    "Biolume Serpent",
    "Creature — Serpent",
    "4/4",
    "Color indicator: Blue",
    "Sacrifice two Islands: This creature can't be blocked this turn."
  ]

def bladestitchedSkaab : CardDef :=
  fromOracle [
    "Bladestitched Skaab",
    "{U}{B}",
    "Creature — Zombie Soldier",
    "2/3",
    "Other Zombies you control get +1/+0."
  ]

def blazingTorch : CardDef :=
  fromOracle [
    "Blazing Torch",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature can't be blocked by Vampires or Zombies.",
    "Equipped creature has \"{T}, Sacrifice Blazing Torch: Blazing Torch deals 2 damage to any target.\"",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def bloodMist : CardDef :=
  fromOracle [
    "Blood Mist",
    "{3}{R}",
    "Enchantment",
    "At the beginning of combat on your turn, target creature you control gains double strike until end of turn."
  ]

def bloodPetalCelebrant : CardDef :=
  fromOracle [
    "Blood Petal Celebrant",
    "{1}{R}",
    "Creature — Vampire",
    "2/1",
    "This creature has first strike as long as it's attacking.",
    "When this creature dies, create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")"
  ]

def bloodhallPriest : CardDef :=
  fromOracle [
    "Bloodhall Priest",
    "{2}{B}{R}",
    "Creature — Vampire Cleric",
    "4/4",
    "Whenever this creature enters or attacks, if you have no cards in hand, this creature deals 2 damage to any target.",
    "Madness {1}{B}{R} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def bloodlineKeeper : CardDef :=
  fromOracle [
    "Bloodline Keeper",
    "{2}{B}{B}",
    "Creature — Vampire",
    "3/3",
    "Flying",
    "{T}: Create a 2/2 black Vampire creature token with flying.",
    "{B}: Transform this creature. Activate only if you control five or more Vampires.",
    "//",
    "Lord of Lineage",
    "Creature — Vampire",
    "5/5",
    "Color indicator: Black",
    "Flying",
    "Other Vampire creatures you control get +2/+2.",
    "{T}: Create a 2/2 black Vampire creature token with flying."
  ]

def bloodmadVampire : CardDef :=
  fromOracle [
    "Bloodmad Vampire",
    "{2}{R}",
    "Creature — Vampire Berserker",
    "4/1",
    "Whenever this creature deals combat damage to a player, put a +1/+1 counter on it.",
    "Madness {1}{R} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def bloodtitheHarvester : CardDef :=
  fromOracle [
    "Bloodtithe Harvester",
    "{B}{R}",
    "Creature — Vampire",
    "3/2",
    "When this creature enters, create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")",
    "{T}, Sacrifice this creature: Target creature gets -X/-X until end of turn, where X is twice the number of Blood tokens you control. Activate only as a sorcery."
  ]

def boardedWindow : CardDef :=
  fromOracle [
    "Boarded Window",
    "{3}",
    "Artifact",
    "Creatures attacking you get -1/-0.",
    "At the beginning of each end step, if you were dealt 4 or more damage this turn, exile this artifact."
  ]

def borrowedHostility : CardDef :=
  fromOracle [
    "Borrowed Hostility",
    "{R}",
    "Instant",
    "Escalate {3} (Pay this cost for each mode chosen beyond the first.)",
    "Choose one or both —",
    "• Target creature gets +3/+0 until end of turn.",
    "• Target creature gains first strike until end of turn."
  ]

def boundByMoonsilver : CardDef :=
  fromOracle [
    "Bound by Moonsilver",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't attack, block, or transform.",
    "Sacrifice another permanent: Attach this Aura to target creature. Activate only as a sorcery and only once each turn."
  ]

def brambleWurm : CardDef :=
  fromOracle [
    "Bramble Wurm",
    "{6}{G}",
    "Creature — Wurm",
    "7/6",
    "Reach, trample",
    "When this creature enters, you gain 5 life.",
    "{2}{G}, Exile this card from your graveyard: You gain 5 life."
  ]

def brunaTheFadingLight : CardDef :=
  fromOracle [
    "Bruna, the Fading Light",
    "{5}{W}{W}",
    "Legendary Creature — Angel Horror",
    "5/7",
    "When you cast this spell, you may return target Angel or Human creature card from your graveyard to the battlefield.",
    "Flying, vigilance",
    "(Melds with Gisela, the Broken Blade.)"
  ]

def burningVengeance : CardDef :=
  fromOracle [
    "Burning Vengeance",
    "{2}{R}",
    "Enchantment",
    "Whenever you cast a spell from your graveyard, this enchantment deals 2 damage to any target."
  ]

def butcherGhoul : CardDef :=
  fromOracle [
    "Butcher Ghoul",
    "{1}{B}",
    "Creature — Zombie",
    "1/1",
    "Undying (When this creature dies, if it had no +1/+1 counters on it, return it to the battlefield under its owner's control with a +1/+1 counter on it.)"
  ]

def butchersCleaver : CardDef :=
  fromOracle [
    "Butcher's Cleaver",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+0.",
    "As long as equipped creature is a Human, it has lifelink.",
    "Equip {3}"
  ]

def cacklingCounterpart : CardDef :=
  fromOracle [
    "Cackling Counterpart",
    "{1}{U}{U}",
    "Instant",
    "Create a token that's a copy of target creature you control.",
    "Flashback {5}{U}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def captivatingVampire : CardDef :=
  fromOracle [
    "Captivating Vampire",
    "{1}{B}{B}",
    "Creature — Vampire",
    "2/2",
    "Other Vampire creatures you control get +1/+1.",
    "Tap five untapped Vampires you control: Gain control of target creature. It becomes a Vampire in addition to its other types."
  ]

def catharCommando : CardDef :=
  fromOracle [
    "Cathar Commando",
    "{1}{W}",
    "Creature — Human Soldier",
    "3/1",
    "Flash",
    "{1}, Sacrifice this creature: Destroy target artifact or enchantment."
  ]

def catharsCall : CardDef :=
  fromOracle [
    "Cathar's Call",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has vigilance and \"At the beginning of your end step, create a 1/1 white Human creature token.\""
  ]

def catharsCrusade : CardDef :=
  fromOracle [
    "Cathars' Crusade",
    "{3}{W}{W}",
    "Enchantment",
    "Whenever a creature you control enters, put a +1/+1 counter on each creature you control."
  ]

def chaliceOfLife : CardDef :=
  fromOracle [
    "Chalice of Life",
    "{3}",
    "Artifact",
    "{T}: You gain 1 life. Then if you have at least 10 life more than your starting life total, transform this artifact.",
    "//",
    "Chalice of Death",
    "Artifact",
    "{T}: Target player loses 5 life."
  ]

def chandraDressedToKill : CardDef :=
  fromOracle [
    "Chandra, Dressed to Kill",
    "{1}{R}{R}",
    "Legendary Planeswalker — Chandra",
    "Loyalty: 3",
    "+1: Add {R}. Chandra deals 1 damage to up to one target player or planeswalker.",
    "+1: Exile the top card of your library. If it's red, you may cast it this turn.",
    "−7: Exile the top five cards of your library. You may cast red spells from among them this turn. You get an emblem with \"Whenever you cast a red spell, this emblem deals X damage to any target, where X is the amount of mana spent to cast that spell.\""
  ]

def clearShot : CardDef :=
  fromOracle [
    "Clear Shot",
    "{2}{G}",
    "Instant",
    "Target creature you control gets +1/+1 until end of turn. It deals damage equal to its power to target creature you don't control."
  ]

def cobbledLancer : CardDef :=
  fromOracle [
    "Cobbled Lancer",
    "{U}",
    "Creature — Zombie Horse",
    "3/3",
    "As an additional cost to cast this spell, exile a creature card from your graveyard.",
    "{3}{U}, Exile this card from your graveyard: Draw a card."
  ]

def cobbledWings : CardDef :=
  fromOracle [
    "Cobbled Wings",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature has flying.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def collectiveBrutality : CardDef :=
  fromOracle [
    "Collective Brutality",
    "{1}{B}",
    "Sorcery",
    "Escalate—Discard a card. (Pay this cost for each mode chosen beyond the first.)",
    "Choose one or more —",
    "• Target opponent reveals their hand. You choose an instant or sorcery card from it. That player discards that card.",
    "• Target creature gets -2/-2 until end of turn.",
    "• Target opponent loses 2 life and you gain 2 life."
  ]

def collectiveDefiance : CardDef :=
  fromOracle [
    "Collective Defiance",
    "{1}{R}{R}",
    "Sorcery",
    "Escalate {1} (Pay this cost for each mode chosen beyond the first.)",
    "Choose one or more —",
    "• Target player discards all the cards in their hand, then draws that many cards.",
    "• Collective Defiance deals 4 damage to target creature.",
    "• Collective Defiance deals 3 damage to target opponent or planeswalker."
  ]

def compellingDeterrence : CardDef :=
  fromOracle [
    "Compelling Deterrence",
    "{1}{U}",
    "Instant",
    "Return target nonland permanent to its owner's hand. Then that player discards a card if you control a Zombie."
  ]

def conduitOfStorms : CardDef :=
  fromOracle [
    "Conduit of Storms",
    "{2}{R}",
    "Creature — Werewolf Horror",
    "2/3",
    "Whenever this creature attacks, add {R} at the beginning of your next main phase this turn.",
    "{3}{R}{R}: Transform this creature.",
    "//",
    "Conduit of Emrakul",
    "Creature — Eldrazi Werewolf",
    "5/4",
    "Whenever this creature attacks, add {C}{C} at the beginning of your next main phase this turn."
  ]

def covetousCastaway : CardDef :=
  fromOracle [
    "Covetous Castaway",
    "{1}{U}",
    "Creature — Human",
    "1/3",
    "When this creature dies, mill three cards. (Put the top three cards of your library into your graveyard.)",
    "Disturb {3}{U}{U} (You may cast this card from your graveyard transformed for its disturb cost.)",
    "//",
    "Ghostly Castigator",
    "Creature — Spirit",
    "3/4",
    "Color indicator: Blue",
    "Flying",
    "When this creature enters, you may shuffle up to three target cards from your graveyard into your library.",
    "If Ghostly Castigator would be put into a graveyard from anywhere, exile it instead."
  ]

def crawlFromTheCellar : CardDef :=
  fromOracle [
    "Crawl from the Cellar",
    "{B}",
    "Sorcery",
    "Return target creature card from your graveyard to your hand. Put a +1/+1 counter on up to one target Zombie you control.",
    "Flashback {3}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def crusaderOfOdric : CardDef :=
  fromOracle [
    "Crusader of Odric",
    "{2}{W}",
    "Creature — Human Soldier",
    "*/*",
    "Crusader of Odric's power and toughness are each equal to the number of creatures you control."
  ]

def cryptolithFragment : CardDef :=
  fromOracle [
    "Cryptolith Fragment",
    "{3}",
    "Artifact",
    "This artifact enters tapped.",
    "{T}: Add one mana of any color. Each player loses 1 life.",
    "At the beginning of your upkeep, if each player has 10 or less life, transform this artifact.",
    "//",
    "Aurora of Emrakul",
    "Creature — Eldrazi Reflection",
    "1/4",
    "Flying, deathtouch",
    "Whenever this creature attacks, each opponent loses 3 life."
  ]

def cryptolithRite : CardDef :=
  fromOracle [
    "Cryptolith Rite",
    "{1}{G}",
    "Enchantment",
    "Creatures you control have \"{T}: Add one mana of any color.\""
  ]

def cultivatorColossus : CardDef :=
  fromOracle [
    "Cultivator Colossus",
    "{4}{G}{G}{G}",
    "Creature — Plant Beast",
    "*/*",
    "Trample",
    "Cultivator Colossus's power and toughness are each equal to the number of lands you control.",
    "When this creature enters, you may put a land card from your hand onto the battlefield tapped. If you do, draw a card and repeat this process."
  ]

def dauntlessCathar : CardDef :=
  fromOracle [
    "Dauntless Cathar",
    "{2}{W}",
    "Creature — Human Soldier",
    "3/2",
    "{1}{W}, Exile this card from your graveyard: Create a 1/1 white Spirit creature token with flying. Activate only as a sorcery."
  ]

def dawnhartDisciple : CardDef :=
  fromOracle [
    "Dawnhart Disciple",
    "{1}{G}",
    "Creature — Human Warlock",
    "2/2",
    "Whenever another Human you control enters, this creature gets +1/+1 until end of turn."
  ]

def deadeyeNavigator : CardDef :=
  fromOracle [
    "Deadeye Navigator",
    "{4}{U}{U}",
    "Creature — Spirit",
    "5/5",
    "Soulbond (You may pair this creature with another unpaired creature when either enters. They remain paired for as long as you control both of them.)",
    "As long as Deadeye Navigator is paired with another creature, each of those creatures has \"{1}{U}: Exile this creature, then return it to the battlefield under your control.\""
  ]

def deadlyAllure : CardDef :=
  fromOracle [
    "Deadly Allure",
    "{B}",
    "Sorcery",
    "Target creature gains deathtouch until end of turn and must be blocked this turn if able.",
    "Flashback {G} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def decimatorOfTheProvinces : CardDef :=
  fromOracle [
    "Decimator of the Provinces",
    "{10}",
    "Creature — Eldrazi Boar",
    "7/7",
    "Emerge {6}{G}{G}{G} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, creatures you control get +2/+2 and gain trample until end of turn.",
    "Trample, haste"
  ]

def delverOfSecrets : CardDef :=
  fromOracle [
    "Delver of Secrets",
    "{U}",
    "Creature — Human Wizard",
    "1/1",
    "At the beginning of your upkeep, look at the top card of your library. You may reveal that card. If an instant or sorcery card is revealed this way, transform this creature.",
    "//",
    "Insectile Aberration",
    "Creature — Human Insect",
    "3/2",
    "Color indicator: Blue",
    "Flying"
  ]

def demonicTaskmaster : CardDef :=
  fromOracle [
    "Demonic Taskmaster",
    "{2}{B}",
    "Creature — Demon",
    "4/3",
    "Flying",
    "At the beginning of your upkeep, sacrifice a creature other than this creature."
  ]

def demonmailHauberk : CardDef :=
  fromOracle [
    "Demonmail Hauberk",
    "{4}",
    "Artifact — Equipment",
    "Equipped creature gets +4/+2.",
    "Equip—Sacrifice a creature."
  ]

def derangedAssistant : CardDef :=
  fromOracle [
    "Deranged Assistant",
    "{1}{U}",
    "Creature — Human Wizard",
    "1/1",
    "{T}, Mill a card: Add {C}. (Activate only as an instant. To mill a card, put the top card of your library into your graveyard.)"
  ]

def desperateFarmer : CardDef :=
  fromOracle [
    "Desperate Farmer",
    "{2}{B}",
    "Creature — Human Peasant",
    "2/2",
    "Lifelink",
    "When another creature you control dies, transform this creature.",
    "//",
    "Depraved Harvester",
    "Creature — Human Knight",
    "4/3",
    "Color indicator: Black",
    "Lifelink"
  ]

def distendedMindbender : CardDef :=
  fromOracle [
    "Distended Mindbender",
    "{8}",
    "Creature — Eldrazi Insect",
    "5/5",
    "Emerge {5}{B}{B} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, target opponent reveals their hand. You choose from it a nonland card with mana value 3 or less and a card with mana value 4 or greater. That player discards those cards."
  ]

def docentOfPerfection : CardDef :=
  fromOracle [
    "Docent of Perfection",
    "{3}{U}{U}",
    "Creature — Insect Horror",
    "5/4",
    "Flying",
    "Whenever you cast an instant or sorcery spell, create a 1/1 blue Human Wizard creature token. Then if you control three or more Wizards, transform this creature.",
    "//",
    "Final Iteration",
    "Creature — Eldrazi Insect",
    "6/5",
    "Flying",
    "Wizards you control get +2/+1 and have flying.",
    "Whenever you cast an instant or sorcery spell, create a 1/1 blue Human Wizard creature token."
  ]

def drogskolShieldmate : CardDef :=
  fromOracle [
    "Drogskol Shieldmate",
    "{2}{W}",
    "Creature — Spirit Soldier",
    "2/3",
    "Flash",
    "When this creature enters, other creatures you control get +0/+1 until end of turn."
  ]

def drunauCorpseTrawler : CardDef :=
  fromOracle [
    "Drunau Corpse Trawler",
    "{3}{U}",
    "Creature — Zombie",
    "1/1",
    "When this creature enters, create a 2/2 black Zombie creature token.",
    "{2}{B}: Target Zombie gains deathtouch until end of turn."
  ]

def duelForDominance : CardDef :=
  fromOracle [
    "Duel for Dominance",
    "{1}{G}",
    "Instant",
    "Coven — Choose target creature you control and target creature you don't control. If you control three or more creatures with different powers, put a +1/+1 counter on the chosen creature you control. Then the chosen creatures fight each other. (Each deals damage equal to its power to the other.)"
  ]

def duskwatchRecruiter : CardDef :=
  fromOracle [
    "Duskwatch Recruiter",
    "{1}{G}",
    "Creature — Human Warrior Werewolf",
    "2/2",
    "{2}{G}: Look at the top three cards of your library. You may reveal a creature card from among them and put it into your hand. Put the rest on the bottom of your library in any order.",
    "At the beginning of each upkeep, if no spells were cast last turn, transform this creature.",
    "//",
    "Krallenhorde Howler",
    "Creature — Werewolf",
    "3/3",
    "Color indicator: Green",
    "Creature spells you cast cost {1} less to cast.",
    "At the beginning of each upkeep, if a player cast two or more spells last turn, transform this creature."
  ]

def eatenAlive : CardDef :=
  fromOracle [
    "Eaten Alive",
    "{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature or pay {3}{B}.",
    "Exile target creature or planeswalker."
  ]

def eccentricFarmer : CardDef :=
  fromOracle [
    "Eccentric Farmer",
    "{2}{G}",
    "Creature — Human Peasant",
    "2/3",
    "When this creature enters, mill three cards, then you may return a land card from your graveyard to your hand. (To mill three cards, put the top three cards of your library into your graveyard.)"
  ]

def ecstaticAwakener : CardDef :=
  fromOracle [
    "Ecstatic Awakener",
    "{B}",
    "Creature — Human Wizard",
    "1/1",
    "{2}{B}, Sacrifice another creature: Draw a card, then transform this creature. Activate only once each turn.",
    "//",
    "Awoken Demon",
    "Creature — Demon",
    "4/4",
    "Color indicator: Black"
  ]

def edgarMarkov : CardDef :=
  fromOracle [
    "Edgar Markov",
    "{3}{R}{W}{B}",
    "Legendary Creature — Vampire Knight",
    "4/4",
    "Eminence — Whenever you cast another Vampire spell, if Edgar is in the command zone or on the battlefield, create a 1/1 black Vampire creature token.",
    "First strike, haste",
    "Whenever Edgar attacks, put a +1/+1 counter on each Vampire you control."
  ]

def edgarsAwakening : CardDef :=
  fromOracle [
    "Edgar's Awakening",
    "{3}{B}{B}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield.",
    "When you discard this card, you may pay {B}. When you do, return target creature card from your graveyard to your hand."
  ]

def elderDeepFiend : CardDef :=
  fromOracle [
    "Elder Deep-Fiend",
    "{8}",
    "Creature — Eldrazi Octopus",
    "5/6",
    "Flash",
    "Emerge {5}{U}{U} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, tap up to four target permanents."
  ]

def eldritchEvolution : CardDef :=
  fromOracle [
    "Eldritch Evolution",
    "{1}{G}{G}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Search your library for a creature card with mana value X or less, where X is 2 plus the sacrificed creature's mana value. Put that card onto the battlefield, then shuffle. Exile Eldritch Evolution."
  ]

def emrakulThePromisedEnd : CardDef :=
  fromOracle [
    "Emrakul, the Promised End",
    "{13}",
    "Legendary Creature — Eldrazi",
    "13/13",
    "This spell costs {1} less to cast for each card type among cards in your graveyard.",
    "When you cast this spell, you gain control of target opponent during that player's next turn. After that turn, that player takes an extra turn.",
    "Flying, trample, protection from instants"
  ]

def epitaphGolem : CardDef :=
  fromOracle [
    "Epitaph Golem",
    "{5}",
    "Artifact Creature — Golem",
    "3/5",
    "{2}: Put target card from your graveyard on the bottom of your library."
  ]

def essenceFlux : CardDef :=
  fromOracle [
    "Essence Flux",
    "{U}",
    "Instant",
    "Exile target creature you control, then return that card to the battlefield under its owner's control. If it's a Spirit, put a +1/+1 counter on it."
  ]

def faithUnbroken : CardDef :=
  fromOracle [
    "Faith Unbroken",
    "{3}{W}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "When this Aura enters, exile target creature an opponent controls until this Aura leaves the battlefield.",
    "Enchanted creature gets +2/+2."
  ]

def falkenrathGorger : CardDef :=
  fromOracle [
    "Falkenrath Gorger",
    "{R}",
    "Creature — Vampire Berserker",
    "2/1",
    "Each Vampire creature card you own that isn't on the battlefield has madness. The madness cost is equal to its mana cost. (If you discard a card with madness, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def falkenrathTorturer : CardDef :=
  fromOracle [
    "Falkenrath Torturer",
    "{2}{B}",
    "Creature — Vampire",
    "2/1",
    "Sacrifice a creature: This creature gains flying until end of turn. If the sacrificed creature was a Human, put a +1/+1 counter on this creature."
  ]

def festerhideBoar : CardDef :=
  fromOracle [
    "Festerhide Boar",
    "{3}{G}",
    "Creature — Boar",
    "3/3",
    "Trample",
    "Morbid — This creature enters with two +1/+1 counters on it if a creature died this turn."
  ]

def festivalCrasher : CardDef :=
  fromOracle [
    "Festival Crasher",
    "{1}{R}",
    "Creature — Devil",
    "1/3",
    "Whenever you cast an instant or sorcery spell, this creature gets +2/+0 until end of turn."
  ]

def fieryTemper : CardDef :=
  fromOracle [
    "Fiery Temper",
    "{1}{R}{R}",
    "Instant",
    "Fiery Temper deals 3 damage to any target.",
    "Madness {R} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def fleshtaker : CardDef :=
  fromOracle [
    "Fleshtaker",
    "{W}{B}",
    "Creature — Human Assassin",
    "2/2",
    "Whenever you sacrifice another creature, you gain 1 life and scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "{1}, Sacrifice another creature: This creature gets +2/+2 until end of turn."
  ]

def furybladeVampire : CardDef :=
  fromOracle [
    "Furyblade Vampire",
    "{1}{R}",
    "Creature — Vampire Berserker",
    "1/2",
    "Trample",
    "At the beginning of combat on your turn, you may discard a card. If you do, this creature gets +3/+0 until end of turn."
  ]

def galvanicJuggernaut : CardDef :=
  fromOracle [
    "Galvanic Juggernaut",
    "{4}",
    "Artifact Creature — Juggernaut",
    "5/5",
    "This creature attacks each combat if able.",
    "This creature doesn't untap during your untap step.",
    "Whenever another creature dies, untap this creature."
  ]

def garrukRelentless : CardDef :=
  fromOracle [
    "Garruk Relentless",
    "{3}{G}",
    "Legendary Planeswalker — Garruk",
    "Loyalty: 3",
    "When Garruk has two or fewer loyalty counters on him, transform him.",
    "0: Garruk deals 3 damage to target creature. That creature deals damage equal to its power to him.",
    "0: Create a 2/2 green Wolf creature token.",
    "//",
    "Garruk, the Veil-Cursed",
    "Legendary Planeswalker — Garruk",
    "Color indicator: Black, Green",
    "+1: Create a 1/1 black Wolf creature token with deathtouch.",
    "−1: Sacrifice a creature. If you do, search your library for a creature card, reveal it, put it into your hand, then shuffle.",
    "−3: Creatures you control gain trample and get +X/+X until end of turn, where X is the number of creature cards in your graveyard."
  ]

def gatherTheTownsfolk : CardDef :=
  fromOracle [
    "Gather the Townsfolk",
    "{1}{W}",
    "Sorcery",
    "Create two 1/1 white Human creature tokens.",
    "Fateful hour — If you have 5 or less life, create five of those tokens instead."
  ]

def geierReachBandit : CardDef :=
  fromOracle [
    "Geier Reach Bandit",
    "{2}{R}",
    "Creature — Human Rogue Werewolf",
    "3/2",
    "Haste",
    "At the beginning of each upkeep, if no spells were cast last turn, transform this creature.",
    "//",
    "Vildin-Pack Alpha",
    "Creature — Werewolf",
    "4/3",
    "Color indicator: Red",
    "Whenever a Werewolf you control enters, you may transform it.",
    "At the beginning of each upkeep, if a player cast two or more spells last turn, transform this creature."
  ]

def geistcatchersRig : CardDef :=
  fromOracle [
    "Geistcatcher's Rig",
    "{6}",
    "Artifact Creature — Construct",
    "4/5",
    "When this creature enters, you may have it deal 4 damage to target creature with flying."
  ]

def geistlightSnare : CardDef :=
  fromOracle [
    "Geistlight Snare",
    "{2}{U}",
    "Instant",
    "This spell costs {1} less to cast if you control a Spirit. It also costs {1} less to cast if you control an enchantment.",
    "Counter target spell unless its controller pays {3}."
  ]

def ghoulishProcession : CardDef :=
  fromOracle [
    "Ghoulish Procession",
    "{1}{B}",
    "Enchantment",
    "Whenever one or more nontoken creatures die, create a 2/2 black Zombie creature token with decayed. This ability triggers only once each turn. (A creature with decayed can't block. When it attacks, sacrifice it at end of combat.)"
  ]

def ghoultree : CardDef :=
  fromOracle [
    "Ghoultree",
    "{7}{G}",
    "Creature — Zombie Treefolk",
    "10/10",
    "This spell costs {1} less to cast for each creature card in your graveyard."
  ]

def gisaAndGeralf : CardDef :=
  fromOracle [
    "Gisa and Geralf",
    "{2}{U}{B}",
    "Legendary Creature — Human Wizard",
    "4/4",
    "When Gisa and Geralf enters, mill four cards.",
    "Once during each of your turns, you may cast a Zombie creature spell from your graveyard."
  ]

def gisasBidding : CardDef :=
  fromOracle [
    "Gisa's Bidding",
    "{2}{B}{B}",
    "Sorcery",
    "Create two 2/2 black Zombie creature tokens.",
    "Madness {2}{B} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def giselaTheBrokenBlade : CardDef :=
  fromOracle [
    "Gisela, the Broken Blade",
    "{2}{W}{W}",
    "Legendary Creature — Angel Horror",
    "4/3",
    "Flying, first strike, lifelink",
    "At the beginning of your end step, if you both own and control Gisela and a creature named Bruna, the Fading Light, exile them, then meld them into Brisela, Voice of Nightmares."
  ]

def gluttonousGuest : CardDef :=
  fromOracle [
    "Gluttonous Guest",
    "{2}{B}",
    "Creature — Vampire",
    "1/4",
    "When this creature enters, create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")",
    "Whenever you sacrifice a Blood token, you gain 1 life."
  ]

def grafRats : CardDef :=
  fromOracle [
    "Graf Rats",
    "{1}{B}",
    "Creature — Rat",
    "2/1",
    "At the beginning of combat on your turn, if you both own and control this creature and a creature named Midnight Scavengers, exile them, then meld them into Chittering Host."
  ]

def grimgrinCorpseBorn : CardDef :=
  fromOracle [
    "Grimgrin, Corpse-Born",
    "{3}{U}{B}",
    "Legendary Creature — Zombie Warrior",
    "5/5",
    "Grimgrin enters tapped and doesn't untap during your untap step.",
    "Sacrifice another creature: Untap Grimgrin and put a +1/+1 counter on it.",
    "Whenever Grimgrin attacks, destroy target creature defending player controls, then put a +1/+1 counter on Grimgrin."
  ]

def griselbrand : CardDef :=
  fromOracle [
    "Griselbrand",
    "{4}{B}{B}{B}{B}",
    "Legendary Creature — Demon",
    "7/7",
    "Flying, lifelink",
    "Pay 7 life: Draw seven cards."
  ]

def grizzledAngler : CardDef :=
  fromOracle [
    "Grizzled Angler",
    "{2}{U}",
    "Creature — Human",
    "2/3",
    "{T}: Mill two cards. Then if there is a colorless creature card in your graveyard, transform this creature. (To mill two cards, put the top two cards of your library into your graveyard.)",
    "//",
    "Grisly Anglerfish",
    "Creature — Eldrazi Fish",
    "4/5",
    "{6}: Creatures your opponents control attack this turn if able."
  ]

def grizzlyGhoul : CardDef :=
  fromOracle [
    "Grizzly Ghoul",
    "{2}{B}{G}",
    "Creature — Zombie Bear",
    "4/3",
    "Trample",
    "This creature enters with a +1/+1 counter on it for each creature that died this turn."
  ]

def gryffsBoon : CardDef :=
  fromOracle [
    "Gryff's Boon",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+0 and has flying.",
    "{3}{W}: Return this card from your graveyard to the battlefield attached to target creature. Activate only as a sorcery."
  ]

def guardianOfPilgrims : CardDef :=
  fromOracle [
    "Guardian of Pilgrims",
    "{1}{W}",
    "Creature — Spirit Cleric",
    "2/2",
    "When this creature enters, target creature gets +1/+1 until end of turn."
  ]

def hamletCaptain : CardDef :=
  fromOracle [
    "Hamlet Captain",
    "{1}{G}",
    "Creature — Human Warrior",
    "2/2",
    "Whenever this creature attacks or blocks, other Humans you control get +1/+1 until end of turn."
  ]

def hanweirBattlements : CardDef :=
  fromOracle [
    "Hanweir Battlements",
    "Land",
    "{T}: Add {C}.",
    "{R}, {T}: Target creature gains haste until end of turn.",
    "{3}{R}{R}, {T}: If you both own and control this land and a creature named Hanweir Garrison, exile them, then meld them into Hanweir, the Writhing Township."
  ]

def hanweirGarrison : CardDef :=
  fromOracle [
    "Hanweir Garrison",
    "{2}{R}",
    "Creature — Human Soldier",
    "2/3",
    "Whenever this creature attacks, create two 1/1 red Human creature tokens that are tapped and attacking.",
    "(Melds with Hanweir Battlements.)"
  ]

def hanweirWatchkeep : CardDef :=
  fromOracle [
    "Hanweir Watchkeep",
    "{2}{R}",
    "Creature — Human Warrior Werewolf",
    "1/5",
    "Defender",
    "At the beginning of each upkeep, if no spells were cast last turn, transform this creature.",
    "//",
    "Bane of Hanweir",
    "Creature — Werewolf",
    "5/5",
    "Color indicator: Red",
    "This creature attacks each combat if able.",
    "At the beginning of each upkeep, if a player cast two or more spells last turn, transform this creature."
  ]

def harvestHand : CardDef :=
  fromOracle [
    "Harvest Hand",
    "{3}",
    "Artifact Creature — Scarecrow",
    "2/2",
    "When this creature dies, return it to the battlefield transformed under your control.",
    "//",
    "Scrounged Scythe",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "As long as equipped creature is a Human, it has menace. (It can't be blocked except by two or more creatures.)",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def hauntedDead : CardDef :=
  fromOracle [
    "Haunted Dead",
    "{3}{B}",
    "Creature — Zombie",
    "2/2",
    "When this creature enters, create a 1/1 white Spirit creature token with flying.",
    "{1}{B}, Discard two cards: Return this card from your graveyard to the battlefield tapped."
  ]

def heartlessSummoning : CardDef :=
  fromOracle [
    "Heartless Summoning",
    "{1}{B}",
    "Enchantment",
    "Creature spells you cast cost {2} less to cast.",
    "Creatures you control get -1/-1."
  ]

def helvault : CardDef :=
  fromOracle [
    "Helvault",
    "{3}",
    "Legendary Artifact",
    "{1}, {T}: Exile target creature you control.",
    "{7}, {T}: Exile target creature you don't control.",
    "When Helvault is put into a graveyard from the battlefield, return all cards exiled with it to the battlefield under their owners' control."
  ]

def hermitDruid : CardDef :=
  fromOracle [
    "Hermit Druid",
    "{1}{G}",
    "Creature — Human Druid",
    "1/1",
    "{G}, {T}: Reveal cards from the top of your library until you reveal a basic land card. Put that card into your hand and all other cards revealed this way into your graveyard."
  ]

def hinterlandLogger : CardDef :=
  fromOracle [
    "Hinterland Logger",
    "{1}{G}",
    "Creature — Human Werewolf",
    "2/1",
    "At the beginning of each upkeep, if no spells were cast last turn, transform this creature.",
    "//",
    "Timber Shredder",
    "Creature — Werewolf",
    "4/2",
    "Color indicator: Green",
    "Trample",
    "At the beginning of each upkeep, if a player cast two or more spells last turn, transform this creature."
  ]

def honeymoonHearse : CardDef :=
  fromOracle [
    "Honeymoon Hearse",
    "{2}{R}",
    "Artifact — Vehicle",
    "5/5",
    "Trample",
    "Tap two untapped creatures you control: This Vehicle becomes an artifact creature until end of turn."
  ]

def hopefulInitiate : CardDef :=
  fromOracle [
    "Hopeful Initiate",
    "{W}",
    "Creature — Human Warlock",
    "1/2",
    "Training (Whenever this creature attacks with another creature with greater power, put a +1/+1 counter on this creature.)",
    "{2}{W}, Remove two +1/+1 counters from among creatures you control: Destroy target artifact or enchantment."
  ]

def howlpackResurgence : CardDef :=
  fromOracle [
    "Howlpack Resurgence",
    "{2}{G}",
    "Enchantment",
    "Flash",
    "Each creature you control that's a Wolf or a Werewolf gets +1/+1 and has trample."
  ]

def hungryRidgewolf : CardDef :=
  fromOracle [
    "Hungry Ridgewolf",
    "{1}{R}",
    "Creature — Wolf",
    "2/2",
    "As long as you control another Wolf or Werewolf, this creature gets +1/+0 and has trample."
  ]

def huntmasterOfTheFells : CardDef :=
  fromOracle [
    "Huntmaster of the Fells",
    "{2}{R}{G}",
    "Creature — Human Werewolf",
    "2/2",
    "Whenever this creature enters or transforms into Huntmaster of the Fells, create a 2/2 green Wolf creature token and you gain 2 life.",
    "At the beginning of each upkeep, if no spells were cast last turn, transform this creature.",
    "//",
    "Ravager of the Fells",
    "Creature — Werewolf",
    "4/4",
    "Color indicator: Red, Green",
    "Trample",
    "Whenever this creature transforms into Ravager of the Fells, it deals 2 damage to target opponent or planeswalker and 2 damage to up to one target creature that player or that planeswalker's controller controls.",
    "At the beginning of each upkeep, if a player cast two or more spells last turn, transform this creature."
  ]

def indulgentAristocrat : CardDef :=
  fromOracle [
    "Indulgent Aristocrat",
    "{B}",
    "Creature — Vampire Noble",
    "1/1",
    "Lifelink",
    "{2}, Sacrifice a creature: Put a +1/+1 counter on each Vampire you control."
  ]

def inspiringCaptain : CardDef :=
  fromOracle [
    "Inspiring Captain",
    "{3}{W}",
    "Creature — Human Knight",
    "3/3",
    "When this creature enters, creatures you control get +1/+1 until end of turn."
  ]

def intangibleVirtue : CardDef :=
  fromOracle [
    "Intangible Virtue",
    "{1}{W}",
    "Enchantment",
    "Creature tokens you control get +1/+1 and have vigilance."
  ]

def intrepidProvisioner : CardDef :=
  fromOracle [
    "Intrepid Provisioner",
    "{3}{G}",
    "Creature — Human Scout",
    "3/3",
    "Trample",
    "When this creature enters, another target Human you control gets +2/+2 until end of turn."
  ]

def invasionOfInnistrad : CardDef :=
  fromOracle [
    "Invasion of Innistrad",
    "{2}{B}{B}",
    "Battle — Siege",
    "Defense: 5",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "Flash",
    "When this Siege enters, target creature an opponent controls gets -13/-13 until end of turn.",
    "//",
    "Deluge of the Dead",
    "Enchantment",
    "Color indicator: Black",
    "When this enchantment enters, create two 2/2 black Zombie creature tokens.",
    "{2}{B}: Exile target card from a graveyard. If it was a creature card, create a 2/2 black Zombie creature token."
  ]

def itOfTheHorridSwarm : CardDef :=
  fromOracle [
    "It of the Horrid Swarm",
    "{8}",
    "Creature — Eldrazi Insect",
    "4/4",
    "Emerge {6}{G} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, create two 1/1 green Insect creature tokens."
  ]

def jaceUnravelerOfSecrets : CardDef :=
  fromOracle [
    "Jace, Unraveler of Secrets",
    "{3}{U}{U}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 5",
    "+1: Scry 1, then draw a card.",
    "−2: Return target creature to its owner's hand.",
    "−8: You get an emblem with \"Whenever an opponent casts their first spell each turn, counter that spell.\""
  ]

def killingWave : CardDef :=
  fromOracle [
    "Killing Wave",
    "{X}{B}",
    "Sorcery",
    "For each creature, its controller sacrifices it unless they pay X life."
  ]

def kruinOutlaw : CardDef :=
  fromOracle [
    "Kruin Outlaw",
    "{1}{R}{R}",
    "Creature — Human Rogue Werewolf",
    "2/2",
    "First strike",
    "At the beginning of each upkeep, if no spells were cast last turn, transform this creature.",
    "//",
    "Terror of Kruin Pass",
    "Creature — Werewolf",
    "3/3",
    "Color indicator: Red",
    "Double strike",
    "Werewolves you control have menace. (A creature with menace can't be blocked except by two or more creatures.)",
    "At the beginning of each upkeep, if a player cast two or more spells last turn, transform this creature."
  ]

def lanternBearer : CardDef :=
  fromOracle [
    "Lantern Bearer",
    "{U}",
    "Creature — Spirit",
    "1/1",
    "Flying",
    "Disturb {2}{U} (You may cast this card from your graveyard transformed for its disturb cost.)",
    "//",
    "Lanterns' Lift",
    "Enchantment — Aura",
    "Color indicator: Blue",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has flying.",
    "If Lanterns' Lift would be put into a graveyard from anywhere, exile it instead."
  ]

def liesaForgottenArchangel : CardDef :=
  fromOracle [
    "Liesa, Forgotten Archangel",
    "{2}{W}{W}{B}",
    "Legendary Creature — Angel",
    "4/5",
    "Flying, lifelink",
    "Whenever another nontoken creature you control dies, return that card to its owner's hand at the beginning of the next end step.",
    "If a creature an opponent controls would die, exile it instead."
  ]

def lightningAxe : CardDef :=
  fromOracle [
    "Lightning Axe",
    "{R}",
    "Instant",
    "As an additional cost to cast this spell, discard a card or pay {5}.",
    "Lightning Axe deals 5 damage to target creature."
  ]

def lightningMauler : CardDef :=
  fromOracle [
    "Lightning Mauler",
    "{1}{R}",
    "Creature — Human Berserker",
    "2/1",
    "Soulbond (You may pair this creature with another unpaired creature when either enters. They remain paired for as long as you control both of them.)",
    "As long as this creature is paired with another creature, both creatures have haste."
  ]

def lilianaOfTheVeil : CardDef :=
  fromOracle [
    "Liliana of the Veil",
    "{1}{B}{B}",
    "Legendary Planeswalker — Liliana",
    "Loyalty: 3",
    "+1: Each player discards a card.",
    "−2: Target player sacrifices a creature.",
    "−6: Separate all permanents target player controls into two piles. That player sacrifices all permanents in the pile of their choice."
  ]

def lumberknot : CardDef :=
  fromOracle [
    "Lumberknot",
    "{2}{G}{G}",
    "Creature — Treefolk",
    "1/1",
    "Hexproof (This creature can't be the target of spells or abilities your opponents control.)",
    "Whenever a creature dies, put a +1/+1 counter on this creature."
  ]

def lunarchMantle : CardDef :=
  fromOracle [
    "Lunarch Mantle",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and has \"{1}, Sacrifice a permanent: This creature gains flying until end of turn.\""
  ]

def lunarchVeteran : CardDef :=
  fromOracle [
    "Lunarch Veteran",
    "{W}",
    "Creature — Human Cleric",
    "1/1",
    "Whenever another creature you control enters, you gain 1 life.",
    "Disturb {1}{W} (You may cast this card from your graveyard transformed for its disturb cost.)",
    "//",
    "Luminous Phantom",
    "Creature — Spirit Cleric",
    "1/1",
    "Color indicator: White",
    "Flying",
    "Whenever another creature you control leaves the battlefield, you gain 1 life.",
    "If Luminous Phantom would be put into a graveyard from anywhere, exile it instead."
  ]

def lupinePrototype : CardDef :=
  fromOracle [
    "Lupine Prototype",
    "{2}",
    "Artifact Creature — Wolf Construct",
    "5/5",
    "This creature can't attack or block unless a player has no cards in hand."
  ]

def maelstromPulse : CardDef :=
  fromOracle [
    "Maelstrom Pulse",
    "{1}{B}{G}",
    "Sorcery",
    "Destroy target nonland permanent and all other permanents with the same name as that permanent."
  ]

def makeshiftMauler : CardDef :=
  fromOracle [
    "Makeshift Mauler",
    "{3}{U}",
    "Creature — Zombie Horror",
    "4/5",
    "As an additional cost to cast this spell, exile a creature card from your graveyard."
  ]

def markovWaltzer : CardDef :=
  fromOracle [
    "Markov Waltzer",
    "{2}{R}{W}",
    "Creature — Vampire",
    "1/3",
    "Flying, haste",
    "At the beginning of combat on your turn, up to two target creatures you control each get +1/+0 until end of turn."
  ]

def massHysteria : CardDef :=
  fromOracle [
    "Mass Hysteria",
    "{R}",
    "Enchantment",
    "All creatures have haste."
  ]

def mausoleumGuard : CardDef :=
  fromOracle [
    "Mausoleum Guard",
    "{3}{W}",
    "Creature — Human Scout",
    "2/2",
    "When this creature dies, create two 1/1 white Spirit creature tokens with flying."
  ]

def mausoleumWanderer : CardDef :=
  fromOracle [
    "Mausoleum Wanderer",
    "{U}",
    "Creature — Spirit",
    "1/1",
    "Flying",
    "Whenever another Spirit you control enters, this creature gets +1/+1 until end of turn.",
    "Sacrifice this creature: Counter target instant or sorcery spell unless its controller pays {X}, where X is this creature's power."
  ]

def mayorOfAvabruck : CardDef :=
  fromOracle [
    "Mayor of Avabruck",
    "{1}{G}",
    "Creature — Human Advisor Werewolf",
    "1/1",
    "Other Human creatures you control get +1/+1.",
    "At the beginning of each upkeep, if no spells were cast last turn, transform this creature.",
    "//",
    "Howlpack Alpha",
    "Creature — Werewolf",
    "3/3",
    "Color indicator: Green",
    "Each other creature you control that's a Werewolf or a Wolf gets +1/+1.",
    "At the beginning of your end step, create a 2/2 green Wolf creature token.",
    "At the beginning of each upkeep, if a player cast two or more spells last turn, transform this creature."
  ]

def memoryDeluge : CardDef :=
  fromOracle [
    "Memory Deluge",
    "{2}{U}{U}",
    "Instant",
    "Look at the top X cards of your library, where X is the amount of mana spent to cast this spell. Put two of them into your hand and the rest on the bottom of your library in a random order.",
    "Flashback {5}{U}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def midnightScavengers : CardDef :=
  fromOracle [
    "Midnight Scavengers",
    "{4}{B}",
    "Creature — Human Rogue",
    "3/3",
    "When this creature enters, you may return target creature card with mana value 3 or less from your graveyard to your hand.",
    "(Melds with Graf Rats.)"
  ]

def mistRaven : CardDef :=
  fromOracle [
    "Mist Raven",
    "{2}{U}{U}",
    "Creature — Bird",
    "2/2",
    "Flying",
    "When this creature enters, return target creature to its owner's hand."
  ]

def moldgrafMillipede : CardDef :=
  fromOracle [
    "Moldgraf Millipede",
    "{4}{G}",
    "Creature — Insect Horror",
    "2/2",
    "When this creature enters, mill three cards, then put a +1/+1 counter on this creature for each creature card in your graveyard. (To mill three cards, put the top three cards of your library into your graveyard.)"
  ]

def moonlightHunt : CardDef :=
  fromOracle [
    "Moonlight Hunt",
    "{1}{G}",
    "Instant",
    "Choose target creature you don't control. Each creature you control that's a Wolf or a Werewolf deals damage equal to its power to that creature."
  ]

def morkrutBanshee : CardDef :=
  fromOracle [
    "Morkrut Banshee",
    "{3}{B}{B}",
    "Creature — Spirit",
    "4/4",
    "Morbid — When this creature enters, if a creature died this turn, target creature gets -4/-4 until end of turn."
  ]

def murderousCompulsion : CardDef :=
  fromOracle [
    "Murderous Compulsion",
    "{1}{B}",
    "Sorcery",
    "Destroy target tapped creature.",
    "Madness {1}{B} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def mysticRetrieval : CardDef :=
  fromOracle [
    "Mystic Retrieval",
    "{3}{U}",
    "Sorcery",
    "Return target instant or sorcery card from your graveyard to your hand.",
    "Flashback {2}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def nebelgastHerald : CardDef :=
  fromOracle [
    "Nebelgast Herald",
    "{2}{U}",
    "Creature — Spirit",
    "2/1",
    "Flash",
    "Flying",
    "Whenever this creature or another Spirit you control enters, tap target creature an opponent controls."
  ]

def necroduality : CardDef :=
  fromOracle [
    "Necroduality",
    "{3}{U}",
    "Enchantment",
    "Whenever a nontoken Zombie you control enters, create a token that's a copy of that creature."
  ]

def neglectedHeirloom : CardDef :=
  fromOracle [
    "Neglected Heirloom",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "When equipped creature transforms, transform this Equipment.",
    "Equip {1}",
    "//",
    "Ashmouth Blade",
    "Artifact — Equipment",
    "Equipped creature gets +3/+3 and has first strike.",
    "Equip {3}"
  ]

def neonatesRush : CardDef :=
  fromOracle [
    "Neonate's Rush",
    "{2}{R}",
    "Instant",
    "This spell costs {1} less to cast if you control a Vampire.",
    "Neonate's Rush deals 1 damage to target creature and 1 damage to its controller. Draw a card."
  ]

def niblisOfTheUrn : CardDef :=
  fromOracle [
    "Niblis of the Urn",
    "{1}{W}",
    "Creature — Spirit",
    "1/1",
    "Flying",
    "Whenever this creature attacks, you may tap target creature."
  ]

def nooseConstrictor : CardDef :=
  fromOracle [
    "Noose Constrictor",
    "{1}{G}",
    "Creature — Snake",
    "2/2",
    "Reach",
    "Discard a card: This creature gets +1/+1 until end of turn."
  ]

def odricLunarchMarshal : CardDef :=
  fromOracle [
    "Odric, Lunarch Marshal",
    "{3}{W}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "At the beginning of each combat, creatures you control gain first strike until end of turn if a creature you control has first strike. The same is true for flying, deathtouch, double strike, haste, hexproof, indestructible, lifelink, menace, reach, skulk, trample, and vigilance."
  ]

def oliviaVoldaren : CardDef :=
  fromOracle [
    "Olivia Voldaren",
    "{2}{B}{R}",
    "Legendary Creature — Vampire",
    "3/3",
    "Flying",
    "{1}{R}: Olivia Voldaren deals 1 damage to another target creature. That creature becomes a Vampire in addition to its other types. Put a +1/+1 counter on Olivia Voldaren.",
    "{3}{B}{B}: Gain control of target Vampire for as long as you control Olivia Voldaren."
  ]

def oliviasDragoon : CardDef :=
  fromOracle [
    "Olivia's Dragoon",
    "{1}{B}",
    "Creature — Vampire Berserker",
    "2/2",
    "Discard a card: This creature gains flying until end of turn."
  ]

def overchargedAmalgam : CardDef :=
  fromOracle [
    "Overcharged Amalgam",
    "{2}{U}{U}",
    "Creature — Zombie Horror",
    "3/3",
    "Flash",
    "Flying",
    "Exploit (When this creature enters, you may sacrifice a creature.)",
    "When this creature exploits a creature, counter target spell, activated ability, or triggered ability."
  ]

def packGuardian : CardDef :=
  fromOracle [
    "Pack Guardian",
    "{2}{G}{G}",
    "Creature — Wolf Spirit",
    "4/3",
    "Flash",
    "When this creature enters, you may discard a land card. If you do, create a 2/2 green Wolf creature token."
  ]

def rallyThePeasants : CardDef :=
  fromOracle [
    "Rally the Peasants",
    "{2}{W}",
    "Instant",
    "Creatures you control get +2/+0 until end of turn.",
    "Flashback {2}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def recklessScholar : CardDef :=
  fromOracle [
    "Reckless Scholar",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/1",
    "{T}: Target player draws a card, then discards a card."
  ]

def reforgeTheSoul : CardDef :=
  fromOracle [
    "Reforge the Soul",
    "{3}{R}{R}",
    "Sorcery",
    "Each player discards their hand, then draws seven cards.",
    "Miracle {1}{R} (You may cast this card for its miracle cost when you draw it if it's the first card you drew this turn.)"
  ]

def restlessBloodseeker : CardDef :=
  fromOracle [
    "Restless Bloodseeker",
    "{1}{B}",
    "Creature — Vampire",
    "1/3",
    "At the beginning of your end step, if you gained life this turn, create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")",
    "Sacrifice two Blood tokens: Transform this creature. Activate only as a sorcery.",
    "//",
    "Bloodsoaked Reveler",
    "Creature — Vampire",
    "3/3",
    "Color indicator: Black",
    "At the beginning of your end step, if you gained life this turn, create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")",
    "{4}{B}: Each opponent loses 2 life and you gain 2 life."
  ]

def restorationAngel : CardDef :=
  fromOracle [
    "Restoration Angel",
    "{3}{W}",
    "Creature — Angel",
    "3/4",
    "Flash",
    "Flying",
    "When this creature enters, you may exile target non-Angel creature you control, then return that card to the battlefield under your control."
  ]

def riseFromTheTides : CardDef :=
  fromOracle [
    "Rise from the Tides",
    "{5}{U}",
    "Sorcery",
    "Create a tapped 2/2 black Zombie creature token for each instant and sorcery card in your graveyard."
  ]

def rooftopStorm : CardDef :=
  fromOracle [
    "Rooftop Storm",
    "{5}{U}",
    "Enchantment",
    "You may pay {0} rather than pay the mana cost for Zombie creature spells you cast."
  ]

def runeboundWolf : CardDef :=
  fromOracle [
    "Runebound Wolf",
    "{1}{R}",
    "Creature — Wolf",
    "2/2",
    "{3}{R}, {T}: This creature deals damage equal to the number of Wolves and Werewolves you control to target opponent."
  ]

def sanitariumSkeleton : CardDef :=
  fromOracle [
    "Sanitarium Skeleton",
    "{B}",
    "Creature — Skeleton",
    "1/2",
    "{2}{B}: Return this card from your graveyard to your hand."
  ]

def savageAlliance : CardDef :=
  fromOracle [
    "Savage Alliance",
    "{2}{R}",
    "Instant",
    "Escalate {1} (Pay this cost for each mode chosen beyond the first.)",
    "Choose one or more —",
    "• Creatures target player controls gain trample until end of turn.",
    "• Savage Alliance deals 2 damage to target creature.",
    "• Savage Alliance deals 1 damage to each creature target opponent controls."
  ]

def scornedVillager : CardDef :=
  fromOracle [
    "Scorned Villager",
    "{1}{G}",
    "Creature — Human Werewolf",
    "1/1",
    "{T}: Add {G}.",
    "At the beginning of each upkeep, if no spells were cast last turn, transform this creature.",
    "//",
    "Moonscarred Werewolf",
    "Creature — Werewolf",
    "2/2",
    "Color indicator: Green",
    "Vigilance",
    "{T}: Add {G}{G}.",
    "At the beginning of each upkeep, if a player cast two or more spells last turn, transform this creature."
  ]

def secondHarvest : CardDef :=
  fromOracle [
    "Second Harvest",
    "{2}{G}{G}",
    "Instant",
    "For each token you control, create a token that's a copy of that permanent."
  ]

def seizeTheStorm : CardDef :=
  fromOracle [
    "Seize the Storm",
    "{4}{R}",
    "Sorcery",
    "Create a red Elemental creature token with trample and \"This token's power and toughness are each equal to the number of instant and sorcery cards in your graveyard plus the number of cards with flashback you own in exile.\"",
    "Flashback {6}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def severTheBloodline : CardDef :=
  fromOracle [
    "Sever the Bloodline",
    "{3}{B}",
    "Sorcery",
    "Exile target creature and all other creatures with the same name as that creature.",
    "Flashback {5}{B}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def shrillHowler : CardDef :=
  fromOracle [
    "Shrill Howler",
    "{2}{G}",
    "Creature — Werewolf Horror",
    "3/1",
    "Creatures with power less than this creature's power can't block it.",
    "{5}{G}: Transform this creature.",
    "//",
    "Howling Chorus",
    "Creature — Eldrazi Werewolf",
    "3/5",
    "Creatures with power less than this creature's power can't block it.",
    "Whenever this creature deals combat damage to a player, create a 3/2 colorless Eldrazi Horror creature token."
  ]

def siegeZombie : CardDef :=
  fromOracle [
    "Siege Zombie",
    "{1}{B}",
    "Creature — Zombie",
    "2/2",
    "Tap three untapped creatures you control: Each opponent loses 1 life."
  ]

def sigardaHostOfHerons : CardDef :=
  fromOracle [
    "Sigarda, Host of Herons",
    "{2}{G}{W}{W}",
    "Legendary Creature — Angel",
    "5/5",
    "Flying, hexproof",
    "Spells and abilities your opponents control can't cause you to sacrifice permanents."
  ]

def silentDeparture : CardDef :=
  fromOracle [
    "Silent Departure",
    "{U}",
    "Sorcery",
    "Return target creature to its owner's hand.",
    "Flashback {4}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def skirsdagHighPriest : CardDef :=
  fromOracle [
    "Skirsdag High Priest",
    "{1}{B}",
    "Creature — Human Cleric",
    "1/2",
    "Morbid — {T}, Tap two untapped creatures you control: Create a 5/5 black Demon creature token with flying. Activate only if a creature died this turn."
  ]

def slayerOfTheWicked : CardDef :=
  fromOracle [
    "Slayer of the Wicked",
    "{3}{W}",
    "Creature — Human Soldier",
    "3/2",
    "When this creature enters, you may destroy target Vampire, Werewolf, or Zombie."
  ]

def smolderingWerewolf : CardDef :=
  fromOracle [
    "Smoldering Werewolf",
    "{2}{R}{R}",
    "Creature — Werewolf Horror",
    "3/2",
    "When this creature enters, it deals 1 damage to each of up to two target creatures.",
    "{4}{R}{R}: Transform this creature.",
    "//",
    "Erupting Dreadwolf",
    "Creature — Eldrazi Werewolf",
    "6/4",
    "Whenever this creature attacks, it deals 2 damage to any target."
  ]

def somberwaldSage : CardDef :=
  fromOracle [
    "Somberwald Sage",
    "{2}{G}",
    "Creature — Human Druid",
    "0/1",
    "{T}: Add three mana of any one color. Spend this mana only to cast creature spells."
  ]

def sorinImperiousBloodlord : CardDef :=
  fromOracle [
    "Sorin, Imperious Bloodlord",
    "{2}{B}",
    "Legendary Planeswalker — Sorin",
    "Loyalty: 4",
    "+1: Target creature you control gains deathtouch and lifelink until end of turn. If it's a Vampire, put a +1/+1 counter on it.",
    "+1: You may sacrifice a Vampire. When you do, Sorin deals 3 damage to any target and you gain 3 life.",
    "−3: You may put a Vampire creature card from your hand onto the battlefield."
  ]

def soulSeparator : CardDef :=
  fromOracle [
    "Soul Separator",
    "{3}",
    "Artifact",
    "{5}, {T}, Sacrifice this artifact: Exile target creature card from your graveyard. Create a token that's a copy of that card, except it's 1/1, it's a Spirit in addition to its other types, and it has flying. Create a black Zombie creature token with power equal to that card's power and toughness equal to that card's toughness."
  ]

def soulGuideGryff : CardDef :=
  fromOracle [
    "Soul-Guide Gryff",
    "{4}{W}",
    "Creature — Hippogriff Spirit",
    "3/4",
    "Flying",
    "When this creature enters, exile up to one target card from a graveyard."
  ]

def soulcipherBoard : CardDef :=
  fromOracle [
    "Soulcipher Board",
    "{1}{U}",
    "Artifact",
    "This artifact enters with three omen counters on it.",
    "{1}{U}, {T}: Look at the top two cards of your library. Put one of them into your graveyard.",
    "Whenever a creature card is put into your graveyard from anywhere, remove an omen counter from this artifact. Then if it has no omen counters on it, transform it.",
    "//",
    "Cipherbound Spirit",
    "Creature — Spirit",
    "3/2",
    "Color indicator: Blue",
    "Flying",
    "This creature can block only creatures with flying.",
    "{3}{U}: Draw two cards, then discard a card."
  ]

def spectralShepherd : CardDef :=
  fromOracle [
    "Spectral Shepherd",
    "{2}{W}",
    "Creature — Spirit",
    "2/2",
    "Flying",
    "{1}{U}: Return target Spirit you control to its owner's hand."
  ]

def spellQueller : CardDef :=
  fromOracle [
    "Spell Queller",
    "{1}{W}{U}",
    "Creature — Spirit",
    "2/3",
    "Flash",
    "Flying",
    "When this creature enters, exile target spell with mana value 4 or less.",
    "When this creature leaves the battlefield, the exiled card's owner may cast that card without paying its mana cost."
  ]

def spiderSpawning : CardDef :=
  fromOracle [
    "Spider Spawning",
    "{4}{G}",
    "Sorcery",
    "Create a 1/2 green Spider creature token with reach for each creature card in your graveyard.",
    "Flashback {6}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def splinterfright : CardDef :=
  fromOracle [
    "Splinterfright",
    "{2}{G}",
    "Creature — Elemental",
    "*/*",
    "Trample",
    "Splinterfright's power and toughness are each equal to the number of creature cards in your graveyard.",
    "At the beginning of your upkeep, mill two cards. (Put the top two cards of your library into your graveyard.)"
  ]

def spontaneousMutation : CardDef :=
  fromOracle [
    "Spontaneous Mutation",
    "{U}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "Enchanted creature gets -X/-0, where X is the number of cards in your graveyard."
  ]

def sporeCrawler : CardDef :=
  fromOracle [
    "Spore Crawler",
    "{2}{G}",
    "Creature — Fungus",
    "3/2",
    "When this creature dies, draw a card."
  ]

def stensiaMasquerade : CardDef :=
  fromOracle [
    "Stensia Masquerade",
    "{2}{R}",
    "Enchantment",
    "Attacking creatures you control have first strike.",
    "Whenever a Vampire you control deals combat damage to a player, put a +1/+1 counter on it.",
    "Madness {2}{R} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def stitchedMangler : CardDef :=
  fromOracle [
    "Stitched Mangler",
    "{2}{U}",
    "Creature — Zombie Horror",
    "2/3",
    "This creature enters tapped.",
    "When this creature enters, tap target creature an opponent controls. That creature doesn't untap during its controller's next untap step."
  ]

def stitchersGraft : CardDef :=
  fromOracle [
    "Stitcher's Graft",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+3.",
    "Whenever equipped creature attacks, it doesn't untap during its controller's next untap step.",
    "Whenever this Equipment becomes unattached from a permanent, sacrifice that permanent.",
    "Equip {2}"
  ]

def strengthOfArms : CardDef :=
  fromOracle [
    "Strength of Arms",
    "{W}",
    "Instant",
    "Target creature gets +2/+2 until end of turn. If you control an Equipment, create a 1/1 white Human Soldier creature token."
  ]

def stromkirkOccultist : CardDef :=
  fromOracle [
    "Stromkirk Occultist",
    "{2}{R}",
    "Creature — Vampire Horror",
    "3/2",
    "Trample",
    "Whenever this creature deals combat damage to a player, exile the top card of your library. Until end of turn, you may play that card.",
    "Madness {1}{R} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def subjugatorAngel : CardDef :=
  fromOracle [
    "Subjugator Angel",
    "{4}{W}{W}",
    "Creature — Angel",
    "4/3",
    "Flying",
    "When this creature enters, tap all creatures your opponents control."
  ]

def summaryDismissal : CardDef :=
  fromOracle [
    "Summary Dismissal",
    "{2}{U}{U}",
    "Instant",
    "Exile all other spells and counter all abilities."
  ]

def tamiyosJournal : CardDef :=
  fromOracle [
    "Tamiyo's Journal",
    "{5}",
    "Legendary Artifact — Book",
    "At the beginning of your upkeep, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "{T}, Sacrifice three Clues: Search your library for a card, put that card into your hand, then shuffle."
  ]

def tamiyoFieldResearcher : CardDef :=
  fromOracle [
    "Tamiyo, Field Researcher",
    "{1}{G}{W}{U}",
    "Legendary Planeswalker — Tamiyo",
    "Loyalty: 4",
    "+1: Choose up to two target creatures. Until your next turn, whenever either of those creatures deals combat damage, you draw a card.",
    "−2: Tap up to two target nonland permanents. They don't untap during their controller's next untap step.",
    "−7: Draw three cards. You get an emblem with \"You may cast spells from your hand without paying their mana costs.\""
  ]

def temporalMastery : CardDef :=
  fromOracle [
    "Temporal Mastery",
    "{5}{U}{U}",
    "Sorcery",
    "Take an extra turn after this one. Exile Temporal Mastery.",
    "Miracle {1}{U} (You may cast this card for its miracle cost when you draw it if it's the first card you drew this turn.)"
  ]

def thaliaHereticCathar : CardDef :=
  fromOracle [
    "Thalia, Heretic Cathar",
    "{2}{W}",
    "Legendary Creature — Human Soldier",
    "3/2",
    "First strike",
    "Creatures and nonbasic lands your opponents control enter tapped."
  ]

def theMeathookMassacre : CardDef :=
  fromOracle [
    "The Meathook Massacre",
    "{X}{B}{B}",
    "Legendary Enchantment",
    "When The Meathook Massacre enters, each creature gets -X/-X until end of turn.",
    "Whenever a creature you control dies, each opponent loses 1 life.",
    "Whenever a creature an opponent controls dies, you gain 1 life."
  ]

def thermoAlchemist : CardDef :=
  fromOracle [
    "Thermo-Alchemist",
    "{1}{R}",
    "Creature — Human Shaman",
    "0/3",
    "Defender",
    "{T}: This creature deals 1 damage to each opponent.",
    "Whenever you cast an instant or sorcery spell, untap this creature."
  ]

def thingInTheIce : CardDef :=
  fromOracle [
    "Thing in the Ice",
    "{1}{U}",
    "Creature — Horror",
    "0/4",
    "Defender",
    "This creature enters with four ice counters on it.",
    "Whenever you cast an instant or sorcery spell, remove an ice counter from this creature. Then if it has no ice counters on it, transform it.",
    "//",
    "Awoken Horror",
    "Creature — Kraken Horror",
    "7/8",
    "Color indicator: Blue",
    "When this creature transforms into Awoken Horror, return all non-Horror creatures to their owners' hands."
  ]

def thrabenInspector : CardDef :=
  fromOracle [
    "Thraben Inspector",
    "{W}",
    "Creature — Human Soldier",
    "1/2",
    "When this creature enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def throughTheBreach : CardDef :=
  fromOracle [
    "Through the Breach",
    "{4}{R}",
    "Instant — Arcane",
    "You may put a creature card from your hand onto the battlefield. That creature gains haste. Sacrifice that creature at the beginning of the next end step.",
    "Splice onto Arcane {2}{R}{R} (As you cast an Arcane spell, you may reveal this card from your hand and pay its splice cost. If you do, add this card's effects to that spell.)"
  ]

def torensFistOfTheAngels : CardDef :=
  fromOracle [
    "Torens, Fist of the Angels",
    "{1}{G}{W}",
    "Legendary Creature — Human Cleric",
    "2/2",
    "Training (Whenever this creature attacks with another creature with greater power, put a +1/+1 counter on this creature.)",
    "Whenever you cast a creature spell, create a 1/1 green and white Human Soldier creature token with training."
  ]

def towerGeist : CardDef :=
  fromOracle [
    "Tower Geist",
    "{3}{U}",
    "Creature — Spirit",
    "2/2",
    "Flying",
    "When this creature enters, look at the top two cards of your library. Put one of them into your hand and the other into your graveyard."
  ]

def townGossipmonger : CardDef :=
  fromOracle [
    "Town Gossipmonger",
    "{W}",
    "Creature — Human",
    "1/1",
    "{T}, Tap an untapped creature you control: Transform this creature.",
    "//",
    "Incited Rabble",
    "Creature — Human",
    "2/3",
    "Color indicator: Red",
    "This creature attacks each combat if able.",
    "{2}: This creature gets +1/+0 until end of turn."
  ]

def travelPreparations : CardDef :=
  fromOracle [
    "Travel Preparations",
    "{1}{G}",
    "Sorcery",
    "Put a +1/+1 counter on each of up to two target creatures.",
    "Flashback {1}{W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def travelersAmulet : CardDef :=
  fromOracle [
    "Traveler's Amulet",
    "{1}",
    "Artifact",
    "{1}, Sacrifice this artifact: Search your library for a basic land card, reveal it, put it into your hand, then shuffle."
  ]

def traverseTheUlvenwald : CardDef :=
  fromOracle [
    "Traverse the Ulvenwald",
    "{G}",
    "Sorcery",
    "Search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "Delirium — If there are four or more card types among cards in your graveyard, instead search your library for a creature or land card, reveal it, put it into your hand, then shuffle."
  ]

def triskaidekaphobia : CardDef :=
  fromOracle [
    "Triskaidekaphobia",
    "{3}{B}",
    "Enchantment",
    "At the beginning of your upkeep, choose one —",
    "• Each player with exactly 13 life loses the game, then each player gains 1 life.",
    "• Each player with exactly 13 life loses the game, then each player loses 1 life."
  ]

def twinbladeGeist : CardDef :=
  fromOracle [
    "Twinblade Geist",
    "{1}{W}",
    "Creature — Spirit Warrior",
    "1/1",
    "Double strike",
    "Disturb {2}{W} (You may cast this card from your graveyard transformed for its disturb cost.)",
    "//",
    "Twinblade Invocation",
    "Enchantment — Aura",
    "Color indicator: White",
    "Enchant creature",
    "Enchanted creature has double strike.",
    "If Twinblade Invocation would be put into a graveyard from anywhere, exile it instead."
  ]

def ulrichsKindred : CardDef :=
  fromOracle [
    "Ulrich's Kindred",
    "{2}{R}",
    "Creature — Wolf",
    "3/2",
    "Trample",
    "{3}{G}: Target attacking Wolf or Werewolf gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def ulvenwaldMysteries : CardDef :=
  fromOracle [
    "Ulvenwald Mysteries",
    "{2}{G}",
    "Enchantment",
    "Whenever a nontoken creature you control dies, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Whenever you sacrifice a Clue, create a 1/1 white Human Soldier creature token."
  ]

def uncagedFury : CardDef :=
  fromOracle [
    "Uncaged Fury",
    "{2}{R}",
    "Instant",
    "Target creature gets +1/+1 and gains double strike until end of turn."
  ]

def vexingDevil : CardDef :=
  fromOracle [
    "Vexing Devil",
    "{R}",
    "Creature — Devil",
    "4/3",
    "When this creature enters, any opponent may have it deal 4 damage to them. If a player does, sacrifice this creature."
  ]

def vilespawnSpider : CardDef :=
  fromOracle [
    "Vilespawn Spider",
    "{G}{U}",
    "Creature — Spider",
    "2/3",
    "Reach",
    "At the beginning of your upkeep, mill a card. (Put the top card of your library into your graveyard.)",
    "{2}{G}{U}, {T}, Sacrifice this creature: Create a 1/1 green Insect creature token for each creature card in your graveyard. Activate only as a sorcery."
  ]

def villageMessenger : CardDef :=
  fromOracle [
    "Village Messenger",
    "{R}",
    "Creature — Human Werewolf",
    "1/1",
    "Haste",
    "At the beginning of each upkeep, if no spells were cast last turn, transform this creature.",
    "//",
    "Moonrise Intruder",
    "Creature — Werewolf",
    "2/2",
    "Color indicator: Red",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "At the beginning of each upkeep, if a player cast two or more spells last turn, transform this creature."
  ]

def villageRites : CardDef :=
  fromOracle [
    "Village Rites",
    "{B}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Draw two cards."
  ]

def villagersOfEstwald : CardDef :=
  fromOracle [
    "Villagers of Estwald",
    "{2}{G}",
    "Creature — Human Werewolf",
    "2/3",
    "At the beginning of each upkeep, if no spells were cast last turn, transform this creature.",
    "//",
    "Howlpack of Estwald",
    "Creature — Werewolf",
    "4/6",
    "Color indicator: Green",
    "At the beginning of each upkeep, if a player cast two or more spells last turn, transform this creature."
  ]

def voiceOfTheBlessed : CardDef :=
  fromOracle [
    "Voice of the Blessed",
    "{W}{W}",
    "Creature — Spirit Cleric",
    "2/2",
    "Whenever you gain life, put a +1/+1 counter on this creature.",
    "As long as this creature has four or more +1/+1 counters on it, it has flying and vigilance.",
    "As long as this creature has ten or more +1/+1 counters on it, it has indestructible."
  ]

def voldarenAmbusher : CardDef :=
  fromOracle [
    "Voldaren Ambusher",
    "{2}{R}",
    "Creature — Vampire Archer",
    "2/2",
    "When this creature enters, if an opponent lost life this turn, it deals X damage to up to one target creature or planeswalker, where X is the number of Vampires you control."
  ]

def voldarenBloodcaster : CardDef :=
  fromOracle [
    "Voldaren Bloodcaster",
    "{1}{B}",
    "Creature — Vampire Wizard",
    "2/1",
    "Flying",
    "Whenever this creature or another nontoken creature you control dies, create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")",
    "Whenever you create a Blood token, if you control five or more Blood tokens, transform this creature.",
    "//",
    "Bloodbat Summoner",
    "Creature — Vampire Wizard",
    "3/3",
    "Color indicator: Black",
    "Flying",
    "At the beginning of combat on your turn, up to one target Blood token you control becomes a 2/2 black Bat creature with flying and haste in addition to its other types."
  ]

def voldarenDuelist : CardDef :=
  fromOracle [
    "Voldaren Duelist",
    "{3}{R}",
    "Creature — Vampire Warrior",
    "3/2",
    "Haste",
    "When this creature enters, target creature can't block this turn."
  ]

def voldarenEpicure : CardDef :=
  fromOracle [
    "Voldaren Epicure",
    "{R}",
    "Creature — Vampire",
    "1/1",
    "When this creature enters, it deals 1 damage to each opponent. Create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")"
  ]

def wanderingMind : CardDef :=
  fromOracle [
    "Wandering Mind",
    "{1}{U}{R}",
    "Creature — Horror",
    "2/1",
    "Flying",
    "When this creature enters, look at the top six cards of your library. You may reveal a noncreature, nonland card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def weddingAnnouncement : CardDef :=
  fromOracle [
    "Wedding Announcement",
    "{2}{W}",
    "Enchantment",
    "At the beginning of your end step, put an invitation counter on this enchantment. If you attacked with two or more creatures this turn, draw a card. Otherwise, create a 1/1 white Human creature token. Then if this enchantment has three or more invitation counters on it, transform it.",
    "//",
    "Wedding Festivity",
    "Enchantment",
    "Color indicator: White",
    "Creatures you control get +1/+1."
  ]

def westvaleAbbey : CardDef :=
  fromOracle [
    "Westvale Abbey",
    "Land",
    "{T}: Add {C}.",
    "{5}, {T}, Pay 1 life: Create a 1/1 white and black Human Cleric creature token.",
    "{5}, {T}, Sacrifice five creatures: Transform this land, then untap it.",
    "//",
    "Ormendahl, Profane Prince",
    "Legendary Creature — Demon",
    "9/7",
    "Color indicator: Black",
    "Flying, lifelink, indestructible, haste"
  ]

def wildHunger : CardDef :=
  fromOracle [
    "Wild Hunger",
    "{2}{G}",
    "Instant",
    "Target creature gets +3/+1 and gains trample until end of turn.",
    "Flashback {3}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def wildFieldScarecrow : CardDef :=
  fromOracle [
    "Wild-Field Scarecrow",
    "{3}",
    "Artifact Creature — Scarecrow",
    "1/4",
    "Defender",
    "{2}, Sacrifice this creature: Search your library for up to two basic land cards, reveal them, put them into your hand, then shuffle."
  ]

def wrennAndSeven : CardDef :=
  fromOracle [
    "Wrenn and Seven",
    "{3}{G}{G}",
    "Legendary Planeswalker — Wrenn",
    "Loyalty: 5",
    "+1: Reveal the top four cards of your library. Put all land cards revealed this way into your hand and the rest into your graveyard.",
    "0: Put any number of land cards from your hand onto the battlefield tapped.",
    "−3: Create a green Treefolk creature token with reach and \"This token's power and toughness are each equal to the number of lands you control.\"",
    "−8: Return all permanent cards from your graveyard to your hand. You get an emblem with \"You have no maximum hand size.\""
  ]

def wretchedGryff : CardDef :=
  fromOracle [
    "Wretched Gryff",
    "{7}",
    "Creature — Eldrazi Hippogriff",
    "3/4",
    "Emerge {5}{U} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, draw a card.",
    "Flying"
  ]

def wretchedThrong : CardDef :=
  fromOracle [
    "Wretched Throng",
    "{1}{U}",
    "Creature — Zombie Horror",
    "2/1",
    "When this creature dies, you may search your library for a card named Wretched Throng, reveal it, put it into your hand, then shuffle."
  ]

def youngWolf : CardDef :=
  fromOracle [
    "Young Wolf",
    "{G}",
    "Creature — Wolf",
    "1/1",
    "Undying (When this creature dies, if it had no +1/+1 counters on it, return it to the battlefield under its owner's control with a +1/+1 counter on it.)"
  ]

def zealousConscripts : CardDef :=
  fromOracle [
    "Zealous Conscripts",
    "{4}{R}",
    "Creature — Human Warrior",
    "3/3",
    "Haste",
    "When this creature enters, gain control of target permanent until end of turn. Untap that permanent. It gains haste until end of turn."
  ]

/-- Every unique playable card in *Innistrad Remastered* (INR). -/
@[irreducible, noinline] def innistradRemasteredCards : Array CardDef := #[
  aberrantResearcher,
  abrade,
  abundantGrowth,
  abundantMaw,
  aimHigh,
  alchemistsGreeting,
  alteredEgo,
  ambitiousFarmhand,
  ambushViper,
  ancestralAnger,
  angelsTomb,
  angelfireIgnition,
  angelicPurge,
  apothecaryGeist,
  archangelAvacyn,
  archghoulOfThraben,
  arlinnKord,
  asylumVisitor,
  avacynAngelOfHope,
  avacynianPriest,
  balefireDragon,
  battlegroundGeist,
  bedlamReveler,
  biolumeEgg,
  bladestitchedSkaab,
  blazingTorch,
  bloodArtist,
  bloodMist,
  bloodPetalCelebrant,
  bloodhallPriest,
  bloodlineKeeper,
  bloodmadVampire,
  bloodtitheHarvester,
  boardedWindow,
  borrowedHostility,
  boundByMoonsilver,
  brambleWurm,
  brunaTheFadingLight,
  burningVengeance,
  butcherGhoul,
  butchersCleaver,
  cacklingCounterpart,
  captivatingVampire,
  catharCommando,
  catharsCall,
  catharsCrusade,
  chaliceOfLife,
  chandraDressedToKill,
  clearShot,
  cobbledLancer,
  cobbledWings,
  collectiveBrutality,
  collectiveDefiance,
  compellingDeterrence,
  conduitOfStorms,
  conjurersCloset,
  covetousCastaway,
  craterhoofBehemoth,
  crawlFromTheCellar,
  crusaderOfOdric,
  cryptolithFragment,
  cryptolithRite,
  cultivatorColossus,
  dauntlessCathar,
  dawnhartDisciple,
  deadeyeNavigator,
  deadlyAllure,
  deathcapGlade,
  decimatorOfTheProvinces,
  delverOfSecrets,
  demonicTaskmaster,
  demonmailHauberk,
  derangedAssistant,
  desertedBeach,
  desperateFarmer,
  distendedMindbender,
  docentOfPerfection,
  dreamrootCascade,
  drogskolShieldmate,
  drunauCorpseTrawler,
  duelForDominance,
  duskwatchRecruiter,
  eatenAlive,
  eccentricFarmer,
  ecstaticAwakener,
  edgarMarkov,
  edgarsAwakening,
  elderDeepFiend,
  eldritchEvolution,
  emrakulThePromisedEnd,
  epitaphGolem,
  essenceFlux,
  evolvingWilds,
  faithUnbroken,
  faithlessLooting,
  falkenrathGorger,
  falkenrathTorturer,
  festerhideBoar,
  festivalCrasher,
  fiendHunter,
  fieryTemper,
  fleshtaker,
  forbiddenAlchemy,
  forest,
  furybladeVampire,
  galvanicIteration,
  galvanicJuggernaut,
  garrukRelentless,
  gatherTheTownsfolk,
  geierReachBandit,
  geistcatchersRig,
  geistlightSnare,
  ghoulishProcession,
  ghoultree,
  gisaAndGeralf,
  gisasBidding,
  giselaTheBrokenBlade,
  gluttonousGuest,
  grafRats,
  grappleWithThePast,
  gravecrawler,
  grimgrinCorpseBorn,
  griselbrand,
  grizzledAngler,
  grizzlyGhoul,
  groundskeeper,
  gryffsBoon,
  guardianOfPilgrims,
  hamletCaptain,
  hanweirBattlements,
  hanweirGarrison,
  hanweirWatchkeep,
  harvestHand,
  hauntedDead,
  hauntedRidge,
  heartlessSummoning,
  helvault,
  hermitDruid,
  hinterlandLogger,
  honeymoonHearse,
  hopefulInitiate,
  howlpackResurgence,
  hullbreakerHorror,
  hungryRidgewolf,
  huntmasterOfTheFells,
  imprisonedInTheMoon,
  indulgentAristocrat,
  infernalGrasp,
  inspiringCaptain,
  intangibleVirtue,
  intrepidProvisioner,
  invasionOfInnistrad,
  island,
  itOfTheHorridSwarm,
  jaceUnravelerOfSecrets,
  joinTheDance,
  killingWave,
  kruinOutlaw,
  laboratoryManiac,
  lanternBearer,
  liesaForgottenArchangel,
  lightningAxe,
  lightningMauler,
  lilianaOfTheVeil,
  lingeringSouls,
  lumberknot,
  lunarchMantle,
  lunarchVeteran,
  lupinePrototype,
  maelstromPulse,
  makeshiftMauler,
  markovWaltzer,
  massHysteria,
  mausoleumGuard,
  mausoleumWanderer,
  mayorOfAvabruck,
  memoryDeluge,
  mentorOfTheMeek,
  metallicMimic,
  midnightScavengers,
  mirrorwingDragon,
  mistRaven,
  moldgrafMillipede,
  moonlightHunt,
  morbidOpportunist,
  morkrutBanshee,
  mountain,
  murderousCompulsion,
  mysticRetrieval,
  nebelgastHerald,
  necroduality,
  neglectedHeirloom,
  neonatesRush,
  niblisOfTheUrn,
  nooseConstrictor,
  odricLunarchMarshal,
  oliviaVoldaren,
  oliviasDragoon,
  overchargedAmalgam,
  overgrownFarmland,
  packGuardian,
  plains,
  rallyThePeasants,
  recklessScholar,
  reforgeTheSoul,
  restlessBloodseeker,
  restorationAngel,
  riseFromTheTides,
  rockfallVale,
  rooftopStorm,
  runeboundWolf,
  sanitariumSkeleton,
  savageAlliance,
  scornedVillager,
  secondHarvest,
  seizeTheStorm,
  severTheBloodline,
  shatteredSanctum,
  shipwreckMarsh,
  shrillHowler,
  siegeZombie,
  sigardaHostOfHerons,
  silentDeparture,
  skirsdagHighPriest,
  slayerOfTheWicked,
  smolderingWerewolf,
  snapcasterMage,
  somberwaldSage,
  sorinImperiousBloodlord,
  soulSeparator,
  soulGuideGryff,
  soulcipherBoard,
  spectralShepherd,
  spellQueller,
  spiderSpawning,
  splinterfright,
  spontaneousMutation,
  sporeCrawler,
  stensiaMasquerade,
  stitchedMangler,
  stitchersGraft,
  stormcarvedCoast,
  strengthOfArms,
  stromkirkOccultist,
  subjugatorAngel,
  summaryDismissal,
  sundownPass,
  swamp,
  syncopate,
  tamiyosJournal,
  tamiyoFieldResearcher,
  temporalMastery,
  thaliaHereticCathar,
  theGitrogMonster,
  theMeathookMassacre,
  thermoAlchemist,
  thingInTheIce,
  thinkTwice,
  thrabenInspector,
  throughTheBreach,
  tirelessTracker,
  torensFistOfTheAngels,
  towerGeist,
  townGossipmonger,
  tragicSlip,
  travelPreparations,
  travelersAmulet,
  traverseTheUlvenwald,
  treeOfPerdition,
  triskaidekaphobia,
  twinbladeGeist,
  ulrichsKindred,
  ulvenwaldMysteries,
  uncagedFury,
  unnaturalGrowth,
  valorousStance,
  vanquishTheHorde,
  vexingDevil,
  vilespawnSpider,
  villageMessenger,
  villageRites,
  villagersOfEstwald,
  voiceOfTheBlessed,
  voldarenAmbusher,
  voldarenBloodcaster,
  voldarenDuelist,
  voldarenEpicure,
  wanderingMind,
  weddingAnnouncement,
  westvaleAbbey,
  wildHunger,
  wildFieldScarecrow,
  wrennAndSeven,
  wretchedGryff,
  wretchedThrong,
  youngWolf,
  zealousConscripts
]

end Mtg.Engine.Catalog
