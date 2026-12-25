import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Ravnica Remastered (RVR) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Ravnica Remastered* (RVR) is recorded in
`uniqueOracleRulings` (507 unique comments across 227 ruled cards / 821 card-ruling pairs:
215 new RVR rulings `12064–12278` plus 292 shared with earlier sets; official Scryfall `wotc`
rulings fill the 10 split cards omitted by the new Gatherer web frontend). Full RVR
catalog-to-ruling card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer RVR rulings and mechanics across:
- **Haunt** (CR 702.55a): *Blind Hunter* & *Orzhov Euthanist* ETB, death-exile haunting, and exile-zone trigger.
- **Forecast** (CR 702.57a / `12265`): *Sky Hussar* upkeep-only, once-per-turn, summoning-sick tapping.
- **Aetherplasm** (`12072`, `12075`, `12184`, `12233`, `12234`): bounce-before-damage, blocking restrictions bypassed, no block-trigger re-fire, self-reentry, and decline keeping attacker blocked.
- **Master of Cruelties** (`12085`, `12105`, `12198`, `12199`): attacks alone, must-attack precedence, unpreventable-damage zero assignment, life becomes 1, and planeswalker non-trigger.
- **Phytohydra** (`12122`, `12140`, `12211`): unpreventable damage replaced by `+1/+1` counters, first-strike timing.
- **Carom** (`12091`, `12145`): draw on resolve, 3-damage split (2 + 1), and left-battlefield no-op.
- **Demonfire**: Hellbent uncounterability, unpreventable damage, and death-exile replacement.
- **Kaya, Orzhov Usurper** (`12194`): `-5` life gain independent of damage prevention.
- **Tomik, Distinguished Advokist** (`12213`, `12251`): battlefield & graveyard land targeting lock, graveyard land-play lock, and non-hexproof status.
- **Magewright's Stone** (`12137`, `12249`): granted `{T}` vs. non-`{T}` tap-creature costs.
- **Nicol Bolas, Dragon-God** (`12074`, `12141`, `12202`, `12203`, `12257`): copying loyalty-only abilities, APNAP simultaneous exile, and `-8` legendary creature / planeswalker check.
- **Illusionist's Bracers** (`12079`, `12151`, `12162`): non-mana activated ability copy vs. mana ability exclusion.
- **Gideon Blackblade** (`12081`, `12138`, `12143`): turn-only 4/4 indestructible creature planeswalker, damage prevention, and unpreventable dual effect.
- **Seal of the Guildpact** (`12134`, `12218`, `12219`, `12277`): 10 distinct color pairs and 0/1/2 generic cost reduction.
- **Simic Guildmage** (`12106`, `12107`, `12108`): same-controller counter move and Aura transfer.
- **Signature RVR Cards**: *Civic Saber* (`12094`), *Aurelia, Exemplar of Justice* (`12242`), *Protean Hulk* (`12127`, `12262`), *Response // Resurgence* (`12178`), *Cloudstone Curio*, *Persistent Petitioners* (`12239`), *Voyager Staff* (`12129`), and *Quicken* (`12073`).
-/

namespace Mtg.Engine.RvrRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13802
#guard uniqueRvrOracleRulingCount == 507
#guard uniqueRvrOracleRulings.all (fun r => (rvrRuling r.id).id == r.id)
#guard uniqueRvrOracleRulings.all (fun r => r.sets.any (· == "rvr"))
#guard (uniqueRvrOracleRulings.filter (fun r => r.id ≥ 12064)).size == 215

/-! ### Complete verbatim check for all 215 new RVR rulings (12064–12278) -/

#guard (checkRulingComments #[
  (12064, "A creature attacks alone if it's the only creature declared as an attacker durin"),
  (12065, "A creature with lifelink dealing combat damage is a single life-gaining event. F"),
  (12066, "A monocolored creature is exactly one color. Colorless creatures aren't monocolo"),
  (12067, "A spell that can't be countered is a legal target for Sinister Sabotage. The spe"),
  (12068, "Act of Treason can target any creature, even one that's untapped or one you alre"),
  (12069, "Activated abilities include a colon and are written in the form \"[cost]: [effect"),
  (12070, "Activating Tin Street Dodger's ability after it has become blocked by a creature"),
  (12071, "Advisors that you haven't controlled continuously since your turn began may be t"),
  (12072, "Aetherplasm will return to your hand before any combat damage is assigned."),
  (12073, "After Quicken resolves, you can Suspend a sorcery in your hand any time you can "),
  (12074, "After you draw a card as Nicol Bolas's first loyalty ability resolves, the next "),
  (12075, "Although the creature that enters the battlefield is blocking, it was never decl"),
  (12076, "Although the new creature is attacking, it was never declared as an attacking cr"),
  (12077, "An \"attacking creature\" is one that has been declared as an attacker or put onto"),
  (12078, "An ability that triggers when something \"attacks and isn't blocked\" triggers in "),
  (12079, "An activated ability is written in the form \"Cost: Effect.\""),
  (12080, "Any choices made as a spell resolves won't have been made yet once it's copied. "),
  (12081, "Any counters that are put on Gideon remain on him while he's not a creature, eve"),
  (12082, "Any enters-the-battlefield abilities of the copied creature will trigger when Gi"),
  (12083, "Any enters-the-battlefield abilities of the copied permanent will trigger when C"),
  (12084, "As Eyes Everywhere's last ability resolves, Eyes Everywhere must be on the battl"),
  (12085, "Assigning no combat damage isn't the same as preventing that damage. Effects tha"),
  (12086, "Aurelia's last ability resolves before attackers are chosen."),
  (12087, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (12088, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (12089, "Because the beginning of combat step is before attackers are declared, you can a"),
  (12090, "Burning Prophet's ability resolves before the spell that caused it to trigger. I"),
  (12091, "Carom's controller draws a card when Carom resolves, not when the damage is redi"),
  (12092, "Cindervines can be the target of its own activated ability. The ability won't re"),
  (12093, "Cindervines's triggered ability resolves before the spell that caused it to trig"),
  (12094, "Civic Saber's bonus can range from +0/+0 (for a colorless creature) to +5/+0 (fo"),
  (12095, "Copy Enchantment copies exactly what was printed on the original permanent and n"),
  (12096, "Creatures that are going to die after getting -1/-1 will still be on the battlef"),
  (12097, "Effects that modify Gigantoplasm's power and/or toughness, such as the effect of"),
  (12098, "Effects that modify a creature's power and/or toughness, such as the effect of B"),
  (12099, "Errata'd to make it clear that only the cards you own go into your hand, so if y"),
  (12100, "Expansion can copy any instant or sorcery spell with an appropriate mana value, "),
  (12101, "Fblthp's last ability resolves before the spell that caused it to trigger. It re"),
  (12102, "Fblthp's last ability triggers only if it's on the battlefield when it becomes t"),
  (12103, "Finality affects only creatures on the battlefield at the time it resolves. Crea"),
  (12104, "Finality doesn't target the creature to receive +1/+1 counters. You can cast it "),
  (12105, "For a player's life total to become 1, what actually happens is that the player "),
  (12106, "For the first ability, if the two target creatures aren't controlled by the same"),
  (12107, "For the first ability, the first target creature doesn't need to have a +1/+1 co"),
  (12108, "For the second ability, only the Aura is targeted. When the ability resolves, yo"),
  (12109, "Gigantoplasm copies exactly what was printed on the original creature and nothin"),
  (12110, "Homing Lightning has only one target. Other creatures with that name are not tar"),
  (12111, "However, the effect of that ability isn't copiable. That is, if Gigantoplasm is "),
  (12112, "If Copy Enchantment copies an Aura this way, you choose what the Aura will encha"),
  (12113, "If Copy Enchantment somehow enters the battlefield at the same time as another p"),
  (12114, "If Forced Adaptation's ability triggers but Forced Adaptation isn't on the battl"),
  (12115, "If Gigantoplasm isn't a creature (perhaps because it copied a land that had temp"),
  (12116, "If Gigantoplasm somehow enters the battlefield at the same time as another creat"),
  (12117, "If Illusionist's Bracers somehow becomes equipped to a creature an opponent cont"),
  (12118, "If Loaming Shaman's triggered ability targets a player but doesn't target any ca"),
  (12119, "If Master of Cruelties attacks alone, another creature entering the battlefield "),
  (12120, "If Pack Rat leaves the battlefield before its activated ability resolves, the to"),
  (12121, "If Pariah's Shield isn't attached to a creature, all damage that would be dealt "),
  (12122, "If Phytohydra blocks or is blocked by a creature with first strike or double str"),
  (12123, "If Rakdos Pit Dragon loses double strike after first strike combat damage has be"),
  (12124, "If Rising Populace and another creature you control die simultaneously (perhaps "),
  (12125, "If Sunder Shaman gains menace, it can't be blocked at all."),
  (12126, "If Tajic and other creatures you control would be dealt lethal noncombat damage "),
  (12127, "If a card in your library has {X} in its mana cost, X is considered to be 0."),
  (12128, "If a creature has both double strike and trample, the combat damage it assigned "),
  (12129, "If a creature token is exiled by Voyager Staff's ability, it will cease to exist"),
  (12130, "If a loyalty ability of a planeswalker references the card it's printed on by na"),
  (12131, "If a planeswalker that's also a creature dies, Rising Populace's ability trigger"),
  (12132, "If a spell has {X} in its mana cost, include the value chosen for that X when de"),
  (12133, "If a spell or ability causes you to draw multiple cards, Niv-Mizzet's ability tr"),
  (12134, "If a spell you cast has {X} in its mana cost, you choose the value of X before c"),
  (12135, "If an Equipment becomes attached to Gideon while he's a creature, it'll become u"),
  (12136, "If an ability of a planeswalker exiles cards and another loyalty ability of that"),
  (12137, "If an activated ability with {T} in its cost is granted to a creature by an effe"),
  (12138, "If an effect causes Gideon to lose all abilities during your turn, he's still a "),
  (12139, "If an effect exiles Fblthp from your library and then lets you cast that card, i"),
  (12140, "If another effect would prevent damage from being dealt to Phytohydra or replace"),
  (12141, "If any abilities trigger as you draw a card while resolving Nicol Bolas's first "),
  (12142, "If any exiled cards you own are face down, they have no characteristics. If they"),
  (12143, "If damage that can't be prevented is dealt to Gideon during your turn, that dama"),
  (12144, "If dealing 1 damage to a permanent or player causes you to draw a card, perhaps "),
  (12145, "If either target has left the battlefield before the damage would be dealt, that"),
  (12146, "If either target is an illegal target as Thrash tries to resolve, the creature y"),
  (12147, "If either target is an illegal target as Titanic Brawl resolves, neither creatur"),
  (12148, "If either target of Domri's second ability is an illegal target when the ability"),
  (12149, "If equipped creature becomes tapped, untapped creatures you control will immedia"),
  (12150, "If one of Explosion's two targets becomes illegal, the other is affected as appr"),
  (12151, "If the ability has {X} in its cost, the value of X is copied."),
  (12152, "If the ability is modal (that is, it says \"Choose one —\" or the like), the copy "),
  (12153, "If the affected creature gains an ability after Kasmina's Transmutation becomes "),
  (12154, "If the chosen creature has {X} in its mana cost, X is 0. The ability that Gigant"),
  (12155, "If the chosen creature is a token, Gigantoplasm copies the original characterist"),
  (12156, "If the chosen creature is copying something else (for example, if the chosen cre"),
  (12157, "If the chosen permanent has {X} in its mana cost, X is 0."),
  (12158, "If the chosen permanent is a token, Copy Enchantment copies the original charact"),
  (12159, "If the chosen permanent is copying something else (for example, if the chosen pe"),
  (12160, "If the copied creature is copying something else (for example, if the copied cre"),
  (12161, "If the copied creature is itself a token, the token created by Quasiduplicate co"),
  (12162, "If the cost of an activated ability requires Illusionist's Bracers or the equipp"),
  (12163, "If the equipped creature becomes a different number of colors, the bonus will ch"),
  (12164, "If the new creature has an ability that triggers at the beginning of the end ste"),
  (12165, "If the new creature leaves the battlefield before the end step, most likely beca"),
  (12166, "If the second ability is activated during the end step, the token won't be exile"),
  (12167, "If the spell or ability that targets Petrahydrox has no other targets, it won't "),
  (12168, "If the spell that targets Fblthp has no other targets, it won't resolve (because"),
  (12169, "If the spell that's copied has an X whose value was determined as it was cast (l"),
  (12170, "If the target cards become illegal targets, the target player shuffles their lib"),
  (12171, "If the target creature is an illegal target by the time Bladebrand tries to reso"),
  (12172, "If the target creature is an illegal target when Fists of Ironwood tries to reso"),
  (12173, "If the target permanent is an illegal target by the time Cindervines's activated"),
  (12174, "If the top ten cards of your library don't contain all ten color pairs, you choo"),
  (12175, "If the value chosen for X is larger than the number of cards left in your librar"),
  (12176, "If you are playing with the top card of your library revealed (due to Garruk's H"),
  (12177, "If you can't target any opponent with Rakdos Firewheeler's ability, the ability "),
  (12178, "If you cast Resurgence when it's not a main phase (perhaps with Omnispell Adept'"),
  (12179, "If you cast a permanent spell this way, it will enter the battlefield under your"),
  (12180, "If you cast a spell without paying its mana cost, you can't choose to cast it fo"),
  (12181, "If you cast multiple Quickens on the same turn, they'll all apply to the very ne"),
  (12182, "If you choose the last mode, you draw two cards and discard two cards all while "),
  (12183, "If you return Golgari Grave-Troll from your graveyard directly to the battlefiel"),
  (12184, "If you want, you can return Aetherplasm to your hand and not put anything onto t"),
  (12185, "If your life total is brought to 0 or less at the same time that Truefire Captai"),
  (12186, "In a Two-Headed Giant game, Creeping Chill causes the opposing team to lose 6 li"),
  (12187, "In a Two-Headed Giant game, Ill-Gotten Inheritance's first ability causes the op"),
  (12188, "In a Two-Headed Giant game, if one player on a team loses the game, the entire t"),
  (12189, "In a Two-Headed Giant game, life gained by your teammate won't cause the ability"),
  (12190, "In a multiplayer game, if a player leaves the game, all cards that player owns l"),
  (12191, "It's not possible to tap one Persistent Petitioners to activate both its first a"),
  (12192, "Izzet Guildmage's abilities can copy any instant or sorcery spell with an approp"),
  (12193, "Kasmina's Transmutation overwrites all previous effects that set the creature's "),
  (12194, "Kaya's last ability causes you to gain life equal to the number of cards the tar"),
  (12195, "Keymaster Rogue's last ability isn't optional. If Keymaster Rogue is the only cr"),
  (12196, "Lord of the Void's ability isn't optional. If there is a creature card among the"),
  (12197, "Makeshift Battalion and the other attacking creatures don't have to be attacking"),
  (12198, "Master of Cruelties isn't forced to attack, but if it does, it must do so alone."),
  (12199, "Master of Cruelties's last ability won't trigger if it attacks a planeswalker or"),
  (12200, "Mephitic Vapors affects only creatures on the battlefield at the time it resolve"),
  (12201, "Mortus Strider will return to its owner's hand only if it is still in the gravey"),
  (12202, "Nicol Bolas doesn't gain any static or triggered abilities of other planeswalker"),
  (12203, "Nicol Bolas doesn't remove loyalty abilities from the other planeswalkers."),
  (12204, "Once Aurelia's last ability has resolved, the creature keeps whatever bonuses it"),
  (12205, "Once Makeshift Battalion's ability has triggered, it doesn't matter how many cre"),
  (12206, "Once Pithing Needle has left the battlefield, activated abilities of sources wit"),
  (12207, "Other creatures you control that are both green and white, including Voja, get +"),
  (12208, "Pack Rat's first ability counts any creature you control with the creature type "),
  (12209, "Petrahydrox's ability resolves before the spell or ability that caused it to tri"),
  (12210, "Petrahydrox's ability triggers only if it's on the battlefield when it becomes t"),
  (12211, "Phytohydra's ability doesn't prevent damage. Damage that can't be prevented will"),
  (12212, "Pithing Needle affects cards regardless of what zone they're in. This includes c"),
  (12213, "Players can't normally play a land card from a graveyard. If a player finds a wa"),
  (12214, "Ral Zarek's first ability can target any two permanents. It doesn't matter wheth"),
  (12215, "Resurgence affects only creatures you control at the time it resolves. Creatures"),
  (12216, "Sacrificing a creature that's both black and green will make both abilities trig"),
  (12217, "Savra itself doesn't let you sacrifice creatures. Its abilities trigger whenever"),
  (12218, "Seal of the Guildpact's last ability can't reduce the amount of colored mana you"),
  (12219, "Seal of the Guildpact's last ability doesn't change the mana cost or mana value "),
  (12220, "Shadow Alley Denizen can be chosen as the target of its own ability."),
  (12221, "Sharktocrab's triggered ability can target a creature that's already tapped. Tha"),
  (12222, "The \"legend rule\" means that creating a second Voja while one is already under y"),
  (12223, "The Mountain will remain a creature for the rest of the game. It doesn't have a "),
  (12224, "The Saproling tokens aren't created until after Fists of Ironwood is on the batt"),
  (12225, "The ability that defines Crackling Drake's power works in all zones."),
  (12226, "The ability triggers just once for each life-gaining event, whether it's 1 life "),
  (12227, "The activated ability Gigantoplasm gives itself becomes part of its copiable val"),
  (12228, "The activated ability overwrites all previous effects that set Gigantoplasm's ba"),
  (12229, "The activated ability that Gigantoplasm gives itself doesn't have a duration. It"),
  (12230, "The black creature that entered can be chosen as the target of Shadow Alley Deni"),
  (12231, "The cost reduction can apply to alternative costs such as evoke costs."),
  (12232, "The creature that gets the +1/+1 counter is the creature enchanted by Forced Ada"),
  (12233, "The creature you put onto the battlefield from your hand is blocking the attacki"),
  (12234, "The creature you put onto the battlefield may be the Aetherplasm you just return"),
  (12235, "The declare blockers step is the last chance to cast Devouring Light before crea"),
  (12236, "The effect of Eyes Everywhere's last ability lasts indefinitely. It doesn't wear"),
  (12237, "The five coins you flip for Ral Zarek's last ability aren't called, and no one w"),
  (12238, "The land card you put on top of your library may be one that you just milled or "),
  (12239, "The last ability of Persistent Petitioners lets you ignore the \"four-of\" rule. I"),
  (12240, "The second target of Domri's second ability can be another creature you control,"),
  (12241, "The spell you cast via the triggered ability is cast as part of the resolution o"),
  (12242, "The target creature gains trample and vigilance if it's both red and white. It g"),
  (12243, "The token copies exactly what is printed on the creature and nothing else (unles"),
  (12244, "The token is named \"Voja\" and has creature type \"Wolf.\" This is different from m"),
  (12245, "The token will copy Pack Rat's two abilities. Its power and toughness will be eq"),
  (12246, "The token won't copy counters on Pack Rat, nor will it copy other effects that h"),
  (12247, "The value of X is determined only as Angelic Exaltation's ability begins to reso"),
  (12248, "There's normally no way to cast Fblthp from your library or to have it enter the"),
  (12249, "This looks for the {T} symbol. The phrase \"tap an untapped creature you control\""),
  (12250, "To double a player's life total, that player gains as much life as needed so tha"),
  (12251, "Tomik's middle ability is similar to hexproof, but effects that interact with he"),
  (12252, "Truefire Captain's last ability will trigger even if it is dealt lethal damage. "),
  (12253, "Unbreakable Formation affects only creatures you control at the time it resolves"),
  (12254, "Vigilance only matters when Armory Guard is being declared as an attacking creat"),
  (12255, "When resolving Domri's first ability, if the card you look at isn't a creature c"),
  (12256, "Whether you control a creature with power 4 or greater is checked only after you"),
  (12257, "While Nicol Bolas may end up with an astonishing number of loyalty abilities, yo"),
  (12258, "While casting a spell with convoke, if you sacrifice Wild Cantor to add mana, Wi"),
  (12259, "Wurmweaver Coil can enchant only a green creature. It can't enter attached to a "),
  (12260, "You can choose not to copy anything. In that case, Copy Enchantment simply enter"),
  (12261, "You can choose not to copy anything. In that case, Gigantoplasm enters the battl"),
  (12262, "You can find any number of creature cards, so long as their total mana value is "),
  (12263, "You can name any card, even if that card doesn't normally have an activated abil"),
  (12264, "You can still gain 4 life even if the target opponent can't sacrifice a creature"),
  (12265, "You can tap any two untapped white and/or blue creatures you control, including "),
  (12266, "You can tap any untapped creature you control, including one you haven't control"),
  (12267, "You can't cast Bedazzle without a target nonbasic land and a target opponent or "),
  (12268, "You choose the color when the ability resolves."),
  (12269, "You choose which ability the target creature gains as Gideon's first loyalty abi"),
  (12270, "You choose which player, planeswalker, or battle the new creature is attacking. "),
  (12271, "You create the Saproling tokens, even if Fists of Ironwood enters the battlefiel"),
  (12272, "You decide on resolution if you are tapping or untapping, and which kind of perm"),
  (12273, "You don't choose a sorcery card when Quicken resolves. Rather, this sets up a ru"),
  (12274, "You gain only 4 life, even if you control more than one creature with power 4 or"),
  (12275, "You may find any card with Plains, Island, Swamp, Mountain, or Forest on its typ"),
  (12276, "You may sacrifice Teysa itself to help pay for its first ability, but Teysa dyin"),
  (12277, "You must choose two different colors."),
  (12278, "You won't have to discard any cards during the cleanup step of the turn you cast")
]).isNone

end Mtg.Engine.RvrRulingTests.Part1

/-! ### Part 2: Live `Game` checks exercising official RVR Oracle rulings & signature mechanics -/

namespace Mtg.Engine.RvrRulingTests.Part2

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests

private def rvrMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfRvr (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def clearLibRvr (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def hasPermanentRvr (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def isErrRvr {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def testUncounterableDmgSorcery : CardDef :=
  fromOracle [
    "Unpreventable Ping RVR",
    "{R}",
    "Instant",
    "Damage can't be prevented this turn.",
    "Unpreventable Ping RVR deals 3 damage to target creature or planeswalker."
  ]

private def testPreventDamageInstant : CardDef :=
  fromOracle [
    "Prevent All Player Damage RVR",
    "{W}",
    "Instant",
    "Prevent all damage that would be dealt to you this turn."
  ]

private def testTapCreature : CardDef :=
  fromOracle [
    "Tapper RVR",
    "{1}{U}",
    "Creature — Wizard",
    "1/1",
    "{T}: Draw a card."
  ]

private def testTapCostNoSymbolCreature : CardDef :=
  fromOracle [
    "Convoke-Style RVR",
    "{1}{W}",
    "Creature — Soldier",
    "2/2",
    "Tap an untapped creature you control: Draw a card."
  ]

private def testGrantTapAura : CardDef :=
  fromOracle [
    "Grant Tap Aura RVR",
    "{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has \"{T}: Draw a card.\""
  ]

private def testFirstStrikeAttacker : CardDef :=
  fromOracle [
    "First Striker RVR",
    "{2}{W}",
    "Creature — Knight",
    "2/2",
    "First strike"
  ]

private def testMustAttackCreature : CardDef :=
  fromOracle [
    "Must Attacker RVR",
    "{1}{R}",
    "Creature — Goblin",
    "2/2",
    "This creature attacks each combat if able."
  ]

private def testCantBlockCreature : CardDef :=
  fromOracle [
    "Cant Blocker RVR",
    "{2}{R}",
    "Creature — Warrior",
    "4/4",
    "This creature can't block."
  ]

private def testBlockTriggerWatcher : CardDef :=
  fromOracle [
    "Block Watcher RVR",
    "{1}{W}",
    "Enchantment",
    "Whenever a creature blocks, you gain 5 life."
  ]

private def testTargetLandSorcery : CardDef :=
  fromOracle [
    "Stone Rain RVR",
    "{2}{R}",
    "Sorcery",
    "Destroy target land."
  ]

private def testTargetGyLandSorcery : CardDef :=
  fromOracle [
    "Return Gy Land RVR",
    "{G}",
    "Sorcery",
    "Return target land card from a graveyard to its owner's hand."
  ]

private def testPlayLandFromGyStatic : CardDef :=
  fromOracle [
    "Crucible Test RVR",
    "{3}",
    "Artifact",
    "You may play lands from your graveyard."
  ]

private def testRedWhiteCreature : CardDef :=
  fromOracle [
    "Boros Soldier RVR",
    "{R}{W}",
    "Creature — Soldier",
    "2/2"
  ]

private def testColorlessCreature : CardDef :=
  fromOracle [
    "Myr Test RVR",
    "{2}",
    "Artifact Creature — Myr",
    "1/1"
  ]

private def testAllFiveColorsCreature : CardDef :=
  fromOracle [
    "Five Color Test RVR",
    "{W}{U}{B}{R}{G}",
    "Creature — Avatar",
    "5/5"
  ]

private def testTwoColorCreature : CardDef :=
  fromOracle [
    "Simic Bear RVR",
    "{G}{U}",
    "Creature — Frog",
    "2/2"
  ]

private def testBlueCreature : CardDef :=
  fromOracle [
    "Blue Bear RVR",
    "{1}{U}",
    "Creature — Merfolk",
    "2/2"
  ]

private def testNonManaPingCreature : CardDef :=
  fromOracle [
    "Prodigal Test RVR",
    "{2}{R}",
    "Creature — Wizard",
    "1/1",
    "{T}: This creature deals 1 damage to any target."
  ]

private def testSmallCreatureMv2 : CardDef :=
  fromOracle [
    "Hulk Target Two RVR",
    "{1}{G}",
    "Creature — Elf",
    "2/2"
  ]

private def testBigCreatureMv4 : CardDef :=
  fromOracle [
    "Hulk Target Four RVR",
    "{3}{G}",
    "Creature — Beast",
    "4/4"
  ]

private def testCounterspell : CardDef :=
  fromOracle [
    "Cancel RVR",
    "{1}{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def testLegendaryCreature : CardDef :=
  fromOracle [
    "Legend Test RVR",
    "{1}{W}",
    "Legendary Creature — Human",
    "2/2"
  ]

private def testEnchantCreatureAura : CardDef :=
  fromOracle [
    "Pump Aura RVR",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def testWhiteBlueCreature : CardDef :=
  fromOracle [
    "Azorius Knight RVR",
    "{W}{U}",
    "Creature — Knight",
    "2/2"
  ]

private def testZeroMvCreature : CardDef :=
  fromOracle [
    "Ornithopter Test RVR",
    "{0}",
    "Artifact Creature — Thopter",
    "0/2"
  ]

private def testSuspendSorcery : CardDef :=
  fromOracle [
    "Suspend Sorcery RVR",
    "{3}{U}",
    "Sorcery",
    "Suspend 2—{U}",
    "Draw a card."
  ]

/-! #### 1. Haunt (CR 702.55a): Orzhov Euthanist ETB + dies exile + haunted dies trigger -/

#guard
  let g0 :=
    withBlackMana (withRedMana
      (addToHand (addToHand (addToHand (addPermanent (addPermanent rvrMain
        hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
        orzhovEuthanist ⟨0⟩) shock ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 4
  -- Deal 2 nonlethal damage to Hill Giant (3/3), cast Orzhov Euthanist -> destroys Hill Giant on ETB
  let giant := namedPermanent g0 "Hill Giant"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gDmg := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.permanent giant.id)) ⟨0⟩ .pay) 40
  let euth := handCardNamed gDmg ⟨0⟩ "Orzhov Euthanist"
  let gCast := passBoth (mustApply (mustApply gDmg ⟨0⟩ (.cast euth.id)) ⟨0⟩ .pay)
  let gEtb := Idle.settle (mustApply gCast ⟨0⟩ (.target (.permanent giant.id))) 40
  let giantDead := !hasPermanentRvr gEtb ⟨1⟩ "Hill Giant"
  -- Kill Orzhov Euthanist -> haunts Grizzly Bears
  let euthBf := namedPermanent gEtb "Orzhov Euthanist"
  let bears := namedPermanent gEtb "Grizzly Bears"
  let bolt := handCardNamed gEtb ⟨0⟩ "Lightning Bolt"
  let gKillE := passBoth (mustApply (proposeTargeted gEtb ⟨0⟩ bolt.id (.permanent euthBf.id)) ⟨0⟩ .pay)
  let gHaunted := Idle.settle (mustApply gKillE ⟨0⟩ (.target (.permanent bears.id))) 40
  giantDead &&
    gHaunted.objects.any (fun o =>
      o.zone == .exile && gHaunted.name o == "Orzhov Euthanist" && o.status.hauntingId == some bears.id)

/-! #### 2. Forecast (CR 702.57a / Ruling 12265): Sky Hussar upkeep-only, once/turn, sick creatures OK -/

#guard
  let gUp := emptyHand (skipTo (skipTo (skipTo started .end 40) .precombatMain 40) .upkeep 80) ⟨0⟩
  -- Both Azorius Knights are summoning sick (ruling 12265: still tappable for Forecast!)
  let g0 :=
    withBlueMana (withWhiteMana
      (addToHand (addPermanent (addPermanent gUp
        testWhiteBlueCreature ⟨0⟩ ⟨0⟩) testWhiteBlueCreature ⟨0⟩ ⟨0⟩) skyHussar ⟨0⟩)
      ⟨0⟩ 3) ⟨0⟩ 3
  let sh := handCardNamed g0 ⟨0⟩ "Sky Hussar"
  let knights := (g0.permanentsOf ⟨0⟩).filter (fun o => g0.name o == "Azorius Knight RVR")
  let k1 := (knights[0]!).id
  let k2 := (knights[1]!).id
  -- Can activate during your upkeep
  let gAct1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate sh.id 0)) ⟨0⟩ (.choosePermanents #[k1, k2])) 40
  -- Cannot activate a second time this turn even if creatures untap
  let gUntap := { gAct1 with objects := gAct1.objects.map fun (o : GameObject) =>
    if o.isOnBattlefield then { o with status := { o.status with tapped := false } } else o }
  let secondRejected := isErrRvr (gUntap.apply ⟨0⟩ (.activate sh.id 0))
  -- Cannot activate during main phase
  let gMain :=
    withBlueMana (withWhiteMana
      (addToHand (addPermanent (addPermanent rvrMain
        testWhiteBlueCreature ⟨0⟩ ⟨0⟩) testWhiteBlueCreature ⟨0⟩ ⟨0⟩) skyHussar ⟨0⟩)
      ⟨0⟩ 2) ⟨0⟩ 2
  let shMain := handCardNamed gMain ⟨0⟩ "Sky Hussar"
  let mainRejected := isErrRvr (gMain.apply ⟨0⟩ (.activate shMain.id 0))
  (gAct1.player ⟨0⟩).hand.size == 2 && secondRejected && mainRejected

/-! #### 3. Aetherplasm (Rulings 12072, 12075, 12184, 12233, 12234) -/

#guard
  let gTurn1 := skipTo (skipTo started .end 40) .precombatMain 60
  let g0 := readyBfRvr (addToHand
    (addPermanent (addPermanent (addPermanent (emptyHand gTurn1 ⟨0⟩)
      hillGiant ⟨1⟩ ⟨1⟩) aetherplasm ⟨0⟩ ⟨0⟩) testBlockTriggerWatcher ⟨1⟩ ⟨1⟩)
    testCantBlockCreature ⟨0⟩)
  let gDeclAtk := skipToPending g0 .declareAttackers 40
  let giant := namedPermanent gDeclAtk "Hill Giant"
  let gAtk := passBoth (mustApply gDeclAtk ⟨1⟩ (.declareAttackers #[giant.id]))
  let plasm := namedPermanent gAtk "Aetherplasm"
  let gBlk := mustApply gAtk ⟨0⟩ (.declareBlockers #[(plasm.id, giant.id)])
  -- APNAP: ⟨1⟩'s Block Watcher goes on bottom, ⟨0⟩'s Aetherplasm trigger goes on top!
  let gPrompt := passBoth gBlk
  -- Branch A (Rulings 12233 & 12075): put "can't block" creature onto battlefield blocking; no second block trigger!
  let gAccA := mustApply gPrompt ⟨0⟩ .accept
  let cantBlk := handCardNamed gAccA ⟨0⟩ "Cant Blocker RVR"
  let gPutA := Idle.settle (mustApply gAccA ⟨0⟩ (.choosePermanents #[cantBlk.id])) 40
  let gPostA := skipTo gPutA .postcombatMain 60
  let branchAOk :=
    hasPermanentRvr gPostA ⟨0⟩ "Cant Blocker RVR" &&
    !hasPermanentRvr gPostA ⟨1⟩ "Hill Giant" &&
    (gPostA.player ⟨1⟩).life == 25 -- Only ONE +5 life trigger (NOT two, Ruling 12075)!
  -- Branch B (Ruling 12234): put Aetherplasm itself back onto the battlefield blocking!
  let gAccB := mustApply gPrompt ⟨0⟩ .accept
  let plasmInHand := handCardNamed gAccB ⟨0⟩ "Aetherplasm"
  let gPutB := Idle.settle (mustApply gAccB ⟨0⟩ (.choosePermanents #[plasmInHand.id])) 40
  let branchBOk :=
    hasPermanentRvr gPutB ⟨0⟩ "Aetherplasm" &&
    (namedPermanent gPutB "Aetherplasm").status.blocking.contains giant.id
  -- Branch C (Ruling 12184): decline putting any creature -> Hill Giant stays blocked, deals 0 to player!
  let gAccC := mustApply gPrompt ⟨0⟩ .accept
  let gDeclC := Idle.settle (mustApply gAccC ⟨0⟩ .decline) 40
  let gPostC := skipTo gDeclC .postcombatMain 60
  let branchCOk :=
    (gPostC.player ⟨0⟩).life == 20 &&
    (gPostC.player ⟨1⟩).life == 25 &&
    (gPostC.handObjects ⟨0⟩).any (fun o => gPostC.name o == "Aetherplasm")
  branchAOk && branchBOk && branchCOk

/-! #### 4. Master of Cruelties (Rulings 12085, 12105, 12198, 12199) -/

#guard
  -- Ruling 12198: cannot attack with another creature; if another creature must attack, Master can't attack
  let gPair := readyBfRvr (addPermanent (addPermanent rvrMain masterOfCruelties ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let gAtkPair := skipToPending gPair .declareAttackers 40
  let mocId := (namedPermanent gAtkPair "Master of Cruelties").id
  let bearId := (namedPermanent gAtkPair "Grizzly Bears").id
  let togetherRejected := isErrRvr (gAtkPair.apply ⟨0⟩ (.declareAttackers #[mocId, bearId]))
  let gMust := readyBfRvr (addPermanent (addPermanent rvrMain masterOfCruelties ⟨0⟩ ⟨0⟩) testMustAttackCreature ⟨0⟩ ⟨0⟩)
  let gAtkMust := skipToPending gMust .declareAttackers 40
  let mocMustId := (namedPermanent gAtkMust "Master of Cruelties").id
  let mustId := (namedPermanent gAtkMust "Must Attacker RVR").id
  let mocOverMustRejected := isErrRvr (gAtkMust.apply ⟨0⟩ (.declareAttackers #[mocMustId]))
  let mustAloneOk := (gAtkMust.apply ⟨0⟩ (.declareAttackers #[mustId])).isOk
  -- Ruling 12085 & 12105: attacks player alone unblocked -> life becomes 1 (even if damage unpreventable!), assigns 0 combat damage!
  let gSolo := readyBfRvr (addPermanent rvrMain masterOfCruelties ⟨0⟩ ⟨0⟩)
  let gSoloUnprev := gSolo.createEffect (.gameRule (.damageCantBePrevented false none) .untilEndOfTurn)
  let gAtkSolo := skipToPending gSoloUnprev .declareAttackers 40
  let mocSoloId := (namedPermanent gAtkSolo "Master of Cruelties").id
  let gBlkSolo := passBoth (mustApply gAtkSolo ⟨0⟩ (.declareAttackers #[mocSoloId]))
  let gAfterSolo := skipTo (mustApply gBlkSolo ⟨1⟩ (.declareBlockers #[])) .postcombatMain 60
  let soloLifeOne := (gAfterSolo.player ⟨1⟩).life == 1 && !gAfterSolo.over
  -- Ruling 12199: attacking a planeswalker does NOT trigger Master of Cruelties's last ability
  let gPw := readyBfRvr (addPermanent (addPermanent rvrMain masterOfCruelties ⟨0⟩ ⟨0⟩) ralZarek ⟨1⟩ ⟨1⟩)
  let ralBf := namedPermanent gPw "Ral Zarek"
  let gPw := gPw.addCounters ralBf .loyalty 4
  let gAtkPw := skipToPending gPw .declareAttackers 40
  let mocPwId := (namedPermanent gAtkPw "Master of Cruelties").id
  let gBlkPw := passBoth (mustApply gAtkPw ⟨0⟩ (.declareAttackers #[mocPwId] (planeswalkers := #[some ralBf.id])))
  let gAfterPw := skipTo (mustApply gBlkPw ⟨1⟩ (.declareBlockers #[])) .postcombatMain 60
  let pwNoTrigger := (gAfterPw.player ⟨1⟩).life == 20 && (namedPermanent gAfterPw "Ral Zarek").status.loyaltyCounters == 3
  togetherRejected && mocOverMustRejected && mustAloneOk && soloLifeOne && pwNoTrigger

/-! #### 5. Phytohydra (Rulings 12122, 12140, 12211): unpreventable damage & first strike -/

#guard
  -- Ruling 12211: unpreventable damage still becomes +1/+1 counters on Phytohydra!
  let g0 := withRedMana (addToHand (addPermanent rvrMain phytohydra ⟨0⟩ ⟨0⟩) testUncounterableDmgSorcery ⟨0⟩) ⟨0⟩ 2
  let ph := namedPermanent g0 "Phytohydra"
  let sp := handCardNamed g0 ⟨0⟩ "Unpreventable Ping RVR"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sp.id (.permanent ph.id)) ⟨0⟩ .pay) 40
  let ph1 := namedPermanent g1 "Phytohydra"
  let unprevOk := ph1.status.plusOnePlusOne == 3 && g1.power ph1 == 4 && g1.toughness ph1 == 4 && ph1.status.damage == 0
  -- Ruling 12122: blocked by first striker -> gets 2 +1/+1 counters in first-strike step, then deals 3 damage in regular step!
  let gFs := readyBfRvr (addPermanent (addPermanent rvrMain phytohydra ⟨0⟩ ⟨0⟩) testFirstStrikeAttacker ⟨1⟩ ⟨1⟩)
  let gAtkFs := skipToPending gFs .declareAttackers 40
  let phFs := namedPermanent gAtkFs "Phytohydra"
  let knFs := namedPermanent gAtkFs "First Striker RVR"
  let gBlkFs := passBoth (mustApply gAtkFs ⟨0⟩ (.declareAttackers #[phFs.id]))
  let gAfterFs := skipTo (mustApply gBlkFs ⟨1⟩ (.declareBlockers #[(knFs.id, phFs.id)])) .postcombatMain 60
  let fsOk :=
    hasPermanentRvr gAfterFs ⟨0⟩ "Phytohydra" &&
    (namedPermanent gAfterFs "Phytohydra").status.plusOnePlusOne == 2 &&
    !hasPermanentRvr gAfterFs ⟨1⟩ "First Striker RVR"
  unprevOk && fsOk

/-! #### 6. Carom (Rulings 12091, 12145): 1 damage redirect, 3-damage split, left-bf no-op -/

#guard
  let g0 :=
    withWhiteMana (withRedMana
      (addToHand (addToHand (addPermanent (addPermanent rvrMain
        hillGiant ⟨0⟩ ⟨0⟩) canyonMinotaur ⟨1⟩ ⟨1⟩) carom ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 3
  let giant := namedPermanent g0 "Hill Giant"
  let mino := namedPermanent g0 "Canyon Minotaur"
  let car := handCardNamed g0 ⟨0⟩ "Carom"
  let gCar := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast car.id))
    ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ (.target (.permanent mino.id))) ⟨0⟩ .pay) 40
  -- Ruling 12091: drew a card on resolve (had 2 in hand -> cast Carom -> drew 1 -> 2 in hand)
  let drewOnResolve := (gCar.player ⟨0⟩).hand.size == 2
  -- Bolt Hill Giant for 3 -> 1 redirected to Canyon Minotaur, 2 stays on Hill Giant (both survive!)
  let bolt := handCardNamed gCar ⟨0⟩ "Lightning Bolt"
  let gBolt := Idle.settle (mustApply (proposeTargeted gCar ⟨0⟩ bolt.id (.permanent giant.id)) ⟨0⟩ .pay) 40
  let splitOk :=
    (namedPermanent gBolt "Hill Giant").status.damage == 2 &&
    (namedPermanent gBolt "Canyon Minotaur").status.damage == 1
  -- Ruling 12145: if second target leaves battlefield before damage, no damage is redirected
  let g0b :=
    withWhiteMana (withRedMana
      (addToHand (addToHand (addToHand (addPermanent (addPermanent rvrMain
        hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) carom ⟨0⟩) shock ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 4
  let gB := namedPermanent g0b "Hill Giant"
  let bB := namedPermanent g0b "Grizzly Bears"
  let cB := handCardNamed g0b ⟨0⟩ "Carom"
  let gCarB := Idle.settle (mustApply (mustApply (mustApply (mustApply g0b ⟨0⟩ (.cast cB.id))
    ⟨0⟩ (.target (.permanent gB.id))) ⟨0⟩ (.target (.permanent bB.id))) ⟨0⟩ .pay) 40
  let shB := handCardNamed gCarB ⟨0⟩ "Shock"
  let gKillB := Idle.settle (mustApply (proposeTargeted gCarB ⟨0⟩ shB.id (.permanent bB.id)) ⟨0⟩ .pay) 40
  let boltB := handCardNamed gKillB ⟨0⟩ "Lightning Bolt"
  let gBoltB := Idle.settle (mustApply (proposeTargeted gKillB ⟨0⟩ boltB.id (.permanent gB.id)) ⟨0⟩ .pay) 40
  let leftBfOk := !hasPermanentRvr gBoltB ⟨0⟩ "Hill Giant" -- took all 3 damage and died
  drewOnResolve && splitOk && leftBfOk

/-! #### 7. Demonfire (Hellbent uncounterable + unpreventable + exile on die) -/

#guard
  -- Hellbent (empty hand after casting Demonfire): cannot be countered, damage can't be prevented, creature exiled!
  let g0 :=
    withBlueMana (withRedMana
      (addToHand (addToHand (addPermanent rvrMain grizzlyBears ⟨1⟩ ⟨1⟩)
        demonfire ⟨0⟩) testCounterspell ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 3
  let df := handCardNamed g0 ⟨0⟩ "Demonfire"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gCast := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast df.id))
    ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay
  -- Opponent tries to Counterspell while caster is hellbent -> fails to counter, Demonfire resolves and exiles Bears!
  let dfStackId := gCast.stack.back!.objectId
  let gP1 := mustApply gCast ⟨0⟩ .pass
  let cs := handCardNamed gP1 ⟨1⟩ "Cancel RVR"
  let gCounter := Idle.settle (mustApply (proposeTargeted gP1 ⟨1⟩ cs.id (.card dfStackId)) ⟨1⟩ .pay) 40
  let hellbentExiled :=
    !hasPermanentRvr gCounter ⟨1⟩ "Grizzly Bears" &&
    gCounter.objects.any (fun o => o.zone == .exile && gCounter.name o == "Grizzly Bears")
  hellbentExiled

/-! #### 8. Kaya, Orzhov Usurper (-5, Ruling 12194): gain life even if damage prevented -/

#guard
  let g0 :=
    withWhiteMana (addToHand (addPermanent rvrMain kayaOrzhovUsurper ⟨0⟩ ⟨0⟩)
      testPreventDamageInstant ⟨1⟩) ⟨1⟩ 2
  let (g0, ex1) := g0.allocObject grizzlyBears ⟨1⟩ .exile none
  let (g0, ex2) := g0.allocObject hillGiant ⟨1⟩ .exile none
  let (g0, ex3) := g0.allocObject grayOgre ⟨1⟩ .exile none
  let _ := (ex1, ex2, ex3)
  let kaya := namedPermanent g0 "Kaya, Orzhov Usurper"
  let g5 := g0.addCounters kaya .loyalty 5
  -- Opponent casts damage prevention on themselves first
  let gP1 := mustApply g5 ⟨0⟩ .pass
  let prev := handCardNamed gP1 ⟨1⟩ "Prevent All Player Damage RVR"
  let gPrev := Idle.settle (mustApply (mustApply gP1 ⟨1⟩ (.cast prev.id)) ⟨1⟩ .pay) 40
  -- Now activate Kaya's -5 (index 2) targeting opponent ⟨1⟩ who owns 3 cards in exile
  let gDone := Idle.settle (mustApply (mustApply gPrev ⟨0⟩ (.activate kaya.id 2))
    ⟨0⟩ (.target (.player ⟨1⟩))) 40
  -- Damage prevented (⟨1⟩ still at 20 life), YET ⟨0⟩ still gained 3 life (20 -> 23) per Ruling 12194!
  (gDone.player ⟨1⟩).life == 20 && (gDone.player ⟨0⟩).life == 23

/-! #### 9. Tomik, Distinguished Advokist (Rulings 12213, 12251): battlefield & graveyard lands -/

#guard
  let g0 :=
    withRedMana (withGreenMana
      (addToHand (addToHand (addToHand
        (addToGraveyard (addPermanent (addPermanent (addPermanent rvrMain
          tomikDistinguishedAdvokist ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) testPlayLandFromGyStatic ⟨1⟩ ⟨1⟩)
          mountain ⟨1⟩)
        testTargetLandSorcery ⟨1⟩) testTargetGyLandSorcery ⟨1⟩) testTargetLandSorcery ⟨0⟩)
      ⟨1⟩ 2) ⟨1⟩ 3
  -- Give opponent turn to cast sorceries / try playing land from graveyard
  let gOpp := withRedMana (withGreenMana (skipTo (skipTo g0 .end 40) .precombatMain 60) ⟨1⟩ 2) ⟨1⟩ 3
  let sr := handCardNamed gOpp ⟨1⟩ "Stone Rain RVR"
  let gyRet := handCardNamed gOpp ⟨1⟩ "Return Gy Land RVR"
  let bfForest := namedPermanent gOpp "Forest"
  let gyMtn := namedGraveyardCard gOpp ⟨1⟩ "Mountain"
  -- Opponent cannot target battlefield Forest, cannot target graveyard Mountain, cannot play Mountain from graveyard
  let cantTargetBf := isErrRvr (gOpp.apply ⟨1⟩ (.cast sr.id))
  let cantTargetGy := isErrRvr (gOpp.apply ⟨1⟩ (.cast gyRet.id))
  let cantPlayGyLand := isErrRvr (gOpp.apply ⟨1⟩ (.playLand gyMtn.id))
  -- Ruling 12251: Forest does NOT have hexproof!
  let notHexproof := !gOpp.hasHexproof bfForest
  cantTargetBf && cantTargetGy && cantPlayGyLand && notHexproof

/-! #### 10. Magewright's Stone (Rulings 12137, 12249): granted {T} OK, tap-creature cost NOT OK -/

#guard
  let gBase :=
    addPermanent (addPermanent (addPermanent (addPermanent rvrMain
      magewrightsStone ⟨0⟩ ⟨0⟩) testTapCreature ⟨0⟩ ⟨0⟩) testTapCostNoSymbolCreature ⟨0⟩ ⟨0⟩)
      grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent gBase "Grizzly Bears"
  let g0 := withBlueMana (addAttachedAura gBase testGrantTapAura bears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let stone := namedPermanent g0 "Magewright's Stone"
  let tapper := namedPermanent g0 "Tapper RVR"
  let conv := namedPermanent g0 "Convoke-Style RVR"
  let g1 := { g0 with objects := g0.objects.map fun (o : GameObject) =>
    if o.id == tapper.id || o.id == conv.id || o.id == bears.id then
      { o with status := { o.status with tapped := true } }
    else o }
  let targets := g1.legalTargets ⟨0⟩ (g1.activatedAbilitiesOf stone)[0]!.effect (some stone.id)
  targets.contains (.permanent tapper.id) &&
    targets.contains (.permanent bears.id) && -- Ruling 12137: granted {T} counts!
    !targets.contains (.permanent conv.id)    -- Ruling 12249: "Tap an untapped creature" does NOT count!

/-! #### 11. Nicol Bolas, Dragon-God static (Rulings 12202, 12203, 12257) & -8 ultimate -/

#guard
  let g0 := addPermanent (addPermanent rvrMain nicolBolasDragonGod ⟨0⟩ ⟨0⟩) ralZarek ⟨1⟩ ⟨1⟩
  let bolas := namedPermanent g0 "Nicol Bolas, Dragon-God"
  let ral := namedPermanent g0 "Ral Zarek"
  let g0 := (g0.addCounters bolas .loyalty 8).addCounters ral .loyalty 4
  let bolasAbs := g0.activatedAbilitiesOf bolas
  let ralAbs := g0.activatedAbilitiesOf ral
  -- Bolas has his own 3 loyalty abilities + Ral Zarek's 3 loyalty abilities = 6 (Rulings 12202, 12203)
  let gainedLoyaltyOk := bolasAbs.size == 6 && ralAbs.size == 3
  -- Ruling 12257: activating Bolas's -8 (index 2) makes opponent without legendary creature/planeswalker lose;
  -- here opponent ⟨1⟩ controls Ral Zarek (planeswalker), so ⟨1⟩ survives!
  let gUltWithPw := Idle.settle (mustApply g0 ⟨0⟩ (.activate bolas.id 2)) 40
  let survivedWithPw := !gUltWithPw.over
  -- Without planeswalker or legendary creature, opponent loses on -8!
  let gNoLeg := addPermanent rvrMain nicolBolasDragonGod ⟨0⟩ ⟨0⟩
  let bNoLeg := namedPermanent gNoLeg "Nicol Bolas, Dragon-God"
  let gNoLeg := gNoLeg.addCounters bNoLeg .loyalty 8
  let gUltLose := Idle.settle (mustApply gNoLeg ⟨0⟩ (.activate bNoLeg.id 2)) 40
  let lostWithoutLeg := gUltLose.over && !gUltLose.stillInGame ⟨1⟩ && gUltLose.stillInGame ⟨0⟩
  -- With a legendary creature, opponent survives -8!
  let gWithLeg := addPermanent (addPermanent rvrMain nicolBolasDragonGod ⟨0⟩ ⟨0⟩) testLegendaryCreature ⟨1⟩ ⟨1⟩
  let bWithLeg := namedPermanent gWithLeg "Nicol Bolas, Dragon-God"
  let gWithLeg := gWithLeg.addCounters bWithLeg .loyalty 8
  let gUltLeg := Idle.settle (mustApply gWithLeg ⟨0⟩ (.activate bWithLeg.id 2)) 40
  gainedLoyaltyOk && survivedWithPw && lostWithoutLeg && !gUltLeg.over

/-! #### 12. Illusionist's Bracers (Rulings 12079, 12151, 12162): copies non-mana, ignores mana -/

#guard
  let g0 :=
    readyBfRvr (addPermanent (addPermanent rvrMain testNonManaPingCreature ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩)
  let pinger := namedPermanent g0 "Prodigal Test RVR"
  let g1 := addAttachedAura g0 illusionistsBracers pinger ⟨0⟩ ⟨0⟩
  -- Activate pinger targeting opponent ⟨1⟩ -> Illusionist's Bracers triggers and copies it -> 2 total damage!
  let gAct := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate pinger.id 0))
    ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let copiedPingOk := (gAct.player ⟨1⟩).life == 18
  -- Attached to Llanowar Elves -> tapping for mana does NOT trigger Illusionist's Bracers
  let elves := namedPermanent g0 "Llanowar Elves"
  let g2 := addAttachedAura g0 illusionistsBracers elves ⟨0⟩ ⟨0⟩
  let gMana := mustApply g2 ⟨0⟩ (.tapForMana elves.id (.colored .green))
  let manaNotCopied := gMana.stack.isEmpty && !gMana.hasWaitingTriggers
  copiedPingOk && manaNotCopied

/-! #### 13. Gideon Blackblade (Rulings 12081, 12138, 12143) -/

#guard
  let g0 := addPermanent rvrMain gideonBlackblade ⟨0⟩ ⟨0⟩
  let gid := namedPermanent g0 "Gideon Blackblade"
  let g0 := g0.addCounters gid .loyalty 4
  -- During your turn: 4/4 indestructible Human Soldier creature AND planeswalker!
  let ownTurnOk :=
    g0.isCreature gid && g0.isPlaneswalker gid &&
    g0.power gid == 4 && g0.toughness gid == 4 && g0.hasIndestructible gid
  -- Normal Shock during your turn is prevented (0 damage, 4 loyalty)
  let gShock := withRedMana (addToHand g0 shock ⟨1⟩) ⟨1⟩ 1
  let gShockP1 := mustApply gShock ⟨0⟩ .pass
  let sh := handCardNamed gShockP1 ⟨1⟩ "Shock"
  let gAfterShock := Idle.settle (mustApply (proposeTargeted gShockP1 ⟨1⟩ sh.id (.permanent gid.id)) ⟨1⟩ .pay) 40
  let preventedOk := (namedPermanent gAfterShock "Gideon Blackblade").status.loyaltyCounters == 4 &&
    (namedPermanent gAfterShock "Gideon Blackblade").status.damage == 0
  -- Ruling 12143: unpreventable damage marks damage AND removes loyalty!
  let gUnprev := withRedMana (addToHand g0 testUncounterableDmgSorcery ⟨1⟩) ⟨1⟩ 1
  let gUnprevP1 := mustApply gUnprev ⟨0⟩ .pass
  let up := handCardNamed gUnprevP1 ⟨1⟩ "Unpreventable Ping RVR"
  let gAfterUnprev := Idle.settle (mustApply (proposeTargeted gUnprevP1 ⟨1⟩ up.id (.permanent gid.id)) ⟨1⟩ .pay) 40
  let unprevGid := namedPermanent gAfterUnprev "Gideon Blackblade"
  let unprevOk := unprevGid.status.loyaltyCounters == 1 && unprevGid.status.damage == 3
  -- On opponent's turn: NOT a creature
  let gOppTurn := skipTo (skipTo g0 .end 40) .precombatMain 60
  let oppTurnOk := !gOppTurn.isCreature (namedPermanent gOppTurn "Gideon Blackblade") &&
    gOppTurn.isPlaneswalker (namedPermanent gOppTurn "Gideon Blackblade")
  ownTurnOk && preventedOk && unprevOk && oppTurnOk

/-! #### 14. Seal of the Guildpact (Rulings 12134, 12218, 12219, 12277): 0/1/2 generic reduction -/

#guard
  let g0 :=
    addToHand (addToHand (addToHand (addToHand rvrMain
      sealOfTheGuildpact ⟨0⟩) skyHussar ⟨0⟩) testBlueCreature ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := g0.addMana ⟨0⟩ .colorless 5
  let sealCard := handCardNamed g0 ⟨0⟩ "Seal of the Guildpact"
  let gPrompt := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sealCard.id)) ⟨0⟩ .pay)
  -- 10 distinct color pairs (Ruling 12277)
  let tenPairs := match gPrompt.pending with | .chooseReplacement _ cs => cs.size == 10 | _ => false
  -- Choose (White, Blue) = index 0
  let g1 := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseMode 0)) 40
  let hussar := handCardNamed g1 ⟨0⟩ "Sky Hussar"
  let blueBear := handCardNamed g1 ⟨0⟩ "Blue Bear RVR"
  let greenBear := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let c2 := g1.playManaCost hussar hussar.printed       -- {3}{W}{U} -> {1}{W}{U}
  let c1 := g1.playManaCost blueBear blueBear.printed   -- {1}{U} -> {U}
  let c0 := g1.playManaCost greenBear greenBear.printed -- {1}{G} -> {1}{G}
  tenPairs && c2.genericCount == 1 && c1.genericCount == 0 && c0.genericCount == 1

/-! #### 15. Simic Guildmage ({1}{G} same-controller + {1}{U} move Aura; Rulings 12106, 12107, 12108) -/

#guard
  let g0 :=
    withGreenMana (addPermanent (addPermanent (addPermanent rvrMain
      simicGuildmage ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ 3
  let gm := namedPermanent g0 "Simic Guildmage"
  let b := namedPermanent g0 "Grizzly Bears"
  let h := namedPermanent g0 "Hill Giant"
  let g0 := g0.addCounters b .plusOnePlusOne 1
  -- Move +1/+1 counter between two creatures controlled by opponent ⟨1⟩ (Ruling 12106!)
  let gMoved := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate gm.id 0))
    ⟨0⟩ (.target (.permanent b.id))) ⟨0⟩ (.target (.permanent h.id))) ⟨0⟩ .pay) 40
  let moveCtrOk :=
    (namedPermanent gMoved "Grizzly Bears").status.plusOnePlusOne == 0 &&
    (namedPermanent gMoved "Hill Giant").status.plusOnePlusOne == 1
  -- Ruling 12108: {1}{U} with only 1 legal permanent (no other permanent controlled by host's controller) -> no-op
  let gSolo := withBlueMana (addAttachedAura
    (addPermanent (addPermanent rvrMain simicGuildmage ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
    testEnchantCreatureAura (namedPermanent (addPermanent (addPermanent rvrMain simicGuildmage ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) "Grizzly Bears") ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let gmS := namedPermanent gSolo "Simic Guildmage"
  let auraS := namedPermanent gSolo "Pump Aura RVR"
  let bS := namedPermanent gSolo "Grizzly Bears"
  let gNoMove := Idle.settle (mustApply (mustApply (mustApply gSolo ⟨0⟩ (.activate gmS.id 1))
    ⟨0⟩ (.target (.permanent auraS.id))) ⟨0⟩ .pay) 40
  moveCtrOk && (namedPermanent gNoMove "Pump Aura RVR").attachedTo == some bS.id

/-! #### 16. Civic Saber (Ruling 12094): +0/+0 colorless, +2/+0 two-color, +5/+0 five-color -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent rvrMain
    testColorlessCreature ⟨0⟩ ⟨0⟩) testTwoColorCreature ⟨0⟩ ⟨0⟩) testAllFiveColorsCreature ⟨0⟩ ⟨0⟩
  let gA := addAttachedAura g0 civicSaber (namedPermanent g0 "Myr Test RVR") ⟨0⟩ ⟨0⟩
  let gB := addAttachedAura g0 civicSaber (namedPermanent g0 "Simic Bear RVR") ⟨0⟩ ⟨0⟩
  let gC := addAttachedAura g0 civicSaber (namedPermanent g0 "Five Color Test RVR") ⟨0⟩ ⟨0⟩
  gA.power (namedPermanent gA "Myr Test RVR") == 1 &&
    gB.power (namedPermanent gB "Simic Bear RVR") == 4 &&
    gC.power (namedPermanent gC "Five Color Test RVR") == 10

/-! #### 17. Aurelia, Exemplar of Justice (Ruling 12242): R/W gets +2/+0 once + trample + vigilance -/

#guard
  let g0 := addPermanent (addPermanent rvrMain aureliaExemplarOfJustice ⟨0⟩ ⟨0⟩) testRedWhiteCreature ⟨0⟩ ⟨0⟩
  let gBoc := skipTo g0 .beginningOfCombat 40
  let gDone := Idle.settle gBoc 40
  let bAfter := namedPermanent gDone "Boros Soldier RVR"
  gDone.power bAfter == 4 && gDone.toughness bAfter == 2 &&
    gDone.hasTrample bAfter && gDone.hasVigilance bAfter

/-! #### 18. Protean Hulk (Rulings 12127, 12262): dies search for total MV <= 6 -/

#guard
  let gBase := clearLibRvr rvrMain ⟨0⟩
  let gLib :=
    addToLibraryTop
      (addToLibraryTop
        (addToLibraryTop
          (addToLibraryTop gBase testBigCreatureMv4 ⟨0⟩)
          testSmallCreatureMv2 ⟨0⟩)
        testBigCreatureMv4 ⟨0⟩)
      testZeroMvCreature ⟨0⟩
  let g0 := addPermanent gLib proteanHulk ⟨0⟩ ⟨0⟩
  let hulk := namedPermanent g0 "Protean Hulk"
  let gDied := passBoth (g0.destroyPermanent hulk |>.receivePriority ⟨0⟩)
  let cands := match gDied.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates | _ => #[]
  let mv4s := cands.filter (fun id => (gDied.findObject? id).any (fun o => gDied.name o == "Hulk Target Four RVR"))
  let mv2s := cands.filter (fun id => (gDied.findObject? id).any (fun o => gDied.name o == "Hulk Target Two RVR"))
  let mv0s := cands.filter (fun id => (gDied.findObject? id).any (fun o => gDied.name o == "Ornithopter Test RVR"))
  -- Two MV 4 creatures (total 8 > 6) rejected; MV 4 + MV 2 + MV 0 (total 6 <= 6) accepted!
  let overRejected := isErrRvr (gDied.apply ⟨0⟩ (.choosePermanents #[mv4s[0]!, mv4s[1]!]))
  let gFound := Idle.settle (mustApply gDied ⟨0⟩ (.choosePermanents #[mv4s[0]!, mv2s[0]!, mv0s[0]!])) 40
  overRejected &&
    hasPermanentRvr gFound ⟨0⟩ "Hulk Target Four RVR" &&
    hasPermanentRvr gFound ⟨0⟩ "Hulk Target Two RVR" &&
    hasPermanentRvr gFound ⟨0⟩ "Ornithopter Test RVR"

/-! #### 19. Response // Resurgence (Ruling 12178): extra combat only during a main phase -/

#guard
  let g0 := withWhiteMana (withRedMana (addToHand (addPermanent rvrMain grizzlyBears ⟨0⟩ ⟨0⟩)
    responseResurgence ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2
  let rr := handCardNamed g0 ⟨0⟩ "Response"
  -- Cast right half (Resurgence) during main phase -> grants first strike + vigilance + extra combat!
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.castSplitRight rr.id)) ⟨0⟩ .pay) 40
  let bears := namedPermanent gDone "Grizzly Bears"
  gDone.hasFirstStrike bears && gDone.hasVigilance bears &&
    (!gDone.pendingAfterCurrentMainCombats.isEmpty || gDone.additionalCombatPhases > 0 || !gDone.pendingAfterPhaseStack.isEmpty)

/-! #### 20. Cloudstone Curio: nonartifact permanent shares permanent type with another permanent -/

#guard
  let g0 :=
    withGreenMana (addToHand (addPermanent (addPermanent rvrMain
      cloudstoneCurio ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 3
  let bears := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let gCast := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay)
  let gTrig := passBoth gCast
  let gAcc := mustApply gTrig ⟨0⟩ .accept
  let gDone := Idle.settle gAcc 40
  hasPermanentRvr gDone ⟨0⟩ "Grizzly Bears" &&
    !hasPermanentRvr gDone ⟨0⟩ "Hill Giant" &&
    (gDone.handObjects ⟨0⟩).any (fun o => gDone.name o == "Hill Giant")

/-! #### 21. Persistent Petitioners (Ruling 12239): unlimited constructed copies + Voyager Staff -/

#guard
  let deck60 := Array.replicate 60 persistentPetitioners
  let deckOk := match validateDeck .constructed deck60 with | .ok () => true | .error _ => false
  -- Voyager Staff: sacrifice as cost, exiles creature, returns at next end step!
  let g0 := (addPermanent (addPermanent rvrMain voyagerStaff ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩).addMana ⟨0⟩ .colorless 2
  let vs := namedPermanent g0 "Voyager Staff"
  let b := namedPermanent g0 "Grizzly Bears"
  let gEx := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate vs.id 0))
    ⟨0⟩ (.target (.permanent b.id))) ⟨0⟩ .pay) 40
  let exiledNow := !hasPermanentRvr gEx ⟨0⟩ "Grizzly Bears" &&
    gEx.objects.any (fun o => o.zone == .exile && gEx.name o == "Grizzly Bears")
  let gEnd := Idle.settle (skipTo gEx .end 40) 40
  let returnedAtEnd := hasPermanentRvr gEnd ⟨0⟩ "Grizzly Bears"
  deckOk && exiledNow && returnedAtEnd

/-! #### 22. Quicken (Ruling 12073): suspend sorcery at instant speed, consumed on sorcery cast -/

#guard
  let gOpp := skipTo (skipTo started .end 40) .precombatMain 60
  let g0 := withBlueMana (addToHand (addToHand (emptyHand gOpp ⟨0⟩) quicken ⟨0⟩) testSuspendSorcery ⟨0⟩) ⟨0⟩ 4
  let gP0 := mustApply g0 ⟨1⟩ .pass
  let qk := handCardNamed gP0 ⟨0⟩ "Quicken"
  let gQ := Idle.settle (mustApply (mustApply gP0 ⟨0⟩ (.cast qk.id)) ⟨0⟩ .pay) 40
  let gQ0 := mustApply gQ ⟨1⟩ .pass
  let ss := handCardNamed gQ0 ⟨0⟩ "Suspend Sorcery RVR"
  -- After Quicken resolves, player ⟨0⟩ can suspend a sorcery on opponent's turn!
  (gQ0.apply ⟨0⟩ (.suspend ss.id)).isOk

/-! #### 23. Partial player damage redirects (`splitRedirectSpecs`) for noncombat & combat + lifelink -/

private def testLifelinkThreeAttacker : CardDef :=
  fromOracle [
    "Lifelink Brute RVR",
    "{2}{W}",
    "Creature — Vampire",
    "3/3",
    "Lifelink"
  ]

private def testLifelinkThreeSpell : CardDef :=
  fromOracle [
    "Lifelink Bolt RVR",
    "{R}",
    "Instant",
    "Lifelink",
    "This spell deals 3 damage to any target."
  ]

#guard
  -- (a) Noncombat 3-damage lifelink spell to player ⟨1⟩ with 1-damage redirect to Hill Giant:
  -- ⟨1⟩ loses 2 life (20 -> 18), Hill Giant takes 1 damage, and ⟨0⟩ gains full 3 lifelink life (20 -> 23)!
  let g0 := withRedMana (addToHand (addPermanent rvrMain hillGiant ⟨1⟩ ⟨1⟩) testLifelinkThreeSpell ⟨0⟩) ⟨0⟩ 2
  let giant := namedPermanent g0 "Hill Giant"
  let spell := handCardNamed g0 ⟨0⟩ "Lifelink Bolt RVR"
  let gRedir := g0.createEffect
    (.replacement {
      id := { kind := .redirectDamage, object := none }
      kind := .redirectDamageToPermanent (.player .you) giant.id ⟨1⟩ none (some 1)
    } .untilEndOfTurn)
  let gDone := Idle.settle (mustApply (proposeTargeted gRedir ⟨0⟩ spell.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let noncombatOk :=
    (gDone.player ⟨1⟩).life == 18 &&
    (gDone.player ⟨0⟩).life == 23 &&
    (namedPermanent gDone "Hill Giant").status.damage == 1
  -- (b) Combat 3/3 lifelink attacker unblocked into player ⟨1⟩ with 1-damage redirect to Hill Giant:
  -- ⟨1⟩ loses 2 life (20 -> 18), Hill Giant takes 1 combat damage, and ⟨0⟩ gains full 3 lifelink life (20 -> 23)!
  let gC0 := readyBfRvr (addPermanent (addPermanent rvrMain testLifelinkThreeAttacker ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
  let cGiant := namedPermanent gC0 "Hill Giant"
  let gCRedir := gC0.createEffect
    (.replacement {
      id := { kind := .redirectDamage, object := none }
      kind := .redirectDamageToPermanent (.player .you) cGiant.id ⟨1⟩ none (some 1)
    } .untilEndOfTurn)
  let gCAtk := skipToPending gCRedir .declareAttackers 40
  let brute := namedPermanent gCAtk "Lifelink Brute RVR"
  let gCBlk := passBoth (mustApply gCAtk ⟨0⟩ (.declareAttackers #[brute.id]))
  let gCPost := skipTo (mustApply gCBlk ⟨1⟩ (.declareBlockers #[])) .postcombatMain 60
  let combatOk :=
    (gCPost.player ⟨1⟩).life == 18 &&
    (gCPost.player ⟨0⟩).life == 23 &&
    (namedPermanent gCPost "Hill Giant").status.damage == 1
  noncombatOk && combatOk

/-! #### 24. Carom partial permanent redirect: synchronous lifelink & combat-damage batch accounting -/

#guard
  -- (a) Noncombat 3-damage lifelink spell to Hill Giant with Carom redirecting 1 to Canyon Minotaur:
  -- Hill Giant takes 2, Canyon Minotaur takes 1, caster gains full 3 lifelink life (20 -> 23)!
  let g0 :=
    withWhiteMana (withRedMana
      (addToHand (addToHand (addPermanent (addPermanent rvrMain
        hillGiant ⟨1⟩ ⟨1⟩) canyonMinotaur ⟨1⟩ ⟨1⟩) carom ⟨0⟩) testLifelinkThreeSpell ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 3
  let giant := namedPermanent g0 "Hill Giant"
  let mino := namedPermanent g0 "Canyon Minotaur"
  let car := handCardNamed g0 ⟨0⟩ "Carom"
  let gCar := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast car.id))
    ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ (.target (.permanent mino.id))) ⟨0⟩ .pay) 40
  let sp := handCardNamed gCar ⟨0⟩ "Lifelink Bolt RVR"
  let gBolt := Idle.settle (mustApply (proposeTargeted gCar ⟨0⟩ sp.id (.permanent giant.id)) ⟨0⟩ .pay) 40
  let noncombatOk :=
    (namedPermanent gBolt "Hill Giant").status.damage == 2 &&
    (namedPermanent gBolt "Canyon Minotaur").status.damage == 1 &&
    (gBolt.player ⟨0⟩).life == 23
  -- (b) Combat 3/3 lifelink attacker blocked by Hill Giant with Carom redirecting 1 to Canyon Minotaur:
  -- Hill Giant takes 2, Canyon Minotaur takes 1 in the same combat batch, attacker controller gains full 3 life!
  let gC0 :=
    withWhiteMana (readyBfRvr (addToHand
      (addPermanent (addPermanent (addPermanent rvrMain
        testLifelinkThreeAttacker ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) canyonMinotaur ⟨1⟩ ⟨1⟩)
      carom ⟨0⟩)) ⟨0⟩ 3
  let cGiant := namedPermanent gC0 "Hill Giant"
  let cMino := namedPermanent gC0 "Canyon Minotaur"
  let cCar := handCardNamed gC0 ⟨0⟩ "Carom"
  let gCCar := Idle.settle (mustApply (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast cCar.id))
    ⟨0⟩ (.target (.permanent cGiant.id))) ⟨0⟩ (.target (.permanent cMino.id))) ⟨0⟩ .pay) 40
  let gCAtk := skipToPending gCCar .declareAttackers 40
  let brute := namedPermanent gCAtk "Lifelink Brute RVR"
  let gCBlk := passBoth (mustApply gCAtk ⟨0⟩ (.declareAttackers #[brute.id]))
  let gCPost := skipTo (mustApply gCBlk ⟨1⟩ (.declareBlockers #[(cGiant.id, brute.id)])) .postcombatMain 60
  let combatOk :=
    (namedPermanent gCPost "Hill Giant").status.damage == 2 &&
    (namedPermanent gCPost "Canyon Minotaur").status.damage == 1 &&
    (gCPost.player ⟨0⟩).life == 23
  noncombatOk && combatOk

/-! #### 25. Resolved `PlayerRule.cantPlayFromZone` respects arbitrary `cardPred` -/

#guard
  let g0 :=
    withRedMana (withGreenMana
      (addToHand (addToHand
        (addToGraveyard (addToGraveyard (addPermanent rvrMain testPlayLandFromGyStatic ⟨0⟩ ⟨0⟩)
          mountain ⟨0⟩) forest ⟨0⟩)
        grizzlyBears ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 3
  let gRule :=
    (g0.createEffect (.playerRule ⟨0⟩ (.cantPlayFromZone .hand (.hasType .creature)) .untilEndOfTurn)).createEffect
      (.playerRule ⟨0⟩ (.cantPlayFromZone .graveyard (.all #[.hasType .land, .hasSubtype (.literal .mountain)])) .untilEndOfTurn)
  let bears := handCardNamed gRule ⟨0⟩ "Grizzly Bears"
  let bolt := handCardNamed gRule ⟨0⟩ "Lightning Bolt"
  let gyMtn := namedGraveyardCard gRule ⟨0⟩ "Mountain"
  let gyFor := namedGraveyardCard gRule ⟨0⟩ "Forest"
  -- Creature card in hand blocked, instant in hand still castable; Mountain in gy blocked, Forest in gy still playable!
  !gRule.canCastFrontFace ⟨0⟩ bears &&
    isErrRvr (gRule.apply ⟨0⟩ (.cast bears.id)) &&
    gRule.canCastFrontFace ⟨0⟩ bolt &&
    (gRule.apply ⟨0⟩ (.cast bolt.id)).isOk &&
    !gRule.mayPlayLand ⟨0⟩ gyMtn &&
    isErrRvr (gRule.apply ⟨0⟩ (.playLand gyMtn.id)) &&
    gRule.mayPlayLand ⟨0⟩ gyFor &&
    (gRule.apply ⟨0⟩ (.playLand gyFor.id)).isOk

/-! #### 26. Static `cantPlayFromZone` enforced across suspend, looked-at library, and resolution land/cast -/

private def testCantPlayFromHandStatic : CardDef :=
  { name := "Hand Lock Test RVR"
    types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.player (.cantPlayFromZone .opponent .hand .anyObject))] }

private def testCantPlayFromLibStatic : CardDef :=
  { name := "Library Lock Test RVR"
    types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.player (.cantPlayFromZone .opponent .library .anyObject))] }

#guard
  -- (a) Suspend from hand blocked by opponent's static `cantPlayFromZone .hand`
  let gH0 := withBlueMana (addToHand (addPermanent rvrMain testCantPlayFromHandStatic ⟨0⟩ ⟨0⟩) testSuspendSorcery ⟨1⟩) ⟨1⟩ 3
  let gH1 := skipTo (skipTo gH0 .end 40) .precombatMain 60
  let gH1 := withBlueMana gH1 ⟨1⟩ 3
  let ss := handCardNamed gH1 ⟨1⟩ "Suspend Sorcery RVR"
  let suspendBlocked := isErrRvr (gH1.suspendCard ⟨1⟩ ss.id)
  -- (b) Looked-at library cast (`mayCastFromLookedError`) blocked by opponent's static `cantPlayFromZone .library`
  let gL0 := addToLibraryTop (addPermanent rvrMain testCantPlayFromLibStatic ⟨0⟩ ⟨0⟩) lightningBolt ⟨1⟩
  let topId := (gL0.player ⟨1⟩).library.back!
  let lookedBlocked := (gL0.mayCastFromLookedError ⟨1⟩ #[topId] none topId).isSome
  -- (c) Resolution land play (`canDefaultCastCard`) from graveyard blocked by Tomik static
  let gT0 := addToGraveyard (addPermanent rvrMain tomikDistinguishedAdvokist ⟨0⟩ ⟨0⟩) mountain ⟨1⟩
  let gT1 := skipTo (skipTo gT0 .end 40) .precombatMain 60
  let gyMtn := namedGraveyardCard gT1 ⟨1⟩ "Mountain"
  let resSpec : ResolutionCastSpec := {
    eligible := #[gyMtn.id], filter := .any, landsAllowed := true
  }
  let resLandBlocked := !gT1.canDefaultCastCard ⟨1⟩ resSpec gyMtn.id
  suspendBlocked && lookedBlocked && resLandBlocked

/-! #### 27. Scoped `damageCantBePrevented` stays scoped (not widened to global) -/

#guard
  let g0 := addPermanent (addPermanent rvrMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let myBears := namedPermanent g0 "Grizzly Bears"
  let oppGiant := namedPermanent g0 "Hill Giant"
  -- (a) Resolved `applyRule` with `sourcePred? := some (.all #[.hasType .creature, .controlledBy .you])`
  let pred : ObjectPred := .all #[.hasType .creature, .controlledBy .you]
  let gScoped := g0.createEffect
    (.gameRule (.damageCantBePrevented false none (some (⟨0⟩, pred))) .untilEndOfTurn)
  let ruleScopedOk :=
    gScoped.damageCantBePrevented false (some myBears) none &&
    !gScoped.damageCantBePrevented false (some oppGiant) none
  -- (b) Granted static ability via `applyContinuousMod` on `myBears` for combat-only scoped predicate
  let gStatic := g0.createEffect
    (.layered (.objects #[myBears.id])
      (.abilities { staticAbilities := #[.ruleModifying none (.game (.damageCantBePrevented true (some pred)))] } .none)
      .untilEndOfTurn)
  let staticScopedOk :=
    gStatic.damageCantBePrevented true (some myBears) none &&
    !gStatic.damageCantBePrevented true (some oppGiant) none &&
    !gStatic.damageCantBePrevented false (some myBears) none
  ruleScopedOk && staticScopedOk

/-! #### 28. Upkeep "return another creature you control" keeps `.otherThan .this` (not `.triggerSubject`) -/

private def testUpkeepBounceCreature : CardDef :=
  fromOracle [
    "Upkeep Bouncer RVR",
    "{2}{U}",
    "Creature — Spirit",
    "2/2",
    "At the beginning of your upkeep, return another creature you control to its owner's hand."
  ]

#guard
  let hasOtherThis : AstFold Bool := {
    expr := { shortCircuit := id, onObjectPred := fun p acc => acc || p == .otherThan .this }
  }
  let hasOtherTrig : AstFold Bool := {
    expr := { shortCircuit := id, onObjectPred := fun p acc => acc || p == .otherThan .triggerSubject }
  }
  let upkeepEff := testUpkeepBounceCreature.triggeredAbilities[0]!.effect
  let curioEff := cloudstoneCurio.triggeredAbilities[0]!.effect
  -- Upkeep bounce preserves `ObjectPred.otherThan .this`, while Cloudstone Curio rebinds to `.triggerSubject`!
  hasOtherThis.foldEffect false upkeepEff &&
    !hasOtherTrig.foldEffect false upkeepEff &&
    hasOtherTrig.foldEffect false curioEff

/-! #### 29. Non-`you` `attackersUnblocked` keeps `causeController = atkCtrl?` while `"that player"` is defending player -/

private def testUnblockedControllerDraws : CardDef :=
  fromOracle [
    "Unblocked Draw RVR",
    "{2}{U}",
    "Enchantment",
    "Whenever a creature attacks an opponent and isn't blocked, its controller draws a card."
  ]

#guard
  let g0 := readyBfRvr (addPermanent (addPermanent rvrMain testUnblockedControllerDraws ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let h0Before := (g0.player ⟨0⟩).hand.size
  let h1Before := (g0.player ⟨1⟩).hand.size
  let gAtk := skipToPending g0 .declareAttackers 40
  let bears := namedPermanent gAtk "Grizzly Bears"
  let gBlk := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[bears.id]))
  let gPost := skipTo (mustApply gBlk ⟨1⟩ (.declareBlockers #[])) .postcombatMain 60
  -- Attacker's controller ⟨0⟩ drew the card (NOT defending player ⟨1⟩)!
  (gPost.player ⟨0⟩).hand.size == h0Before + 1 &&
    (gPost.player ⟨1⟩).hand.size == h1Before

/-! #### 30. `.nonMana` activation trigger referring to activating creature puts counter on permanent, not stack ability -/

private def testNonManaActivateCounterEnch : CardDef :=
  { name := "Activation Counter RVR"
    types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.ofPattern
      (.activateAbility .you (.hasType .creature) .nonMana)
      (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .triggerSubject))] }

#guard
  let g0 := readyBfRvr (addPermanent (addPermanent rvrMain
    testNonManaActivateCounterEnch ⟨0⟩ ⟨0⟩) testNonManaPingCreature ⟨0⟩ ⟨0⟩)
  let pinger := namedPermanent g0 "Prodigal Test RVR"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate pinger.id 0))
    ⟨0⟩ (.target (.player ⟨1⟩))) 40
  (namedPermanent gDone "Prodigal Test RVR").status.plusOnePlusOne == 1 &&
    (gDone.player ⟨1⟩).life == 19

/-! #### 31. Departed source's `allLinkedExilesOf` records post-departure linked exiles without collecting unrelated `exiledBy` cards -/

#guard
  let g0 := addPermanent rvrMain grizzlyBears ⟨0⟩ ⟨0⟩
  let src := namedPermanent g0 "Grizzly Bears"
  -- Depart `src` from the battlefield before recording a linked exile and an unrelated `exiledBy` exile
  let g1 := g0.destroyPermanent src
  let (g2, linkedCard) := g1.allocObject hillGiant ⟨1⟩ .exile none
  let (g3, unrelatedCard) := g2.allocObject canyonMinotaur ⟨1⟩ .exile none
  let g4 := (g3.changeObject linkedCard.id (.exiledBy (some src.id))).changeObject src.id (.pushLeaveTriggerExile linkedCard.id)
  let g5 := g4.changeObject unrelatedCard.id (.exiledBy (some src.id))
  let exiles := g5.allLinkedExilesOf src.id
  exiles.contains linkedCard.id && !exiles.contains unrelatedCard.id

/-! #### 32. `objectHasTapActivatedAbility` rejects non-`{T}` granted mana abilities while accepting Chromatic Lantern -/

private def testGrantSacManaEnch : CardDef :=
  { name := "Sac Mana Grant RVR"
    types := #[.enchantment]
    staticAbilities := #[.continuous none
      (.onBattlefield (.hasType .creature))
      (.grantActivated #[{
        cost := { items := #[.sacrifice (.count (.const 1)) .self] }
        effect := { body := .player (.addMana .you { spec := .sequence #[(.colorless, .const 1)] }) }
      }])] }

private def testGrantTapAnyManaEnch : CardDef :=
  fromOracle [
    "Lantern Grant RVR",
    "{2}{G}",
    "Enchantment",
    "Creatures you control have \"{T}: Add one mana of any color.\""
  ]

#guard
  let gSac := addPermanent (addPermanent rvrMain testGrantSacManaEnch ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gTap := addPermanent (addPermanent rvrMain testGrantTapAnyManaEnch ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let sacBears := namedPermanent gSac "Grizzly Bears"
  let tapBears := namedPermanent gTap "Grizzly Bears"
  -- Granted "Sacrifice this creature: Add {C}" does NOT have `{T}` -> rejected by Magewright's Stone!
  -- Granted "{T}: Add one mana of any color" DOES have `{T}` -> accepted by Magewright's Stone!
  !gSac.objectHasTapActivatedAbility sacBears && gTap.objectHasTapActivatedAbility tapBears

/-! #### 33. Infernal Tutor (CR 701.23d): hellbent unrestricted search requires 1 card; same-name search may fail to find -/

#guard
  -- (a) Hellbent (empty hand, nonempty library): unrestricted search CANNOT fail to find (`#[]` rejected!)
  let gHb0 :=
    withBlackMana (addToLibraryTop (addToLibraryTop
      (addToHand (emptyHand rvrMain ⟨0⟩) infernalTutor ⟨0⟩)
      hillGiant ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 2
  let tutHb := handCardNamed gHb0 ⟨0⟩ "Infernal Tutor"
  let gHbSearch := passBoth (mustApply (mustApply gHb0 ⟨0⟩ (.cast tutHb.id)) ⟨0⟩ .pay)
  let hbFailRejected := isErrRvr (gHbSearch.apply ⟨0⟩ (.choosePermanents #[]))
  let hbBearsId := ((gHbSearch.objects.find? fun o =>
    o.zone == .library ⟨0⟩ && gHbSearch.name o == "Grizzly Bears").map (·.id)).getD ⟨9999⟩
  let gHbDone := Idle.settle (mustApply gHbSearch ⟨0⟩ (.choosePermanents #[hbBearsId])) 40
  let hbFoundOk := (gHbDone.handObjects ⟨0⟩).any (fun o => gHbDone.name o == "Grizzly Bears")
  -- (b) Non-hellbent (cards in hand to reveal): restricted same-name search MAY fail to find (`#[]` accepted!)
  let gNh0 :=
    withBlackMana (addToLibraryTop
      (addToHand (addToHand (addToHand (emptyHand rvrMain ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) infernalTutor ⟨0⟩)
      grizzlyBears ⟨0⟩) ⟨0⟩ 2
  let tutNh := handCardNamed gNh0 ⟨0⟩ "Infernal Tutor"
  let gNhRev := passBoth (mustApply (mustApply gNh0 ⟨0⟩ (.cast tutNh.id)) ⟨0⟩ .pay)
  let bearsInHand := handCardNamed gNhRev ⟨0⟩ "Grizzly Bears"
  let gNhSearch := mustApply gNhRev ⟨0⟩ (.choosePermanents #[bearsInHand.id])
  let nhFailOk := (gNhSearch.apply ⟨0⟩ (.choosePermanents #[])).isOk
  hbFailRejected && hbFoundOk && nhFailOk

/-! #### 34. CR 508.1d: global attack-requirement maximization across solo (`canOnlyAttackAlone`) vs. non-solo declarations -/

private def testMustAttackAuraRvr : CardDef :=
  fromOracle [
    "Mandatory Charge RVR",
    "{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature attacks each combat if able."
  ]

#guard
  -- (a) Master of Cruelties (1 req via Aura) + two ordinary must-attack creatures (1 req each):
  -- Non-solo pair meets 2 > 1, so declaring Master alone is REJECTED, omitting either ordinary is REJECTED,
  -- and declaring both ordinary creatures is ACCEPTED (excusing Master)!
  let gA0 := readyBfRvr
    (addPermanent (addPermanent (addPermanent rvrMain
      masterOfCruelties ⟨0⟩ ⟨0⟩) testMustAttackCreature ⟨0⟩ ⟨0⟩) testMustAttackCreature ⟨0⟩ ⟨0⟩)
  let mocA := namedPermanent gA0 "Master of Cruelties"
  let gA1 := addAttachedAura gA0 testMustAttackAuraRvr mocA ⟨0⟩ ⟨0⟩
  let gAtkA := skipToPending gA1 .declareAttackers 40
  let mocAId := (namedPermanent gAtkA "Master of Cruelties").id
  let mustIdsA := ((gAtkA.permanentsOf ⟨0⟩).filter fun o => gAtkA.name o == "Must Attacker RVR").map (·.id)
  let m1A := mustIdsA[0]!
  let m2A := mustIdsA[1]!
  let caseAOk :=
    isErrRvr (gAtkA.apply ⟨0⟩ (.declareAttackers #[mocAId])) &&
    isErrRvr (gAtkA.apply ⟨0⟩ (.declareAttackers #[m1A])) &&
    (gAtkA.apply ⟨0⟩ (.declareAttackers #[m1A, m2A])).isOk
  -- (b) Tie (Master 1 req + one ordinary must-attacker 1 req): BOTH `[Master]` and `[Must1]` accepted; `#[]` rejected!
  let gB0 := readyBfRvr (addPermanent (addPermanent rvrMain masterOfCruelties ⟨0⟩ ⟨0⟩) testMustAttackCreature ⟨0⟩ ⟨0⟩)
  let mocB := namedPermanent gB0 "Master of Cruelties"
  let gB1 := addAttachedAura gB0 testMustAttackAuraRvr mocB ⟨0⟩ ⟨0⟩
  let gAtkB := skipToPending gB1 .declareAttackers 40
  let mocBId := (namedPermanent gAtkB "Master of Cruelties").id
  let m1B := (namedPermanent gAtkB "Must Attacker RVR").id
  let caseBOk :=
    (gAtkB.apply ⟨0⟩ (.declareAttackers #[mocBId])).isOk &&
    (gAtkB.apply ⟨0⟩ (.declareAttackers #[m1B])).isOk &&
    isErrRvr (gAtkB.apply ⟨0⟩ (.declareAttackers #[]))
  -- (c) Master strictly ahead (2 reqs: Aura + mustAttackPlayer ⟨1⟩ vs. one ordinary 1 req):
  -- ONLY `[Master]` accepted; `[Must1]` rejected!
  let gC0 := gB1.createEffect (.gameRule (.mustAttackPlayer mocB.id ⟨1⟩) .untilEndOfTurn)
  let gAtkC := skipToPending gC0 .declareAttackers 40
  let mocCId := (namedPermanent gAtkC "Master of Cruelties").id
  let m1C := (namedPermanent gAtkC "Must Attacker RVR").id
  let caseCOk :=
    (gAtkC.apply ⟨0⟩ (.declareAttackers #[mocCId])).isOk &&
    isErrRvr (gAtkC.apply ⟨0⟩ (.declareAttackers #[m1C]))
  caseAOk && caseBOk && caseCOk

/-! #### 35. Edgar, King of Figaro + Ral Zarek (-7) + Chance Encounter (FIN Release Notes / Ruling 5647) -/

private def testChanceEncounterRvr : CardDef :=
  fromOracle [
    "Chance Encounter RVR",
    "{2}{R}{R}",
    "Enchantment",
    "Whenever you win a coin flip, put a luck counter on this enchantment."
  ]

#guard
  -- (a) With Edgar + Ral Zarek + Chance Encounter (first coin flips of the turn):
  -- All 5 flips are forced heads AND recorded as wins (`won? = some true`), putting 5 luck counters on
  -- Chance Encounter and granting 5 extra turns without prompting random!
  let gE0 := addPermanent (addPermanent (addPermanent rvrMain
    edgarKingOfFigaro ⟨0⟩ ⟨0⟩) ralZarek ⟨0⟩ ⟨0⟩) testChanceEncounterRvr ⟨0⟩ ⟨0⟩
  let ralE := namedPermanent gE0 "Ral Zarek"
  let gE0 := gE0.addCounters ralE .loyalty 7
  let gEDone := Idle.settle (mustApply gE0 ⟨0⟩ (.activate ralE.id 2)) 60
  let edgarWins := (gEDone.events.filter fun e =>
    match e.change with
    | .rules (.player (.coinFlipped ⟨0⟩ true (some true))) => true
    | _ => false).size
  let ceE := namedPermanent gEDone "Chance Encounter RVR"
  let edgarOk :=
    edgarWins == 5 &&
    ceE.status.counterCount .luck == 5 &&
    gEDone.extraTurns.size == 5
  -- (b) Without Edgar: ordinary Ral Zarek -7 flips remain uncalled (`won? = none`), so even 5 heads
  -- grant 5 extra turns but put 0 luck counters on Chance Encounter!
  let gN0 := addPermanent (addPermanent rvrMain ralZarek ⟨0⟩ ⟨0⟩) testChanceEncounterRvr ⟨0⟩ ⟨0⟩
  let ralN := namedPermanent gN0 "Ral Zarek"
  let gN0 := gN0.addCounters ralN .loyalty 7
  let gNF0 := mustApply (mustApply (mustApply gN0 ⟨0⟩ (.activate ralN.id 2)) ⟨0⟩ .pass) ⟨1⟩ .pass
  let rec supplyHeads : Nat → Game → Game
    | 0, g => g
    | n + 1, g =>
      match g.pending with
      | .resolveRandom (.chooseIndex 2) => supplyHeads n (mustApply g ⟨0⟩ (.supplyIndex 0))
      | _ => g
  let gNDone := Idle.settle (supplyHeads 5 gNF0) 60
  let plainUncalled := (gNDone.events.filter fun e =>
    match e.change with
    | .rules (.player (.coinFlipped ⟨0⟩ true none)) => true
    | _ => false).size
  let ceN := namedPermanent gNDone "Chance Encounter RVR"
  let plainOk :=
    plainUncalled == 5 &&
    ceN.status.counterCount .luck == 0 &&
    gNDone.extraTurns.size == 5
  edgarOk && plainOk

/-! #### 36. Entering blocking (CR 506.3): noncreature God & non-defending opponent rejected; "can't block" still bypassed -/

#guard
  -- (a) Aetherplasm putting a Theros God (Purphoros, devotion to red < 5 -> not a creature on battlefield)
  -- onto the battlefield: enters as a noncreature enchantment and is NOT blocking!
  let gTurn1 := skipTo (skipTo started .end 40) .precombatMain 60
  let gGod0 := readyBfRvr (addToHand
    (addPermanent (addPermanent (emptyHand gTurn1 ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) aetherplasm ⟨0⟩ ⟨0⟩)
    purphorosGodOfTheForge ⟨0⟩)
  let gGodAtk := skipToPending gGod0 .declareAttackers 40
  let giantG := namedPermanent gGodAtk "Hill Giant"
  let gGodBlk := passBoth (mustApply gGodAtk ⟨1⟩ (.declareAttackers #[giantG.id]))
  let plasmG := namedPermanent gGodBlk "Aetherplasm"
  let gGodPrompt := passBoth (mustApply gGodBlk ⟨0⟩ (.declareBlockers #[(plasmG.id, giantG.id)]))
  let gGodAcc := mustApply gGodPrompt ⟨0⟩ .accept
  let purphHand := handCardNamed gGodAcc ⟨0⟩ "Purphoros, God of the Forge"
  let gGodPut := Idle.settle (mustApply gGodAcc ⟨0⟩ (.choosePermanents #[purphHand.id])) 40
  let purphBf := namedPermanent gGodPut "Purphoros, God of the Forge"
  let godNotBlockingOk :=
    purphBf.isOnBattlefield &&
    !gGodPut.isCreature purphBf &&
    purphBf.status.blocking.isEmpty
  -- (b) 3-player CR 506.3 defending-player check: ⟨0⟩ attacks ⟨1⟩; ⟨2⟩ putting a creature onto the
  -- battlefield with `blocking? := some attackerId` must NOT make it block ⟨0⟩'s attacker, while
  -- defending player ⟨1⟩ putting a "can't block" creature onto the battlefield DOES make it block!
  let g3Base := emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩
  let g30 := readyBfRvr (addPermanent (addPermanent (addPermanent g3Base hillGiant ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨2⟩ ⟨2⟩) testCantBlockCreature ⟨1⟩ ⟨1⟩)
  let g3Atk := skipToPending g30 .declareAttackers 40
  let giant3 := namedPermanent g3Atk "Hill Giant"
  let g3Blk := mustApply (mustApply (mustApply
    (mustApply g3Atk ⟨0⟩ (.declareAttackers #[giant3.id] (defender := some ⟨1⟩)))
    ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  let bearsP2 := namedPermanent g3Blk "Grizzly Bears"
  let cantBlkP1 := namedPermanent g3Blk "Cant Blocker RVR"
  let env3 : EvalEnv := { controller := ⟨2⟩, targetSlots := #[#[.permanent giant3.id]] }
  let ctx3 : InterpCtx := { controller := ⟨2⟩ }
  let blkMods : MoveMods := { blocking? := some (.target 0) }
  let g3AfterP2 := g3Blk.applyEnterModsToMoved env3 ctx3 bearsP2.id blkMods (.turnBased .declareBlockers)
  let env1 : EvalEnv := { controller := ⟨1⟩, targetSlots := #[#[.permanent giant3.id]] }
  let ctx1 : InterpCtx := { controller := ⟨1⟩ }
  let g3AfterP1 := g3AfterP2.applyEnterModsToMoved env1 ctx1 cantBlkP1.id blkMods (.turnBased .declareBlockers)
  let p2Bears := namedPermanent g3AfterP1 "Grizzly Bears"
  let p1CantBlk := namedPermanent g3AfterP1 "Cant Blocker RVR"
  let cr506_3Ok :=
    p2Bears.status.blocking.isEmpty &&
    p1CantBlk.status.blocking.contains giant3.id
  godNotBlockingOk && cr506_3Ok

/-! #### 37. Nicol Bolas, Dragon-God live Layer 6 loyalty copying: Dress Down + Gideon (both timestamps) & two Bolases -/

private def testDressDownRvr : CardDef :=
  fromOracle [
    "Dress Down Test RVR",
    "{1}{U}",
    "Enchantment",
    "Creatures lose all abilities."
  ]

#guard
  -- (a) Gideon (own turn -> creature) + Dress Down entered BEFORE Bolas:
  -- Gideon loses all abilities in Layer 6, so Bolas has ONLY his own 3 loyalty abilities!
  let gDD1 := addPermanent (addPermanent (addPermanent rvrMain
    gideonBlackblade ⟨0⟩ ⟨0⟩) testDressDownRvr ⟨0⟩ ⟨0⟩) nicolBolasDragonGod ⟨0⟩ ⟨0⟩
  let gid1 := namedPermanent gDD1 "Gideon Blackblade"
  let bol1 := namedPermanent gDD1 "Nicol Bolas, Dragon-God"
  let gDD1 := (gDD1.addCounters gid1 .loyalty 4).addCounters bol1 .loyalty 4
  let gid1 := namedPermanent gDD1 "Gideon Blackblade"
  let bol1 := namedPermanent gDD1 "Nicol Bolas, Dragon-God"
  let orderAOk :=
    gDD1.isCreature gid1 && gDD1.isPlaneswalker gid1 &&
    (gDD1.activatedAbilitiesOf gid1).isEmpty &&
    (gDD1.activatedAbilitiesOf bol1).size == 3
  -- (b) Reversed timestamp order (Gideon -> Bolas -> Dress Down): CR 613.8 dependency still applies
  -- Dress Down before Bolas's loyalty copy, so Bolas STILL has only his own 3 loyalty abilities!
  let gDD2 := addPermanent (addPermanent (addPermanent rvrMain
    gideonBlackblade ⟨0⟩ ⟨0⟩) nicolBolasDragonGod ⟨0⟩ ⟨0⟩) testDressDownRvr ⟨0⟩ ⟨0⟩
  let gid2 := namedPermanent gDD2 "Gideon Blackblade"
  let bol2 := namedPermanent gDD2 "Nicol Bolas, Dragon-God"
  let orderBOk :=
    (gDD2.activatedAbilitiesOf gid2).isEmpty &&
    (gDD2.activatedAbilitiesOf bol2).size == 3
  -- (c) On opponent's turn, Gideon is NOT a creature, so Dress Down does NOT strip Gideon -> Bolas has 5 (3 + 2)!
  let gOppTurn := skipTo (skipTo gDD1 .end 40) .precombatMain 60
  let gidOpp := namedPermanent gOppTurn "Gideon Blackblade"
  let bolOpp := namedPermanent gOppTurn "Nicol Bolas, Dragon-God"
  let oppTurnOk :=
    !gOppTurn.isCreature gidOpp &&
    (gOppTurn.activatedAbilitiesOf gidOpp).size == 2 &&
    (gOppTurn.activatedAbilitiesOf bolOpp).size == 5 &&
    gDD1.power gid1 == 4 && gDD1.toughness gid1 == 4
  -- (d) Two Nicol Bolases (under different controllers) + Ral Zarek: zero recursion, 9 loyalty abilities;
  -- animating the second Bolas into a creature with Dress Down strips it so first Bolas sees only 6!
  let gTwo0 := addPermanent (addPermanent (addPermanent rvrMain
    nicolBolasDragonGod ⟨0⟩ ⟨0⟩) nicolBolasDragonGod ⟨1⟩ ⟨1⟩) ralZarek ⟨1⟩ ⟨1⟩
  let b1 := ((gTwo0.permanentsOf ⟨0⟩).find? fun o => gTwo0.name o == "Nicol Bolas, Dragon-God").get!
  let b2 := ((gTwo0.permanentsOf ⟨1⟩).find? fun o => gTwo0.name o == "Nicol Bolas, Dragon-God").get!
  let twoBolasOk :=
    (gTwo0.activatedAbilitiesOf b1).size == 9 &&
    (gTwo0.activatedAbilitiesOf b2).size == 9
  let gTwoStrip := (addPermanent gTwo0 testDressDownRvr ⟨0⟩ ⟨0⟩).createEffect
    (.layered (.objects #[b2.id]) (.types .add #[.creature] #[] #[]) .untilEndOfTurn)
  let b1S := ((gTwoStrip.permanentsOf ⟨0⟩).find? fun o => gTwoStrip.name o == "Nicol Bolas, Dragon-God").get!
  let b2S := ((gTwoStrip.permanentsOf ⟨1⟩).find? fun o => gTwoStrip.name o == "Nicol Bolas, Dragon-God").get!
  let twoBolasStrippedOk :=
    (gTwoStrip.activatedAbilitiesOf b2S).isEmpty &&
    (gTwoStrip.activatedAbilitiesOf b1S).size == 6
  orderAOk && orderBOk && oppTurnOk && twoBolasOk && twoBolasStrippedOk

/-! #### 38. Lifelink accounting preserved across Carom -> Phytohydra -> Carom redirect choice (3 life vs. 2 life) -/

#guard
  let g0 :=
    withWhiteMana (withRedMana (addToHand (addToHand (addToHand
      (addPermanent (addPermanent (addPermanent rvrMain
        hillGiant ⟨1⟩ ⟨1⟩) phytohydra ⟨1⟩ ⟨1⟩) canyonMinotaur ⟨1⟩ ⟨1⟩)
      carom ⟨0⟩) carom ⟨0⟩) testLifelinkThreeSpell ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 4
  let giant := namedPermanent g0 "Hill Giant"
  let hydra := namedPermanent g0 "Phytohydra"
  let mino := namedPermanent g0 "Canyon Minotaur"
  let car1 := handCardNamed g0 ⟨0⟩ "Carom"
  let gCar1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast car1.id))
    ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ (.target (.permanent hydra.id))) ⟨0⟩ .pay) 40
  let car2 := handCardNamed gCar1 ⟨0⟩ "Carom"
  let gCar2 := Idle.settle (mustApply (mustApply (mustApply (mustApply gCar1 ⟨0⟩ (.cast car2.id))
    ⟨0⟩ (.target (.permanent hydra.id))) ⟨0⟩ (.target (.permanent mino.id))) ⟨0⟩ .pay) 40
  let sp := handCardNamed gCar2 ⟨0⟩ "Lifelink Bolt RVR"
  -- Pass priority so Lifelink Bolt resolves and pauses at ⟨1⟩'s replacement choice on Phytohydra
  let gChoice := passBoth (mustApply (proposeTargeted gCar2 ⟨0⟩ sp.id (.permanent giant.id)) ⟨0⟩ .pay)
  let (redirRid?, ctrRid?) :=
    match gChoice.pending with
    | .chooseReplacement ⟨1⟩ cs =>
      (cs.find? (fun c => c.kind == .redirectDamage),
       cs.find? (fun c => match c.kind with | .replaceDamageWithCounters _ => true | _ => false))
    | _ => (none, none)
  match redirRid?, ctrRid? with
  | some rRid, some cRid =>
    -- Outcome 1: choose Carom #2 redirect to Canyon Minotaur -> A takes 2, C takes 1, 0 counters, +3 life!
    let gRedir := Idle.settle (mustApply gChoice ⟨1⟩ (.chooseReplacement rRid)) 40
    let redirOk :=
      (namedPermanent gRedir "Hill Giant").status.damage == 2 &&
      (namedPermanent gRedir "Canyon Minotaur").status.damage == 1 &&
      (namedPermanent gRedir "Phytohydra").status.plusOnePlusOne == 0 &&
      (gRedir.player ⟨0⟩).life == 23
    -- Outcome 2: choose Phytohydra +1/+1 counter -> A takes 2, C takes 0, 1 counter, +2 life!
    let gCtr := Idle.settle (mustApply gChoice ⟨1⟩ (.chooseReplacement cRid)) 40
    let ctrOk :=
      (namedPermanent gCtr "Hill Giant").status.damage == 2 &&
      (namedPermanent gCtr "Canyon Minotaur").status.damage == 0 &&
      (namedPermanent gCtr "Phytohydra").status.plusOnePlusOne == 1 &&
      (gCtr.player ⟨0⟩).life == 22
    redirOk && ctrOk
  | _, _ => false

/-! #### 39. Nicol Bolas (+1) recomputes current chooser's candidates when another player concedes -/

#guard
  let g3Base := emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩
  -- ⟨0⟩ controls Bolas; ⟨1⟩ (B) has empty hand and controls only Hill Giant owned by ⟨2⟩ (C);
  -- ⟨2⟩ (C) controls a source enchantment + Canyon Minotaur owned by ⟨1⟩ (B) via a control effect
  -- lasting `.untilSourceLeaves` C's enchantment.
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent g3Base nicolBolasDragonGod ⟨0⟩ ⟨0⟩)
          hillGiant ⟨2⟩ ⟨1⟩)
        canyonMinotaur ⟨1⟩ ⟨1⟩)
      testDressDownRvr ⟨2⟩ ⟨2⟩
  let bolas := namedPermanent g0 "Nicol Bolas, Dragon-God"
  let pC := namedPermanent g0 "Hill Giant"
  let pB := namedPermanent g0 "Canyon Minotaur"
  let cSrc := namedPermanent g0 "Dress Down Test RVR"
  let gCtrl := g0.createEffect (.layered (.objects #[pB.id]) (.control ⟨2⟩) (.untilSourceLeaves cSrc.id))
  let gAct := mustApply gCtrl ⟨0⟩ (.activate bolas.id 0)
  let gPromptB := mustApply (mustApply (mustApply gAct ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  let beforeOk :=
    match gPromptB.pending with
    | .resolutionChoice ⟨1⟩ (.chooseObjects spec) => spec.candidates == #[pC.id]
    | _ => false
  -- C (⟨2⟩) concedes: Hill Giant (owned by C) & C's source leave the game, so Canyon Minotaur
  -- returns to B's control! B must STILL be prompted with #[pB.id] (NOT skipped)!
  let gAfterConcede := mustApply gPromptB ⟨2⟩ .concede
  let afterConcedeOk :=
    match gAfterConcede.pending with
    | .resolutionChoice ⟨1⟩ (.chooseObjects spec) => spec.candidates == #[pB.id]
    | _ => false
  let gDone := Idle.settle (mustApply gAfterConcede ⟨1⟩ (.choosePermanents #[pB.id])) 40
  let exiledOk :=
    !gDone.over &&
    !hasPermanentRvr gDone ⟨1⟩ "Canyon Minotaur" &&
    gDone.objects.any (fun o => gDone.name o == "Canyon Minotaur" && o.zone == .exile)
  beforeOk && afterConcedeOk && exiledOk

/-! #### 40. `WorkStep.applyLifelinkSince` avoids double clamped life loss while preserving deferred Worship/Angel's Grace accounting -/

#guard
  -- (a) `dealDamageToPlayer` with `damageReducesLifeToAtLeastOne` + partial redirect to Phytohydra
  -- + Carom #2 to Canyon Minotaur: ⟨1⟩ takes 2 damage once (20 -> 18), C takes 1, ⟨0⟩ gains 3 (20 -> 23)!
  let gA0 :=
    withWhiteMana (withRedMana (addToHand (addToHand
      (addPermanent (addPermanent rvrMain phytohydra ⟨1⟩ ⟨1⟩) canyonMinotaur ⟨1⟩ ⟨1⟩)
      carom ⟨0⟩) testLifelinkThreeSpell ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let hydraA := namedPermanent gA0 "Phytohydra"
  let minoA := namedPermanent gA0 "Canyon Minotaur"
  let carA := handCardNamed gA0 ⟨0⟩ "Carom"
  let gACar := Idle.settle (mustApply (mustApply (mustApply (mustApply gA0 ⟨0⟩ (.cast carA.id))
    ⟨0⟩ (.target (.permanent hydraA.id))) ⟨0⟩ (.target (.permanent minoA.id))) ⟨0⟩ .pay) 40
  let gAFloor :=
    (gACar.createEffect (.playerRule ⟨1⟩ .damageReducesLifeToAtLeastOne .untilEndOfTurn)).createEffect
      (.replacement {
        id := { kind := .redirectDamage, object := none }
        kind := .redirectDamageToPermanent (.player .you) hydraA.id ⟨1⟩ none (some 1)
      } .untilEndOfTurn)
  let spA := handCardNamed gAFloor ⟨0⟩ "Lifelink Bolt RVR"
  let gAChoice := passBoth (mustApply (proposeTargeted gAFloor ⟨0⟩ spA.id (.player ⟨1⟩)) ⟨0⟩ .pay)
  let aRedirRid? :=
    match gAChoice.pending with
    | .chooseReplacement ⟨1⟩ cs => cs.find? (fun c => c.kind == .redirectDamage)
    | _ => none
  let caseAOk :=
    match aRedirRid? with
    | some rRid =>
      let gADone := Idle.settle (mustApply gAChoice ⟨1⟩ (.chooseReplacement rRid)) 40
      (gADone.player ⟨1⟩).life == 18 &&
      (namedPermanent gADone "Canyon Minotaur").status.damage == 1 &&
      (gADone.player ⟨0⟩).life == 23
    | none => false
  caseAOk

#guard
  -- (b) `applyLifelinkSince` with `clampedLossEvIdx? = none` (used by `dealDamageToPermanentCore` and
  -- non-deferring player branches) MUST NOT re-apply clamped life loss to a player already damaged in `[startIdx:]`!
  let gB0 :=
    (addPermanent rvrMain testLifelinkThreeAttacker ⟨0⟩ ⟨0⟩).createEffect
      (.playerRule ⟨1⟩ .damageReducesLifeToAtLeastOne .untilEndOfTurn)
  let srcB := namedPermanent gB0 "Lifelink Brute RVR"
  let evB := gB0.events.size
  let gB1 := gB0.dealDamageToPlayer ⟨1⟩ 2 (source := some srcB) (suppressLifelink := true)
  let gB2 := gB0.dealDamageToPlayer ⟨1⟩ 2 (source := some srcB) (suppressLifelink := false)
  let lifeBeforeStep := (gB2.player ⟨1⟩).life
  let gB3 := gB2.stepWorkStep
    (.applyLifelinkSince evB (some srcB.id) (some (gB2.snapshot srcB)) none none)
  gB1.events.size > evB &&
    lifeBeforeStep == 18 &&
    (gB3.player ⟨1⟩).life == 18 &&
    (gB3.player ⟨0⟩).life == 24

#guard
  -- (c) Self-targeted lifelink under `damageReducesLifeToAtLeastOne` at 1 life + split redirect choice (CR 120.4c):
  -- simultaneous +3 lifelink keeps post-event life at 1 + 3 - 2 = 2 >= 1, so full 2 loss applies (life == 2)!
  let gA0 :=
    withWhiteMana (withRedMana (addToHand (addToHand
      (addPermanent (addPermanent rvrMain phytohydra ⟨1⟩ ⟨1⟩) canyonMinotaur ⟨1⟩ ⟨1⟩)
      carom ⟨0⟩) testLifelinkThreeSpell ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let hydraA := namedPermanent gA0 "Phytohydra"
  let minoA := namedPermanent gA0 "Canyon Minotaur"
  let carA := handCardNamed gA0 ⟨0⟩ "Carom"
  let gACar := Idle.settle (mustApply (mustApply (mustApply (mustApply gA0 ⟨0⟩ (.cast carA.id))
    ⟨0⟩ (.target (.permanent hydraA.id))) ⟨0⟩ (.target (.permanent minoA.id))) ⟨0⟩ .pay) 40
  let gC0 := gACar.loseLife ⟨0⟩ 19
  let gCFloor :=
    (gC0.createEffect (.playerRule ⟨0⟩ .damageReducesLifeToAtLeastOne .untilEndOfTurn)).createEffect
      (.replacement {
        id := { kind := .redirectDamage, object := none }
        kind := .redirectDamageToPermanent (.player .you) hydraA.id ⟨0⟩ none (some 1)
      } .untilEndOfTurn)
  let spC := handCardNamed gCFloor ⟨0⟩ "Lifelink Bolt RVR"
  let gCChoice := passBoth (mustApply (proposeTargeted gCFloor ⟨0⟩ spC.id (.player ⟨0⟩)) ⟨0⟩ .pay)
  let cRedirRid? :=
    match gCChoice.pending with
    | .chooseReplacement ⟨1⟩ cs => cs.find? (fun c => c.kind == .redirectDamage)
    | _ => none
  match cRedirRid? with
  | some rRid =>
    let gCDone := Idle.settle (mustApply gCChoice ⟨1⟩ (.chooseReplacement rRid)) 40
    (gCDone.player ⟨0⟩).life == 2 &&
    (namedPermanent gCDone "Canyon Minotaur").status.damage == 1
  | none => false

/-! #### 41. CR 508.1d: solo-only attacker is NOT excused by an undeclared non-solo group -/

private def testMaxOneAttackerAtYouEnchRvr : CardDef :=
  { name := "One Attacker Cap RVR"
    types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.combat (.maxAttackersAtPlayer .you 1))] }

#guard
  -- Master of Cruelties (1 req via Aura) + Grizzly Bears (ONLY req is `mustAttackPlayer ⟨1⟩`, 1 req)
  -- + Hill Giant (0 reqs), while ⟨1⟩ has a 1-attacker player cap AND controls Ral Zarek (so Master
  -- can still attack Ral Zarek cost-free even when Hill Giant fills ⟨1⟩'s player cap!).
  -- Declaring only Hill Giant meets 0 reqs < bestSolo (1), so it MUST be rejected!
  let g0 := readyBfRvr
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent rvrMain
      masterOfCruelties ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
      ralZarek ⟨1⟩ ⟨1⟩) testMaxOneAttackerAtYouEnchRvr ⟨1⟩ ⟨1⟩)
  let moc := namedPermanent g0 "Master of Cruelties"
  let bears := namedPermanent g0 "Grizzly Bears"
  let ral := namedPermanent g0 "Ral Zarek"
  let g1 :=
    ((addAttachedAura g0 testMustAttackAuraRvr moc ⟨0⟩ ⟨0⟩).addCounters ral .loyalty 4).createEffect
      (.gameRule (.mustAttackPlayer bears.id ⟨1⟩) .untilEndOfTurn)
  let gAtk := skipToPending g1 .declareAttackers 40
  let mocId := (namedPermanent gAtk "Master of Cruelties").id
  let bearsId := (namedPermanent gAtk "Grizzly Bears").id
  let giantId := (namedPermanent gAtk "Hill Giant").id
  isErrRvr (gAtk.apply ⟨0⟩ (.declareAttackers #[giantId])) &&
    (gAtk.apply ⟨0⟩ (.declareAttackers #[bearsId])).isOk &&
    (gAtk.apply ⟨0⟩ (.declareAttackers #[mocId])).isOk

/-! #### 42. CR 508.1d: per-player caps constrain `bestNonSolo` (exact capacity-aware matching) -/

#guard
  let g3Base := emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩
  -- (a) Opponent ⟨1⟩ has `maxAttackersAtPlayer = 1`, opponent ⟨2⟩ is uncapped.
  -- Master of Cruelties (1 req via Aura) + X (only `mustAttackPlayer ⟨1⟩`) + Y (only `mustAttackPlayer ⟨1⟩`):
  -- At most one of X/Y can attack ⟨1⟩, so true `bestNonSolo == 1 == bestSolo`.
  -- Both `[Master]` alone AND `[X -> ⟨1⟩, Y -> ⟨2⟩]` are legal; `[Y -> ⟨2⟩]` alone (0 reqs) is rejected!
  let gA0 := readyBfRvr
    (addPermanent (addPermanent (addPermanent (addPermanent g3Base
      masterOfCruelties ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
      testMaxOneAttackerAtYouEnchRvr ⟨1⟩ ⟨1⟩)
  let mocA := namedPermanent gA0 "Master of Cruelties"
  let xA := namedPermanent gA0 "Grizzly Bears"
  let yA := namedPermanent gA0 "Hill Giant"
  let gA1 :=
    ((addAttachedAura gA0 testMustAttackAuraRvr mocA ⟨0⟩ ⟨0⟩).createEffect
      (.gameRule (.mustAttackPlayer xA.id ⟨1⟩) .untilEndOfTurn)).createEffect
      (.gameRule (.mustAttackPlayer yA.id ⟨1⟩) .untilEndOfTurn)
  let gAtkA := skipToPending gA1 .declareAttackers 40
  let mocAId := (namedPermanent gAtkA "Master of Cruelties").id
  let xAId := (namedPermanent gAtkA "Grizzly Bears").id
  let yAId := (namedPermanent gAtkA "Hill Giant").id
  let caseAOk :=
    (gAtkA.apply ⟨0⟩ (.declareAttackers #[mocAId] (defender := some ⟨2⟩))).isOk &&
    (gAtkA.apply ⟨0⟩ (.declareAttackers #[xAId, yAId] (each := #[some ⟨1⟩, some ⟨2⟩]))).isOk &&
    isErrRvr (gAtkA.apply ⟨0⟩ (.declareAttackers #[yAId] (defender := some ⟨2⟩)))
  -- (b) Augmenting-path re-routing: X has `hasAttacksIfAble` (can attack ⟨1⟩ or ⟨2⟩ for 1 req) and
  -- Y has only `mustAttackPlayer ⟨1⟩` under ⟨1⟩'s 1-attacker cap, vs. Master (1 req).
  -- True `bestNonSolo == 2` (`X -> ⟨2⟩` + `Y -> ⟨1⟩`) > `bestSolo == 1`, so Master alone is REJECTED!
  let gB0 := readyBfRvr
    (addPermanent (addPermanent (addPermanent (addPermanent g3Base
      masterOfCruelties ⟨0⟩ ⟨0⟩) testMustAttackCreature ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
      testMaxOneAttackerAtYouEnchRvr ⟨1⟩ ⟨1⟩)
  let mocB := namedPermanent gB0 "Master of Cruelties"
  let yB := namedPermanent gB0 "Hill Giant"
  let gB1 :=
    (addAttachedAura gB0 testMustAttackAuraRvr mocB ⟨0⟩ ⟨0⟩).createEffect
      (.gameRule (.mustAttackPlayer yB.id ⟨1⟩) .untilEndOfTurn)
  let gAtkB := skipToPending gB1 .declareAttackers 40
  let mocBId := (namedPermanent gAtkB "Master of Cruelties").id
  let xBId := (namedPermanent gAtkB "Must Attacker RVR").id
  let yBId := (namedPermanent gAtkB "Hill Giant").id
  let caseBOk :=
    isErrRvr (gAtkB.apply ⟨0⟩ (.declareAttackers #[mocBId] (defender := some ⟨2⟩))) &&
    (gAtkB.apply ⟨0⟩ (.declareAttackers #[xBId, yBId] (each := #[some ⟨2⟩, some ⟨1⟩]))).isOk
  caseAOk && caseBOk

/-! #### 43. CR 701.15b / 508.1d: Goad counts as 2 requirements in multiplayer solo vs. group comparison -/

#guard
  let g3Base := emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩
  -- (a) 3-player game: Master of Cruelties goaded by ⟨1⟩ (2 reqs when attacking ⟨2⟩) vs. one
  -- `Must Attacker RVR` (1 req): Master MUST attack ⟨2⟩ alone (2 > 1); declaring only Must Attacker is REJECTED!
  let gA0 := readyBfRvr (addPermanent (addPermanent g3Base
    masterOfCruelties ⟨0⟩ ⟨0⟩) testMustAttackCreature ⟨0⟩ ⟨0⟩)
  let mocA := namedPermanent gA0 "Master of Cruelties"
  let gA1 := gA0.createEffect (.gameRule (.goaded mocA.id ⟨1⟩) .untilEndOfTurn)
  let gAtkA := skipToPending gA1 .declareAttackers 40
  let mocAId := (namedPermanent gAtkA "Master of Cruelties").id
  let mustAId := (namedPermanent gAtkA "Must Attacker RVR").id
  let caseAOk :=
    isErrRvr (gAtkA.apply ⟨0⟩ (.declareAttackers #[mustAId] (defender := some ⟨1⟩))) &&
    isErrRvr (gAtkA.apply ⟨0⟩ (.declareAttackers #[mocAId] (defender := some ⟨1⟩))) &&
    (gAtkA.apply ⟨0⟩ (.declareAttackers #[mocAId] (defender := some ⟨2⟩))).isOk
  -- (b) Add a second `Must Attacker RVR` (2 non-solo reqs == Master's 2 goad reqs):
  -- Both `[Master -> ⟨2⟩]` and `[Must1, Must2]` are ACCEPTED; `[Must1]` alone (1 < 2) is REJECTED!
  let gB0 := readyBfRvr (addPermanent gA0 testMustAttackCreature ⟨0⟩ ⟨0⟩)
  let mocB := namedPermanent gB0 "Master of Cruelties"
  let gB1 := gB0.createEffect (.gameRule (.goaded mocB.id ⟨1⟩) .untilEndOfTurn)
  let gAtkB := skipToPending gB1 .declareAttackers 40
  let mocBId := (namedPermanent gAtkB "Master of Cruelties").id
  let mustIdsB := ((gAtkB.permanentsOf ⟨0⟩).filter fun o => gAtkB.name o == "Must Attacker RVR").map (·.id)
  let m1B := mustIdsB[0]!
  let m2B := mustIdsB[1]!
  let caseBOk :=
    (gAtkB.apply ⟨0⟩ (.declareAttackers #[mocBId] (defender := some ⟨2⟩))).isOk &&
    (gAtkB.apply ⟨0⟩ (.declareAttackers #[m1B, m2B] (defender := some ⟨1⟩))).isOk &&
    isErrRvr (gAtkB.apply ⟨0⟩ (.declareAttackers #[m1B] (defender := some ⟨1⟩)))
  caseAOk && caseBOk

/-! #### 44. CR 701.15b–c / 508.1d: Multiple goads & multiple "attacks if able" count each requirement individually -/

#guard
  let lib4 : Array CardDef := #[mountain, mountain, mountain, mountain, mountain]
  let g4Base :=
    skipTo ((miniStart #[
      ("Alice", none, lib4, #[]),
      ("Bob", none, lib4, #[]),
      ("Charlie", none, lib4, #[]),
      ("Dana", none, lib4, #[])
    ]).advanceStep) .precombatMain 60
  -- (a) 4-player game: Master of Cruelties goaded by BOTH ⟨1⟩ and ⟨2⟩ (2 "attack if able" + 2 "other than"
  -- = 4 reqs when attacking ⟨3⟩!) vs. two non-solo creatures each goaded only by ⟨1⟩ (2 + 2 = 4 reqs):
  -- Both `[Master -> ⟨3⟩]` and `[X -> ⟨2⟩, Y -> ⟨3⟩]` tie at 4 and are ACCEPTED; `[Master -> ⟨1⟩]` (3 < 4)
  -- and `[X -> ⟨2⟩]` alone (2 < 4) are REJECTED!
  let gA0 := readyBfRvr
    (addPermanent (addPermanent (addPermanent g4Base
      masterOfCruelties ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let mocA := namedPermanent gA0 "Master of Cruelties"
  let xA := namedPermanent gA0 "Grizzly Bears"
  let yA := namedPermanent gA0 "Hill Giant"
  let gA1 :=
    (((gA0.createEffect (.gameRule (.goaded mocA.id ⟨1⟩) .untilEndOfTurn)).createEffect
      (.gameRule (.goaded mocA.id ⟨2⟩) .untilEndOfTurn)).createEffect
      (.gameRule (.goaded xA.id ⟨1⟩) .untilEndOfTurn)).createEffect
      (.gameRule (.goaded yA.id ⟨1⟩) .untilEndOfTurn)
  let gAtkA := skipToPending gA1 .declareAttackers 40
  let mocAId := (namedPermanent gAtkA "Master of Cruelties").id
  let xAId := (namedPermanent gAtkA "Grizzly Bears").id
  let yAId := (namedPermanent gAtkA "Hill Giant").id
  let caseAOk :=
    (gAtkA.apply ⟨0⟩ (.declareAttackers #[mocAId] (defender := some ⟨3⟩))).isOk &&
    (gAtkA.apply ⟨0⟩ (.declareAttackers #[xAId, yAId] (each := #[some ⟨2⟩, some ⟨3⟩]))).isOk &&
    isErrRvr (gAtkA.apply ⟨0⟩ (.declareAttackers #[mocAId] (defender := some ⟨1⟩))) &&
    isErrRvr (gAtkA.apply ⟨0⟩ (.declareAttackers #[xAId] (defender := some ⟨2⟩)))
  -- (b) Two separate "attacks each combat if able" Auras on Master (2 reqs) vs. one Must Attacker (1 req):
  -- Master MUST attack alone (2 > 1); declaring only Must Attacker is REJECTED!
  let gB0 := readyBfRvr (addPermanent (addPermanent rvrMain
    masterOfCruelties ⟨0⟩ ⟨0⟩) testMustAttackCreature ⟨0⟩ ⟨0⟩)
  let mocB := namedPermanent gB0 "Master of Cruelties"
  let gB1 := addAttachedAura (addAttachedAura gB0 testMustAttackAuraRvr mocB ⟨0⟩ ⟨0⟩)
    testMustAttackAuraRvr mocB ⟨0⟩ ⟨0⟩
  let gAtkB := skipToPending gB1 .declareAttackers 40
  let mocBId := (namedPermanent gAtkB "Master of Cruelties").id
  let mustBId := (namedPermanent gAtkB "Must Attacker RVR").id
  let caseBOk :=
    (gAtkB.apply ⟨0⟩ (.declareAttackers #[mocBId])).isOk &&
    isErrRvr (gAtkB.apply ⟨0⟩ (.declareAttackers #[mustBId]))
  caseAOk && caseBOk

/-! #### 45. CR 508.1d: Declared attackers retain `mustAttackOrBlockIfAble` requirements during post-declaration validation -/

private def testMustAttackOrBlockEnchRvr : CardDef :=
  { name := "Hustle Ench RVR"
    types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.combat (.mustAttackOrBlockIfAble (.matching (ObjectFilter.onBattlefield (.hasSubtype (.literal .demon))))))] }

#guard
  -- (a) Master of Cruelties under `.gameRule (.mustAttackOrBlockIfAble ..)` (1 req) vs. `Must Attacker RVR` (1 req):
  -- Both `[Master]` alone and `[Must]` alone tie at 1 and are ACCEPTED; `#[]` is REJECTED!
  let gA0 := readyBfRvr (addPermanent (addPermanent rvrMain
    masterOfCruelties ⟨0⟩ ⟨0⟩) testMustAttackCreature ⟨0⟩ ⟨0⟩)
  let mocA := namedPermanent gA0 "Master of Cruelties"
  let gA1 := gA0.createEffect (.gameRule (.mustAttackOrBlockIfAble mocA.id) .untilEndOfTurn)
  let gAtkA := skipToPending gA1 .declareAttackers 40
  let mocAId := (namedPermanent gAtkA "Master of Cruelties").id
  let mustAId := (namedPermanent gAtkA "Must Attacker RVR").id
  let caseAOk :=
    (gAtkA.apply ⟨0⟩ (.declareAttackers #[mocAId])).isOk &&
    (gAtkA.apply ⟨0⟩ (.declareAttackers #[mustAId])).isOk &&
    isErrRvr (gAtkA.apply ⟨0⟩ (.declareAttackers #[]))
  -- (b) Static `.mustAttackOrBlockIfAble` on Master (Demon) vs. `Must Attacker RVR`:
  -- Both `[Master]` alone and `[Must]` alone are ACCEPTED!
  let gB1 := addPermanent gA0 testMustAttackOrBlockEnchRvr ⟨0⟩ ⟨0⟩
  let gAtkB := skipToPending gB1 .declareAttackers 40
  let mocBId := (namedPermanent gAtkB "Master of Cruelties").id
  let mustBId := (namedPermanent gAtkB "Must Attacker RVR").id
  let caseBOk :=
    (gAtkB.apply ⟨0⟩ (.declareAttackers #[mocBId])).isOk &&
    (gAtkB.apply ⟨0⟩ (.declareAttackers #[mustBId])).isOk
  -- (c) Second combat after Master already attacked earlier this turn: Master's `mustAttackOrBlockIfAble`
  -- was already fulfilled (0 reqs now), so `[Master]` alone is REJECTED against `Must Attacker RVR` (1 req)!
  let gCPrev := gAtkA.record
    (GameEvent.attackersDeclared gAtkA.turnNumber ⟨0⟩ #[(gAtkA.snapshot (namedPermanent gAtkA "Master of Cruelties"), .player ⟨1⟩)])
  let caseCOk :=
    isErrRvr (gCPrev.apply ⟨0⟩ (.declareAttackers #[mocAId])) &&
    (gCPrev.apply ⟨0⟩ (.declareAttackers #[mustAId])).isOk
  caseAOk && caseBOk && caseCOk

/-! #### 46. CR 508.1d: Duplicate `.mustAttackOtherThan` effects from the same player each count individually -/

#guard
  let g3Base := emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩
  -- (a) Two separate `.mustAttackOtherThan` effects excluding ⟨1⟩ affect Master of Cruelties
  -- (2 "attack if able" + 2 "other than ⟨1⟩" = 4 reqs when attacking ⟨2⟩) vs. two non-solo creatures
  -- each enchanted with two `testMustAttackAuraRvr`s (2 + 2 = 4 reqs):
  -- Both `[Master -> ⟨2⟩]` and `[Bears -> ⟨2⟩, Giant -> ⟨2⟩]` tie at 4 and are ACCEPTED!
  let gA0 := readyBfRvr
    (addPermanent (addPermanent (addPermanent g3Base
      masterOfCruelties ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let bearsA := namedPermanent gA0 "Grizzly Bears"
  let giantA := namedPermanent gA0 "Hill Giant"
  let gA1 :=
    addAttachedAura (addAttachedAura
      (addAttachedAura (addAttachedAura gA0 testMustAttackAuraRvr bearsA ⟨0⟩ ⟨0⟩) testMustAttackAuraRvr bearsA ⟨0⟩ ⟨0⟩)
      testMustAttackAuraRvr giantA ⟨0⟩ ⟨0⟩) testMustAttackAuraRvr giantA ⟨0⟩ ⟨0⟩
  let demonScope : ObjectFilter := ObjectFilter.onBattlefield (.hasSubtype (.literal .demon))
  let gA2 :=
    (gA1.createEffect (.gameRule (.mustAttackOtherThan ⟨1⟩ demonScope ⟨1⟩) .untilEndOfTurn)).createEffect
      (.gameRule (.mustAttackOtherThan ⟨1⟩ demonScope ⟨1⟩) .untilEndOfTurn)
  let gAtkA := skipToPending gA2 .declareAttackers 40
  let mocAId := (namedPermanent gAtkA "Master of Cruelties").id
  let bearsAId := (namedPermanent gAtkA "Grizzly Bears").id
  let giantAId := (namedPermanent gAtkA "Hill Giant").id
  let caseAOk :=
    (gAtkA.apply ⟨0⟩ (.declareAttackers #[mocAId] (defender := some ⟨2⟩))).isOk &&
    (gAtkA.apply ⟨0⟩ (.declareAttackers #[bearsAId, giantAId] (defender := some ⟨2⟩))).isOk &&
    isErrRvr (gAtkA.apply ⟨0⟩ (.declareAttackers #[bearsAId] (defender := some ⟨2⟩)))
  -- (b) `collectDeclaredAttackerOne` also counts duplicate exclusions: 2 excluding ⟨1⟩ vs. 1 excluding ⟨2⟩
  -- requires attacking ⟨2⟩ (2 > 1) and rejects attacking ⟨1⟩ (1 < 2)!
  let gB0 := readyBfRvr (addPermanent g3Base grizzlyBears ⟨0⟩ ⟨0⟩)
  let creatureScope : ObjectFilter := ObjectFilter.onBattlefield (.hasType .creature)
  let gB1 :=
    ((gB0.createEffect (.gameRule (.mustAttackOtherThan ⟨1⟩ creatureScope ⟨1⟩) .untilEndOfTurn)).createEffect
      (.gameRule (.mustAttackOtherThan ⟨1⟩ creatureScope ⟨1⟩) .untilEndOfTurn)).createEffect
      (.gameRule (.mustAttackOtherThan ⟨2⟩ creatureScope ⟨2⟩) .untilEndOfTurn)
  let gAtkB := skipToPending gB1 .declareAttackers 40
  let bearsBId := (namedPermanent gAtkB "Grizzly Bears").id
  let caseBOk :=
    (gAtkB.apply ⟨0⟩ (.declareAttackers #[bearsBId] (defender := some ⟨2⟩))).isOk &&
    isErrRvr (gAtkB.apply ⟨0⟩ (.declareAttackers #[bearsBId] (defender := some ⟨1⟩)))
  caseAOk && caseBOk

end Mtg.Engine.RvrRulingTests.Part2

