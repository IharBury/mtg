import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.RavnicaClueEdition
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.MurdersAtKarlovManor
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Ravnica: Clue Edition (CLU) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Ravnica: Clue Edition* (CLU) is recorded in
`uniqueOracleRulings` (379 unique comments across 185 ruled cards / 654 card-ruling pairs:
180 new CLU rulings `11673–11852` plus 199 shared with earlier sets; official Scryfall
`wotc` rulings fill the 5 split cards omitted by the new Gatherer web frontend). Full CLU
catalog-to-ruling card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer CLU rulings and mechanics across:
- **Mentor & Aegis of the Legion** (`11678`, `6485`, `6486`, `10237`): shield counter when
  equipped creature mentors, unattached-before-resolution non-trigger, attached-on-stack trigger,
  LKI power comparison when mentor leaves, and target-pumped non-trigger.
- **Amzu, Swarm's Hunger** (`11731`): single trigger on simultaneous graveyard departure,
  greatest mana value `+1/+1` counters on created Insect token, and optional once-each-turn
  decline/re-trigger behavior.
- **Apothecary White** (`122`, `11502`): Food token per player being attacked (excluding
  planeswalkers) and Food-tapping activated Human token creation.
- **Boros Strike-Captain** (`11704`, `11779`, `11790`): battalion exile and indefinite play
  permission during any turn you attacked with three or more creatures, even after Strike-Captain
  leaves the battlefield or on later turns.
- **Underrealm Lich** (`11723`, `11831`, `11835`): draw replacement with look-3/1-to-hand/
  2-to-graveyard, one-at-a-time multi-draw replacement, empty-library non-loss replacement,
  and activating pay-4-life indestructible while already tapped.
- **Rescuer Sphinx** (`11709`, `11742`, `11844`): as-enters nonland bounce granting a `+1/+1`
  counter before ETB watchers see Rescuer Sphinx enter, plus decline path.
- **Master Biomancer** (`11825`): additional `+1/+1` counters equal to Biomancer's power at
  entry plus persistent Mutant subtype even after Biomancer leaves.
- **Scuttling Sentinel** (`11810`, `11811`, `11812`): color overwrite to blue only, retaining
  existing subtypes alongside Crab, plus hexproof and `+1/+1` counter.
- **Portal Manipulator** (`11776`, `11785`, `11786`, `11850`): flashing in during declare
  attackers to redirect opponent's attackers to another opponent without re-triggering attack
  abilities, and non-trigger outside declare attackers step.
- **Rakdos, the Showstopper** (`11679`, `11783`): skipping Demons/Devils/Imps and flipping a
  coin for each other creature with simultaneous tails destruction.
- **Discovery // Dispersal & Split Cards** (`11673`, `11683`, `11692`, `11726`, `11824`):
  combined off-stack mana value, Discovery surveil+draw, Dispersal 3-player simultaneous
  highest-MV nonland bounce and discard, and land-only opponent still discarding.
- **Duskmantle Seer** (`11798`, `11804`): non-draw top-card reveal/life-loss and simultaneous
  lethal life loss ending the game in a draw.
- **Emissary Green** (`11769`, `2104`, `3383`): turn-order profit/security voting producing
  Treasures and `+1/+1` counters.
- **Firespout** (`11820`, `11821`): `{R}`-only non-fliers, `{G}`-only fliers, and `{R}{G}` both.
- **Headliner Scarlett** (`11706`, `11780`): ETB no-block restriction, upkeep face-down exile
  playable that turn even if Scarlett leaves, and unplayable/unviewable once the turn ends.
- **Kraul Harpooner** (`11754`, `11758`, `11816`, `11843`): undergrowth `+X/+0` with optional
  fight and zero-target `+X/+0`.
- **Lavinia, Foil to Conspiracy** (`11792`): second-spell investigate counting spells cast
  before Lavinia, and opponent's-turn-only `{T}: Add {C}{C}` mana ability.
- **Signature CLU Cards**: *Mausoleum Turnkey*, *Ornery Goblin* (`11814`), *Predatory Impetus*
  (`11728`, `11782`), *Stampede Surfer* (`10504`), *Suppressor Skyguard* (`11733`, `11795`),
  *Dimir Strandcatcher* (`11817`), *Unruly Krasis* (`11818`, `11832`), *Commander Mustard*
  (`11675`), *Senator Peacock* (`11710`), *Syndicate Heavy* (`11760`, `11796`, `11849`), and
  *Frenzied Gorespawn* (`11691`, `11781`).
-/

namespace Mtg.Engine.CluRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14458
#guard uniqueCluOracleRulingCount == 379
#guard uniqueCluOracleRulings.all (fun r => (cluRuling r.id).id == r.id)
#guard uniqueCluOracleRulings.all (fun r => r.sets.any (· == "clu"))
#guard (uniqueCluOracleRulings.filter (fun r => r.id ≥ 11673)).size == 180

/-! ### Complete verbatim check for all 180 new CLU rulings (11673–11852) -/

#guard (checkRulingComments #[
  (11673, "A split card's characteristics are a combination of its two halves while it is n"),
  (11674, "Activating Chainwhip Cyclops's ability after a creature has blocked won't remove"),
  (11675, "Activating Commander Mustard's last ability multiple times will cause Soldiers y"),
  (11676, "Activating Passwall Adept's ability after a creature has become blocked won't ca"),
  (11677, "Addendum abilities of instant spells apply while the spell is resolving, not imm"),
  (11678, "Aegis of the Legion's last ability triggers when a mentor ability of the equippe"),
  (11679, "All of the creatures whose coins come up tails are destroyed at the same time."),
  (11680, "Although Wojek Bodyguard can't attack alone, other attacking creatures don't hav"),
  (11681, "Any continuous effects with a \"for as long as\" duration, such as that of Extract"),
  (11682, "Any enters-the-battlefield abilities of the copied creature will trigger when St"),
  (11683, "As Dispersal resolves, first the next opponent in turn order (or, if it's an opp"),
  (11684, "As Nissa's Judgment resolves, if at least one of its targets is still legal, it "),
  (11685, "Because Corpse Churn doesn't target the creature card in your graveyard, you may"),
  (11686, "Because Cosmotronic Wave doesn't change the characteristics of any permanents, t"),
  (11687, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (11688, "Casting a spell with overload doesn't change that spell's mana cost. You just pa"),
  (11689, "Code of Constraint can target a creature that's already tapped. If you cast it d"),
  (11690, "Creatures you control that are already untapped get +1/+3, even though they can'"),
  (11691, "Creatures your opponents control attacking one of your opponents will cause Fren"),
  (11692, "Each split card is a single card. For example, if you discard a split card, you'"),
  (11693, "Effects that modify a creature's power and/or toughness, such as the effect of T"),
  (11694, "Fire Urchin's triggered ability resolves before the spell that caused it to trig"),
  (11695, "Fungal Rebirth checks only whether a creature died this turn. It doesn't give yo"),
  (11696, "Furious Spinesplitter doesn't need to have been on the battlefield when the dama"),
  (11697, "Gaining vigilance any time after the moment you choose to attack with a creature"),
  (11698, "Giving a creature flying after it's already been blocked won't change or undo th"),
  (11699, "Havoc Jester's ability is a triggered ability, not an activated ability. It does"),
  (11700, "Havoc Jester's ability triggers when you sacrifice it. If you sacrifice other pe"),
  (11701, "Herald of Ilharg's last ability resolves before the spell that caused it to trig"),
  (11702, "Hypersonic Dragon's last ability applies to sorcery cards in any zone, provided "),
  (11703, "Hypersonic Dragon's last ability has no effect on abilities that you can activat"),
  (11704, "If Boros Strike-Captain leaves the battlefield, the effect allowing you to play "),
  (11705, "If Firemane Avenger's battalion ability resolves but some or all of the damage i"),
  (11706, "If Headliner Scarlett leaves the battlefield, the effect allowing you to look at"),
  (11707, "If Herald of Ilharg leaves the battlefield before its last ability resolves, use"),
  (11708, "If Kronch Wrangler's power is raised to 4 or greater as it enters the battlefiel"),
  (11709, "If Rescuer Sphinx somehow enters the battlefield at the same time as another per"),
  (11710, "If Senator Peacock somehow becomes an artifact, it will also be a Clue."),
  (11711, "If Snakeform affects a creature with changeling, the creature will lose its chan"),
  (11712, "If Spawn of Mayhem gains lifelink, the damage it deals will cause you to simulta"),
  (11713, "If Stunt Double somehow enters the battlefield at the same time as another creat"),
  (11714, "If Territorial Boar's power is raised to 4 or greater as it enters the battlefie"),
  (11715, "If Vindictive Vampire dies at the same time as one or more other creatures you c"),
  (11716, "If a creature died this turn, you get Saproling tokens in addition to the perman"),
  (11717, "If a creature has an ability that triggers at the beginning of each end step and"),
  (11718, "If a permanent on the battlefield has {X} in its mana cost, X is considered to b"),
  (11719, "If a spell or ability has damage divided, the division can't be changed, althoug"),
  (11720, "If a token created by Conclave Evangelist's myriad ability deals combat damage t"),
  (11721, "If an effect allows you to cast a spell with certain characteristics, consider o"),
  (11722, "If an effect copies a spell with an addendum ability while it's on the stack, th"),
  (11723, "If an effect instructs you to draw multiple cards, each draw is performed—and re"),
  (11724, "If an effect says that Wojek Bodyguard attacks or blocks if able and you control"),
  (11725, "If an instant or sorcery spell you own causes Living Lightning to die, its abili"),
  (11726, "If an opponent controls only lands as Dispersal resolves, that player won't retu"),
  (11727, "If creatures you control deal combat damage to more than one player at the same "),
  (11728, "If each creature the defending player controls can't block for any reason (such "),
  (11729, "If each player has 0 life after Spawn of Mayhem's triggered ability resolves, ea"),
  (11730, "If either target of Pit Fight is an illegal target when the ability tries to res"),
  (11731, "If multiple cards leave your graveyard at the same time, Amzu, Swarm's Hunger's "),
  (11732, "If one of the Theros block Gods is affected by Turn to Frog, it will be a legend"),
  (11733, "If the \"intervening if\" clause of Suppressor Skyguard's last ability is no longe"),
  (11734, "If the affected creature gains an ability after Snakeform resolves, it will keep"),
  (11735, "If the affected creature gains an ability after Turn to Frog resolves, it will k"),
  (11736, "If the chosen creature is a token, Stunt Double copies the original characterist"),
  (11737, "If the chosen creature is copying something else (for example, if the chosen cre"),
  (11738, "If the chosen target is an illegal target by the time Intervention tries to reso"),
  (11739, "If the copied creature has {X} in its mana cost, that X is considered to be 0."),
  (11740, "If the entering creature's power changes to 3 or less after it has entered the b"),
  (11741, "If the entering creature's power changes to 3 or less after it has entered the b"),
  (11742, "If the returned permanent had an ability that would otherwise have triggered whe"),
  (11743, "If the target creature is an illegal target by the time Code of Constraint tries"),
  (11744, "If the target creature is an illegal target by the time Depose tries to resolve,"),
  (11745, "If the target creature is an illegal target by the time Gods Willing tries to re"),
  (11746, "If the target creature is an illegal target by the time Incongruity tries to res"),
  (11747, "If the target creature is an illegal target by the time Wildsize tries to resolv"),
  (11748, "If the target permanent is an illegal target by the time Repeal tries to resolve"),
  (11749, "If the target permanent or player is an illegal target when Firemane Avenger's b"),
  (11750, "If the targeted creature is a token, it will cease to exist after it's put into "),
  (11751, "If the targeted creature is an illegal target by the time Oust resolves, the spe"),
  (11752, "If the targeted creature's owner has no cards left in their library, that creatu"),
  (11753, "If the targeted creature's owner has one or more cards in their library, that cr"),
  (11754, "If you choose a target and the target creature is an illegal target when Kraul H"),
  (11755, "If you chose targets for Snow Day as you cast it, and none of those targets are "),
  (11756, "If you control more than one Wojek Bodyguard, they can attack or block together,"),
  (11757, "If you copy a spell that's half of a split card, the copy copies that same half."),
  (11758, "If you don't choose a target creature, Kraul Harpooner simply gets +X/+0 until e"),
  (11759, "If you don't control another creature with power 4 or greater immediately after "),
  (11760, "If you haven't gained 4 or more life by the time an end step begins, Syndicate H"),
  (11761, "If you sacrifice a permanent as part of casting a spell or activating an ability"),
  (11762, "If you use this ability during a turn's end phase, the chance to put \"at end of "),
  (11763, "If your life total is brought to 0 or less at the same time that creatures you c"),
  (11764, "In a Two-Headed Giant game, Dagger Caster's ability causes the opposing team to "),
  (11765, "In a Two-Headed Giant game, Spawn of Mayhem's last ability causes each team to l"),
  (11766, "In a Two-Headed Giant game, Turret Ogre's ability causes the opposing team to lo"),
  (11767, "In a Two-Headed Giant game, Vindictive Vampire's ability causes the opposing tea"),
  (11768, "In a Two-Headed Giant game, Wojek Bodyguard can attack or block with a creature "),
  (11769, "In the case of non-secret voting, votes are cast in turn order, and each player "),
  (11770, "It doesn't matter how many creatures you attacked a player with, only that you a"),
  (11771, "Lavinia's ability doesn't affect permanents an opponent gains control of after i"),
  (11772, "Melee will trigger if the creature with melee attacks a planeswalker. However, t"),
  (11773, "Note that if the spell with overload is dealing damage, protection from that spe"),
  (11774, "Note that the creature's controller, not its owner, is the one who gains life."),
  (11775, "Once Carnage Interpreter has been blocked, causing it to gain menace by removing"),
  (11776, "Once Portal Manipulator's triggered ability resolves, the target attacking creat"),
  (11777, "Once Undercover Butler's ability triggers, it doesn't matter what happens to pla"),
  (11778, "Once Wojek Bodyguard has attacked or blocked, it will remain in combat even if y"),
  (11779, "Once a battalion ability has triggered, it doesn't matter how many creatures are"),
  (11780, "Once the turn ends, you can't look at or play the card exiled with Headliner Sca"),
  (11781, "Only creatures attacking your opponents will gain menace until end of turn. Crea"),
  (11782, "Only one creature is required to block the enchanted creature. Other creatures m"),
  (11783, "Players can't take any action between the time that coins are flipped and the ti"),
  (11784, "Players may choose fewer than two creatures even if they control two or more cre"),
  (11785, "Portal Manipulator's triggered ability doesn't cause \"whenever this creature att"),
  (11786, "Portal Manipulator's triggered ability ignores all requirements, restrictions, a"),
  (11787, "Psychic Impetus causes you to scry 2, not the attacking creature's controller."),
  (11788, "Pyrewild Shaman's last ability triggers only if it's in your graveyard when the "),
  (11789, "Rootborn Defenses affects only creatures you control after populating at the tim"),
  (11790, "Similarly, once you attack with three or more creatures in a single turn, you ca"),
  (11791, "Snakeform doesn't counter abilities that have already triggered or been activate"),
  (11792, "Spells that were cast before Lavinia, Foil to Conspiracy count. If Lavinia was t"),
  (11793, "Starting with the player whose turn it is, each player in turn order chooses up "),
  (11794, "Stunt Double copies exactly what was printed on the original creature (unless th"),
  (11795, "Suppressor Skyguard's ability will trigger if any of the attacking player's oppo"),
  (11796, "Syndicate Heavy's last ability looks at how much life you've gained in the turn,"),
  (11797, "The ability that defines Sumala Rumblers's power works in all zones, not just th"),
  (11798, "The cards put into hands this way are not \"drawn.\" For example, you couldn't rev"),
  (11799, "The copy is created on the stack, so it's not \"cast.\" Creating the copy won't ca"),
  (11800, "The creature will lose all other colors and creature types, but it will retain a"),
  (11801, "The effects of battalion abilities vary from card to card. Read each card carefu"),
  (11802, "The entering creature must have power 4 or greater as it enters the battlefield,"),
  (11803, "The entering creature must have power 4 or greater as it enters the battlefield,"),
  (11804, "The loss of life is simultaneous. If this causes both players to end up at 0 or "),
  (11805, "The owner of a token is the player who created it."),
  (11806, "The power/toughness-setting effect overwrites other effects that set power and t"),
  (11807, "The replacement effect of Reduce to Ashes will exile the target creature if it w"),
  (11808, "The second ability applies only as blockers are declared. If a creature you cont"),
  (11809, "The second target of Pit Fight can be another creature you control, but it can't"),
  (11810, "The target creature retains any types, subtypes, or supertypes it has."),
  (11811, "The target creature will become a blue Crab in addition to its other types and w"),
  (11812, "The target creature will not retain its previous colors; it will just be blue un"),
  (11813, "The tokens are named \"Goblin Wizard Token\" and have the creature types \"Goblin\" "),
  (11814, "The triggered ability triggers once for each creature blocking or blocked by Orn"),
  (11815, "The two creatures can be controlled by the same opponent or by different opponen"),
  (11816, "The value of X is determined only as the undergrowth ability resolves. If the nu"),
  (11817, "The value of X is determined only once, as Dimir Strandcatcher's second ability "),
  (11818, "The value of X is determined only once, as Unruly Krasis's second ability resolv"),
  (11819, "The value of X is the same for each mode you choose."),
  (11820, "This spell cares about what mana was spent to pay its total cost, not just what "),
  (11821, "This spell checks on resolution to see if any mana of the appropriate colors wer"),
  (11822, "Thunder Drake must be on the battlefield in order for the ability to function. N"),
  (11823, "Thunder Drake's ability can trigger only once each turn. The ability will resolv"),
  (11824, "To cast a split card, choose one of its halves to cast. There's no way to cast b"),
  (11825, "To determine how many additional +1/+1 counters a creature enters with, use Mast"),
  (11826, "Tokens that aren't a copy of something else don't have a mana cost. Anything wit"),
  (11827, "Turn to Frog doesn't counter abilities that have already triggered or been activ"),
  (11828, "Turn to Frog overwrites all previous effects that set the creature's base power "),
  (11829, "Turret Ogre's ability doesn't deal more than 2 damage to each opponent if you co"),
  (11830, "Undercover Butler's ability doesn't trigger if it attacks a planeswalker or batt"),
  (11831, "Underrealm Lich's first ability applies even if you have fewer than three cards "),
  (11832, "Unruly Krasis's second ability will overwrite any previous effects that set the "),
  (11833, "When a player leaves a multiplayer game, any continuous effects with durations t"),
  (11834, "Yeva's Forcemage's ability is mandatory, although you can choose Yeva's Forcemag"),
  (11835, "You can activate Underrealm Lich's last ability even if it's already tapped. It "),
  (11836, "You can cast Tandem Tactics with no targets. When it resolves, you'll gain 2 lif"),
  (11837, "You can choose just one mode, any two of the modes, or all three. You make this "),
  (11838, "You can choose not to copy anything. In that case, Stunt Double enters the battl"),
  (11839, "You can target an untapped creature with Vines of the Recluse. It will still get"),
  (11840, "You can't choose \"artifact\" or \"colorless\" as Gods Willing asks you to choose a "),
  (11841, "You can't do anything in between drawing a card and discarding a card, including"),
  (11842, "You choose the color as Gods Willing resolves. Once the color is chosen, it's to"),
  (11843, "You choose the target of the triggered ability (or that it has no target) as it "),
  (11844, "You choose whether to return a nonland permanent and which one to return for Res"),
  (11845, "You create Thopters and gain life all while Deploy is resolving. Nothing can hap"),
  (11846, "You don't choose a target nonland card at the time Memory Vampire's last ability"),
  (11847, "You don't have to choose any target players for Memory Vampire's last ability if"),
  (11848, "You finish the support action before any creatures deal damage. Creatures that g"),
  (11849, "You investigate just once, no matter how much life you've gained past 4."),
  (11850, "You may cast Portal Manipulator outside of a declare attackers step. If Portal M"),
  (11851, "You may choose tapped creatures as targets. Those creatures won't untap during t"),
  (11852, "You must activate Towering Thunderfist's ability before you declare attackers (a")
]).isNone

-- All five CLU split cards are associated with their shared split-card rulings and card-specific rulings.
#guard
  let splits := #["Depose // Deploy", "Discovery // Dispersal", "Incubation // Incongruity",
    "Integrity // Intervention", "Status // Statue"]
  let sharedSplitOk := #[11666, 11670, 11673, 11692, 11721, 11757, 11824].all fun rid =>
    (cluRuling rid).sets.contains "clu" && splits.all (cluRuling rid).cards.contains
  let dispersalOk := #[11683, 11726].all fun rid => (cluRuling rid).cards.contains "Discovery // Dispersal"
  let deposeOk := #[11744, 11845].all fun rid => (cluRuling rid).cards.contains "Depose // Deploy"
  let incOk := (cluRuling 11746).cards.contains "Incubation // Incongruity"
  let intOk := (cluRuling 11738).cards.contains "Integrity // Intervention"
  sharedSplitOk && dispersalOk && deposeOk && incOk && intOk

end Mtg.Engine.CluRulingTests.Part1

namespace Mtg.Engine.CluRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def cluMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def cluThreePlayerMain : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfClu (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentClu (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermanentsClu (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

private def isErrClu {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def applyRawClu (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! e

private def passBothRawClu (g : Game) : Game :=
  let g1 := applyRawClu g (g.rawActor.getD ⟨0⟩) .pass
  applyRawClu g1 (g1.rawActor.getD ⟨0⟩) .pass

private def clearLibClu (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def exileObjsClu (g : Game) : Array GameObject :=
  g.objects.filter (·.zone == .exile)

private def gyObjsClu (g : Game) (p : PlayerId) : Array GameObject :=
  g.objects.filter (·.zone == Zone.graveyard p)

private def testVanilla11Clu : CardDef :=
  fromOracle [
    "Tiny Rat CLU Test",
    "{B}",
    "Creature — Rat",
    "1/1"
  ]

private def testFlier55Clu : CardDef :=
  fromOracle [
    "Sky Drake CLU Test",
    "{4}{U}",
    "Creature — Drake",
    "5/5",
    "Flying"
  ]

private def testFlier22Clu : CardDef :=
  fromOracle [
    "Wind Drake CLU Test",
    "{2}{U}",
    "Creature — Drake",
    "2/2",
    "Flying"
  ]

private def testEtbLifeWatcherClu : CardDef :=
  fromOracle [
    "Soul Watcher CLU Test",
    "{W}",
    "Creature — Human Cleric",
    "1/1",
    "Whenever another creature enters, you gain 2 life."
  ]

private def testDrawWatcherClu : CardDef :=
  fromOracle [
    "Draw Watcher CLU Test",
    "{1}{U}",
    "Enchantment",
    "Whenever you draw a card, you gain 3 life."
  ]

private def testAttackWatcherClu : CardDef :=
  fromOracle [
    "Attack Watcher CLU Test",
    "{1}{R}",
    "Creature — Goblin",
    "2/2",
    "Whenever this creature attacks, you gain 2 life."
  ]

private def testExileTwoGyClu : CardDef :=
  fromOracle [
    "Double Grave Purge CLU Test",
    "{B}",
    "Instant",
    "Exile up to two target cards from a single graveyard."
  ]

private def testDrawTwoClu : CardDef :=
  fromOracle [
    "Divination CLU Test",
    "{2}{U}",
    "Sorcery",
    "Draw two cards."
  ]

private def testMillThreeClu : CardDef :=
  fromOracle [
    "Tome Scour CLU Test",
    "{U}",
    "Sorcery",
    "Target player mills three cards."
  ]

private def testPlaneswalkerClu : CardDef :=
  fromOracle [
    "Test Walker CLU",
    "{3}{W}",
    "Legendary Planeswalker — Jace",
    "4"
  ]

private def testMakeArtifactClu : CardDef :=
  fromOracle [
    "Liquimetal CLU Test",
    "{1}",
    "Instant",
    "Target permanent becomes an artifact in addition to its other types until end of turn."
  ]

private def testGainFourClu : CardDef :=
  fromOracle [
    "Healing Salve CLU Test",
    "{W}",
    "Instant",
    "You gain 4 life."
  ]

private def testGainThreeClu : CardDef :=
  fromOracle [
    "Minor Salve CLU Test",
    "{W}",
    "Instant",
    "You gain 3 life."
  ]

private def testAttachEquipInstantClu : CardDef :=
  fromOracle [
    "Instant Attach CLU Test",
    "{W}",
    "Instant",
    "Attach target Equipment you control to target creature you control."
  ]

private def testBounceEquipInstantClu : CardDef :=
  fromOracle [
    "Bounce Equip CLU Test",
    "{U}",
    "Instant",
    "Return target artifact to its owner's hand."
  ]

private def testMentorCreatureClu : CardDef :=
  fromOracle [
    "Legion Mentor CLU Test",
    "{2}{R}",
    "Creature — Human Soldier",
    "3/3",
    "Mentor"
  ]

private def testSolemnityClu : CardDef :=
  fromOracle [
    "Solemnity CLU Test",
    "{2}{W}",
    "Enchantment",
    "Creatures can't have counters put on them."
  ]

private def testChainsClu : CardDef :=
  fromOracle [
    "Chains CLU Test",
    "{1}{B}",
    "Enchantment",
    "If a player would draw a card except the first one they draw in each of their draw steps, that player discards a card instead. If the player discards a card this way, they draw a card. If the player doesn't discard a card this way, they mill a card."
  ]

private def testDrawOneClu : CardDef :=
  fromOracle [
    "Cantrip CLU Test",
    "{U}",
    "Sorcery",
    "Draw a card."
  ]

private def testCreateSoldierClu : CardDef :=
  fromOracle [
    "Raise Soldier CLU Test",
    "{W}",
    "Sorcery",
    "Create a 1/1 white Soldier creature token."
  ]

private def testCreateCopyClu : CardDef :=
  fromOracle [
    "Cackling Copy CLU Test",
    "{1}{U}",
    "Sorcery",
    "Create a token that's a copy of target creature you control."
  ]

private def testWinFlipWatcherClu : CardDef :=
  fromOracle [
    "Chance Watcher CLU Test",
    "{2}{R}",
    "Enchantment",
    "Whenever you win a coin flip, create two tapped Treasure tokens."
  ]

private def testSimpleFlipSpellClu : CardDef :=
  fromOracle [
    "Coin Flip CLU Test",
    "{R}",
    "Sorcery",
    "Flip a coin. If you win the flip, you gain 2 life."
  ]

private def testMillTwoClu : CardDef :=
  fromOracle [
    "Mill Two CLU Test",
    "{U}",
    "Sorcery",
    "Target player mills two cards."
  ]

private def testCopySpellArtifactClu : CardDef :=
  fromOracle [
    "Spell Copier CLU Test",
    "{2}",
    "Artifact",
    "{T}: Copy target instant or sorcery spell. You may choose new targets for the copy."
  ]

private def testSoulfireClu : CardDef :=
  fromOracle [
    "Soulfire CLU Test",
    "{1}{W}",
    "Enchantment",
    "Instant and sorcery spells you control have lifelink."
  ]

private def testLifeGainWatcherClu : CardDef :=
  fromOracle [
    "Life Gain Watcher CLU Test",
    "{1}{W}",
    "Enchantment",
    "Whenever you gain life, create a 1/1 white Cat creature token."
  ]

private def testDrawTwoDiscardTwoClu : CardDef :=
  fromOracle [
    "Looting CLU Test",
    "{R}",
    "Sorcery",
    "Draw two cards, then discard two cards."
  ]

private def testBecomeCopyClu : CardDef :=
  fromOracle [
    "Mirror Mock CLU Test",
    "{U}",
    "Sorcery",
    "Target creature you control becomes a copy of another target creature until end of turn."
  ]

private def testExileDrawReturnSlot0Clu : CardDef :=
  let base := fromOracle [
    "Exile Draw Return CLU Test",
    "{U}",
    "Sorcery",
    "Exile target creature you control."
  ]
  { base with
    spellAbility := base.spellAbility.map fun sa => {
      sa with
      effect := {
        sa.effect with
        body :=
          .bind ⟨0⟩ (.moveZone (.target 0) .exile .exile {})
            (.seq #[
              .player (.drawCards .you (.const 1)),
              .moveZone (.stepObjects ⟨0⟩) .battlefield .put {}
            ])
      }
    } }

#guard testSolemnityClu.modellingError?.isNone
#guard testChainsClu.modellingError?.isNone
#guard testDrawOneClu.modellingError?.isNone
#guard testCreateSoldierClu.modellingError?.isNone
#guard testCreateCopyClu.modellingError?.isNone
#guard testWinFlipWatcherClu.modellingError?.isNone
#guard testSimpleFlipSpellClu.modellingError?.isNone
#guard testMillTwoClu.modellingError?.isNone
#guard testCopySpellArtifactClu.modellingError?.isNone
#guard testSoulfireClu.modellingError?.isNone
#guard testLifeGainWatcherClu.modellingError?.isNone
#guard testDrawTwoDiscardTwoClu.modellingError?.isNone
#guard testBecomeCopyClu.modellingError?.isNone

/-! ### 1. Mentor & Aegis of the Legion (Rulings 11678, 6485, 6486, 10237) -/

#guard
  -- Basic equipped mentor: 3/3 Centaur (+1/+1 from Aegis = 4/4 with mentor) attacks with 2/2 Bears ->
  -- Bears gets +1/+1 counter AND Aegis triggers to put a shield counter on Bears!
  let g0 := readyBfClu (addPermanent (addPermanent (addPermanent cluMain centaurCourser ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) aegisOfTheLegion ⟨0⟩ ⟨0⟩)
  let cent := namedPermanent g0 "Centaur Courser"
  let bear := namedPermanent g0 "Grizzly Bears"
  let aegis := namedPermanent g0 "Aegis of the Legion"
  let gEq := Idle.settle (mustApply (mustApply (mustApply (g0.addMana ⟨0⟩ .colorless 3) ⟨0⟩ (.activate aegis.id 0)) ⟨0⟩ (.target (.permanent cent.id))) ⟨0⟩ .pay) 40
  let gAtk := skipToPending gEq .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[cent.id, bear.id])
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bear.id))) 40
  let bearAfter := gDone.object! bear.id
  let equippedOk :=
    bearAfter.status.counterCount .plusOnePlusOne == 1 &&
    bearAfter.status.counterCount .shield == 1
  -- Ruling 11678 (negative): Unattaching Aegis (bouncing it) before mentor resolves ->
  -- mentor still puts +1/+1 counter, Aegis does NOT trigger (0 shield counters).
  let gU0 := addToHand gEq testBounceEquipInstantClu ⟨0⟩
  let gUAtk := skipToPending gU0 .declareAttackers 40
  let gU1 := withBlueMana (mustApply (mustApply gUAtk ⟨0⟩ (.declareAttackers #[cent.id, bear.id])) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ 1
  let bounce := handCardNamed gU1 ⟨0⟩ "Bounce Equip CLU Test"
  let gU2 := mustApply (mustApply (mustApply gU1 ⟨0⟩ (.cast bounce.id)) ⟨0⟩ (.target (.permanent aegis.id))) ⟨0⟩ .pay
  let gUDone := Idle.settle gU2 40
  let bearUnatt := gUDone.object! bear.id
  let unattachedOk :=
    bearUnatt.status.counterCount .plusOnePlusOne == 1 &&
    bearUnatt.status.counterCount .shield == 0
  -- Ruling 11678 (positive): Attaching Aegis while mentor ability is already on the stack ->
  -- Aegis triggers when mentor resolves and puts a shield counter on Bears!
  let gS0 := readyBfClu (addToHand (addPermanent (addPermanent (addPermanent cluMain testMentorCreatureClu ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) aegisOfTheLegion ⟨0⟩ ⟨0⟩) testAttachEquipInstantClu ⟨0⟩)
  let mCreat := namedPermanent gS0 "Legion Mentor CLU Test"
  let sBear := namedPermanent gS0 "Grizzly Bears"
  let sAegis := namedPermanent gS0 "Aegis of the Legion"
  let gSAtk := skipToPending gS0 .declareAttackers 40
  let gS1 := withWhiteMana (mustApply (mustApply gSAtk ⟨0⟩ (.declareAttackers #[mCreat.id, sBear.id])) ⟨0⟩ (.target (.permanent sBear.id))) ⟨0⟩ 1
  let instAtt := handCardNamed gS1 ⟨0⟩ "Instant Attach CLU Test"
  let gS2 := mustApply (mustApply (mustApply (mustApply gS1 ⟨0⟩ (.cast instAtt.id)) ⟨0⟩ (.target (.permanent sAegis.id))) ⟨0⟩ (.target (.permanent mCreat.id))) ⟨0⟩ .pay
  let gSDone := Idle.settle gS2 40
  let bearOnStack := gSDone.object! sBear.id
  let attachOnStackOk :=
    bearOnStack.status.counterCount .plusOnePlusOne == 1 &&
    bearOnStack.status.counterCount .shield == 1
  -- Ruling 6486: Target pumped to >= mentor's power before resolution -> 0 +1/+1 counters & 0 shield counters!
  let gP0 := addToHand gEq giantGrowth ⟨0⟩
  let gPAtk := skipToPending gP0 .declareAttackers 40
  let gP1 := withGreenMana (mustApply (mustApply gPAtk ⟨0⟩ (.declareAttackers #[cent.id, bear.id])) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ 1
  let gg := handCardNamed gP1 ⟨0⟩ "Giant Growth"
  let gP2 := mustApply (mustApply (mustApply gP1 ⟨0⟩ (.cast gg.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay
  let gPDone := Idle.settle gP2 40
  let bearPumped := gPDone.object! bear.id
  let pumpedOk :=
    bearPumped.status.counterCount .plusOnePlusOne == 0 &&
    bearPumped.status.counterCount .shield == 0
  -- Ruling 10237: Mentor dies with trigger on stack -> LKI power (3 > 2) still puts +1/+1 counter!
  let gL0 := readyBfClu (addToHand (addPermanent (addPermanent cluMain testMentorCreatureClu ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) lightningBolt ⟨0⟩)
  let lm := namedPermanent gL0 "Legion Mentor CLU Test"
  let lbBear := namedPermanent gL0 "Grizzly Bears"
  let gLAtk := skipToPending gL0 .declareAttackers 40
  let gL1 := withRedMana (mustApply (mustApply gLAtk ⟨0⟩ (.declareAttackers #[lm.id, lbBear.id])) ⟨0⟩ (.target (.permanent lbBear.id))) ⟨0⟩ 1
  let bolt := handCardNamed gL1 ⟨0⟩ "Lightning Bolt"
  let gL2 := mustApply (mustApply (mustApply gL1 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent lm.id))) ⟨0⟩ .pay
  let gLDone := Idle.settle gL2 40
  let lkiOk :=
    !hasPermanentClu gLDone ⟨0⟩ "Legion Mentor CLU Test" &&
    (gLDone.object! lbBear.id).status.counterCount .plusOnePlusOne == 1
  -- PR Review #1 (CR 702.134c / Ruling 11678): With Solemnity preventing counters, mentor
  -- still resolves with a legal target, emits `PermanentEvent.mentored`, and puts Aegis of the
  -- Legion's trigger onto the stack (even though Solemnity also prevents the shield counter).
  let gSol0 := addPermanent gEq testSolemnityClu ⟨1⟩ ⟨1⟩
  let gSolAtk := skipToPending gSol0 .declareAttackers 40
  let gSol1 := mustApply (mustApply gSolAtk ⟨0⟩ (.declareAttackers #[cent.id, bear.id])) ⟨0⟩ (.target (.permanent bear.id))
  -- Resolve the mentor trigger once -> Aegis trigger must now be on the stack!
  let gAfterMentor := passBoth gSol1
  let mentoredEvExists := gAfterMentor.events.any fun e =>
    match e.change with
    | .rules (.permanent (.mentored _ mEo _)) => mEo.id == some bear.id
    | _ => false
  let aegisOnStack :=
    gAfterMentor.stack.size == 1 &&
    (gAfterMentor.findObject? gAfterMentor.stack[0]!.objectId).any fun ab =>
      ab.triggeredAbility.isSome && ab.printed.name == "Aegis of the Legion's ability"
  let gSolDone := Idle.settle gAfterMentor 40
  let bearSol := gSolDone.object! bear.id
  let solemnityOk :=
    mentoredEvExists && aegisOnStack &&
    bearSol.status.counterCount .plusOnePlusOne == 0 &&
    bearSol.status.counterCount .shield == 0
  equippedOk && unattachedOk && attachOnStackOk && pumpedOk && lkiOk && solemnityOk

/-! ### 2. Amzu, Swarm's Hunger (Ruling 11731) -/

#guard
  -- Simultaneous departure of 2 cards (MV 2 & MV 6) triggers ONCE; accepting creates ONE 1/1 Insect
  -- with 6 +1/+1 counters (7/7), and a later graveyard exile in the same turn does NOT trigger again.
  let g0 := withBlackMana (addToHand (addToHand (addToGraveyard (addToGraveyard (addToGraveyard
    (addPermanent cluMain amzuSwarmsHunger ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) crawWurm ⟨0⟩) hillGiant ⟨0⟩)
    testExileTwoGyClu ⟨0⟩) testExileTwoGyClu ⟨0⟩) ⟨0⟩ 2
  let gyBear := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let gyWurm := namedGraveyardCard g0 ⟨0⟩ "Craw Wurm"
  let gyGiant := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  let p1 := (g0.handObjects ⟨0⟩)[0]!
  let p2 := (g0.handObjects ⟨0⟩)[1]!
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast p1.id)) ⟨0⟩
    (.targets #[.card gyBear.id, .card gyWurm.id])) ⟨0⟩ .pay)
  -- Amzu triggers once -> pass priority -> optional prompt
  let gPrompt := passBoth g1
  let gAccept := Idle.settle (mustApply gPrompt ⟨0⟩ .accept) 40
  let insect := namedPermanent gAccept "Insect"
  let acceptOk :=
    countPermanentsClu gAccept ⟨0⟩ "Insect" == 1 &&
    insect.status.counterCount .plusOnePlusOne == 6 &&
    gAccept.power insect == 7 && gAccept.toughness insect == 7
  -- Second exile in same turn after accepting -> already used this turn, no second token!
  let gSecond := Idle.settle (mustApply (mustApply (mustApply gAccept ⟨0⟩ (.cast p2.id)) ⟨0⟩
    (.targets #[.card gyGiant.id])) ⟨0⟩ .pay) 40
  let noSecondAfterAccept := countPermanentsClu gSecond ⟨0⟩ "Insect" == 1
  -- Declining first prompt allows triggering & accepting on the second exile in the same turn!
  let gDecl := Idle.settle (mustApply gPrompt ⟨0⟩ .decline) 40
  let gDecl2 := passBoth (passBoth (mustApply (mustApply (mustApply gDecl ⟨0⟩ (.cast p2.id)) ⟨0⟩
    (.targets #[.card gyGiant.id])) ⟨0⟩ .pay))
  let gAcceptLater := Idle.settle (mustApply gDecl2 ⟨0⟩ .accept) 40
  let insect2 := namedPermanent gAcceptLater "Insect"
  let declineThenAcceptOk :=
    countPermanentsClu gAcceptLater ⟨0⟩ "Insect" == 1 &&
    insect2.status.counterCount .plusOnePlusOne == 4
  acceptOk && noSecondAfterAccept && declineThenAcceptOk

/-! ### 3. Apothecary White (Rulings 122, 11502) -/

#guard
  -- 3-player game: attacking 2 opponents creates 2 Food tokens; attacking 1 opponent + a planeswalker
  -- controlled by another creates only 1 Food token. Activated ability taps 2 Foods -> creates 2 Humans.
  let g0 := readyBfClu (addPermanent (addPermanent (addPermanent cluThreePlayerMain
    apothecaryWhite ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) centaurCourser ⟨0⟩ ⟨0⟩)
  let white := namedPermanent g0 "Apothecary White"
  let bear := namedPermanent g0 "Grizzly Bears"
  let cent := namedPermanent g0 "Centaur Courser"
  let gAtk := skipToPending g0 .declareAttackers 60
  let g1 := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[bear.id, cent.id]
    (each := #[some ⟨1⟩, some ⟨2⟩]))) 60
  let twoFoodsOk := countPermanentsClu g1 ⟨0⟩ "Food" == 2
  -- Activate Apothecary White's second ability tapping both Foods (X = 2) -> creates 2 Humans!
  let gMain2 := withWhiteMana (skipTo g1 .postcombatMain 60) ⟨0⟩ 1
  let foods := (gMain2.permanentsOf ⟨0⟩).filter (fun o => gMain2.name o == "Food")
  let gAct := mustApply (mustApply (mustApply gMain2 ⟨0⟩ (.activate white.id 0)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gActDone := Idle.settle (mustApply gAct ⟨0⟩ (.choosePermanents (foods.map (·.id)))) 60
  let humansOk := countPermanentsClu gActDone ⟨0⟩ "Human" == 2
  -- Planeswalker attack does NOT count as a player being attacked!
  let gPw0 := readyBfClu (addPermanent (addPermanent (addPermanent (addPermanent cluThreePlayerMain
    apothecaryWhite ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) centaurCourser ⟨0⟩ ⟨0⟩) testPlaneswalkerClu ⟨2⟩ ⟨2⟩)
  let pw0 := namedPermanent gPw0 "Test Walker CLU"
  let gPw0 := { gPw0 with objects := gPw0.objects.map fun o =>
    if o.id == pw0.id then { o with status := { o.status with counters := o.status.counters.add .loyalty 4 } } else o }
  let bearP := namedPermanent gPw0 "Grizzly Bears"
  let centP := namedPermanent gPw0 "Centaur Courser"
  let pw := namedPermanent gPw0 "Test Walker CLU"
  let gPwAtk := skipToPending gPw0 .declareAttackers 60
  let gPw1 := Idle.settle (mustApply gPwAtk ⟨0⟩ (.declareAttackers #[bearP.id, centP.id]
    (each := #[some ⟨1⟩, none]) (planeswalkers := #[none, some pw.id]))) 60
  let pwExcludedOk := countPermanentsClu gPw1 ⟨0⟩ "Food" == 1
  twoFoodsOk && humansOk && pwExcludedOk

/-! ### 4. Boros Strike-Captain (Rulings 11704, 11779, 11790) -/

#guard
  -- Attack with 3 creatures (incl. Strike-Captain) -> exiles top card (Shock).
  -- Even after Strike-Captain dies on that turn, Shock is playable that turn!
  -- On a later turn BEFORE attacking with 3 creatures, Shock cannot be cast;
  -- AFTER attacking with 3 creatures on that later turn (without Strike-Captain!), Shock CAN be cast!
  let g0 := clearLibClu (readyBfClu (addPermanent (addPermanent (addPermanent (addPermanent cluMain
    borosStrikeCaptain ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) centaurCourser ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) forest ⟨0⟩) shock ⟨0⟩
  let cap := namedPermanent g0 "Boros Strike-Captain"
  let bear := namedPermanent g0 "Grizzly Bears"
  let cent := namedPermanent g0 "Centaur Courser"
  let giant := namedPermanent g0 "Hill Giant"
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[cap.id, bear.id, cent.id])) 40
  let exShock := ((exileObjsClu g1).find? (·.printed.name == "Shock")).get!
  -- Kill Strike-Captain with Lightning Bolt; Shock is still playable THIS turn!
  let gKill0 := withRedMana (addToHand g1 lightningBolt ⟨0⟩) ⟨0⟩ 2
  let bolt := handCardNamed gKill0 ⟨0⟩ "Lightning Bolt"
  let gKill1 := Idle.settle (mustApply (mustApply (mustApply gKill0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent cap.id))) ⟨0⟩ .pay) 40
  let deadSameTurnOk :=
    !hasPermanentClu gKill1 ⟨0⟩ "Boros Strike-Captain" &&
    (gKill1.apply ⟨0⟩ (.cast exShock.id)).isOk
  -- Advance to player 0's NEXT turn (past opponent's turn) without Strike-Captain:
  let gOpp := skipTo gKill1 .end 40
  let gNext := skipTo (skipTo (Idle.settle gOpp 40) .precombatMain 60) .precombatMain 60
  let gNext0 := if gNext.activePlayer == ⟨0⟩ then gNext else skipTo (Idle.settle (skipTo gNext .end 40) 40) .precombatMain 60
  let gNext0 := withRedMana gNext0 ⟨0⟩ 1
  -- Before attacking with 3 creatures on later turn -> cannot cast exiled Shock!
  let blockedBeforeAtk := isErrClu (gNext0.apply ⟨0⟩ (.cast exShock.id))
  -- Attack with 3 creatures (bear, cent, giant) on later turn -> NOW Shock IS castable from exile!
  let gNextAtk := skipToPending (readyBfClu gNext0) .declareAttackers 40
  let gNext1 := Idle.settle (mustApply gNextAtk ⟨0⟩ (.declareAttackers #[bear.id, cent.id, giant.id])) 40
  let gNextMain2 := withRedMana (skipTo gNext1 .postcombatMain 40) ⟨0⟩ 1
  let oppLife0 := (gNextMain2.player ⟨1⟩).life
  let gCastLater := Idle.settle (mustApply (mustApply (mustApply gNextMain2 ⟨0⟩ (.cast exShock.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  deadSameTurnOk && blockedBeforeAtk && (gCastLater.player ⟨1⟩).life == oppLife0 - 2

/-! ### 5. Underrealm Lich (Rulings 11723, 11831, 11835) -/

#guard
  -- 11723: Multi-draw (draw 2 cards) replaces one draw at a time: top 3 -> pick 1 to hand, 2 to GY;
  -- then next 3 -> pick 1 to hand, 2 to GY! Neither counts as drawing (Draw Watcher does NOT trigger).
  let g0 := clearLibClu (withBlueMana (addToHand (addPermanent (addPermanent (cluMain.addMana ⟨0⟩ .colorless 2)
    underrealmLich ⟨0⟩ ⟨0⟩) testDrawWatcherClu ⟨0⟩ ⟨0⟩) testDrawTwoClu ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩)
    mountain ⟨0⟩) forest ⟨0⟩) shock ⟨0⟩
  let life0 := (g0.player ⟨0⟩).life
  let div := handCardNamed g0 ⟨0⟩ "Divination CLU Test"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast div.id)) ⟨0⟩ .pay)
  -- First draw replaced -> choose Shock from top 3 (shock, forest, mountain)
  let c1 := (g1.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Shock")).get!
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[c1.id])
  -- Second draw replaced -> choose Swamp from next 3 (swamp, island, plains)
  let c2 := (g2.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Swamp")).get!
  let gDone := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[c2.id])) 40
  let multiDrawOk :=
    (gDone.handObjects ⟨0⟩).size == 2 &&
    (gyObjsClu gDone ⟨0⟩).size == 5 && -- Divination + 4 milled cards
    (gDone.player ⟨0⟩).life == life0 -- Draw Watcher did NOT trigger!
  -- 11831: Empty library draw is replaced without losing the game!
  let gEmpty0 := clearLibClu (withBlueMana (addToHand (addPermanent (cluMain.addMana ⟨0⟩ .colorless 2)
    underrealmLich ⟨0⟩ ⟨0⟩) testDrawTwoClu ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let divE := handCardNamed gEmpty0 ⟨0⟩ "Divination CLU Test"
  let gEmptyDone := Idle.settle (mustApply (mustApply gEmpty0 ⟨0⟩ (.cast divE.id)) ⟨0⟩ .pay) 40
  let emptyNoLossOk := !gEmptyDone.over && gEmptyDone.stillInGame ⟨0⟩
  -- 11835: Activated pay-4-life works even when Underrealm Lich is ALREADY tapped and grants indestructible!
  let gTap0 := addPermanent cluMain underrealmLich ⟨0⟩ ⟨0⟩
  let lich := namedPermanent gTap0 "Underrealm Lich"
  let gTap0 := { gTap0 with objects := gTap0.objects.map fun o => if o.id == lich.id then { o with status := { o.status with tapped := true } } else o }
  let l0 := (gTap0.player ⟨0⟩).life
  let gTapDone := Idle.settle (mustApply gTap0 ⟨0⟩ (.activate lich.id 0)) 40
  let tappedActOk :=
    (gTapDone.player ⟨0⟩).life == l0 - 4 &&
    gTapDone.hasSimpleKeyword (gTapDone.object! lich.id) .indestructible
  -- PR Review #2 (CR 614.5): `WorkStep.runDrawReplacement` carries `applied'` into any draw
  -- performed by the replacement itself (Chains of Mephistopheles) and resets it on the next
  -- independent draw.
  -- (a) 1 card in hand outside draw step + draw 1 -> discard it, then DRAW (do not re-apply Chains & mill).
  let gCh0 := clearLibClu (withBlueMana (addToHand (addToHand (addPermanent cluMain testChainsClu ⟨1⟩ ⟨1⟩)
    shock ⟨0⟩) testDrawOneClu ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let gCh0 := addToLibraryTop (addToLibraryTop (addToLibraryTop gCh0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let cantrip := handCardNamed gCh0 ⟨0⟩ "Cantrip CLU Test"
  let gChPrompt := passBoth (mustApply (mustApply gCh0 ⟨0⟩ (.cast cantrip.id)) ⟨0⟩ .pay)
  let shCh := handCardNamed gChPrompt ⟨0⟩ "Shock"
  let gChDone := Idle.settle (mustApply gChPrompt ⟨0⟩ (.discard shCh.id)) 40
  let chainsSingleOk :=
    (gChDone.handObjects ⟨0⟩).size == 1 &&
    (gChDone.handObjects ⟨0⟩).any (·.printed.name == "Swamp") &&
    (gyObjsClu gChDone ⟨0⟩).any (·.printed.name == "Shock") &&
    !(gyObjsClu gChDone ⟨0⟩).any (·.printed.name == "Swamp") &&
    (gChDone.player ⟨0⟩).library.size == 2
  -- (b) 1 card in hand outside draw step + draw 2 -> Draw #1 discards Shock and draws Forest;
  --     Draw #2 starts with a fresh replacement history so Chains applies again -> discards Forest and draws Swamp!
  let gCh20 := clearLibClu (withBlueMana (addToHand (addToHand (addPermanent (cluMain.addMana ⟨0⟩ .colorless 2)
    testChainsClu ⟨1⟩ ⟨1⟩) shock ⟨0⟩) testDrawTwoClu ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let gCh20 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gCh20 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) forest ⟨0⟩
  let divCh := handCardNamed gCh20 ⟨0⟩ "Divination CLU Test"
  let gCh2P1 := passBoth (mustApply (mustApply gCh20 ⟨0⟩ (.cast divCh.id)) ⟨0⟩ .pay)
  let shCh2 := handCardNamed gCh2P1 ⟨0⟩ "Shock"
  let gCh2P2 := mustApply gCh2P1 ⟨0⟩ (.discard shCh2.id)
  let forCh2 := handCardNamed gCh2P2 ⟨0⟩ "Forest"
  let gCh2Done := Idle.settle (mustApply gCh2P2 ⟨0⟩ (.discard forCh2.id)) 40
  let chainsMultiOk :=
    (gCh2Done.handObjects ⟨0⟩).size == 1 &&
    (gCh2Done.handObjects ⟨0⟩).any (·.printed.name == "Swamp") &&
    (gyObjsClu gCh2Done ⟨0⟩).any (·.printed.name == "Shock") &&
    (gyObjsClu gCh2Done ⟨0⟩).any (·.printed.name == "Forest") &&
    (gCh2Done.player ⟨0⟩).library.size == 2
  -- (c) 0 cards in hand outside draw step + draw 1 -> cannot discard, so mills top card instead of drawing.
  let gChE0 := clearLibClu (withBlueMana (addToHand (addPermanent cluMain testChainsClu ⟨1⟩ ⟨1⟩)
    testDrawOneClu ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let gChE0 := addToLibraryTop (addToLibraryTop gChE0 plains ⟨0⟩) swamp ⟨0⟩
  let cantripE := handCardNamed gChE0 ⟨0⟩ "Cantrip CLU Test"
  let gChEDone := Idle.settle (mustApply (mustApply gChE0 ⟨0⟩ (.cast cantripE.id)) ⟨0⟩ .pay) 40
  let chainsEmptyOk :=
    (gChEDone.handObjects ⟨0⟩).isEmpty &&
    (gyObjsClu gChEDone ⟨0⟩).any (·.printed.name == "Swamp") &&
    (gChEDone.player ⟨0⟩).library.size == 1
  -- PR Review Round 3 #1: Pause enclosing interpreter until queued draw replacements finish!
  -- (a) With Underrealm Lich and an EMPTY hand, activating Erratic Visionary ("Draw a card,
  --     then discard a card") must run Lich's look-3-pick-1 BEFORE running the discard so
  --     the hand ends EMPTY!
  let gEv0 := clearLibClu (readyBfClu (withBlueMana (addPermanent (addPermanent
    (cluMain.addMana ⟨0⟩ .colorless 1) underrealmLich ⟨0⟩ ⟨0⟩) erraticVisionary ⟨0⟩ ⟨0⟩) ⟨0⟩ 1)) ⟨0⟩
  let gEv0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gEv0 plains ⟨0⟩)
    island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩
  let evObj := namedPermanent gEv0 "Erratic Visionary"
  let gEvPrompt := passBoth (mustApply (mustApply gEv0 ⟨0⟩ (.activate evObj.id 0)) ⟨0⟩ .pay)
  let evWaitingLich :=
    (gEvPrompt.handObjects ⟨0⟩).isEmpty &&
    match gEvPrompt.pending with | .resolutionChoice ⟨0⟩ (.chooseObjects _) => true | _ => false
  let evMtn := (gEvPrompt.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Mountain")).get!
  let gEvAfterLich := mustApply gEvPrompt ⟨0⟩ (.choosePermanents #[evMtn.id])
  let gEvDone :=
    match gEvAfterLich.pending with
    | .none => gEvAfterLich
    | _ =>
      let evMtnHand := handCardNamed gEvAfterLich ⟨0⟩ "Mountain"
      Idle.settle (mustApply gEvAfterLich ⟨0⟩ (.discard evMtnHand.id)) 40
  let erraticLichOk :=
    evWaitingLich &&
    (gEvDone.handObjects ⟨0⟩).isEmpty &&
    (gyObjsClu gEvDone ⟨0⟩).any (·.printed.name == "Mountain") &&
    (gyObjsClu gEvDone ⟨0⟩).any (·.printed.name == "Swamp") &&
    (gyObjsClu gEvDone ⟨0⟩).any (·.printed.name == "Island") &&
    (gEvDone.player ⟨0⟩).library.size == 1
  -- (b) Multi-draw before discard ("Draw two cards, then discard two cards") with Underrealm Lich
  --     and an empty hand: BOTH replaced draws complete before the discard resumes, ending with an empty hand!
  let gLoot0 := clearLibClu (withRedMana (addToHand (addPermanent cluMain underrealmLich ⟨0⟩ ⟨0⟩)
    testDrawTwoDiscardTwoClu ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let gLoot0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (addToLibraryTop (addToLibraryTop (addToLibraryTop gLoot0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩)
    mountain ⟨0⟩) forest ⟨0⟩) shock ⟨0⟩
  let lootSpell := handCardNamed gLoot0 ⟨0⟩ "Looting CLU Test"
  let gLootP1 := passBoth (mustApply (mustApply gLoot0 ⟨0⟩ (.cast lootSpell.id)) ⟨0⟩ .pay)
  let lShock := (gLootP1.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Shock")).get!
  let gLootP2 := mustApply gLootP1 ⟨0⟩ (.choosePermanents #[lShock.id])
  let lSwamp := (gLootP2.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Swamp")).get!
  let gLootAfterDraws := mustApply gLootP2 ⟨0⟩ (.choosePermanents #[lSwamp.id])
  let gLootDone := Idle.settle gLootAfterDraws 40
  let multiDrawDiscardLichOk :=
    (gLootAfterDraws.handObjects ⟨0⟩).size == 2 &&
    (gLootDone.handObjects ⟨0⟩).isEmpty &&
    (gLootDone.player ⟨0⟩).library.isEmpty
  -- PR Review Round 3 #4: Isolate draw replacement's lexical `stepEnv` across prompts & completion!
  -- Enclosing spell binds VarId ⟨0⟩ to exiled Grizzly Bears, draws a card (replaced by Chains of
  -- Mephistopheles, which binds VarId ⟨0⟩ to the discarded Hill Giant), then returns slot ⟨0⟩ to
  -- the battlefield -> Grizzly Bears returns (NOT Hill Giant)!
  let gIso0 := clearLibClu (withBlueMana (addToHand (addToHand (addPermanent (addPermanent cluMain
    testChainsClu ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩) testExileDrawReturnSlot0Clu ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let gIso0 := addToLibraryTop (addToLibraryTop gIso0 forest ⟨0⟩) swamp ⟨0⟩
  let isoBear := namedPermanent gIso0 "Grizzly Bears"
  let isoSpell := handCardNamed gIso0 ⟨0⟩ "Exile Draw Return CLU Test"
  let gIsoPrompt := passBoth (mustApply (mustApply (mustApply gIso0 ⟨0⟩ (.cast isoSpell.id)) ⟨0⟩
    (.target (.permanent isoBear.id))) ⟨0⟩ .pay)
  let isoGiant := handCardNamed gIsoPrompt ⟨0⟩ "Hill Giant"
  let gIsoDone := Idle.settle (mustApply gIsoPrompt ⟨0⟩ (.discard isoGiant.id)) 40
  let stepEnvIsoOk :=
    hasPermanentClu gIsoDone ⟨0⟩ "Grizzly Bears" &&
    !hasPermanentClu gIsoDone ⟨0⟩ "Hill Giant" &&
    (gyObjsClu gIsoDone ⟨0⟩).any (·.printed.name == "Hill Giant") &&
    (gIsoDone.handObjects ⟨0⟩).any (·.printed.name == "Swamp") &&
    (exileObjsClu gIsoDone).isEmpty
  multiDrawOk && emptyNoLossOk && tappedActOk && chainsSingleOk && chainsMultiOk && chainsEmptyOk &&
    erraticLichOk && multiDrawDiscardLichOk && stepEnvIsoOk

/-! ### 6. Rescuer Sphinx (Rulings 11709, 11742, 11844) -/

#guard
  -- 11742 & 11844: Bouncing Soul Watcher as Rescuer Sphinx enters grants Sphinx a +1/+1 counter
  -- AND Soul Watcher does NOT trigger for Rescuer Sphinx entering!
  let g0 := withBlueMana (addToHand (addPermanent (addPermanent (cluMain.addMana ⟨0⟩ .colorless 2)
    testEtbLifeWatcherClu ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) rescuerSphinx ⟨0⟩) ⟨0⟩ 2
  let watcher := namedPermanent g0 "Soul Watcher CLU Test"
  let isl := namedPermanent g0 "Island"
  let sphinx := handCardNamed g0 ⟨0⟩ "Rescuer Sphinx"
  let life0 := (g0.player ⟨0⟩).life
  let gRepl := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sphinx.id)) ⟨0⟩ .pay)
  -- Cannot bounce a land!
  let landRejected := isErrClu (gRepl.apply ⟨0⟩ (.choosePermanents #[isl.id]))
  -- Bounce Soul Watcher -> enters with +1/+1 counter and life unchanged!
  let gBounce := Idle.settle (mustApply gRepl ⟨0⟩ (.choosePermanents #[watcher.id])) 40
  let sphObj := namedPermanent gBounce "Rescuer Sphinx"
  let bounceOk :=
    !hasPermanentClu gBounce ⟨0⟩ "Soul Watcher CLU Test" &&
    (gBounce.handObjects ⟨0⟩).any (·.printed.name == "Soul Watcher CLU Test") &&
    sphObj.status.counterCount .plusOnePlusOne == 1 &&
    (gBounce.player ⟨0⟩).life == life0
  -- Declining bounce -> enters with 0 +1/+1 counters and Soul Watcher DOES trigger (+2 life)!
  let gDecl := Idle.settle (mustApply gRepl ⟨0⟩ .decline) 40
  let sphDecl := namedPermanent gDecl "Rescuer Sphinx"
  let declineOk :=
    hasPermanentClu gDecl ⟨0⟩ "Soul Watcher CLU Test" &&
    sphDecl.status.counterCount .plusOnePlusOne == 0 &&
    (gDecl.player ⟨0⟩).life == life0 + 2
  -- PR Review Round 4 (Decisions.lean `openedNestedPending` + Ruling 11742):
  -- When the permanent chosen to bounce has two non-commuting leave-the-battlefield replacement
  -- effects, choosing it opens a nested `Pending.chooseReplacement` that must stay pending while
  -- Rescuer Sphinx remains un-entered; once the nested choice resolves, the permanent's move runs
  -- BEFORE Rescuer Sphinx enters so Soul Watcher's ETB trigger still does NOT fire!
  let gN0 := withBlueMana (addToHand (addPermanent (addPermanent (cluMain.addMana ⟨0⟩ .colorless 2)
    testEtbLifeWatcherClu ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) rescuerSphinx ⟨0⟩) ⟨0⟩ 2
  let nWatcher := namedPermanent gN0 "Soul Watcher CLU Test"
  let nBear := namedPermanent gN0 "Grizzly Bears"
  let rLeaveA : ReplacementId :=
    { kind := .exileIfLeavesBattlefield, object := some nWatcher.id, grantor := some nWatcher.id }
  let rLeaveB : ReplacementId :=
    { kind := .exileIfLeavesBattlefield, object := some nWatcher.id, grantor := some nBear.id }
  let gN0 := gN0.createEffect (.replacement {
    id := rLeaveA
    source := some nWatcher.id
    controller := some ⟨0⟩
    affectedPlayer := ⟨0⟩
    kind := .exileIfLeavesBattlefield nWatcher.id
  } .indefinite)
  let gN0 := gN0.createEffect (.replacement {
    id := rLeaveB
    source := some nWatcher.id
    controller := some ⟨0⟩
    affectedPlayer := ⟨0⟩
    kind := .exileIfLeavesBattlefield nWatcher.id
  } .indefinite)
  let nSphinx := handCardNamed gN0 ⟨0⟩ "Rescuer Sphinx"
  let nLife0 := (gN0.player ⟨0⟩).life
  let gNOuter := passBoth (mustApply (mustApply gN0 ⟨0⟩ (.cast nSphinx.id)) ⟨0⟩ .pay)
  let gNNested := mustApply gNOuter ⟨0⟩ (.choosePermanents #[nWatcher.id])
  let nestedPausedOk :=
    (match gNNested.pending with
     | .chooseReplacement ⟨0⟩ cs => cs.contains rLeaveA && cs.contains rLeaveB
     | _ => false) &&
    !hasPermanentClu gNNested ⟨0⟩ "Rescuer Sphinx" &&
    hasPermanentClu gNNested ⟨0⟩ "Soul Watcher CLU Test" &&
    (gNNested.player ⟨0⟩).life == nLife0
  let gNDone := Idle.settle (mustApply gNNested ⟨0⟩ (.chooseReplacement rLeaveA)) 40
  let nSphObj := namedPermanent gNDone "Rescuer Sphinx"
  let nestedResolvedOk :=
    hasPermanentClu gNDone ⟨0⟩ "Rescuer Sphinx" &&
    nSphObj.status.counterCount .plusOnePlusOne == 1 &&
    !hasPermanentClu gNDone ⟨0⟩ "Soul Watcher CLU Test" &&
    (exileObjsClu gNDone).any (·.printed.name == "Soul Watcher CLU Test") &&
    (gNDone.player ⟨0⟩).life == nLife0 -- Soul Watcher left BEFORE Sphinx entered!
  landRejected && bounceOk && declineOk && nestedPausedOk && nestedResolvedOk

/-! ### 7. Master Biomancer (Ruling 11825) -/

#guard
  -- Master Biomancer (2/4) gives entering Grizzly Bears 2 +1/+1 counters AND Mutant subtype.
  -- Pumping Biomancer with Giant Growth (+3/+3 -> power 5) gives entering creature 5 counters.
  -- Mutant subtype persists even after Master Biomancer leaves the battlefield!
  let g0 := withGreenMana (withRedMana (addToHand (addToHand (addToHand (addPermanent
    (cluMain.addMana ⟨0⟩ .colorless 2) masterBiomancer ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩) giantGrowth ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let bio := namedPermanent g0 "Master Biomancer"
  let gg := handCardNamed g0 ⟨0⟩ "Giant Growth"
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let gPump := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gg.id)) ⟨0⟩ (.target (.permanent bio.id))) ⟨0⟩ .pay) 40
  let gBear := Idle.settle (mustApply (mustApply gPump ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 40
  let bearObj := namedPermanent gBear "Grizzly Bears"
  let enterOk :=
    bearObj.status.counterCount .plusOnePlusOne == 5 &&
    gBear.power bearObj == 7 &&
    (gBear.subtypes bearObj).contains .mutant &&
    (gBear.subtypes bearObj).contains .bear
  -- Kill Biomancer (add Murder to hand and destroy it) -> Bears STILL has Mutant subtype!
  let gKill0 := withBlackMana (addToHand (gBear.addMana ⟨0⟩ .colorless 1) murder ⟨0⟩) ⟨0⟩ 2
  let mur := handCardNamed gKill0 ⟨0⟩ "Murder"
  let gKill := Idle.settle (mustApply (mustApply (mustApply gKill0 ⟨0⟩ (.cast mur.id)) ⟨0⟩ (.target (.permanent bio.id))) ⟨0⟩ .pay) 40
  let persistsOk :=
    !hasPermanentClu gKill ⟨0⟩ "Master Biomancer" &&
    (gKill.subtypes (gKill.object! bearObj.id)).contains .mutant
  -- PR Review #3: Master Biomancer's `entersSubtypes` (Mutant) must apply to both ordinary
  -- tokens and copy tokens — in both the `GameEvent.created` snapshot and persistent effects!
  let gTok0 := withWhiteMana (withBlueMana (withBlackMana (addToHand (addToHand (addToHand
    (addPermanent (addPermanent (cluMain.addMana ⟨0⟩ .colorless 2) masterBiomancer ⟨0⟩ ⟨0⟩)
      grizzlyBears ⟨0⟩ ⟨0⟩) testCreateSoldierClu ⟨0⟩) testCreateCopyClu ⟨0⟩) murder ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 1) ⟨0⟩ 1
  let tokBio := namedPermanent gTok0 "Master Biomancer"
  let origBear := namedPermanent gTok0 "Grizzly Bears"
  let raiseSol := handCardNamed gTok0 ⟨0⟩ "Raise Soldier CLU Test"
  let evBeforeSol := gTok0.events.size
  let gTok1 := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast raiseSol.id)) ⟨0⟩ .pay) 40
  let solTok := namedPermanent gTok1 "Soldier"
  let solSnapMutant := (gTok1.events.extract evBeforeSol gTok1.events.size).any fun e =>
    match e.change with
    | .rules (.zone (.created eo _)) => eo.id == some solTok.id && eo.subtypes.contains .mutant
    | _ => false
  let ordTokOk :=
    solTok.status.counterCount .plusOnePlusOne == 2 &&
    (gTok1.subtypes solTok).contains .mutant &&
    (gTok1.subtypes solTok).contains .soldier &&
    solSnapMutant
  -- Now create a copy token of Grizzly Bears while Master Biomancer is on the battlefield:
  let cack := handCardNamed gTok1 ⟨0⟩ "Cackling Copy CLU Test"
  let evBeforeCopy := gTok1.events.size
  let gTok2 := Idle.settle (mustApply (mustApply (mustApply gTok1 ⟨0⟩ (.cast cack.id)) ⟨0⟩
    (.target (.permanent origBear.id))) ⟨0⟩ .pay) 40
  let bearCopyTok? := (gTok2.permanentsOf ⟨0⟩).find? fun o =>
    o.printed.isToken && gTok2.name o == "Grizzly Bears"
  let copyTokOk :=
    match bearCopyTok? with
    | none => false
    | some cTok =>
      let copySnapMutant := (gTok2.events.extract evBeforeCopy gTok2.events.size).any fun e =>
        match e.change with
        | .rules (.zone (.created eo _)) => eo.id == some cTok.id && eo.subtypes.contains .mutant
        | _ => false
      -- Kill Master Biomancer -> both tokens STILL retain Mutant subtype!
      let murT := handCardNamed gTok2 ⟨0⟩ "Murder"
      let gTokKill := Idle.settle (mustApply (mustApply (mustApply gTok2 ⟨0⟩ (.cast murT.id)) ⟨0⟩
        (.target (.permanent tokBio.id))) ⟨0⟩ .pay) 40
      cTok.status.counterCount .plusOnePlusOne == 2 &&
      (gTok2.subtypes cTok).contains .mutant &&
      (gTok2.subtypes cTok).contains .bear &&
      copySnapMutant &&
      !hasPermanentClu gTokKill ⟨0⟩ "Master Biomancer" &&
      (gTokKill.subtypes (gTokKill.object! solTok.id)).contains .mutant &&
      (gTokKill.subtypes (gTokKill.object! cTok.id)).contains .mutant
  -- PR Review Round 3 #3 (CR 614.12): Subtypes added by Master Biomancer must be visible to
  -- subsequent entry replacements on the same ETB loop! With Master Biomancer (power 2) and
  -- Metallic Mimic set to Mutant, Grizzly Bears enters with 3 +1/+1 counters (2 + 1) and Bear + Mutant!
  let gMim0 := withGreenMana (addToHand (addToHand (addPermanent
    (cluMain.addMana ⟨0⟩ .colorless 3) masterBiomancer ⟨0⟩ ⟨0⟩)
    metallicMimic ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 1
  let mimCard := handCardNamed gMim0 ⟨0⟩ "Metallic Mimic"
  let gMimPrompt := passBoth (mustApply (mustApply gMim0 ⟨0⟩ (.cast mimCard.id)) ⟨0⟩ .pay)
  let gMimSet := Idle.settle (mustApply gMimPrompt ⟨0⟩ (.chooseName "Mutant")) 40
  let bearCardM := handCardNamed gMimSet ⟨0⟩ "Grizzly Bears"
  let gMimBear := passBoth (mustApply (mustApply gMimSet ⟨0⟩ (.cast bearCardM.id)) ⟨0⟩ .pay)
  let bearM := namedPermanent gMimBear "Grizzly Bears"
  let mimicChainsOk :=
    gMimBear.pending == .none &&
    bearM.status.counterCount .plusOnePlusOne == 3 &&
    (gMimBear.subtypes bearM).contains .mutant &&
    (gMimBear.subtypes bearM).contains .bear
  -- PR Review Round 5 #1 & #2 (CR 616.1): Master Biomancer's counters and Mutant subtype are ONE
  -- replacement effect, and already-applied ETB modifications survive an intervening Rescuer Sphinx
  -- bounce that removes Biomancer from the battlefield!
  let gBs0 := withBlueMana (addToHand (addPermanent (addPermanent (cluMain.addMana ⟨0⟩ .colorless 2)
    masterBiomancer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) rescuerSphinx ⟨0⟩) ⟨0⟩ 2
  let bsBio := namedPermanent gBs0 "Master Biomancer"
  let bsBear := namedPermanent gBs0 "Grizzly Bears"
  let bsSph := handCardNamed gBs0 ⟨0⟩ "Rescuer Sphinx"
  let gBsPrompt := passBoth (mustApply (mustApply gBs0 ⟨0⟩ (.cast bsSph.id)) ⟨0⟩ .pay)
  let (singleBioChoiceOk, bioRid?) : Bool × Option ReplacementId :=
    match gBsPrompt.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      let bioCs := cs.filter fun c => c.grantor == some bsBio.id || c.object == some bsBio.id
      let oneBio :=
        bioCs.size == 1 &&
        bioCs.all (fun c => c.kind == .entersWithAddedSubtypes && c.grantor == some bsBio.id)
      let hasBounceBio := cs.any (fun c => c.kind == .asEntersBounceForCounters bsBio.id)
      let hasDecline := cs.any (fun c => c.kind == .declineAsEntersBounceForCounters)
      (oneBio && hasBounceBio && hasDecline, bioCs[0]?)
    | _ => (false, none)
  -- Order 1: Apply Biomancer FIRST, then bounce Biomancer for Rescuer Sphinx -> Mutant with 3 +1/+1 counters!
  let (bioFirstThenBounceBioOk, bioFirstThenBounceBearOk) :=
    match bioRid? with
    | none => (false, false)
    | some bioRid =>
      let gAfterBio := mustApply gBsPrompt ⟨0⟩ (.chooseReplacement bioRid)
      -- After selecting Biomancer's single choice, Biomancer is no longer offered; only bounce/decline remain!
      let promptAfterBioOk :=
        match gAfterBio.pending with
        | .chooseReplacement ⟨0⟩ cs =>
          !cs.any (fun (c : ReplacementId) => c.grantor == some bsBio.id || c.object == some bsBio.id) &&
          cs.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.asEntersBounceForCounters bsBio.id) &&
          cs.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.declineAsEntersBounceForCounters)
        | _ => false
      let gBounceBio := Idle.settle (mustApply gAfterBio ⟨0⟩ (.choosePermanents #[bsBio.id])) 40
      let sphAfterBio := namedPermanent gBounceBio "Rescuer Sphinx"
      let order1Ok :=
        promptAfterBioOk &&
        !hasPermanentClu gBounceBio ⟨0⟩ "Master Biomancer" &&
        (gBounceBio.handObjects ⟨0⟩).any (·.printed.name == "Master Biomancer") &&
        sphAfterBio.status.counterCount .plusOnePlusOne == 3 &&
        (gBounceBio.subtypes sphAfterBio).contains .mutant &&
        (gBounceBio.subtypes sphAfterBio).contains .sphinx
      -- Also verify bouncing Grizzly Bears instead of Biomancer does NOT double-apply Biomancer (3, not 5)!
      let gBounceBear := Idle.settle (mustApply gAfterBio ⟨0⟩ (.choosePermanents #[bsBear.id])) 40
      let sphAfterBear := namedPermanent gBounceBear "Rescuer Sphinx"
      let noDoubleApplyOk :=
        hasPermanentClu gBounceBear ⟨0⟩ "Master Biomancer" &&
        !hasPermanentClu gBounceBear ⟨0⟩ "Grizzly Bears" &&
        sphAfterBear.status.counterCount .plusOnePlusOne == 3 &&
        (gBounceBear.subtypes sphAfterBear).contains .mutant
      (order1Ok, noDoubleApplyOk)
  -- Order 2: Bounce Biomancer FIRST -> Biomancer leaves before applying, so Sphinx is non-Mutant with 1 counter!
  let gBounceFirst := Idle.settle (mustApply gBsPrompt ⟨0⟩ (.choosePermanents #[bsBio.id])) 40
  let sphBounceFirst := namedPermanent gBounceFirst "Rescuer Sphinx"
  let bounceFirstOk :=
    !hasPermanentClu gBounceFirst ⟨0⟩ "Master Biomancer" &&
    (gBounceFirst.handObjects ⟨0⟩).any (·.printed.name == "Master Biomancer") &&
    sphBounceFirst.status.counterCount .plusOnePlusOne == 1 &&
    !(gBounceFirst.subtypes sphBounceFirst).contains .mutant &&
    (gBounceFirst.subtypes sphBounceFirst).contains .sphinx
  -- Combined check: Master Biomancer + Metallic Mimic (Mutant) + Rescuer Sphinx:
  -- Selecting Biomancer's single choice applies BOTH counters & Mutant before re-collecting candidates,
  -- so the very next prompt immediately offers Metallic Mimic alongside Sphinx's bounce; bouncing Biomancer
  -- next still yields a Mutant Sphinx with 4 +1/+1 counters (2 Biomancer + 1 Sphinx + 1 Mimic)!
  let gBms0 := withBlueMana (addToHand (addToHand (addPermanent
    (cluMain.addMana ⟨0⟩ .colorless 4) masterBiomancer ⟨0⟩ ⟨0⟩)
    metallicMimic ⟨0⟩) rescuerSphinx ⟨0⟩) ⟨0⟩ 2
  let bmsMimCard := handCardNamed gBms0 ⟨0⟩ "Metallic Mimic"
  let gBmsMimSet := Idle.settle (mustApply (passBoth (mustApply (mustApply gBms0 ⟨0⟩
    (.cast bmsMimCard.id)) ⟨0⟩ .pay)) ⟨0⟩ (.chooseName "Mutant")) 40
  let bmsBio := namedPermanent gBmsMimSet "Master Biomancer"
  let bmsMim := namedPermanent gBmsMimSet "Metallic Mimic"
  let bmsSph := handCardNamed gBmsMimSet ⟨0⟩ "Rescuer Sphinx"
  let gBmsP1 := passBoth (mustApply (mustApply gBmsMimSet ⟨0⟩ (.cast bmsSph.id)) ⟨0⟩ .pay)
  let bmsAtomicOk :=
    match gBmsP1.pending with
    | .chooseReplacement ⟨0⟩ cs1 =>
      let bioCs := cs1.filter fun (c : ReplacementId) => c.grantor == some bmsBio.id || c.object == some bmsBio.id
      let mimicAbsentInitially := !cs1.any (fun (c : ReplacementId) => c.object == some bmsMim.id)
      match bioCs[0]? with
      | some bioRid1 =>
        let gBmsP2 := mustApply gBmsP1 ⟨0⟩ (.chooseReplacement bioRid1)
        let mimicVisibleNext :=
          match gBmsP2.pending with
          | .chooseReplacement ⟨0⟩ cs2 =>
            cs2.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.othersEnterWithPlusOneEqualToughness && c.object == some bmsMim.id) &&
            cs2.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.asEntersBounceForCounters bmsBio.id)
          | _ => false
        let gBmsDone := Idle.settle (mustApply gBmsP2 ⟨0⟩ (.choosePermanents #[bmsBio.id])) 40
        let sphBms := namedPermanent gBmsDone "Rescuer Sphinx"
        bioCs.size == 1 && mimicAbsentInitially && mimicVisibleNext &&
          !hasPermanentClu gBmsDone ⟨0⟩ "Master Biomancer" &&
          sphBms.status.counterCount .plusOnePlusOne == 4 &&
          (gBmsDone.subtypes sphBms).contains .mutant
      | none => false
    | _ => false
  enterOk && persistsOk && ordTokOk && copyTokOk && mimicChainsOk &&
    singleBioChoiceOk && bioFirstThenBounceBioOk && bioFirstThenBounceBearOk &&
    bounceFirstOk && bmsAtomicOk

/-! ### 8. Scuttling Sentinel (Rulings 11810, 11811, 11812) -/

#guard
  -- Target green Bear gets +1/+1 counter, becomes ONLY blue (no longer green!), gains Crab while
  -- retaining Bear, and gains hexproof until end of turn!
  let g0 := withBlueMana (addToHand (addPermanent (cluMain.addMana ⟨0⟩ .colorless 1)
    grizzlyBears ⟨0⟩ ⟨0⟩) scuttlingSentinel ⟨0⟩) ⟨0⟩ 2
  let bear := namedPermanent g0 "Grizzly Bears"
  let sent := handCardNamed g0 ⟨0⟩ "Scuttling Sentinel"
  let gTrig := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sent.id)) ⟨0⟩ .pay)
  let gDone := Idle.settle (mustApply gTrig ⟨0⟩ (.target (.permanent bear.id))) 40
  let b := gDone.object! bear.id
  let cols := gDone.colors b
  let subs := gDone.subtypes b
  b.status.counterCount .plusOnePlusOne == 1 &&
    cols.contains .blue && !cols.contains .green &&
    subs.any (·.englishName == "Crab") && subs.contains .bear &&
    gDone.hasHexproof b

/-! ### 9. Portal Manipulator (Rulings 11776, 11785, 11786, 11850) -/

#guard
  -- 3-player game: Player 1 attacks Player 0 with Attack Watcher (gains 2 life on attack).
  -- Player 0 flashes in Portal Manipulator during declare attackers step, targeting Player 2 and
  -- Attack Watcher -> Watcher is now attacking Player 2 WITHOUT re-triggering its attack ability!
  let g0 := readyBfClu (addPermanent (addToHand (withWhiteMana (withBlueMana (cluThreePlayerMain.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1) ⟨0⟩ 1)
    portalManipulator ⟨0⟩) testAttackWatcherClu ⟨1⟩ ⟨1⟩)
  -- Advance to Player 1's declare attackers step
  let gP1 := skipTo (Idle.settle (skipTo g0 .end 60) 60) .precombatMain 60
  let gP1Atk := skipToPending (readyBfClu gP1) .declareAttackers 60
  let watcher := namedPermanent gP1Atk "Attack Watcher CLU Test"
  let lifeP1Before := (gP1Atk.player ⟨1⟩).life
  let gDeclared := mustApply gP1Atk ⟨1⟩ (.declareAttackers #[watcher.id] (defender := some ⟨0⟩))
  -- Resolve Attack Watcher's initial attack trigger (+2 life for P1)
  let gStackEmpty := mustApply (mustApply (mustApply gDeclared ⟨1⟩ .pass) ⟨2⟩ .pass) ⟨0⟩ .pass
  -- Now still in declareAttackers, P1 has priority; P1 passes, P2 passes, P0 flashes in Portal Manipulator!
  let gP0Prio := withWhiteMana (withBlueMana ((mustApply (mustApply gStackEmpty ⟨1⟩ .pass) ⟨2⟩ .pass).addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1) ⟨0⟩ 1
  let pm := handCardNamed gP0Prio ⟨0⟩ "Portal Manipulator"
  let gCast := mustApply (mustApply gP0Prio ⟨0⟩ (.cast pm.id)) ⟨0⟩ .pay
  let gEnter := mustApply (mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  -- Portal Manipulator's ETB triggers during declare attackers step -> target Player 2 & Attack Watcher!
  let gTgt := mustApply (mustApply gEnter ⟨0⟩ (.target (.player ⟨2⟩))) ⟨0⟩ (.targets #[.permanent watcher.id])
  let gRedir := mustApply (mustApply (mustApply gTgt ⟨1⟩ .pass) ⟨2⟩ .pass) ⟨0⟩ .pass
  let watcherAfter := gRedir.object! watcher.id
  let redirectOk :=
    gRedir.step == .declareAttackers &&
    watcherAfter.status.attackingTarget == some (.player ⟨2⟩) &&
    (gRedir.player ⟨1⟩).life == lifeP1Before + 2 -- triggered ONCE, NOT twice!
  -- 11850: Casting Portal Manipulator in main phase does NOT trigger its ability!
  let gMain0 := withWhiteMana (withBlueMana (addToHand (cluThreePlayerMain.addMana ⟨0⟩ .colorless 2) portalManipulator ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let pmM := handCardNamed gMain0 ⟨0⟩ "Portal Manipulator"
  let gMainDone := Idle.settle (mustApply (mustApply gMain0 ⟨0⟩ (.cast pmM.id)) ⟨0⟩ .pay) 60
  let mainNoTrigOk := hasPermanentClu gMainDone ⟨0⟩ "Portal Manipulator" && gMainDone.pending == .none
  redirectOk && mainNoTrigOk

/-! ### 10. Rakdos, the Showstopper (Rulings 11679, 11783) -/

#guard
  -- ETB skips Demons, Devils, and Imps (including opponent's Carnage Interpreter, a Devil!),
  -- flips a coin for each other creature, and destroys all tails simultaneously.
  let g0 := withBlackMana (withRedMana (addToHand (addPermanent (addPermanent (addPermanent
    (cluMain.addMana ⟨0⟩ .colorless 4) carnageInterpreter ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
    centaurCourser ⟨1⟩ ⟨1⟩) rakdosTheShowstopper ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let rak := handCardNamed g0 ⟨0⟩ "Rakdos, the Showstopper"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rak.id)) ⟨0⟩ .pay) 60
  -- Rakdos (Demon) and Carnage Interpreter (Devil) ALWAYS survive; two non-D/D/I creatures had coins flipped!
  let flips := gDone.events.filter fun e =>
    match e.change with | .rules (.player (.coinFlipped ⟨0⟩ _ _)) => true | _ => false
  let baseOk :=
    hasPermanentClu gDone ⟨0⟩ "Rakdos, the Showstopper" &&
    hasPermanentClu gDone ⟨1⟩ "Carnage Interpreter" &&
    flips.size == 2
  -- PR Review #4 (CR 705.2): Heads on Rakdos's heads/tails flip has no winner (`won? = none`),
  -- so a forced heads does NOT trigger `winCoinFlip` payoffs (Chance Encounter / Setzer), yet
  -- still counts as having flipped a coin this turn for first-flip rules (Edgar, King of Figaro).
  let gF0 := withBlackMana (withRedMana (addToHand (addToHand (addPermanent (addPermanent
    (cluMain.addMana ⟨0⟩ .colorless 4) testWinFlipWatcherClu ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
    rakdosTheShowstopper ⟨0⟩) testSimpleFlipSpellClu ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 1
  let rakF := handCardNamed gF0 ⟨0⟩ "Rakdos, the Showstopper"
  -- Pass priority twice (without auto-resolving random) so Rakdos enters and its ETB pauses at chooseIndex 2
  let gF1 := passBothRawClu (passBoth (mustApply (mustApply gF0 ⟨0⟩ (.cast rakF.id)) ⟨0⟩ .pay))
  let waitingRandom := match gF1.pending with | .resolveRandom (.chooseIndex 2) => true | _ => false
  -- Force heads (index 0)
  let gFHeads := Idle.settle (mustApply gF1 ⟨0⟩ (.supplyIndex 0)) 60
  let headsNoWinEv := gFHeads.events.any fun e =>
    match e.change with
    | .rules (.player (.coinFlipped ⟨0⟩ true none)) => true
    | _ => false
  let noWinTriggerOk :=
    waitingRandom && headsNoWinEv &&
    hasPermanentClu gFHeads ⟨1⟩ "Grizzly Bears" && -- heads -> survives
    countPermanentsClu gFHeads ⟨0⟩ "Treasure" == 0 -- winCoinFlip did NOT trigger!
  -- Now put Edgar, King of Figaro on battlefield on the SAME turn and cast a win-flip spell:
  -- because Rakdos already recorded a coin flip this turn, Edgar must NOT force heads (prompts random)!
  let gEdgar0 := addPermanent gFHeads edgarKingOfFigaro ⟨0⟩ ⟨0⟩
  let flipSpell := handCardNamed gEdgar0 ⟨0⟩ "Coin Flip CLU Test"
  let gEdgar1 := passBothRawClu (mustApply (mustApply gEdgar0 ⟨0⟩ (.cast flipSpell.id)) ⟨0⟩ .pay)
  let countsAsFirstFlipOk := match gEdgar1.pending with | .resolveRandom (.chooseIndex 2) => true | _ => false
  baseOk && noWinTriggerOk && countsAsFirstFlipOk

/-! ### 11. Discovery // Dispersal & Split Cards (Rulings 11673, 11683, 11692, 11726) -/

#guard
  -- 11673: Combined mana value off the stack is 2 + 5 = 7.
  let mvOk := discoveryDispersal.manaValue == 7 && deposeDeploy.manaValue == 6
  -- Casting Discovery (left half): surveils 2, then draws a card.
  let gD0 := clearLibClu (withBlueMana (addToHand (cluMain.addMana ⟨0⟩ .colorless 1) discoveryDispersal ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let gD0 := addToLibraryTop (addToLibraryTop (addToLibraryTop gD0 plains ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let disc := handCardNamed gD0 ⟨0⟩ "Discovery"
  let gD1 := passBoth (mustApply (mustApply gD0 ⟨0⟩ (.cast disc.id)) ⟨0⟩ .pay)
  let topForest := (gD1.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Forest")).get!
  let topMtn := (gD1.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Mountain")).get!
  let gDDone := Idle.settle (mustApply gD1 ⟨0⟩ (.surveil #[topMtn.id] #[topForest.id])) 40
  let discoveryOk :=
    (gyObjsClu gDDone ⟨0⟩).any (·.printed.name == "Forest") &&
    (gDDone.handObjects ⟨0⟩).any (·.printed.name == "Mountain")
  -- 11683 & 11726: Casting Dispersal (right half) in 3-player game:
  -- Player 1 controls Bears (MV 2) & Craw Wurm (MV 6) + Shock in hand -> must bounce Craw Wurm (highest MV), then discard.
  -- Player 2 controls ONLY a Forest + Plains in hand -> returns nothing, STILL discards Plains!
  let gR0 := withBlueMana (withBlackMana (addToHand (addPermanent (addPermanent (addPermanent
    (addToHand (addToHand (cluThreePlayerMain.addMana ⟨0⟩ .colorless 3) shock ⟨1⟩) plains ⟨2⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩) forest ⟨2⟩ ⟨2⟩) discoveryDispersal ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let disp := handCardNamed gR0 ⟨0⟩ "Discovery"
  let gR1 := mustApply (mustApply gR0 ⟨0⟩ (.castSplitRight disp.id)) ⟨0⟩ .pay
  let gR2 := mustApply (mustApply (mustApply gR1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  -- Craw Wurm is unique highest MV for P1 (auto-picked) & P2 has only land (skipped) -> both bounced simultaneously;
  -- now P1 discards a card from hand (Shock or Craw Wurm), then P2 discards Plains (only card or chosen)!
  let p1Shock := handCardNamed gR2 ⟨1⟩ "Shock"
  let gR3 := mustApply gR2 ⟨1⟩ (.choosePermanents #[p1Shock.id])
  let gRDone := Idle.settle (match gR3.pending with
    | .none => gR3
    | _ =>
      let p2Pl := handCardNamed gR3 ⟨2⟩ "Plains"
      mustApply gR3 ⟨2⟩ (.choosePermanents #[p2Pl.id])) 60
  let dispersalOk :=
    !hasPermanentClu gRDone ⟨1⟩ "Craw Wurm" &&
    hasPermanentClu gRDone ⟨1⟩ "Grizzly Bears" &&
    hasPermanentClu gRDone ⟨2⟩ "Forest" &&
    (gRDone.handObjects ⟨1⟩).any (·.printed.name == "Craw Wurm") &&
    (gyObjsClu gRDone ⟨1⟩).any (·.printed.name == "Shock") &&
    (gyObjsClu gRDone ⟨2⟩).any (·.printed.name == "Plains")
  mvOk && discoveryOk && dispersalOk

/-! ### 12. Duskmantle Seer (Rulings 11798, 11804) -/

#guard
  -- 11798: Upkeep trigger reveals top card, loses life = MV, puts into hand WITHOUT drawing!
  let gEndOpp := skipTo (emptyHand (emptyHand (skipTo nissaStarts .precombatMain 40) ⟨0⟩) ⟨1⟩) .end 40
  let gU0 := clearLibClu (clearLibClu (addPermanent (addPermanent gEndOpp duskmantleSeer ⟨0⟩ ⟨0⟩)
    testDrawWatcherClu ⟨0⟩ ⟨0⟩) ⟨0⟩) ⟨1⟩
  let gU0 := addToLibraryTop (addToLibraryTop gU0 crawWurm ⟨0⟩) hillGiant ⟨1⟩
  let l0 := (gU0.player ⟨0⟩).life
  let l1 := (gU0.player ⟨1⟩).life
  let evBeforeU := gU0.events.size
  let gUDone := Idle.settle (skipTo gU0 .upkeep 20) 40
  let nonDrawOk :=
    (gUDone.player ⟨0⟩).life == l0 - 6 && -- NO +3 from Draw Watcher!
    (gUDone.player ⟨1⟩).life == l1 - 4 &&
    (gUDone.handObjects ⟨0⟩).any (·.printed.name == "Craw Wurm") &&
    (gUDone.handObjects ⟨1⟩).any (·.printed.name == "Hill Giant")
  -- PR Review #5 (Ruling 11804): Verify event order (all reveals < all life losses < all
  -- moves to hand) and that both players' life losses share a single simultaneous batch ID!
  let uEvs := gUDone.events.extract evBeforeU gUDone.events.size
  let indexedUEvs := uEvs.zipIdx.map fun (e, i) => (i, e)
  let revIdxs := indexedUEvs.filterMap fun (i, e) =>
    match e.change with | .rules (.player (.revealed _ _)) => some i | _ => none
  let lossEvs := indexedUEvs.filterMap fun (i, e) =>
    match e.change with | .rules (.life (.lost _ _ false false)) => some (i, e.batch) | _ => none
  let handMoveIdxs := indexedUEvs.filterMap fun (i, e) =>
    match e.change with
    | .rules (.zone (.moved _ _ (.library _) (.hand _) .put _ _ _)) => some i
    | _ => none
  let orderAndBatchOk :=
    revIdxs.size == 2 && lossEvs.size == 2 && handMoveIdxs.size == 2 &&
    (revIdxs.all fun ri => lossEvs.all fun (li, _) => ri < li) &&
    (lossEvs.all fun (li, _) => handMoveIdxs.all fun mi => li < mi) &&
    (match lossEvs[0]?, lossEvs[1]? with
     | some (_, some b0), some (_, some b1) => b0 == b1
     | _, _ => false)
  -- 11804: Simultaneous lethal life loss ends the game in a draw (`result == some .draw`)!
  let gDraw0 := { gU0 with players := gU0.players.map fun pl => { pl with life := 4 } }
  let gDrawDone := Idle.settle (skipTo gDraw0 .upkeep 20) 40
  let drawGameOk := gDrawDone.over && gDrawDone.result == some .draw
  nonDrawOk && orderAndBatchOk && drawGameOk

/-! ### 13. Emissary Green (Rulings 11769, 2104) -/

#guard
  -- Attack trigger: P0 votes profit (0), P1 votes security (1) -> 2 Treasure tokens AND +1/+1 counter on each creature!
  let g0 := readyBfClu (addPermanent (addPermanent cluMain emissaryGreen ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let eg := namedPermanent g0 "Emissary Green"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gTrig := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[eg.id]))
  let gV1 := mustApply gTrig ⟨0⟩ (.chooseMode 0) -- profit
  let gDone := Idle.settle (mustApply gV1 ⟨1⟩ (.chooseMode 1)) 40 -- security
  countPermanentsClu gDone ⟨0⟩ "Treasure" == 2 &&
    (gDone.object! eg.id).status.counterCount .plusOnePlusOne == 1 &&
    (gDone.object! bear.id).status.counterCount .plusOnePlusOne == 1

/-! ### 14. Firespout (Rulings 11820, 11821) -/

#guard
  let mkFsGame (gMana : Game) : Game :=
    addPermanent (addPermanent (addToHand gMana firespout ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) testFlier22Clu ⟨1⟩ ⟨1⟩
  -- {2}{R}: damages ONLY non-flier (Grizzly Bears dies, Wind Drake lives)
  let gR0 := mkFsGame (withRedMana (cluMain.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1)
  let fsR := handCardNamed gR0 ⟨0⟩ "Firespout"
  let gRDone := Idle.settle (mustApply (mustApply gR0 ⟨0⟩ (.cast fsR.id)) ⟨0⟩ .pay) 40
  let redOnlyOk := !hasPermanentClu gRDone ⟨1⟩ "Grizzly Bears" && hasPermanentClu gRDone ⟨1⟩ "Wind Drake CLU Test"
  -- {2}{G}: damages ONLY flier (Wind Drake dies, Grizzly Bears lives)
  let gG0 := mkFsGame (withGreenMana (cluMain.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1)
  let fsG := handCardNamed gG0 ⟨0⟩ "Firespout"
  let gGDone := Idle.settle (mustApply (mustApply gG0 ⟨0⟩ (.cast fsG.id)) ⟨0⟩ .pay) 40
  let greenOnlyOk := hasPermanentClu gGDone ⟨1⟩ "Grizzly Bears" && !hasPermanentClu gGDone ⟨1⟩ "Wind Drake CLU Test"
  -- {1}{R}{G}: damages BOTH simultaneously in a SINGLE damage batch!
  -- PR Review #7: With lifelink granted to instant/sorcery spells (Soulfire Grand Master) and
  -- a life-gain trigger watcher, casting Firespout with {R} and {G} runs ONE damage batch
  -- (shared `batchId`) and produces ONE lifelink life-gain event of 6 (only 1 trigger, not 2!).
  let gRG0 := addPermanent (addPermanent (mkFsGame (withRedMana (withGreenMana
    (cluMain.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1) ⟨0⟩ 1)) testSoulfireClu ⟨0⟩ ⟨0⟩) testLifeGainWatcherClu ⟨0⟩ ⟨0⟩
  let fsRG := handCardNamed gRG0 ⟨0⟩ "Firespout"
  let lifeBeforeRG := (gRG0.player ⟨0⟩).life
  let evBeforeRG := gRG0.events.size
  let gRGDone := Idle.settle (mustApply (mustApply gRG0 ⟨0⟩ (.cast fsRG.id)) ⟨0⟩ .pay) 40
  let rgEvs := gRGDone.events.extract evBeforeRG gRGDone.events.size
  let dmgEvs := rgEvs.filter fun e =>
    match e.change with | .rules (.damage (.dealt _)) => true | _ => false
  let dmgBatches : Array (Option BatchId) := dmgEvs.foldl (fun acc e =>
    if acc.contains e.batch then acc else acc.push e.batch) #[]
  let totalDmgDealt : Nat := dmgEvs.foldl (fun acc e =>
    match e.change with
    | .rules (.damage (.dealt pkts)) => acc + pkts.foldl (fun s p => s + p.amount) 0
    | _ => acc) 0
  let lifeGainEvs := rgEvs.filter fun e =>
    match e.change with | .rules (.life (.gained ⟨0⟩ _)) => true | _ => false
  let bothOk :=
    !hasPermanentClu gRGDone ⟨1⟩ "Grizzly Bears" &&
    !hasPermanentClu gRGDone ⟨1⟩ "Wind Drake CLU Test" &&
    totalDmgDealt == 6 &&
    dmgBatches.size == 1 && (dmgBatches[0]?.join).isSome &&
    lifeGainEvs.size == 1 &&
    (gRGDone.player ⟨0⟩).life == lifeBeforeRG + 6 &&
    countPermanentsClu gRGDone ⟨0⟩ "Cat" == 1
  redOnlyOk && greenOnlyOk && bothOk

/-! ### 15. Headliner Scarlett (Rulings 11706, 11780) -/

#guard
  -- 11706 & 11780: Upkeep exiles top card face down; playable & visible that turn even if Scarlett leaves,
  -- and unplayable & unviewable once the turn ends!
  let gEndOpp := skipTo (emptyHand (emptyHand (skipTo nissaStarts .precombatMain 40) ⟨0⟩) ⟨1⟩) .end 40
  let g0 := clearLibClu (addPermanent gEndOpp headlinerScarlett ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) shock ⟨0⟩
  let scar := namedPermanent g0 "Headliner Scarlett"
  let gMain := skipTo g0 .precombatMain 40
  let exShock := ((exileObjsClu gMain).find? (·.printed.name == "Shock")).get!
  let faceDownOk := exShock.status.faceDown
  let permActiveOk := !(gMain.playPermissionEntriesOf exShock.id).isEmpty
  -- Kill Scarlett -> Shock is STILL playable this turn!
  let gKill0 := withBlackMana (withRedMana (addToHand (gMain.addMana ⟨0⟩ .colorless 1) murder ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  let mur := handCardNamed gKill0 ⟨0⟩ "Murder"
  let gKill := Idle.settle (mustApply (mustApply (mustApply gKill0 ⟨0⟩ (.cast mur.id)) ⟨0⟩ (.target (.permanent scar.id))) ⟨0⟩ .pay) 40
  let oppLife0 := (gKill.player ⟨1⟩).life
  let gCast := Idle.settle (mustApply (mustApply (mustApply gKill ⟨0⟩ (.cast exShock.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let playAfterLeaveOk := !hasPermanentClu gKill ⟨0⟩ "Headliner Scarlett" && (gCast.player ⟨1⟩).life == oppLife0 - 2
  -- Ruling 11780: After the turn ends, permission expires and controller can no longer play OR look at it!
  let gNext := withRedMana (skipTo (Idle.settle (skipTo gKill .end 40) 40) .precombatMain 60) ⟨0⟩ 1
  let exNext := gNext.object! exShock.id
  let expiredOk :=
    exNext.status.faceDown &&
    (gNext.playPermissionEntriesOf exNext.id).isEmpty &&
    isErrClu (gNext.apply ⟨0⟩ (.cast exNext.id))
  faceDownOk && permActiveOk && playAfterLeaveOk && expiredOk

/-! ### 16. Kraul Harpooner (Rulings 11754, 11758, 11816, 11843) -/

#guard
  -- With 2 creature cards in graveyard: targeting 5/5 flier -> gets +2/+0 (5/2) and accepting fight kills 5/5!
  -- Declining fight leaves flier alive while Harpooner is 5/2; choosing 0 targets still gives +2/+0!
  let g0 := withGreenMana (addToHand (addToGraveyard (addToGraveyard (addPermanent
    (cluMain.addMana ⟨0⟩ .colorless 1) testFlier55Clu ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩) centaurCourser ⟨0⟩)
    kraulHarpooner ⟨0⟩) ⟨0⟩ 1
  let harp := handCardNamed g0 ⟨0⟩ "Kraul Harpooner"
  let drake := namedPermanent g0 "Sky Drake CLU Test"
  let gTrig := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast harp.id)) ⟨0⟩ .pay)
  -- Path A: Target drake and accept fight -> both die (5/2 fights 5/5)
  let gFightPrompt := passBoth (mustApply gTrig ⟨0⟩ (.targets #[.permanent drake.id]))
  let gFought := Idle.settle (mustApply gFightPrompt ⟨0⟩ .accept) 40
  let fightOk := !hasPermanentClu gFought ⟨1⟩ "Sky Drake CLU Test" && !hasPermanentClu gFought ⟨0⟩ "Kraul Harpooner"
  -- Path B: Target drake and decline fight -> Harpooner is 5/2, drake lives!
  let gNoFight := Idle.settle (mustApply gFightPrompt ⟨0⟩ .decline) 40
  let declineFightOk :=
    hasPermanentClu gNoFight ⟨1⟩ "Sky Drake CLU Test" &&
    gNoFight.power (namedPermanent gNoFight "Kraul Harpooner") == 5
  -- Path C (11758): Choose 0 targets -> still gets +2/+0 (5/2)!
  let gZero := Idle.settle (mustApply gTrig ⟨0⟩ .decline) 40
  let zeroTargetOk := gZero.power (namedPermanent gZero "Kraul Harpooner") == 5
  fightOk && declineFightOk && zeroTargetOk

/-! ### 17. Lavinia, Foil to Conspiracy (Ruling 11792) -/

#guard
  -- 11792: Lavinia cast as spell #1, Shock as spell #2 -> investigates (1 Clue)!
  -- Activated mana ability {T}: Add {C}{C} rejected on your turn, succeeds on opponent's turn!
  let g0 := withWhiteMana (withBlueMana (withRedMana (addToHand (addToHand
    (cluMain.addMana ⟨0⟩ .colorless 2) laviniaFoilToConspiracy ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let lav := handCardNamed g0 ⟨0⟩ "Lavinia, Foil to Conspiracy"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast lav.id)) ⟨0⟩ .pay) 40
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let secondSpellOk := countPermanentsClu g2 ⟨0⟩ "Clue" == 1
  let lavBf := namedPermanent g2 "Lavinia, Foil to Conspiracy"
  let gOwn := readyBfClu g2
  let ownTurnBlocked := isErrClu (gOwn.apply ⟨0⟩ (.activateManaAbility lavBf.id 0 #[.colorless, .colorless] #[]))
  let gOpp := skipTo (Idle.settle (skipTo gOwn .end 40) 40) .precombatMain 60
  let gOppP0 := mustApply gOpp ⟨1⟩ .pass
  let oppTurnOk :=
    match gOppP0.apply ⟨0⟩ (.activateManaAbility lavBf.id 0 #[.colorless, .colorless] #[]) with
    | .ok gM => (gM.player ⟨0⟩).manaPool.colorless == 2
    | .error _ => false
  secondSpellOk && ownTurnBlocked && oppTurnOk

/-! ### 18. Mausoleum Turnkey, Ornery Goblin (11814), Predatory Impetus (11782), Stampede Surfer (10504) -/

#guard
  -- Mausoleum Turnkey: opponent chooses which creature card from your graveyard returns to hand!
  let g0 := withBlackMana (addToHand (addToGraveyard (addToGraveyard
    (cluMain.addMana ⟨0⟩ .colorless 3) grizzlyBears ⟨0⟩) crawWurm ⟨0⟩) mausoleumTurnkey ⟨0⟩) ⟨0⟩ 1
  let mt := handCardNamed g0 ⟨0⟩ "Mausoleum Turnkey"
  let gyBear := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let gPrompt := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast mt.id)) ⟨0⟩ .pay)
  -- Opponent ⟨1⟩ chooses Grizzly Bears -> returns Bears to P0's hand!
  let gDone := Idle.settle (mustApply gPrompt ⟨1⟩ (.target (.card gyBear.id))) 40
  let turnkeyOk :=
    (gDone.handObjects ⟨0⟩).any (·.printed.name == "Grizzly Bears") &&
    (gyObjsClu gDone ⟨0⟩).any (·.printed.name == "Craw Wurm")
  -- Ornery Goblin (11814): blocking 1/1 dies to trigger before combat damage, Goblin remains blocked!
  let gG0 := readyBfClu (addPermanent (addPermanent cluMain orneryGoblin ⟨0⟩ ⟨0⟩) testVanilla11Clu ⟨1⟩ ⟨1⟩)
  let gob := namedPermanent gG0 "Ornery Goblin"
  let rat := namedPermanent gG0 "Tiny Rat CLU Test"
  let oppLife0 := (gG0.player ⟨1⟩).life
  let gGAtk := skipToPending gG0 .declareAttackers 40
  let gGBlk := skipToPending (mustApply gGAtk ⟨0⟩ (.declareAttackers #[gob.id])) .declareBlockers 40
  let gGDone := Idle.settle (mustApply gGBlk ⟨1⟩ (.declareBlockers #[(rat.id, gob.id)])) 40
  let goblinOk :=
    !hasPermanentClu gGDone ⟨1⟩ "Tiny Rat CLU Test" &&
    hasPermanentClu gGDone ⟨0⟩ "Ornery Goblin" &&
    (gGDone.player ⟨1⟩).life == oppLife0 -- remained blocked, no combat damage to player!
  -- Predatory Impetus (11782): +3/+3, goaded, and must be blocked if able!
  let gP0 := readyBfClu (addPermanent (addPermanent cluMain grizzlyBears ⟨0⟩ ⟨0⟩) centaurCourser ⟨1⟩ ⟨1⟩)
  let pBear := namedPermanent gP0 "Grizzly Bears"
  let gP1 := addAttachedAura gP0 predatoryImpetus pBear ⟨1⟩ ⟨1⟩
  let statsOk := gP1.power pBear == 5 && gP1.toughness pBear == 5
  let gPBlk := skipToPending (mustApply (skipToPending gP1 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[pBear.id])) .declareBlockers 40
  let mustBlockOk := isErrClu (gPBlk.apply ⟨1⟩ (.declareBlockers #[]))
  -- Stampede Surfer (10504): creates 2/2 Boar attacking opponent directly (player-only even with planeswalker!)
  let gS0 := readyBfClu (addPermanent (addPermanent cluMain stampedeSurfer ⟨0⟩ ⟨0⟩) testPlaneswalkerClu ⟨1⟩ ⟨1⟩)
  let surf := namedPermanent gS0 "Stampede Surfer"
  let gS1 := Idle.settle (mustApply (skipToPending gS0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[surf.id])) 40
  let boar := namedPermanent gS1 "Boar"
  let surferOk :=
    boar.status.tapped && boar.status.attacking && boar.status.attackingTarget == some (.player ⟨1⟩)
  turnkeyOk && goblinOk && statsOk && mustBlockOk && surferOk

/-! ### 19. Suppressor Skyguard (Rulings 11733, 11795) -/

#guard
  -- 3-player game: Player 1 attacks ONLY Player 0 (leaving Player 2 unattacked) ->
  -- Suppressor Skyguard prevents all combat damage to Player 0!
  let g0 := readyBfClu (addPermanent (addPermanent (addPermanent cluThreePlayerMain
    suppressorSkyguard ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let gP1 := skipTo (Idle.settle (skipTo g0 .end 60) 60) .precombatMain 60
  let gP1Atk := skipToPending (readyBfClu gP1) .declareAttackers 60
  let giant := namedPermanent gP1Atk "Hill Giant"
  let bear := namedPermanent gP1Atk "Grizzly Bears"
  let lifeP0 := (gP1Atk.player ⟨0⟩).life
  -- Case A: Attack only Player 0 -> triggers & prevents all 3 combat damage!
  let gABlk := skipToPending (mustApply gP1Atk ⟨1⟩ (.declareAttackers #[giant.id] (defender := some ⟨0⟩))) .declareBlockers 60
  let gA := skipTo (mustApply gABlk ⟨0⟩ (.declareBlockers #[])) .postcombatMain 60
  let preventedOk := (gA.player ⟨0⟩).life == lifeP0
  -- Case B: Attack BOTH Player 0 and Player 2 -> no unattacked other opponent -> does NOT trigger (takes 3 damage)!
  let gBBlk1 := skipToPending (mustApply gP1Atk ⟨1⟩ (.declareAttackers #[giant.id, bear.id]
    (each := #[some ⟨0⟩, some ⟨2⟩]))) .declareBlockers 60
  let gBBlk2 := mustApply gBBlk1 gBBlk1.currentBlockersPlayer (.declareBlockers #[])
  let gB := skipTo (mustApply gBBlk2 gBBlk2.currentBlockersPlayer (.declareBlockers #[])) .postcombatMain 60
  let notPreventedOk := (gB.player ⟨0⟩).life == lifeP0 - 3
  preventedOk && notPreventedOk

/-! ### 20. Dimir Strandcatcher (Ruling 11817) & Unruly Krasis (Rulings 11818, 11832) -/

#guard
  -- Dimir Strandcatcher: attacking 2 opponents in 3-player surveils 2; end step draws if 3+ cards
  -- entered graveyard from non-battlefield (milled), NOT if 3 creatures died from battlefield!
  let g0 := clearLibClu (readyBfClu (addPermanent (addPermanent (addPermanent cluThreePlayerMain
    dimirStrandcatcher ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) centaurCourser ⟨0⟩ ⟨0⟩)) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let cent := namedPermanent g0 "Centaur Courser"
  let gAtk := skipToPending g0 .declareAttackers 60
  let gSurv := mustApply (mustApply (mustApply (mustApply gAtk ⟨0⟩
    (.declareAttackers #[bear.id, cent.id] (each := #[some ⟨1⟩, some ⟨2⟩]))) ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  let surveil2Ok := match gSurv.pending with | .surveil ⟨0⟩ 2 _ => true | _ => false
  -- Mill 3 cards from library -> 3 cards put into GY from non-battlefield -> end step draws 1 card!
  let gM0 := clearLibClu (withBlueMana (addToHand (addPermanent cluMain dimirStrandcatcher ⟨0⟩ ⟨0⟩)
    testMillThreeClu ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let gM0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gM0 shock ⟨0⟩) plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let mill := handCardNamed gM0 ⟨0⟩ "Tome Scour CLU Test"
  let gM1 := Idle.settle (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mill.id)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 40
  let gMEnd := Idle.settle (skipTo gM1 .end 40) 40
  let millDrawOk := (gMEnd.handObjects ⟨0⟩).any (·.printed.name == "Shock")
  -- PR Review #6 (CR 108.2b / 707.10a): 2 real cards milled + 1 countered spell copy moving
  -- to P0's graveyard must NOT satisfy Dimir Strandcatcher's 3-card threshold!
  -- Have P1 cast Mill Two targeting P0 so ONLY 2 real cards enter P0's graveyard this turn.
  let gCp0 := clearLibClu (readyBfClu (withBlueMana (withRedMana
    (addToHand (addToHand (addToHand (addPermanent (addPermanent cluMain
      dimirStrandcatcher ⟨0⟩ ⟨0⟩) testCopySpellArtifactClu ⟨0⟩ ⟨0⟩)
      testMillTwoClu ⟨1⟩) shock ⟨1⟩) counterspell ⟨1⟩) ⟨1⟩ 1) ⟨1⟩ 3)) ⟨0⟩
  let gCp0 := addToLibraryTop (addToLibraryTop (addToLibraryTop gCp0 crawWurm ⟨0⟩) plains ⟨0⟩) island ⟨0⟩
  let gCpP1Turn := skipTo (Idle.settle (skipTo gCp0 .end 40) 40) .precombatMain 40
  let gCpP1Turn := withBlueMana (withRedMana gCpP1Turn ⟨1⟩ 1) ⟨1⟩ 3
  let mill2P1 := handCardNamed gCpP1Turn ⟨1⟩ "Mill Two CLU Test"
  let gCpAfterMill := Idle.settle (mustApply (mustApply (mustApply gCpP1Turn ⟨1⟩ (.cast mill2P1.id)) ⟨1⟩
    (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  -- Now P1 casts Shock targeting P0; P1 passes priority -> P0 activates Spell Copier to copy Shock;
  -- P0 declines new target (keeps P0), then P1 counters P0's spell copy with Counterspell!
  let shP1 := handCardNamed gCpAfterMill ⟨1⟩ "Shock"
  let copier := namedPermanent gCpAfterMill "Spell Copier CLU Test"
  let gCpShock := mustApply (mustApply (mustApply (mustApply gCpAfterMill ⟨1⟩ (.cast shP1.id)) ⟨1⟩
    (.target (.player ⟨0⟩))) ⟨1⟩ .pay) ⟨1⟩ .pass
  let shOnStackId := gCpShock.stack.back!.objectId
  let gCpCopy := passBoth (mustApply (mustApply gCpShock ⟨0⟩ (.activate copier.id 0)) ⟨0⟩
    (.target (.card shOnStackId)))
  let gCpCopyStack := match gCpCopy.pending with
    | .resolutionChoice ⟨0⟩ (.retargetStackObjects ..) => mustApply gCpCopy ⟨0⟩ .decline
    | _ => gCpCopy
  -- Pass priority from P1? Active player is P1 so P1 has priority to counter P0's spell copy on top of stack!
  let copyOnStackId := gCpCopyStack.stack.back!.objectId
  let csP1 := handCardNamed gCpCopyStack ⟨1⟩ "Counterspell"
  let evBeforeCounter := gCpCopyStack.events.size
  let gCpCountered := Idle.settle (mustApply (mustApply (mustApply gCpCopyStack ⟨1⟩ (.cast csP1.id)) ⟨1⟩
    (.target (.card copyOnStackId))) ⟨1⟩ .pay) 40
  let copyMovedToP0Gy := (gCpCountered.events.extract evBeforeCounter gCpCountered.events.size).any fun e =>
    match e.change with
    | .rules (.zone (.moved before after .stack (.graveyard ⟨0⟩) _ _ _ _ _)) =>
      before.isCopy && !before.token && after.isCopy && !after.token
    | _ => false
  let gCpEnd := Idle.settle (skipTo gCpCountered .end 40) 40
  let spellCopyExcludedOk :=
    copyMovedToP0Gy &&
    (gyObjsClu gCpCountered ⟨0⟩).size == 2 &&
    EvalExpr.evalValue gCpCountered { controller := ⟨0⟩ }
      (.countTurnEvents .cardPutIntoGraveyardFromAnywhere .you (.all #[])) == 2 &&
    !(gCpEnd.handObjects ⟨0⟩).any (·.printed.name == "Craw Wurm")
  -- PR Review Round 3 #2: A physical nontoken creature card under an active copy effect on the
  -- battlefield (`before.isCopy == true`, `after.isCopy == false`) STILL counts for
  -- `.cardPutIntoGraveyardFromAnywhere` (and Macabre Reconstruction's `{2}` cost reduction) when it dies!
  let gBc0 := withBlueMana (withBlackMana (addToHand (addToHand (addToHand (addPermanent (addPermanent
    (cluMain.addMana ⟨0⟩ .colorless 2) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
    testBecomeCopyClu ⟨0⟩) murder ⟨0⟩) macabreReconstruction ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1
  let bcBear := namedPermanent gBc0 "Grizzly Bears"
  let bcGiant := namedPermanent gBc0 "Hill Giant"
  let bcCopySpell := handCardNamed gBc0 ⟨0⟩ "Mirror Mock CLU Test"
  let gBcCopied := Idle.settle (mustApply (mustApply (mustApply (mustApply gBc0 ⟨0⟩ (.cast bcCopySpell.id)) ⟨0⟩
    (.target (.permanent bcBear.id))) ⟨0⟩ (.target (.permanent bcGiant.id))) ⟨0⟩ .pay) 40
  let bcActiveCopyOk := gBcCopied.name (gBcCopied.object! bcBear.id) == "Hill Giant"
  let bcMurder := handCardNamed gBcCopied ⟨0⟩ "Murder"
  let evBeforeBcMurder := gBcCopied.events.size
  let gBcDead := Idle.settle (mustApply (mustApply (mustApply gBcCopied ⟨0⟩ (.cast bcMurder.id)) ⟨0⟩
    (.target (.permanent bcBear.id))) ⟨0⟩ .pay) 40
  let copiedCardDiedEv := (gBcDead.events.extract evBeforeBcMurder gBcDead.events.size).any fun e =>
    match e.change with
    | .rules (.zone (.moved before after .battlefield (.graveyard ⟨0⟩) _ _ _ _ _)) =>
      before.isCopy && !before.token && !after.isCopy && !after.token
    | _ => false
  -- Only `{1}{B}` remains in P0's pool; Macabre Reconstruction ({3}{B}, costs {2} less if a
  -- creature card was put into your graveyard from anywhere this turn) must be castable!
  let macRec := handCardNamed gBcDead ⟨0⟩ "Macabre Reconstruction"
  let gyBearBc := namedGraveyardCard gBcDead ⟨0⟩ "Grizzly Bears"
  let gMacCast := Idle.settle (mustApply (mustApply (mustApply gBcDead ⟨0⟩ (.cast macRec.id)) ⟨0⟩
    (.targets #[.card gyBearBc.id])) ⟨0⟩ .pay) 40
  let copiedCreatureDiedCountsOk :=
    bcActiveCopyOk &&
    copiedCardDiedEv &&
    EvalExpr.evalValue gBcDead { controller := ⟨0⟩ }
      (.countTurnEvents .cardPutIntoGraveyardFromAnywhere .you (.hasType .creature)) == 1 &&
    (gMacCast.handObjects ⟨0⟩).any (·.printed.name == "Grizzly Bears")
  -- Unruly Krasis (11818, 11832): adapt 3 -> 7/7; attack trigger sets target other creature's base P/T to 7/7!
  let gK0 := readyBfClu (withGreenMana (withBlueMana (addPermanent (addPermanent
    (cluMain.addMana ⟨0⟩ .colorless 5) unrulyKrasis ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1)
  let krasis := namedPermanent gK0 "Unruly Krasis"
  let kBear := namedPermanent gK0 "Grizzly Bears"
  let gAdapt := Idle.settle (mustApply (mustApply gK0 ⟨0⟩ (.activate krasis.id 0)) ⟨0⟩ .pay) 40
  let gKAtk := skipToPending gAdapt .declareAttackers 40
  let gK1 := mustApply gKAtk ⟨0⟩ (.declareAttackers #[krasis.id])
  let gKPrompt := passBoth (mustApply gK1 ⟨0⟩ (.target (.permanent kBear.id)))
  let gK2 := Idle.settle (mustApply gKPrompt ⟨0⟩ .accept) 40
  let kBearAfter := gK2.object! kBear.id
  let krasisOk :=
    (gAdapt.object! krasis.id).status.counterCount .plusOnePlusOne == 3 &&
    gK2.power kBearAfter == 7 && gK2.toughness kBearAfter == 7
  surveil2Ok && millDrawOk && spellCopyExcludedOk && copiedCreatureDiedCountsOk && krasisOk

/-! ### 21. Signature CLU Cards: Commander Mustard (11675), Senator Peacock (11710), Syndicate Heavy (11760, 11796), Frenzied Gorespawn (11691) -/

#guard
  -- Commander Mustard (11675): activating last ability twice stacks two attack-ping triggers -> 2 damage!
  let g0 := readyBfClu (withRedMana (withWhiteMana (addPermanent (cluMain.addMana ⟨0⟩ .colorless 4)
    commanderMustard ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2)
  let mus := namedPermanent g0 "Commander Mustard"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate mus.id 0)) ⟨0⟩ .pay) 40
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate mus.id 0)) ⟨0⟩ .pay) 40
  let oppLife0 := (g2.player ⟨1⟩).life
  let gAtk := Idle.settle (mustApply (skipToPending g2 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[mus.id])) 40
  -- 2 damage from stacked triggers before blockers/combat damage!
  let mustardOk := (gAtk.player ⟨1⟩).life == oppLife0 - 2
  -- Senator Peacock (11710): making Senator Peacock an artifact turns it into a Clue too!
  let gP0 := addToHand (addPermanent (cluMain.addMana ⟨0⟩ .colorless 1) senatorPeacock ⟨0⟩ ⟨0⟩) testMakeArtifactClu ⟨0⟩
  let peac := namedPermanent gP0 "Senator Peacock"
  let liq := handCardNamed gP0 ⟨0⟩ "Liquimetal CLU Test"
  let gP1 := Idle.settle (mustApply (mustApply (mustApply gP0 ⟨0⟩ (.cast liq.id)) ⟨0⟩ (.target (.permanent peac.id))) ⟨0⟩ .pay) 40
  let peacockOk :=
    !(gP0.subtypes peac).contains .clue &&
    (gP1.subtypes (gP1.object! peac.id)).contains .clue
  -- Syndicate Heavy (11760, 11796, 11849): gain 4 life (even after losing life) -> investigates once at end step;
  -- gain only 3 life -> does NOT trigger!
  let gH4 := withWhiteMana (addToHand (addPermanent cluMain syndicateHeavy ⟨0⟩ ⟨0⟩) testGainFourClu ⟨0⟩) ⟨0⟩ 1
  let s4 := handCardNamed gH4 ⟨0⟩ "Healing Salve CLU Test"
  let gH4Done := Idle.settle (skipTo (Idle.settle (mustApply (mustApply gH4 ⟨0⟩ (.cast s4.id)) ⟨0⟩ .pay) 40) .end 40) 40
  let gH3 := withWhiteMana (addToHand (addPermanent cluMain syndicateHeavy ⟨0⟩ ⟨0⟩) testGainThreeClu ⟨0⟩) ⟨0⟩ 1
  let s3 := handCardNamed gH3 ⟨0⟩ "Minor Salve CLU Test"
  let gH3Done := Idle.settle (skipTo (Idle.settle (mustApply (mustApply gH3 ⟨0⟩ (.cast s3.id)) ⟨0⟩ .pay) 40) .end 40) 40
  let heavyOk := countPermanentsClu gH4Done ⟨0⟩ "Clue" == 1 && countPermanentsClu gH3Done ⟨0⟩ "Clue" == 0
  -- Frenzied Gorespawn (11691): in 3-player, P1 attacking P2 triggers P0's Gorespawn and grants menace!
  let gF0 := readyBfClu (addPermanent (addPermanent cluThreePlayerMain frenziedGorespawn ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let gFP1 := skipTo (Idle.settle (skipTo gF0 .end 60) 60) .precombatMain 60
  let gFP1Atk := skipToPending (readyBfClu gFP1) .declareAttackers 60
  let fBear := namedPermanent gFP1Atk "Grizzly Bears"
  let gFDecl := mustApply gFP1Atk ⟨1⟩ (.declareAttackers #[fBear.id] (defender := some ⟨2⟩))
  let gFTrig := mustApply (mustApply (mustApply gFDecl ⟨1⟩ .pass) ⟨2⟩ .pass) ⟨0⟩ .pass
  let gorespawnOk := gFTrig.hasSimpleKeyword (gFTrig.object! fBear.id) .menace
  mustardOk && peacockOk && heavyOk && gorespawnOk

end Mtg.Engine.CluRulingTests.Part2
