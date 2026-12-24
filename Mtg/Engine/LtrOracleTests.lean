import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarth
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# The Lord of the Rings: Tales of Middle-earth (LTR) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *The Lord of the Rings: Tales of
Middle-earth* (LTR) is recorded in `uniqueOracleRulings` (333 unique comments
across 207 ruled cards / 933 card-ruling pairs: 204 new LTR rulings
`12824–13027` plus 129 shared with earlier sets). Full LTR catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise CR 701.54 (*The Ring tempts you*) and
official Gatherer LTR rulings across:
- **CR 701.54 (*The Ring tempts you*) & Call of the Ring** (`12833`, `12890`):
  0-creature temptation (`ringBearerId = none`, no Call trigger `12890`),
  1-creature auto-selection + Stage 1 legendary supertype and re-choose trigger
  (`12833`), 2-creature interactive selection + Stage 1 blocking restriction
  (greater power cannot block), Stage 2 attack draw-then-discard loot, Stage 3
  blocked end-of-combat sacrifice, Stage 4 combat-damage 3-life loss to each
  opponent, and Ring-bearer clearance when leaving the battlefield.
- **Aragorn, Company Leader**: choosing another Ring-bearer grants a chosen
  keyword counter; putting two `+1/+1` counters on Aragorn puts one `+1/+1`
  counter on up to one other target creature.
- **Bewitching Leechcraft**: untap-step counter removal untaps enchanted
  creature when it has a `+1/+1` counter and keeps it tapped with none.
- **Faramir, Prince of Ithilien** (`12829`): attacking player draws a card at
  end step; attacking a planeswalker (`12829`) or not attacking creates three
  1/1 Human Soldier tokens.
- **Fires of Mount Doom** (`12849`, `12908`): playing the exiled card deals 2
  damage to each player, while not playing it deals 0 (`12908`).
- **Forge Anew** (`12959`) & **Éowyn, Lady of Rohan** (`12958`, `13027`):
  instant-speed equip on your turn, `{0}` first equip cost, generic-only `{1}`
  equip reduction (`13027`), and Reconfigure exclusion (`12958`, `12959`).
- **Frodo, Determined Hero**: prevents damage during your turn only, not on an
  opponent's turn.
- **Frodo, Sauron's Bane** (`12852`, `12938`, `12996`): Citizen → Scout →
  Rogue progression and 4-temptation combat-damage game loss.
- **Gandalf the White** (`12854`, `12922`, `12932`, `12948`): doubles legendary
  permanent (including nonlegendary Ring-bearers, `12932`) and artifact ETB/LTB
  triggers, stacks additively (`12922`), and ignores replacement effects (`12948`).
- **Goldberry, River-Daughter**: moves one counter of each missing kind onto
  Goldberry; moves one or more counters off Goldberry to draw a card.
- **Gollum, Scheming Guide** (`12919`, `12920`, `13021`): always reveals top
  card (`13021`), removes Gollum on correct guess, draws + makes unblockable on
  wrong guess, and empty library makes any guess wrong (`12919`).
- **Grishnákh, Brash Instigator** (`13010`): amass Orcs 2 reflexive trigger
  steals an opponent's nonlegendary creature with power ≤ Army's power.
- **Hew the Entwood** (`12826`, `13023`): sacrifices lands on resolution,
  putting chosen nonlands onto the battlefield untapped first and chosen lands
  tapped second.
- **Isildur's Fateful Strike** (`12928`, `12943`, `13001`): CR 205.4e legendary
  instant restriction, creature destruction, and hand exile down to 4.
- **King of the Oathbreakers** (`12867`, `12878`): spell targeting phases out
  Spirit; phasing in creates a tapped 1/1 Spirit token.
- **Long List of the Ents**: notes unused creature type on the Saga, grants
  `+1/+1` counter to next creature spell of that type, and excludes previously
  noted types on subsequent chapters.
- **Merry, Esquire of Rohan** (`12936`): attacking with Merry and another
  legendary creature draws a card; attacking alone does not.
- **Phial of Galadriel** (`12828`, `12888`, `12921`, `12980`): drawing 2 with
  empty hand draws 3 (`12828`), two Phials draw 3 (`12921`), life gain at ≤5
  life doubles (`12888`), and two Phials multiply by 4 (`12980`).
- **Pippin, Guard of the Citadel** (`13018`) & **Éowyn, Fearless Knight**
  (`13026`): protection from chosen card type and protection from each of an
  exiled creature's LKI colors (`13026`).
- **Ringsight** (`12949`, `13025`): tempts first so chosen Ring-bearer is
  legendary for color-sharing search (`13025`), excluding colorless cards (`12949`).
- **Rise of the Witch-king** (`12850`, `13004`): simultaneous sacrifice, then
  returns another permanent card (not the sacrificed creature) from graveyard.
- **Sauron, the Necromancer** (`12974`, `12983`): creates 3/3 black Wraith
  token (`12983`) exiled at end step unless original Sauron is your Ring-bearer
  (`12974`).
- **Sharkey, Tyrant of the Shire** (`12885`, `12950`, `12951`): disables and
  copies opponents' non-mana land activated abilities (excluding mana abilities,
  `12950`) with any-type mana spending (`12951`).
- **Shelob, Child of Ungoliant** (`12845`, `12954`, `12982`): creates Food
  artifact token copy losing all other types/subtypes (`12845`, `12954`).
- **Sméagol, Helpful Guide** (`12955`, `12956`): end-step tempt if creature
  died (`12955`), stealing opponent's revealed land tapped and milling rest into
  opponent's graveyard.
- **You Cannot Pass!** (`12994`, `12995`): destroys creature that blocked or
  was blocked by a legendary creature at block time (`12995`), even after the
  legendary creature leaves or stops being legendary, and rejects creatures
  whose combat partner only became legendary after blocking.
-/

namespace Mtg.Engine.LtrRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13502
#guard uniqueLtrOracleRulingCount == 333
#guard uniqueLtrOracleRulings.all (fun r => (ltrRuling r.id).id == r.id)
#guard uniqueLtrOracleRulings.all (fun r => r.sets.any (· == "ltr"))
#guard (uniqueLtrOracleRulings.filter (fun r => r.id ≥ 12824)).size == 204

/-! ### Complete verbatim check for all 204 new LTR rulings (12824–13027) -/

#guard (checkRulingComments #[
  (12824, "\"Do this only once each turn\" lets you choose whether or not to untap Legolas as"),
  (12825, "Abilities that apply \"as [this permanent] enters the battlefield,\" such as choos"),
  (12826, "Any abilities that trigger during the resolution of Hew the Entwood will wait to"),
  (12827, "Any continuous effects with a \"for as long as\" duration, such as that of Rangers"),
  (12828, "Any time you are instructed to draw more than one card, you draw them one at a t"),
  (12829, "Attacking a planeswalker you control or battle you're protecting doesn't count a"),
  (12830, "Because creatures controlled by opponents aren't being put into a graveyard, any"),
  (12831, "Bill the Pony's last ability doesn't actually change any creature's power. It ch"),
  (12832, "Butterbur, Bree Innkeeper's ability checks if you control a Food at the beginnin"),
  (12833, "Call of the Ring's last ability will trigger any time you choose a creature as y"),
  (12834, "Control of the Equipment doesn't change. If you target an Equipment an opponent "),
  (12835, "Count the number of Forests you control as Mirkwood Channeler's ability resolves"),
  (12836, "Denethor, Ruling Steward doesn't need to have been on the battlefield when the c"),
  (12837, "Denethor, Ruling Steward's first ability will trigger only once during your end "),
  (12838, "Display of Power's first ability only functions on the stack. It can still be co"),
  (12839, "Elanor Gardner doesn't need to have been on the battlefield when you sacrificed "),
  (12840, "Elanor Gardner's last ability will trigger only once during your end step, no ma"),
  (12841, "Elrond, Master of Healing's first ability cares about the number of cards you ac"),
  (12842, "Elvish Mariner's last ability cares about the number of cards you actually looke"),
  (12843, "Erebor Flamesmith's triggered ability will resolve before the spell that caused "),
  (12844, "Erkenbrand, Lord of Westfold's triggered ability affects only creatures you cont"),
  (12845, "Except for being a Food artifact, having the listed activated ability, and losin"),
  (12846, "Faramir, Field Commander doesn't need to have been on the battlefield when the c"),
  (12847, "Faramir, Field Commander's first ability will trigger only once during your end "),
  (12848, "Fiery Inscription's second triggered ability will resolve before the spell that "),
  (12849, "Fires of Mount Doom's first ability can target a creature that has no Equipment "),
  (12850, "First the active player chooses which creature they'll sacrifice, then each othe"),
  (12851, "For the last ability, the target Kraken can (and probably will) be The Watcher i"),
  (12852, "Frodo, Sauron's Bane's first ability checks whether it's a Citizen, and its seco"),
  (12853, "Galadhrim Bow doesn't enter the battlefield attached to a creature. Instead, the"),
  (12854, "Gandalf the White affects a permanent's own enters-the-battlefield and leaves-th"),
  (12855, "Gandalf the White's effect doesn't copy the triggered ability; it just causes th"),
  (12856, "Gandalf's Sanction is not yet in your graveyard when you determine the value of "),
  (12857, "Gimli's Fury checks whether the creature is legendary as it resolves. If the tar"),
  (12858, "Gimli, Mournful Avenger doesn't need to have been on the battlefield when creatu"),
  (12859, "Gríma Wormtongue's activated ability checks whether the sacrificed creature was "),
  (12860, "Halflings attacking a planeswalker or battle won't cause Meriadoc Brandybuck's a"),
  (12861, "Haste reminder text isn't normally included in most card sets these days, but we"),
  (12862, "If Bill Ferny, Bree Swindler is removed from combat, it remains tapped if it was"),
  (12863, "If Frodo Baggins is your Ring-bearer but each creature the defending player cont"),
  (12864, "If Frodo Baggins is your Ring-bearer, only one creature is required to block it."),
  (12865, "If Gandalf, White Rider's owner has three or fewer cards left in their library w"),
  (12866, "If Gimli, Counter of Kills dies at the same time as one or more creatures an opp"),
  (12867, "If King of the Oathbreakers phases in at the same time as one or more other Spir"),
  (12868, "If Riders of the Mark leaves the battlefield before its triggered ability resolv"),
  (12869, "If Saradoc, Master of Buckland's power is greater than 2 as it enters the battle"),
  (12870, "If Scroll of Isildur leaves the battlefield or you lose control of it before its"),
  (12871, "If Shadowfax, Lord of Horses leaves the battlefield before its triggered ability"),
  (12872, "If Shire Shirriff leaves the battlefield before its last ability resolves, you c"),
  (12873, "If Warbeast of Gorgoroth and one or more other creatures you control with power "),
  (12874, "If a Food you control is also a creature, it will be counted twice."),
  (12875, "If a green mana you add has certain restrictions or riders associated with it (f"),
  (12876, "If a legendary permanent or an artifact entering or leaving the battlefield at t"),
  (12877, "If a permanent with {X} in its mana cost is returned to a player's hand this way"),
  (12878, "If a spell an opponent controls targets multiple Spirits you control, King of th"),
  (12879, "If a spell has damage divided as it was put onto the stack, the division can't b"),
  (12880, "If a spell is cast with an alternative cost that includes mana (such as flashbac"),
  (12881, "If a spell that's copied has an X whose value was determined as it was cast, the"),
  (12882, "If a spell that's copied is modal (that is, it says \"Choose one —\" or the like),"),
  (12883, "If a spell with {X} in its mana cost is returned to a player's hand this way, {X"),
  (12884, "If a token copy of Radagast the Brown enters the battlefield, its own ability wi"),
  (12885, "If an activated ability of a land an opponent controls references the card it's "),
  (12886, "If an effect refers to a Food, it means any Food artifact, not just a Food artif"),
  (12887, "If an effect says to set an opponent's life total to a number that's higher than"),
  (12888, "If an effect would set your life total to a specific number that's higher than y"),
  (12889, "If one of the two target creatures you control is an illegal target as Friendly "),
  (12890, "If the Ring tempts you but you can't choose a creature as your Ring-bearer (prob"),
  (12891, "If the ability does trigger, but you control a Food when it tries to resolve, th"),
  (12892, "If the copied creature is a token, the new token that's created copies the origi"),
  (12893, "If the copied creature is copying something else, then the token enters the batt"),
  (12894, "If the creature put onto the battlefield this way is a Dwarf and/or Elf, Doors o"),
  (12895, "If the last target is an illegal target as Friendly Rivalry resolves, or if both"),
  (12896, "If the spell has damage divided as it was put onto the stack, the division can't"),
  (12897, "If the target creature becomes an illegal target, the Equipment remains on the b"),
  (12898, "If the target creature is an illegal target by the time Gandalf's Sanction tries"),
  (12899, "If the target creature is an illegal target by the time Pippin's Bravery tries t"),
  (12900, "If the target creature's controller has zero cards left in their library when Is"),
  (12901, "If the target is not legal as Ringwraiths's first ability tries to resolve, the "),
  (12902, "If the target is not legal as Scroll of Isildur's first chapter ability tries to"),
  (12903, "If the target is not legal as Stone of Erech's activated ability tries to resolv"),
  (12904, "If the target of Fires of Mount Doom's first ability is illegal by the time the "),
  (12905, "If the target permanent's controller has two or fewer cards left in their librar"),
  (12906, "If the top X cards of your library don't contain a creature card that doesn't sh"),
  (12907, "If two creatures you control with +1/+1 counters on them become the target of th"),
  (12908, "If you activate Fires of Mount Doom's last ability but don't play the exiled car"),
  (12909, "If you cast Display of Power, you can, at most, make one copy of each instant an"),
  (12910, "If you cast a spell that targets Legolas, Master Archer and at least one creatur"),
  (12911, "If you choose a value of 0 for X while you control a non-Orc Army, you won't put"),
  (12912, "If you choose a value of 0 for X while you don't control an Army, you will creat"),
  (12913, "If you choose the first mode for Glorfindel, Dauntless Rescuer's triggered abili"),
  (12914, "If you choose the first mode for Glorfindel, Dauntless Rescuer's triggered abili"),
  (12915, "If you copy multiple spells with Display of Power, you can put the copies on the"),
  (12916, "If you create a creature token, you can target it with Rosie Cotton of South Lan"),
  (12917, "If you create multiple tokens at once, Rosie Cotton of South Lane's last ability"),
  (12918, "If you gain control of a creature with the triggered ability, you can immediatel"),
  (12919, "If you have no cards in your library as Gollum, Scheming Guide's ability resolve"),
  (12920, "If you only have one card in your library as Gollum, Scheming Guide's ability re"),
  (12921, "If you somehow control more than one Phial of Galadriel, each one will effective"),
  (12922, "If you somehow control two copies of Gandalf the White, a legendary permanent or"),
  (12923, "If you're fortunate enough to open or draft ten or more Nazgûl during a Limited "),
  (12924, "If Éomer, Marshal of Rohan and one or more other attacking legendary creatures y"),
  (12925, "In a Two-Headed Giant game, life gained by your teammate won't cause Phial of Ga"),
  (12926, "In a multiplayer game, Horn of the Mark's triggered ability triggers once for ea"),
  (12927, "In the rare case that you control multiple Army creatures (perhaps because you c"),
  (12928, "Isildur's Fateful Strike is the first legendary instant. It is subject to the sa"),
  (12929, "It doesn't matter who has chosen any particular mode. For example, say you contr"),
  (12930, "Legolas, Master Archer's last ability triggers when you cast a spell that has mu"),
  (12931, "Legolas, Master Archer's triggered abilities resolve before the spells that caus"),
  (12932, "Look at each legendary permanent and each artifact as it exists on the battlefie"),
  (12933, "Mauhúr's last ability applies to counters placed on Army tokens when you amass O"),
  (12934, "Meneldor's second ability can target any permanent you own, including those anot"),
  (12935, "Meriadoc Brandybuck's ability has you create just one Food token per player you "),
  (12936, "Merry and the other attacking legendary creature don't have to be attacking the "),
  (12937, "Mordor Trebuchet's controller chooses which player, planeswalker, or battle the "),
  (12938, "None of these abilities have a duration. If one of them resolves, it will remain"),
  (12939, "Notably, Éomer, Marshal of Rohan's triggered ability doesn't give you any additi"),
  (12940, "Once Fangorn, Tree Shepherd leaves the battlefield, you have until the end of th"),
  (12941, "Once the exiled creature returns, it's considered a new object with no relation "),
  (12942, "Once you've determined how much damage is excess, Gandalf's Sanction simultaneou"),
  (12943, "Other than the casting restriction, the legendary supertype on an instant carrie"),
  (12944, "Peregrin Took's first ability applies to all kinds of tokens that its controller"),
  (12945, "Players can respond to Lash of the Balrog only after it's been cast and all its "),
  (12946, "Players may cast spells that they know Boromir, Warden of the Tower will counter"),
  (12947, "Rangers of Ithilien's triggered ability lets you gain control of a creature if i"),
  (12948, "Replacement effects are unaffected by Gandalf the White's ability. For example, "),
  (12949, "Ringsight won't let you search for a colorless card, even if you control a color"),
  (12950, "Sharkey, Tyrant of the Shire gains only activated abilities, excluding activated"),
  (12951, "Sharkey, Tyrant of the Shire's last ability uses a new template indicating that "),
  (12952, "Shortcut to Mushrooms doesn't need to have been on the battlefield when the perm"),
  (12953, "Shortcut to Mushrooms's last ability will trigger only once during your end step"),
  (12954, "Since the token is a Food artifact and not a creature, it can't attack or block "),
  (12955, "Sméagol, Helpful Guide doesn't need to have been on the battlefield when the cre"),
  (12956, "Sméagol, Helpful Guide's first ability will trigger only once during your end st"),
  (12957, "Snow mana is not a type of mana. Sharkey, Tyrant of the Shire's last ability won"),
  (12958, "Some Equipment creature cards in other sets have reconfigure, a different abilit"),
  (12959, "Some Equipment creature cards in other sets have reconfigure, a different abilit"),
  (12960, "Spells and abilities that cause opponents to gain life still resolve while Gríma"),
  (12961, "Spells that were cast before Saruman the White count. If Saruman the White was t"),
  (12962, "Spells that were cast before Storm of Saruman count. If Storm of Saruman was the"),
  (12963, "The Balrog, Durin's Bane's first ability can't reduce its cost to less than {B}{"),
  (12964, "The Balrog, Durin's Bane's first ability counts every permanent that was sacrifi"),
  (12965, "The Balrog, Flame of Udûn will be put on the bottom of its owner's library only "),
  (12966, "The Bath Song's final chapter ability is not a mana ability. It uses the stack a"),
  (12967, "The ability triggers only once, no matter how many creatures are blocking it."),
  (12968, "The additional Food tokens won't have any abilities the other tokens were create"),
  (12969, "The copies are created on the stack, so it's not \"cast.\" Creating the copies won"),
  (12970, "The copies will have the same targets as the spells they're copying unless you c"),
  (12971, "The copy will have the same targets as the spell it's copying unless you choose "),
  (12972, "The creature card you put onto the battlefield needs to have lesser power in you"),
  (12973, "The creature's controller chooses whether or not to pay 2 life as the triggered "),
  (12974, "The delayed triggered ability will exile the token at the beginning of your next"),
  (12975, "The last ability of Nazgûl also lets you ignore the \"singleton\" rule in formats "),
  (12976, "The last ability of Nazgûl lets you ignore the \"four-of\" rule. It doesn't let yo"),
  (12977, "The last chapter ability affects only creatures you control at the time it resol"),
  (12978, "The opponent may split the cards into one pile of four and one pile of zero. The"),
  (12979, "The phrase \"that hasn't been chosen\" refers only to that specific Gandalf the Gr"),
  (12980, "The second abilities of multiple Phials of Galadriel are cumulative. If you cont"),
  (12981, "The second ability applies only to casting spells. It does not, for example, cha"),
  (12982, "The token copies the creature as it last existed on the battlefield before it di"),
  (12983, "The token is a Wraith instead of its other creature types (and other subtypes if"),
  (12984, "The token that a resolving copy of a permanent spell becomes isn't said to have "),
  (12985, "The trigger event doesn't have to specifically refer to legendary permanents or "),
  (12986, "The value of X is determined only as Bag End Porter's triggered ability resolves"),
  (12987, "This applies only to casting spells. It does not, for example, change when you c"),
  (12988, "Two or more creatures you control must attack the same player in order for Horn "),
  (12989, "Use Riders of the Mark's toughness as it last existed on the battlefield to dete"),
  (12990, "Use the card's power as it last existed in the graveyard to determine the value "),
  (12991, "When Rangers of Ithilien's ability triggers, you can choose not to target a crea"),
  (12992, "When Shagrat, Loot Bearer's ability triggers, you can choose not to target an Eq"),
  (12993, "Wizard's Rockets last ability triggers no matter how it's put into a graveyard f"),
  (12994, "You Cannot Pass! can target a creature that's currently blocking or being blocke"),
  (12995, "You Cannot Pass! only cares that the second creature was a legendary creature at"),
  (12996, "You can activate Frodo, Sauron's Bane's abilities regardless of what creature ty"),
  (12997, "You can cast Treason of Isengard without a target just to amass Orcs. However, i"),
  (12998, "You can choose no targets for The Bath Song's final chapter ability just to add "),
  (12999, "You can keep unspent green mana indefinitely while Fangorn, Tree Shepherd is on "),
  (13000, "You can target a creature you own but don't control with Slip On the Ring."),
  (13001, "You can't cast a legendary instant unless you control a legendary creature or a "),
  (13002, "You choose a target creature as you cast Pippin's Bravery, but you don't choose "),
  (13003, "You choose just one opponent to look at the top four cards of your library and p"),
  (13004, "You choose which permanent card you're returning to the battlefield, if any, as "),
  (13005, "You choose which player, planeswalker, or battle the creature you put onto the b"),
  (13006, "You don't choose a mode for Gorbag of Minas Morgul's ability at the time it trig"),
  (13007, "You don't choose a target for Eastfarthing Farmer's ability at the time it trigg"),
  (13008, "You don't choose a target for Foray of Orcs at the time you cast it. Rather, a s"),
  (13009, "You don't choose a target for Gimli, Mournful Avenger's last ability at the time"),
  (13010, "You don't choose a target for Grishnákh, Brash Instigator's ability at the time "),
  (13011, "You don't choose a target for Nimble Hobbit's ability at the time it triggers. R"),
  (13012, "You don't choose a target for Old Man Willow's last ability at the time it trigg"),
  (13013, "You don't choose a target for Shire Shirriff's last ability at the time it trigg"),
  (13014, "You don't need to control the permanent entering or leaving the battlefield, onl"),
  (13015, "You don't need to control the spell or ability that creates the tokens, but you "),
  (13016, "You finish scrying before choosing a target for Arwen's first ability."),
  (13017, "You finish scrying before revealing the top card of your library."),
  (13018, "You may choose any card type. The ones that may appear in a normal game of Magic"),
  (13019, "You must choose the colors of mana Wizard's Rockets produces before its last abi"),
  (13020, "You must sacrifice exactly one creature or pay an extra {4} to cast this spell; "),
  (13021, "You reveal the card even if your opponent guessed correctly."),
  (13022, "You sacrifice the lands as part of the resolution of Entish Restoration. It isn'"),
  (13023, "You sacrifice the lands as part of the resolution of Hew the Entwood. It isn't a"),
  (13024, "You won't create tokens if Riders of the Mark is returned to your hand by an eff"),
  (13025, "Your Ring-bearer is legendary, so you can search for a card that shares a color "),
  (13026, "Éowyn, Fearless Knight cares about the creature's colors just before it left the"),
  (13027, "Éowyn, Lady of Rohan's last ability reduces only the amount of generic mana in e")
]).isNone

end Mtg.Engine.LtrRulingTests.Part1

namespace Mtg.Engine.LtrRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def ltrMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfLtr (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def clearLibLtr (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def hasPermLtr (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermLtr (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

private def isErrLtr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def setLifeLtr (g : Game) (p : PlayerId) (n : Int) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with life := n } else pl }

private def setRingStageLtr (g : Game) (p : PlayerId) (stage : Nat) (bearer? : Option ObjectId) : Game :=
  { g with players := g.players.map fun pl =>
      if pl.id == p then { pl with theRingAbilities := stage, ringBearerId := bearer? } else pl }

private def advanceToPlayerMainLtr (g : Game) (p : PlayerId) (fuel : Nat := 180) : Game :=
  let startTurn := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => cur
    | k + 1 =>
      if cur.turnNumber > startTurn && cur.activePlayer == p && cur.step == .precombatMain &&
          cur.pending == .none && cur.stack.isEmpty then cur
      else
        let next :=
          match cur.pending with
          | .none =>
            match cur.apply cur.priority .pass with
            | .ok g' => g'
            | .error _ => cur
          | .declareAttackers => mustApply cur cur.activePlayer (.declareAttackers #[])
          | .declareBlockers => mustApply cur ⟨1 - cur.activePlayer.idx⟩ (.declareBlockers #[])
          | _ => Idle.settle cur 10
        go next k
  go g fuel

private def testVanillaOneOneLtr : CardDef :=
  fromOracle [
    "Shire Scout LTR",
    "{W}",
    "Creature — Halfling",
    "1/1"
  ]

private def testVanillaTwoTwoLtr : CardDef :=
  fromOracle [
    "Bree Guard LTR",
    "{1}{W}",
    "Creature — Human",
    "2/2"
  ]

private def testVanillaThreeThreeLtr : CardDef :=
  fromOracle [
    "Troll Brute LTR",
    "{2}{G}",
    "Creature — Troll",
    "3/3"
  ]

private def testVanillaFourFourLtr : CardDef :=
  fromOracle [
    "Hill Giant LTR",
    "{3}{R}",
    "Creature — Giant",
    "4/4"
  ]

private def testRedFiveFiveLtr : CardDef :=
  fromOracle [
    "Red Dragon LTR",
    "{3}{R}{R}",
    "Creature — Dragon",
    "5/5"
  ]

private def testPlaneswalkerLtr : CardDef :=
  fromOracle [
    "Test Walker LTR",
    "{3}{W}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 4",
    "+1: You gain 1 life."
  ]

private def testReconfigureEquipLtr : CardDef :=
  fromOracle [
    "Cloudsteel Test LTR",
    "{2}{W}",
    "Artifact Creature — Equipment Kirin",
    "2/2",
    "Equipped creature gets +1/+1.",
    "Reconfigure {2}"
  ]

private def testEquipTwoLtr : CardDef :=
  fromOracle [
    "Iron Sword LTR",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+0.",
    "Equip {2}"
  ]

private def testEquipGreenLtr : CardDef :=
  fromOracle [
    "Elven Cloak LTR",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +0/+1.",
    "Equip {G}"
  ]

private def testEtbLifeArtLtr : CardDef :=
  fromOracle [
    "Healing Relic LTR",
    "{1}",
    "Artifact",
    "When this artifact enters, you gain 2 life."
  ]

private def testEntersCounterArtLtr : CardDef :=
  fromOracle [
    "Charge Relic LTR",
    "{1}",
    "Artifact",
    "This artifact enters with a +1/+1 counter on it."
  ]

private def testDrawTwoLtr : CardDef :=
  fromOracle [
    "Divination LTR",
    "{2}{U}",
    "Sorcery",
    "Draw two cards."
  ]

private def testGainThreeLtr : CardDef :=
  fromOracle [
    "Salve LTR",
    "{W}",
    "Instant",
    "You gain 3 life."
  ]

private def testUtilityLandLtr : CardDef :=
  fromOracle [
    "Shire Watchtower LTR",
    "Land",
    "{T}: Add {C}.",
    "{1}{W}, {T}: You gain 2 life."
  ]

private def testSpiderLtr : CardDef :=
  fromOracle [
    "Mirkwood Spider LTR",
    "{2}{G}",
    "Creature — Spider",
    "3/3"
  ]

private def testSpiritLtr : CardDef :=
  fromOracle [
    "Oath Spirit LTR",
    "{1}{W}",
    "Creature — Spirit",
    "2/2"
  ]

private def testElfTwoTwoLtr : CardDef :=
  fromOracle [
    "Lothlorien Scout LTR",
    "{1}{G}",
    "Creature — Elf",
    "2/2"
  ]

private def testColorlessArtLtr : CardDef :=
  fromOracle [
    "Stone Idol LTR",
    "{2}",
    "Artifact"
  ]

private def testNoLegLtr : CardDef :=
  fromOracle [
    "Mirror Helper LTR",
    "{2}",
    "Artifact",
    "The \"legend rule\" doesn't apply to permanents you control."
  ]

private def testDrawOneLtr : CardDef :=
  fromOracle [
    "Quick Draw LTR",
    "{U}",
    "Sorcery",
    "Draw a card."
  ]

private def testDestroyEnchLtr : CardDef :=
  fromOracle [
    "Disenchant Helper LTR",
    "{1}{W}",
    "Instant",
    "Destroy target enchantment."
  ]

private def testDestroyCreatLtr : CardDef :=
  fromOracle [
    "Murder Helper LTR",
    "{1}{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testGoblinTwoTwoLtr : CardDef :=
  fromOracle [
    "Moria Goblin LTR",
    "{1}{R}",
    "Creature — Goblin",
    "2/2"
  ]

private def testDamageBatchWatcherLtr : CardDef :=
  fromOracle [
    "Damage Batch Watcher LTR",
    "{2}",
    "Enchantment",
    "Whenever one or more creatures you control are dealt damage, draw a card."
  ]

private def testBloodMoonLtr : CardDef :=
  fromOracle [
    "Blood Moon LTR",
    "{2}{R}",
    "Enchantment",
    "Nonbasic lands are Mountains."
  ]

private def testLandGrantNonManaLtr : CardDef :=
  fromOracle [
    "Land Blessing LTR",
    "{1}{G}",
    "Enchantment",
    "Lands have \"{1}, {T}: You gain 3 life.\""
  ]

private def testTarmogoyfLtr : CardDef :=
  fromOracle [
    "Tarmogoyf LTR",
    "{1}{G}",
    "Creature — Lhurgoyf",
    "*/1+*",
    "Tarmogoyf LTR's power is equal to the number of card types among cards in all graveyards and its toughness is equal to that number plus 1."
  ]

private def testCallBlockerLtr : CardDef :=
  fromOracle [
    "Call Blocker LTR",
    "{W}",
    "Instant",
    "Create a 1/1 green Saproling creature token that's blocking target attacking creature."
  ]

private def testCallLegendaryBlockerLtr : CardDef :=
  fromOracle [
    "Call Legendary Blocker LTR",
    "{W}",
    "Instant",
    "Create Haldir, a legendary 1/1 white Soldier creature token that's blocking target attacking creature."
  ]

private def testInventorsAxeLtr : CardDef :=
  fromOracle [
    "Inventor's Axe LTR",
    "{R}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "Equip—Pay {E}{E}."
  ]

private def testDissectionToolsLtr : CardDef :=
  fromOracle [
    "Dissection Tools LTR",
    "{5}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2.",
    "Equip—Sacrifice a creature."
  ]

private def testSkyseersChariotLtr : CardDef :=
  fromOracle [
    "Skyseer's Chariot LTR",
    "{1}{W}",
    "Artifact — Vehicle",
    "3/3",
    "Flying",
    "As this Vehicle enters, choose a nonland card name.",
    "Activated abilities of sources with the chosen name cost {2} more to activate.",
    "Crew 2"
  ]

private def advanceToReplacementChoiceLtr (g : Game) (fuel : Nat) : Game :=
  match fuel with
  | 0 => g
  | n + 1 =>
    if g.over then g
    else match g.pending with
      | .chooseReplacement .. => g
      | .declareAttackers =>
        advanceToReplacementChoiceLtr (mustApply g g.activePlayer (.declareAttackers #[])) n
      | .declareBlockers =>
        advanceToReplacementChoiceLtr (mustApply g ⟨1 - g.activePlayer.idx⟩ (.declareBlockers #[])) n
      | _ =>
        match g.apply g.priority .pass with
        | .ok g' => advanceToReplacementChoiceLtr g' n
        | .error _ => g

private def ltrThreePlayerMain : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def passAllThree (g : Game) : Game :=
  let g1 := mustApply g g.priority .pass
  let g2 := mustApply g1 g1.priority .pass
  mustApply g2 g2.priority .pass

/-! ### 1. CR 701.54 (*The Ring tempts you*) & Call of the Ring (12833, 12890) -/

#guard
  -- 0 creatures -> theRingAbilities = 1, ringBearerId = none, Call of the Ring does NOT trigger (12890)
  let g0 := addPermanent ltrMain callOfTheRing ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (addToHand g0 birthdayEscape ⟨0⟩) ⟨0⟩ 1
  let esc := handCardNamed g0 ⟨0⟩ "Birthday Escape"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast esc.id)) ⟨0⟩ .pay) 20
  (gDone.player ⟨0⟩).theRingAbilities == 1 &&
    (gDone.player ⟨0⟩).ringBearerId == none &&
    (gDone.player ⟨0⟩).life == 20 &&
    (gDone.player ⟨0⟩).hand.size == 1

#guard
  -- 1 creature -> auto-choose Ring-bearer, Stage 1 makes it legendary; re-choosing SAME creature still triggers Call (12833)
  let g0 := addPermanent (addPermanent ltrMain callOfTheRing ⟨0⟩ ⟨0⟩) testVanillaOneOneLtr ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (addToHand (addToHand g0 birthdayEscape ⟨0⟩) birthdayEscape ⟨0⟩) ⟨0⟩ 2
  let esc1 := handCardNamed g0 ⟨0⟩ "Birthday Escape"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast esc1.id)) ⟨0⟩ .pay))
  -- Call of the Ring triggered: accept paying 2 life to draw a card
  let g1 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 20
  let scout1 := namedPermanent g1 "Shire Scout LTR"
  let stage1Ok :=
    (g1.player ⟨0⟩).theRingAbilities == 1 &&
    (g1.player ⟨0⟩).ringBearerId == some scout1.id &&
    g1.treatedAsLegendary scout1 &&
    (g1.player ⟨0⟩).life == 18
  -- Tempt a second time with same lone creature -> still triggers Call of the Ring (12833)
  let esc2 := handCardNamed g1 ⟨0⟩ "Birthday Escape"
  let g2 := passBoth (passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast esc2.id)) ⟨0⟩ .pay))
  let g2 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 20
  stage1Ok &&
    (g2.player ⟨0⟩).theRingAbilities == 2 &&
    (g2.player ⟨0⟩).ringBearerId == some scout1.id &&
    (g2.player ⟨0⟩).life == 16

#guard
  -- ≥2 creatures -> interactive Ring-bearer prompt; Stage 1 blocking restriction (greater power cannot block)
  let g0 := readyBfLtr (addPermanent (addPermanent (addPermanent (addPermanent ltrMain
    testVanillaOneOneLtr ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testVanillaTwoTwoLtr ⟨1⟩ ⟨1⟩) testVanillaOneOneLtr ⟨1⟩ ⟨1⟩)
  let g0 := withBlueMana (addToHand g0 birthdayEscape ⟨0⟩) ⟨0⟩ 1
  let esc := handCardNamed g0 ⟨0⟩ "Birthday Escape"
  let myScout := (g0.permanentsOf ⟨0⟩).find? (fun o => g0.name o == "Shire Scout LTR") |>.get!
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast esc.id)) ⟨0⟩ .pay)
  let prompted := match g1.pending with | .resolutionChoice ⟨0⟩ (.chooseObjects _) => true | _ => false
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[myScout.id])) 20
  let g3 := skipToPending g2 .declareAttackers 20
  let g4 := mustApply g3 ⟨0⟩ (.declareAttackers #[myScout.id])
  let g5 := skipToPending g4 .declareBlockers 20
  let rb := (g5.findObject? myScout.id).get!
  let oppOneOne := (g5.permanentsOf ⟨1⟩).find? (fun o => g5.name o == "Shire Scout LTR") |>.get!
  let oppTwoTwo := namedPermanent g5 "Bree Guard LTR"
  prompted &&
    g5.canBlock oppOneOne rb &&
    !g5.canBlock oppTwoTwo rb &&
    (g5.apply ⟨1⟩ (.declareBlockers #[(oppOneOne.id, rb.id)])).isOk &&
    isErrLtr (g5.apply ⟨1⟩ (.declareBlockers #[(oppTwoTwo.id, rb.id)]))

#guard
  -- Stage 2 (attack loot), Stage 3 (blocked -> sacrifice blocker at end of combat),
  -- Stage 4 (combat damage to player -> each opponent loses 3 life), & leaving battlefield clears ringBearerId
  let g0 := readyBfLtr (addPermanent (addPermanent ltrMain testVanillaThreeThreeLtr ⟨0⟩ ⟨0⟩) testVanillaTwoTwoLtr ⟨1⟩ ⟨1⟩)
  let troll := namedPermanent g0 "Troll Brute LTR"
  let guard := namedPermanent g0 "Bree Guard LTR"
  let g0 := setRingStageLtr g0 ⟨0⟩ 3 (some troll.id)
  let g0 := skipToPending g0 .declareAttackers 20
  let g1 := mustApply g0 ⟨0⟩ (.declareAttackers #[troll.id])
  -- Stage 2 attack trigger resolves -> draw 1, then choose 1 to discard
  let g2 := passBoth g1
  let handCardId := ((g2.player ⟨0⟩).hand[0]?).get!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[handCardId])) 20
  let stage2Looted := (g3.player ⟨0⟩).hand.isEmpty && !(g3.player ⟨0⟩).graveyard.isEmpty
  -- Opponent blocks 3/3 Ring-bearer with 2/2 (legal since 2 ≤ 3) -> Stage 3 triggers
  let g4 := skipToPending g3 .declareBlockers 20
  let g5 := mustApply g4 ⟨1⟩ (.declareBlockers #[(guard.id, troll.id)])
  -- Advance past combat; guard dies from combat damage or Stage 3 sacrifice at end of combat
  let g6 := Idle.settle (skipTo g5 .postcombatMain 60) 20
  -- Now test Stage 3 specifically with a surviving 0/4 blocker (not killed by 1/1 Ring-bearer)
  let wall04 : CardDef := fromOracle ["Test Wall 04", "{1}{W}", "Creature — Wall", "0/4", "Defender"]
  let gA := readyBfLtr (addPermanent (addPermanent ltrMain testVanillaOneOneLtr ⟨0⟩ ⟨0⟩) wall04 ⟨1⟩ ⟨1⟩)
  let sc := namedPermanent gA "Shire Scout LTR"
  let wl := namedPermanent gA "Test Wall 04"
  let gA := setRingStageLtr gA ⟨0⟩ 3 (some sc.id)
  let gA := skipToPending gA .declareAttackers 20
  let gA := passBoth (mustApply gA ⟨0⟩ (.declareAttackers #[sc.id]))
  let hcA := ((gA.player ⟨0⟩).hand[0]?).get!
  let gA := Idle.settle (mustApply gA ⟨0⟩ (.choosePermanents #[hcA])) 20
  let gA := skipToPending gA .declareBlockers 20
  let gA := mustApply gA ⟨1⟩ (.declareBlockers #[(wl.id, sc.id)])
  let gADone := Idle.settle (skipTo gA .postcombatMain 60) 20
  let stage3Sacrificed := !onBattlefield gADone "Test Wall 04"
  -- Stage 4: unblocked 1/1 Ring-bearer deals 1 combat damage -> opponent loses 1 + 3 = 4 life (life 16)
  let gB := readyBfLtr (addPermanent ltrMain testVanillaOneOneLtr ⟨0⟩ ⟨0⟩)
  let scB := namedPermanent gB "Shire Scout LTR"
  let gB := setRingStageLtr gB ⟨0⟩ 4 (some scB.id)
  let gB := skipToPending gB .declareAttackers 20
  let gB := passBoth (mustApply gB ⟨0⟩ (.declareAttackers #[scB.id]))
  let hcB := ((gB.player ⟨0⟩).hand[0]?).get!
  let gB := Idle.settle (mustApply gB ⟨0⟩ (.choosePermanents #[hcB])) 20
  let gB := skipToPending gB .declareBlockers 20
  let gB := mustApply gB ⟨1⟩ (.declareBlockers #[])
  let gBDone := Idle.settle (skipTo gB .postcombatMain 60) 20
  let stage4Ok := (gBDone.player ⟨1⟩).life == 16
  -- Leaving battlefield clears ringBearerId
  let gC := withRedMana (addToHand gBDone shock ⟨0⟩) ⟨0⟩ 1
  let shC := handCardNamed gC ⟨0⟩ "Shock"
  let gCDone := Idle.settle (mustApply (mustApply (mustApply gC ⟨0⟩ (.cast shC.id)) ⟨0⟩ (.target (.permanent scB.id))) ⟨0⟩ .pay) 20
  stage2Looted && !onBattlefield g6 "Bree Guard LTR" && stage3Sacrificed && stage4Ok &&
    (gCDone.player ⟨0⟩).ringBearerId == none

#guard
  -- Multiplayer CR 701.54a / CR 800.4: `.chooseRingBearer` redirect when players leave mid-prompt.
  let ringWatcher : CardDef :=
    fromOracle [
      "Ring Tempt Watcher LTR",
      "{1}{U}",
      "Enchantment",
      "Whenever the Ring tempts you, draw a card."
    ]
  -- Case A: P0 controls only 2 creatures owned by P2; P2 concedes while P0 is choosing a Ring-bearer
  -- during Birthday Escape -> P0 is STILL tempted (stage 1, no Ring-bearer), `ringTempted` event is
  -- recorded, and "Whenever the Ring tempts you" triggers!
  let gA0 := addPermanent (addPermanent (addPermanent ltrThreePlayerMain
    ringWatcher ⟨0⟩ ⟨0⟩) testVanillaOneOneLtr ⟨2⟩ ⟨0⟩) testVanillaTwoTwoLtr ⟨2⟩ ⟨0⟩
  let gA0 := withBlueMana (addToHand gA0 birthdayEscape ⟨0⟩) ⟨0⟩ 1
  let escA := handCardNamed gA0 ⟨0⟩ "Birthday Escape"
  let gA1 := passAllThree (mustApply (mustApply gA0 ⟨0⟩ (.cast escA.id)) ⟨0⟩ .pay)
  let promptA :=
    match gA1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .chooseRingBearer _, .. }) => true
    | _ => false
  let gA2 := Idle.settle (mustApply gA1 ⟨2⟩ .concede) 30
  let evRecordedA := gA2.events.any fun ev =>
    match ev.change with
    | .rules (.player (.ringTempted ⟨0⟩ none 1)) => true
    | _ => false
  let caseAOk :=
    promptA && (gA2.player ⟨0⟩).theRingAbilities == 1 && (gA2.player ⟨0⟩).ringBearerId == none &&
    evRecordedA && (gA2.player ⟨0⟩).hand.size == 2
  -- Case B: multi-player queue `#[⟨0⟩, ⟨1⟩]`: P0 controls 2 creatures owned by P2, P1 has 0 creatures;
  -- P2 concedes -> P0 is tempted with no Ring-bearer AND remaining player P1 is also tempted!
  let gB0 := addPermanent (addPermanent ltrThreePlayerMain
    testVanillaOneOneLtr ⟨2⟩ ⟨0⟩) testVanillaTwoTwoLtr ⟨2⟩ ⟨0⟩
  let gB1 := gB0.stepTemptWithRingPlayers #[⟨0⟩, ⟨1⟩]
  let gB2 := Idle.settle (mustApply gB1 ⟨2⟩ .concede) 30
  let caseBOk :=
    (gB2.player ⟨0⟩).theRingAbilities == 1 && (gB2.player ⟨0⟩).ringBearerId == none &&
    (gB2.player ⟨1⟩).theRingAbilities == 1 && (gB2.player ⟨1⟩).ringBearerId == none
  -- Case C: 1 candidate remains (owned by P0) after P2 concedes -> auto-selects P0's creature & continues to P1
  let gC0 := addPermanent (addPermanent ltrThreePlayerMain
    testVanillaOneOneLtr ⟨0⟩ ⟨0⟩) testVanillaTwoTwoLtr ⟨2⟩ ⟨0⟩
  let p0Scout := namedPermanent gC0 "Shire Scout LTR"
  let gC1 := gC0.stepTemptWithRingPlayers #[⟨0⟩, ⟨1⟩]
  let gC2 := Idle.settle (mustApply gC1 ⟨2⟩ .concede) 30
  let caseCOk :=
    (gC2.player ⟨0⟩).theRingAbilities == 1 && (gC2.player ⟨0⟩).ringBearerId == some p0Scout.id &&
    (gC2.player ⟨1⟩).theRingAbilities == 1
  -- Case D: choosing player P0 concedes during `stepTemptWithRingPlayers #[⟨0⟩, ⟨1⟩]` -> P1 is still tempted!
  let gD0 := addPermanent (addPermanent ltrThreePlayerMain
    testVanillaOneOneLtr ⟨0⟩ ⟨0⟩) testVanillaTwoTwoLtr ⟨0⟩ ⟨0⟩
  let gD1 := gD0.stepTemptWithRingPlayers #[⟨0⟩, ⟨1⟩]
  let gD2 := Idle.settle (mustApply gD1 ⟨0⟩ .concede) 30
  let caseDOk := (gD2.player ⟨1⟩).theRingAbilities == 1
  caseAOk && caseBOk && caseCOk && caseDOk

/-! ### 2. Aragorn, Company Leader -/

#guard
  let g0 := addPermanent (addPermanent ltrMain aragornCompanyLeader ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (addToHand g0 birthdayEscape ⟨0⟩) ⟨0⟩ 1
  let esc := handCardNamed g0 ⟨0⟩ "Birthday Escape"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- Cast Birthday Escape -> choose Grizzly Bears (other than Aragorn) as Ring-bearer
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast esc.id)) ⟨0⟩ .pay)
  let g2 := passBoth (mustApply g1 ⟨0⟩ (.choosePermanents #[bear.id]))
  -- Choose lifelink counter (index 3) on Aragorn -> triggers Aragorn's 2nd ability targeting Grizzly Bears
  let g3 := mustApply g2 ⟨0⟩ (.chooseMode 3)
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.target (.permanent bear.id))) 20
  let ara4 := namedPermanent g4 "Aragorn, Company Leader"
  let bear4 := namedPermanent g4 "Grizzly Bears"
  -- Now put TWO +1/+1 counters on Aragorn -> Aragorn's 2nd ability puts only ONE +1/+1 counter on Grizzly Bears
  let g5 := g4.addCounters ara4 .plusOnePlusOne 2
  let g5 := g5.receivePriority ⟨0⟩
  let g6 :=
    match g5.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply g5 ⟨0⟩ (.target (.permanent bear4.id))) 20
    | _ => Idle.settle g5 20
  let bear6 := namedPermanent g6 "Grizzly Bears"
  ara4.status.counterCount .lifelink == 1 &&
    bear4.status.counterCount .lifelink == 1 &&
    bear6.status.counterCount .plusOnePlusOne == 1

/-! ### 3. Bewitching Leechcraft -/

#guard
  let g0 := addPermanent ltrMain grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := addPermanent g0 bewitchingLeechcraft ⟨1⟩ ⟨1⟩
  let aura := namedPermanent g0 "Bewitching Leechcraft"
  let g0 := { g0 with objects := g0.objects.map fun (o : GameObject) =>
    if o.id == aura.id then { o with attachedTo := some bear.id } else o }
  -- Tap bear and give it 1 +1/+1 counter -> on next untap step it removes counter and untaps
  let g1 := g0.addCounters bear .plusOnePlusOne 1
  let g1 := { g1 with objects := g1.objects.map fun (o : GameObject) =>
    if o.id == bear.id then { o with status := { o.status with tapped := true } } else o }
  let g2 := advanceToPlayerMainLtr g1 ⟨0⟩ 200
  let bearAfter1 := namedPermanent g2 "Grizzly Bears"
  let untappedWithCounter := !bearAfter1.status.tapped && bearAfter1.status.counterCount .plusOnePlusOne == 0
  -- Now tap bear with 0 +1/+1 counters -> stays tapped on next untap step
  let g3 := { g2 with objects := g2.objects.map fun (o : GameObject) =>
    if o.id == bearAfter1.id then { o with status := { o.status with tapped := true } } else o }
  let g4 := advanceToPlayerMainLtr g3 ⟨0⟩ 200
  let bearAfter2 := namedPermanent g4 "Grizzly Bears"
  -- Verify `untapStepContinueObject` preserves already-applied Leechcraft instances across
  -- pauses, applies remaining instances, and still untaps `restIds`.
  let gR0 := addPermanent (addPermanent ltrMain grizzlyBears ⟨0⟩ ⟨0⟩) testVanillaTwoTwoLtr ⟨0⟩ ⟨0⟩
  let rBear := namedPermanent gR0 "Grizzly Bears"
  let rGuard := namedPermanent gR0 "Bree Guard LTR"
  let gR0 := addPermanent (addPermanent gR0 bewitchingLeechcraft ⟨1⟩ ⟨1⟩) bewitchingLeechcraft ⟨1⟩ ⟨1⟩
  let rAuras := (gR0.permanentsOf ⟨1⟩).filter (fun o => gR0.name o == "Bewitching Leechcraft")
  let rAuraIds := rAuras.map (·.id)
  let gR0 := { gR0 with objects := gR0.objects.map (fun (o : GameObject) =>
    if (rAuraIds.contains o.id) then { o with attachedTo := some rBear.id }
    else if o.id == rBear.id || o.id == rGuard.id then { o with status := { o.status with tapped := true } }
    else o) }
  let gR0 := gR0.addCounters rBear .plusOnePlusOne 1
  let rBearLive := (gR0.findObject? rBear.id).get!
  let rSpecs := gR0.untapStepReplacementSpecs rBearLive true
  let twoDistinctSpecs := rSpecs.size == 2 && rSpecs[0]!.id != rSpecs[1]!.id
  -- Resuming with instance #0 already applied and 1 remaining +1/+1 counter removes that counter
  -- for instance #1, untaps `rBear`, and untaps `rGuard`.
  let gR1 := gR0.untapStepContinueObject rBear.id #[rSpecs[0]!.id] (.turnBased .untapAll) #[rGuard.id]
  let rBearAfter := namedPermanent gR1 "Grizzly Bears"
  let rGuardAfter := namedPermanent gR1 "Bree Guard LTR"
  let resumeUntapped :=
    twoDistinctSpecs && !rBearAfter.status.tapped &&
    rBearAfter.status.counterCount .plusOnePlusOne == 0 && !rGuardAfter.status.tapped
  -- Two separate Bewitching Leechcraft copies + 1 +1/+1 counter: 1st removes it, 2nd fails -> stays tapped!
  let gTwo1 := addPermanent ltrMain grizzlyBears ⟨0⟩ ⟨0⟩
  let twoBear := namedPermanent gTwo1 "Grizzly Bears"
  let gTwo1 := addPermanent (addPermanent gTwo1 bewitchingLeechcraft ⟨1⟩ ⟨1⟩) bewitchingLeechcraft ⟨1⟩ ⟨1⟩
  let twoAuras := (gTwo1.permanentsOf ⟨1⟩).filter (fun o => gTwo1.name o == "Bewitching Leechcraft")
  let twoAuraIds := twoAuras.map (·.id)
  let gTwo1 := { gTwo1 with objects := gTwo1.objects.map (fun (o : GameObject) =>
    if (twoAuraIds.contains o.id) then { o with attachedTo := some twoBear.id }
    else if o.id == twoBear.id then { o with status := { o.status with tapped := true } }
    else o) }
  let gTwo1One := advanceToPlayerMainLtr (gTwo1.addCounters twoBear .plusOnePlusOne 1) ⟨0⟩ 200
  let bearTwoOne := namedPermanent gTwo1One "Grizzly Bears"
  let twoWithOneStaysTapped :=
    bearTwoOne.status.tapped && bearTwoOne.status.counterCount .plusOnePlusOne == 0
  -- Two separate Bewitching Leechcraft copies + 2 +1/+1 counters -> removes both and untaps!
  let gTwo2 := advanceToPlayerMainLtr (gTwo1.addCounters twoBear .plusOnePlusOne 2) ⟨0⟩ 200
  let bearTwoTwo := namedPermanent gTwo2 "Grizzly Bears"
  let twoWithTwoUntaps :=
    !bearTwoTwo.status.tapped && bearTwoTwo.status.counterCount .plusOnePlusOne == 0
  -- CR 616.1 ordering between Stun counter and Bewitching Leechcraft (0 +1/+1 counters):
  -- Controller gets `Pending.chooseReplacement` and can apply either first:
  -- Order A (Leechcraft first): stays tapped AND keeps the stun counter (no untap event left).
  -- Order B (Stun first): stays tapped AND removes the stun counter.
  let gStun0 := g0.addCounters bear .stun 1
  let gStun0 := { gStun0 with objects := gStun0.objects.map fun (o : GameObject) =>
    if o.id == bear.id then { o with status := { o.status with tapped := true } } else o }
  let gStunChoice := advanceToReplacementChoiceLtr gStun0 200
  let stunOrderingOk :=
    match gStunChoice.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      let stunId? := choices.find? (fun c => c.kind == .stunCounterUntap)
      let leechId? := choices.find? (fun c => match c.kind with | .untapStepRemoveCounterInstead .. => true | _ => false)
      match stunId?, leechId? with
      | some stunId, some leechId =>
        let gLeechFirst := skipTo (mustApply gStunChoice ⟨0⟩ (.chooseReplacement leechId)) .precombatMain 60
        let bLeech := namedPermanent gLeechFirst "Grizzly Bears"
        let gStunFirst := skipTo (mustApply gStunChoice ⟨0⟩ (.chooseReplacement stunId)) .precombatMain 60
        let bStun := namedPermanent gStunFirst "Grizzly Bears"
        bLeech.status.tapped && bLeech.status.stun == 1 &&
          bStun.status.tapped && bStun.status.stun == 0
      | _, _ => false
    | _ => false
  -- 16 copies of Bewitching Leechcraft + 16 +1/+1 counters: candidate-derived fuel bound
  -- removes all 16 counters and still records the final untap (15 counters stays tapped).
  let gSixteen0 := addPermanent ltrMain grizzlyBears ⟨0⟩ ⟨0⟩
  let bear16 := namedPermanent gSixteen0 "Grizzly Bears"
  let gSixteen0 := (List.range 16).foldl (fun g _ => addPermanent g bewitchingLeechcraft ⟨1⟩ ⟨1⟩) gSixteen0
  let auras16Ids := ((gSixteen0.permanentsOf ⟨1⟩).filter (fun o => gSixteen0.name o == "Bewitching Leechcraft")).map (·.id)
  let gSixteen0 := { gSixteen0 with objects := gSixteen0.objects.map (fun (o : GameObject) =>
    if (auras16Ids.contains o.id) then { o with attachedTo := some bear16.id }
    else if o.id == bear16.id then { o with status := { o.status with tapped := true } }
    else o) }
  let gSixteenUntap := advanceToPlayerMainLtr (gSixteen0.addCounters bear16 .plusOnePlusOne 16) ⟨0⟩ 200
  let bear16After := namedPermanent gSixteenUntap "Grizzly Bears"
  let sixteenWith16Untaps :=
    !bear16After.status.tapped && bear16After.status.counterCount .plusOnePlusOne == 0
  let gSixteenShort := advanceToPlayerMainLtr (gSixteen0.addCounters bear16 .plusOnePlusOne 15) ⟨0⟩ 200
  let bear15After := namedPermanent gSixteenShort "Grizzly Bears"
  let sixteenWith15StaysTapped :=
    bear15After.status.tapped && bear15After.status.counterCount .plusOnePlusOne == 0
  untappedWithCounter && bearAfter2.status.tapped && resumeUntapped &&
    twoWithOneStaysTapped && twoWithTwoUntaps && stunOrderingOk &&
    sixteenWith16Untaps && sixteenWith15StaysTapped

/-! ### 4. Faramir, Prince of Ithilien (12829) -/

#guard
  -- Faramir on player 0 triggers at player 0's end step, chooses player 1, and installs
  -- a delayed trigger for player 1's next end step:
  -- Case A: player 1 attacks player 0 -> player 0 creates 3 Human Soldiers (0 draws).
  let gStart := readyBfLtr (addPermanent (addPermanent ltrMain
    faramirPrinceOfIthilien ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let gStart := Idle.settle (skipTo gStart .end 60) 20
  let gTurn1 := advanceToPlayerMainLtr gStart ⟨1⟩ 120
  let bearA := namedPermanent gTurn1 "Grizzly Bears"
  let gA0 := skipToPending gTurn1 .declareAttackers 20
  let gA1 := mustApply gA0 ⟨1⟩ (.declareAttackers #[bearA.id])
  let gA2 := skipToPending gA1 .declareBlockers 20
  let gA3 := mustApply gA2 ⟨0⟩ (.declareBlockers #[])
  let gA := Idle.settle (skipTo gA3 .end 60) 20
  let attackedPlayerTokens := (gA.player ⟨0⟩).hand.isEmpty && countPermLtr gA ⟨0⟩ "Human Soldier" == 3
  -- Case B (12829): player 1 attacks player 0's PLANESWALKER -> did NOT attack player 0 -> player 0 draws 1 card!
  let gBStart := addPermanent gTurn1 testPlaneswalkerLtr ⟨0⟩ ⟨0⟩
  let pwB0 := namedPermanent gBStart "Test Walker LTR"
  let gBStart := gBStart.addCounters pwB0 .loyalty 4
  let bearB := namedPermanent gBStart "Grizzly Bears"
  let pwB := namedPermanent gBStart "Test Walker LTR"
  let gB0 := skipToPending gBStart .declareAttackers 20
  let gB1 := mustApply gB0 ⟨1⟩ (.declareAttackers #[bearB.id] none #[] #[some pwB.id])
  let gB2 := skipToPending gB1 .declareBlockers 20
  let gB3 := mustApply gB2 ⟨0⟩ (.declareBlockers #[])
  let gB := Idle.settle (skipTo gB3 .end 60) 20
  attackedPlayerTokens && (gB.player ⟨0⟩).hand.size == 1 && countPermLtr gB ⟨0⟩ "Human Soldier" == 0

/-! ### 5. Fires of Mount Doom (12908) -/

#guard
  let g0 := clearLibLtr (addPermanent ltrMain firesOfMountDoom ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := withRedMana (addToLibraryTop g0 mountain ⟨0⟩) ⟨0⟩ 3
  let fires := namedPermanent g0 "Fires of Mount Doom"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate fires.id 0)) ⟨0⟩ .pay) 20
  -- 12908: If you DON'T play the exiled card, 0 damage is dealt
  let gNotPlayed := Idle.settle (skipTo g1 .end 60) 20
  -- If you DO play the exiled land, Fires of Mount Doom deals 2 damage to each player
  let exMtn := (g1.objects.find? (fun o => o.zone == .exile && g1.name o == "Mountain")).get!
  let gPlayedLand := Idle.settle (mustApply g1 ⟨0⟩ (.playLand exMtn.id)) 20
  -- Also verify casting an exiled spell deals 2 damage to each player
  let gS0 := clearLibLtr (addPermanent ltrMain firesOfMountDoom ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gS0 := withRedMana (addToLibraryTop gS0 shock ⟨0⟩) ⟨0⟩ 4
  let firesS := namedPermanent gS0 "Fires of Mount Doom"
  let gS1 := Idle.settle (mustApply (mustApply gS0 ⟨0⟩ (.activate firesS.id 0)) ⟨0⟩ .pay) 20
  let exShock := (gS1.objects.find? (fun o => o.zone == .exile && gS1.name o == "Shock")).get!
  let gPlayedSpell := Idle.settle (mustApply (mustApply (mustApply gS1 ⟨0⟩ (.cast exShock.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 20
  (gNotPlayed.player ⟨0⟩).life == 20 && (gNotPlayed.player ⟨1⟩).life == 20 &&
    (gPlayedLand.player ⟨0⟩).life == 18 && (gPlayedLand.player ⟨1⟩).life == 18 &&
    (gPlayedSpell.player ⟨0⟩).life == 18 && (gPlayedSpell.player ⟨1⟩).life == 16

/-! ### 6. Forge Anew (12959) & Éowyn, Lady of Rohan (12958, 13027) -/

#guard
  -- Forge Anew: instant-speed equip on your turn + {0} first equip; does NOT apply to Reconfigure (12959)
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent ltrMain
    forgeAnew ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testEquipTwoLtr ⟨0⟩ ⟨0⟩) testReconfigureEquipLtr ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let sword := namedPermanent g0 "Iron Sword LTR"
  let kirin := namedPermanent g0 "Cloudsteel Test LTR"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  -- Put Shock on the stack (non-empty stack -> sorcery speed illegal)
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  -- Case A: Equip Iron Sword LTR at instant speed, offered optional {0} vs {2}; choose {0} (mode 0)!
  let gActA := mustApply g1 ⟨0⟩ (.activate sword.id 0)
  let offeredAltA :=
    match gActA.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.equipFreeAlt normalCost freeCost _)) =>
      normalCost == ManaCost.ofGeneric 2 && freeCost == ManaCost.zero
    | _ => false
  let g2 := Idle.settle (mustApply (mustApply gActA ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.permanent bear.id))) 20
  let swordAttached := (g2.findObject? sword.id).any (·.attachedTo == some bear.id)
  -- Case B: Controller may instead choose to pay the printed {2} equip cost (mode 1), and that
  -- activation STILL counts as the first equip activation this turn (2nd equip does NOT offer {0}).
  let gB0 := addPermanent (addPermanent (addPermanent (addPermanent ltrMain
    forgeAnew ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testEquipTwoLtr ⟨0⟩ ⟨0⟩) testEquipTwoLtr ⟨0⟩ ⟨0⟩
  let gB0 := gB0.addMana ⟨0⟩ .colorless 4
  let bearB := namedPermanent gB0 "Grizzly Bears"
  let swordsB := (gB0.permanentsOf ⟨0⟩).filter (fun o => gB0.name o == "Iron Sword LTR")
  let swB1 := swordsB[0]!
  let swB2 := swordsB[1]!
  let gBAct1 := mustApply gB0 ⟨0⟩ (.activate swB1.id 0)
  let gBPaid1 := Idle.settle
    (mustApply (mustApply (mustApply gBAct1 ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.permanent bearB.id))) ⟨0⟩ .pay) 20
  let paidPrintedOk :=
    (gBPaid1.player ⟨0⟩).manaPool.total == 2 &&
    (gBPaid1.findObject? swB1.id).any (·.attachedTo == some bearB.id)
  -- Second equip activation this turn goes straight to chooseTargets (no {0} offer) and costs {2}
  let gBAct2 := mustApply gBPaid1 ⟨0⟩ (.activate swB2.id 0)
  let secondNoFreeOffer := gBAct2.pending == .chooseTargets ⟨0⟩
  let gBPaid2 := Idle.settle (mustApply (mustApply gBAct2 ⟨0⟩ (.target (.permanent bearB.id))) ⟨0⟩ .pay) 20
  let secondPaidOk :=
    secondNoFreeOffer && (gBPaid2.player ⟨0⟩).manaPool.total == 0 &&
    (gBPaid2.findObject? swB2.id).any (·.attachedTo == some bearB.id)
  -- Case C: Nonmana equip cost (*Inventor's Axe* `Equip—Pay {E}{E}`) with 0 energy:
  -- Forge Anew allows beginning activation (`canActivate` + `hasGameStatePriorityAction`),
  -- offers `{0}` vs printed `Pay {E}{E}`, and choosing `{0}` attaches with 0 energy spent;
  -- choosing printed cost with 0 energy reverses cleanly; 2nd equip with 0 energy is illegal;
  -- choosing printed cost with 2 energy spends `{E}{E}` and still counts as the 1st equip.
  let gInv0 := addPermanent (addPermanent (addPermanent (addPermanent ltrMain
    forgeAnew ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testInventorsAxeLtr ⟨0⟩ ⟨0⟩) testInventorsAxeLtr ⟨0⟩ ⟨0⟩
  let bearInv := namedPermanent gInv0 "Grizzly Bears"
  let axesInv := (gInv0.permanentsOf ⟨0⟩).filter (fun o => gInv0.name o == "Inventor's Axe LTR")
  let axe1 := axesInv[0]!
  let axe2 := axesInv[1]!
  let axeAb := (gInv0.activatedAbilitiesOf axe1)[0]!
  let invCanActivateZeroE :=
    gInv0.canActivate ⟨0⟩ axe1 axeAb (idx? := some 0) && gInv0.hasGameStatePriorityAction ⟨0⟩
  let gInvAct := mustApply gInv0 ⟨0⟩ (.activate axe1.id 0)
  let invOfferedAlt :=
    match gInvAct.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.equipFreeAlt _ freeCost printedCost)) =>
      freeCost == ManaCost.zero && !printedCost.fixedPlayerCounterCosts.isEmpty
    | _ => false
  let gInvFree := Idle.settle
    (mustApply (mustApply gInvAct ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.permanent bearInv.id))) 20
  let invFreeAttached :=
    (gInvFree.findObject? axe1.id).any (·.attachedTo == some bearInv.id) &&
    (gInvFree.player ⟨0⟩).counterCount .energy == 0 &&
    isErrLtr (gInvFree.apply ⟨0⟩ (.activate axe2.id 0))
  let invPrintedZeroReverted :=
    match (gInvAct.apply ⟨0⟩ (.chooseMode 1)).bind fun g' =>
        g'.apply ⟨0⟩ (.target (.permanent bearInv.id)) with
    | .ok gRev => gRev.stack.isEmpty && !(gRev.findObject? axe1.id).any (·.attachedTo == some bearInv.id)
    | .error _ => true
  let gInv2E := gInv0.record (GameEvent.playerCounters gInv0.turnNumber ⟨0⟩ .energy (.put 2)
    (cause := .gameRule .continuousEffect))
  let gInvAct2E := mustApply gInv2E ⟨0⟩ (.activate axe1.id 0)
  let gInvPaid2E := Idle.settle
    (mustApply (mustApply gInvAct2E ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.permanent bearInv.id))) 20
  let invPrinted2EOk :=
    (gInvPaid2E.findObject? axe1.id).any (·.attachedTo == some bearInv.id) &&
    (gInvPaid2E.player ⟨0⟩).counterCount .energy == 0 &&
    isErrLtr (gInvPaid2E.apply ⟨0⟩ (.activate axe2.id 0))
  -- Case D: Nonmana sacrifice equip cost (*Dissection Tools* `Equip—Sacrifice a creature`)
  -- with Forge Anew and only 1 creature: choosing `{0}` attaches without sacrificing the creature!
  let gDis0 := addPermanent (addPermanent (addPermanent ltrMain
    forgeAnew ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testDissectionToolsLtr ⟨0⟩ ⟨0⟩
  let bearDis := namedPermanent gDis0 "Grizzly Bears"
  let toolsDis := namedPermanent gDis0 "Dissection Tools LTR"
  let gDisAct := mustApply gDis0 ⟨0⟩ (.activate toolsDis.id 0)
  let disOfferedAlt :=
    match gDisAct.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.equipFreeAlt _ freeCost _)) => freeCost == ManaCost.zero
    | _ => false
  let gDisFree := Idle.settle
    (mustApply (mustApply gDisAct ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.permanent bearDis.id))) 20
  let disFreeOk :=
    disOfferedAlt && onBattlefield gDisFree "Grizzly Bears" &&
    (gDisFree.findObject? toolsDis.id).any (·.attachedTo == some bearDis.id)
  -- Case E: Mana surcharge (*Skyseer's Chariot* naming *Inventor's Axe*) combined with
  -- Forge Anew and a nonmana equip cost (`Equip—Pay {E}{E}`):
  -- The prompt, error, and log show `{2}` vs `{2}, Pay {E}{E}`; mode 0 pays `{2}` with 0 energy;
  -- mode 1 logs `{2}, Pay {E}{E}` and pays both `{2}` and `{E}{E}`.
  let gSurSetup := addPermanent (addPermanent (addPermanent ltrMain
    forgeAnew ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testInventorsAxeLtr ⟨0⟩ ⟨0⟩
  let gSurSetup := withWhiteMana (addToHand gSurSetup testSkyseersChariotLtr ⟨0⟩) ⟨0⟩ 2
  let chariotCard := handCardNamed gSurSetup ⟨0⟩ "Skyseer's Chariot LTR"
  let gSurCast := mustApply (mustApply gSurSetup ⟨0⟩ (.cast chariotCard.id)) ⟨0⟩ .pay
  let gSurName := mustApply (mustApply gSurCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gSur0 := Idle.settle (mustApply gSurName ⟨0⟩ (.chooseName "Inventor's Axe LTR")) 40
  let gSur0 := gSur0.addMana ⟨0⟩ .colorless 2
  let gSur0 := gSur0.record (GameEvent.playerCounters gSur0.turnNumber ⟨0⟩ .energy (.put 2)
    (cause := .gameRule .continuousEffect))
  let bearSur := namedPermanent gSur0 "Grizzly Bears"
  let axeSur := namedPermanent gSur0 "Inventor's Axe LTR"
  let gSurAct := mustApply gSur0 ⟨0⟩ (.activate axeSur.id 0)
  let surPromptOk :=
    match gSurAct.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.equipFreeAlt normalCost freeCost printedCost)) =>
      let fmt := OptionChoiceKind.formatEquipCost normalCost printedCost
      let promptLog := gSurAct.log.back?.getD ""
      let errMsg := match gSurAct.apply ⟨0⟩ (.chooseMode 9) with | .error e => e | .ok _ => ""
      let hybridCost : CostSpec :=
        { items := #[.mana (ManaCost.ofGeneric 1), .payPlayerCounters (.count (.const 2)) .energy] }
      let xHybridCost : CostSpec :=
        { items := #[.mana { symbols := #[.x] }, .payPlayerCounters (.count (.const 2)) .energy] }
      normalCost == ManaCost.ofGeneric 2 && freeCost == ManaCost.ofGeneric 2 &&
        fmt == "{2}, Pay {E}{E}" &&
        OptionChoiceKind.formatEquipCost (ManaCost.ofGeneric 3) hybridCost == "{3}, Pay {E}{E}" &&
        OptionChoiceKind.formatEquipCost ManaCost.zero hybridCost == "Pay {E}{E}" &&
        OptionChoiceKind.formatEquipCost { symbols := #[.x] } xHybridCost == "{X}, Pay {E}{E}" &&
        promptLog.contains "{2} (mode 0)" && promptLog.contains "{2}, Pay {E}{E} (mode 1)" &&
        errMsg.contains "{2} (mode 0 / accept) or {2}, Pay {E}{E} (mode 1 / decline)"
    | _ => false
  let gSurFree := Idle.settle
    (mustApply (mustApply (mustApply gSurAct ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.permanent bearSur.id))) ⟨0⟩ .pay) 20
  let surFreeOk :=
    (gSurFree.findObject? axeSur.id).any (·.attachedTo == some bearSur.id) &&
    (gSurFree.player ⟨0⟩).manaPool.total == 0 &&
    (gSurFree.player ⟨0⟩).counterCount .energy == 2
  let gSurChoosePrinted := mustApply gSurAct ⟨0⟩ (.chooseMode 1)
  let surPrintedLogOk := gSurChoosePrinted.log.any (fun s => s.contains "chooses printed equip cost {2}, Pay {E}{E}")
  let gSurPrinted := Idle.settle
    (mustApply (mustApply gSurChoosePrinted ⟨0⟩ (.target (.permanent bearSur.id))) ⟨0⟩ .pay) 20
  let surPrintedOk :=
    surPrintedLogOk &&
    (gSurPrinted.findObject? axeSur.id).any (·.attachedTo == some bearSur.id) &&
    (gSurPrinted.player ⟨0⟩).manaPool.total == 0 &&
    (gSurPrinted.player ⟨0⟩).counterCount .energy == 0
  -- Case F: `isProposalPromptFor` / `clearAbortedProposalPromptInFrame` recognize `.equipFreeAlt`
  -- (and `.mutateCost`) so saved proposal prompts are dropped when a departing player aborts them.
  let equipPend0 : Pending :=
    .resolutionChoice ⟨0⟩ (.chooseOption (.equipFreeAlt (ManaCost.ofGeneric 2) ManaCost.zero {}))
  let equipPend1 : Pending :=
    .resolutionChoice ⟨1⟩ (.chooseOption (.equipFreeAlt (ManaCost.ofGeneric 2) ManaCost.zero {}))
  let mutatePend0 : Pending :=
    .resolutionChoice ⟨0⟩ (.chooseOption (.mutateCost #[]))
  let proposalPromptCleanOk :=
    Game.isProposalPromptFor ⟨0⟩ equipPend0 &&
    !Game.isProposalPromptFor ⟨0⟩ equipPend1 &&
    Game.isProposalPromptFor ⟨0⟩ mutatePend0 &&
    (Game.clearAbortedProposalPromptInFrame ⟨0⟩ (.work (.restorePending equipPend0 none #[] false)) ==
      .work (.restorePending .none none #[] false))
  -- Reconfigure CANNOT be activated at instant speed with Forge Anew (12959), nor made free {0}
  let reconfErr := isErrLtr (g1.apply ⟨0⟩ (.activate kirin.id 0))
  let reconfAb := (g0.activatedAbilitiesOf kirin)[0]!
  let forgeReconfCostOk := g0.activationManaCost ⟨0⟩ reconfAb (some kirin) == ManaCost.ofGeneric 2
  -- Éowyn, Lady of Rohan: reduces generic equip {2} -> {1}, does NOT reduce {G} (13027) or Reconfigure {2} (12958)
  let gE := addPermanent (addPermanent (addPermanent (addPermanent ltrMain
    eowynLadyOfRohan ⟨0⟩ ⟨0⟩) testEquipTwoLtr ⟨0⟩ ⟨0⟩) testEquipGreenLtr ⟨0⟩ ⟨0⟩) testReconfigureEquipLtr ⟨0⟩ ⟨0⟩
  let gE := gE.addMana ⟨0⟩ .colorless 1
  let bearE := namedPermanent gE "Éowyn, Lady of Rohan"
  let swE := namedPermanent gE "Iron Sword LTR"
  let clE := namedPermanent gE "Elven Cloak LTR"
  let kiE := namedPermanent gE "Cloudsteel Test LTR"
  let swCostOk := gE.activationManaCost ⟨0⟩ ((gE.activatedAbilitiesOf swE)[0]!) (some swE) == ManaCost.ofGeneric 1
  let clCostOk := gE.activationManaCost ⟨0⟩ ((gE.activatedAbilitiesOf clE)[0]!) (some clE) == ManaCost.ofColor .green
  let kiCostOk := gE.activationManaCost ⟨0⟩ ((gE.activatedAbilitiesOf kiE)[0]!) (some kiE) == ManaCost.ofGeneric 2
  let gE1 := Idle.settle (mustApply (mustApply (mustApply gE ⟨0⟩ (.activate swE.id 0)) ⟨0⟩ (.target (.permanent bearE.id))) ⟨0⟩ .pay) 20
  -- Per CR 730.1, attempting to pay {G} or {2} with only {C} reverses the activation (stack stays empty)
  let cloakReverted :=
    match (gE.apply ⟨0⟩ (.activate clE.id 0)).bind fun g' =>
        (g'.apply ⟨0⟩ (.target (.permanent bearE.id))).bind fun g'' => g''.apply ⟨0⟩ .pay with
    | .ok gRev => gRev.stack.isEmpty
    | .error _ => true
  let kirinReverted :=
    match (gE.apply ⟨0⟩ (.activate kiE.id 0)).bind fun g' =>
        (g'.apply ⟨0⟩ (.target (.permanent bearE.id))).bind fun g'' => g''.apply ⟨0⟩ .pay with
    | .ok gRev => gRev.stack.isEmpty
    | .error _ => true
  offeredAltA && swordAttached && paidPrintedOk && secondPaidOk &&
    invCanActivateZeroE && invOfferedAlt && invFreeAttached && invPrintedZeroReverted &&
    invPrinted2EOk && disFreeOk && surPromptOk && surFreeOk && surPrintedOk && proposalPromptCleanOk && reconfErr && forgeReconfCostOk && swCostOk && clCostOk && kiCostOk &&
    (gE1.findObject? swE.id).any (·.attachedTo == some bearE.id) &&
    cloakReverted && kirinReverted

/-! ### 7. Frodo, Determined Hero -/

#guard
  -- Prevents damage during YOUR turn, NOT during opponent's turn
  let g0 := addPermanent ltrMain frodoDeterminedHero ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨1⟩) ⟨1⟩ 1
  let frodo := namedPermanent g0 "Frodo, Determined Hero"
  -- Your turn: pass priority to opponent, opponent casts Lightning Bolt at Frodo -> prevented!
  let g1 := mustApply g0 ⟨0⟩ .pass
  let bolt := handCardNamed g1 ⟨1⟩ "Lightning Bolt"
  let gYourTurn := Idle.settle (mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent frodo.id))) ⟨1⟩ .pay) 20
  let survivedYourTurn := onBattlefield gYourTurn "Frodo, Determined Hero"
  -- Opponent's turn: opponent casts Lightning Bolt at Frodo -> NOT prevented -> Frodo dies!
  let gOpp := advanceToPlayerMainLtr g0 ⟨1⟩ 180
  let gOpp := withRedMana (addToHand gOpp lightningBolt ⟨1⟩) ⟨1⟩ 1
  let boltOpp := handCardNamed gOpp ⟨1⟩ "Lightning Bolt"
  let frodoOpp := namedPermanent gOpp "Frodo, Determined Hero"
  let gOppDone := Idle.settle (mustApply (mustApply (mustApply gOpp ⟨1⟩ (.cast boltOpp.id)) ⟨1⟩ (.target (.permanent frodoOpp.id))) ⟨1⟩ .pay) 20
  survivedYourTurn && !onBattlefield gOppDone "Frodo, Determined Hero"

/-! ### 8. Frodo, Sauron's Bane (12852, 12938, 12996) -/

#guard
  -- Progress Citizen -> Scout -> Rogue, then combat damage at 4+ Ring temptations makes opponent lose
  let g0 := readyBfLtr (addPermanent ltrMain frodoSauronsBane ⟨0⟩ ⟨0⟩)
  let g0 := withWhiteMana (withBlackMana g0 ⟨0⟩ 3) ⟨0⟩ 2
  let frodo := namedPermanent g0 "Frodo, Sauron's Bane"
  -- Activate {W}{W}: Citizen -> Scout 2/3
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate frodo.id 0)) ⟨0⟩ .pay) 20
  let f1 := namedPermanent g1 "Frodo, Sauron's Bane"
  let isScout := g1.hasSubtype f1 .scout && !g1.hasSubtype f1 .citizen && g1.snapshotPower f1 == 2 && g1.snapshotToughness f1 == 3
  -- Activate {B}{B}{B}: Scout -> Rogue with lifelink
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate f1.id 1)) ⟨0⟩ .pay) 20
  let f2 := namedPermanent g2 "Frodo, Sauron's Bane"
  let isRogue := g2.hasSubtype f2 .rogue && g2.hasSimpleKeyword f2 .lifelink
  -- Tempted 4 times -> combat damage makes opponent lose the game!
  let g3 := (List.range 4).foldl (fun acc i =>
    acc.record (GameEvent.ringTempted acc.turnNumber ⟨0⟩ none (i + 1))) g2
  let g3 := skipToPending g3 .declareAttackers 20
  let g4 := mustApply g3 ⟨0⟩ (.declareAttackers #[f2.id])
  let g5 := skipToPending g4 .declareBlockers 20
  let g6 := mustApply g5 ⟨1⟩ (.declareBlockers #[])
  let gDone := Idle.settle (passBoth (passBoth g6)) 20
  isScout && isRogue && gDone.over && (gDone.player ⟨1⟩).lost

/-! ### 9. Gandalf the White (12854, 12922, 12932, 12948) -/

#guard
  -- Artifact ETB trigger triggers TWICE with 1 Gandalf, THREE times with 2 Gandalfs (12922),
  -- and replacement effect (enters with +1/+1 counter) is NOT doubled (12948)
  let g0 := addPermanent ltrMain gandalfTheWhite ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (g0.addMana ⟨0⟩ .colorless 2) testEtbLifeArtLtr ⟨0⟩) testEntersCounterArtLtr ⟨0⟩
  let relic := handCardNamed g0 ⟨0⟩ "Healing Relic LTR"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast relic.id)) ⟨0⟩ .pay) 20
  let oneGandalfLife := (g1.player ⟨0⟩).life == 24
  let charge := handCardNamed g1 ⟨0⟩ "Charge Relic LTR"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast charge.id)) ⟨0⟩ .pay) 20
  let replNotDoubled := (namedPermanent g2 "Charge Relic LTR").status.counterCount .plusOnePlusOne == 1
  -- Two Gandalfs -> triggers THREE times (+6 life, not +8) (12922)
  let g3 := addPermanent (addPermanent (addPermanent ltrMain testNoLegLtr ⟨0⟩ ⟨0⟩)
    gandalfTheWhite ⟨0⟩ ⟨0⟩) gandalfTheWhite ⟨0⟩ ⟨0⟩
  let g3 := addToHand (g3.addMana ⟨0⟩ .colorless 1) testEtbLifeArtLtr ⟨0⟩
  let r3 := handCardNamed g3 ⟨0⟩ "Healing Relic LTR"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast r3.id)) ⟨0⟩ .pay) 20
  oneGandalfLife && replNotDoubled && (g4.player ⟨0⟩).life == 26

/-! ### 10. Gollum, Scheming Guide (12919, 13021) -/

#guard
  -- Case A: Guessed right -> reveals card (13021) and removes Gollum from combat
  let g0 := clearLibLtr (readyBfLtr (addPermanent (addPermanent ltrMain
    gollumSchemingGuide ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)) ⟨0⟩
  let g0 := addToLibraryTop g0 forest ⟨0⟩
  let g0 := skipToPending g0 .declareAttackers 20
  let gollum := namedPermanent g0 "Gollum, Scheming Guide"
  let g1 := passBoth (mustApply g0 ⟨0⟩ (.declareAttackers #[gollum.id]))
  -- Choose "land" (0); opponent guesses "yes" (0) -> guessed right -> removed from combat
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  let gA := Idle.settle (mustApply g2 ⟨1⟩ (.chooseMode 0)) 20
  let gollumA := namedPermanent gA "Gollum, Scheming Guide"
  let revealedA := gA.events.any fun e => match e.change with | .rules (.player (.revealed _ _)) => true | _ => false
  let rightRemoved := revealedA && !gollumA.status.attacking && (gA.player ⟨0⟩).hand.isEmpty
  -- Case B: Guessed wrong -> draws a card and Gollum can't be blocked
  let gB := Idle.settle (mustApply g2 ⟨1⟩ (.chooseMode 1)) 20
  let gollumB := namedPermanent gB "Gollum, Scheming Guide"
  let oppBearB := namedPermanent gB "Grizzly Bears"
  let wrongDrew := gollumB.status.attacking && (gB.player ⟨0⟩).hand.size == 1 && !gB.canBlock oppBearB gollumB
  -- Case C (12919): Empty library -> opponent's guess is ALWAYS wrong -> draw from empty library -> lose game!
  let gE0 := clearLibLtr (readyBfLtr (addPermanent ltrMain gollumSchemingGuide ⟨0⟩ ⟨0⟩)) ⟨0⟩
  let gE0 := skipToPending gE0 .declareAttackers 20
  let gollumE := namedPermanent gE0 "Gollum, Scheming Guide"
  let gE1 := passBoth (mustApply gE0 ⟨0⟩ (.declareAttackers #[gollumE.id]))
  let gE2 := mustApply gE1 ⟨0⟩ (.chooseMode 0)
  let gE := Idle.settle (mustApply gE2 ⟨1⟩ (.chooseMode 0)) 20
  -- Case D (multiplayer CR 608.2d): with two opponents, Gollum's controller chooses WHICH opponent guesses
  let gM0 := clearLibLtr (readyBfLtr (addPermanent ltrThreePlayerMain gollumSchemingGuide ⟨0⟩ ⟨0⟩)) ⟨0⟩
  let gM0 := addToLibraryTop gM0 forest ⟨0⟩
  let gM0 := skipToPending gM0 .declareAttackers 30
  let gollumM := namedPermanent gM0 "Gollum, Scheming Guide"
  let gM1 := passAllThree (mustApply gM0 ⟨0⟩ (.declareAttackers #[gollumM.id]))
  -- Player 0 chooses "land" (0) -> prompted to choose which opponent guesses
  let gM2 := mustApply gM1 ⟨0⟩ (.chooseMode 0)
  let askedOppChoice :=
    match gM2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.gollumChooseOpponent ⟨0⟩ true opps)) =>
      opps.size == 2 && opps.contains ⟨1⟩ && opps.contains ⟨2⟩
    | _ => false
  -- Player 0 picks opponent ⟨2⟩ (second opponent, mode 1) -> opponent ⟨2⟩ (not ⟨1⟩) is prompted to guess!
  let gM3 := mustApply gM2 ⟨0⟩ (.chooseMode 1)
  let opp2Prompted :=
    match gM3.pending with
    | .resolutionChoice ⟨2⟩ (.chooseOption (.gollumOppGuess ⟨0⟩ true)) => true
    | _ => false
  let gM4 := Idle.settle (mustApply gM3 ⟨2⟩ (.chooseMode 1)) 20
  let multiOk := askedOppChoice && opp2Prompted && (gM4.player ⟨0⟩).hand.size == 1
  rightRemoved && wrongDrew && gE.over && (gE.player ⟨0⟩).lost && multiOk

/-! ### 11. Grishnákh, Brash Instigator (13010) -/

#guard
  let g0 := addPermanent ltrMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) grishnakhBrashInstigator ⟨0⟩) ⟨0⟩ 1
  let grish := handCardNamed g0 ⟨0⟩ "Grishnákh, Brash Instigator"
  let oppBear := namedPermanent g0 "Grizzly Bears"
  -- Cast Grishnákh -> ETB amasses Orcs 2 (2/2 Army) -> reflexive trigger targets opp's 2/2 Grizzly Bears (13010)
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast grish.id)) ⟨0⟩ .pay))
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent oppBear.id))) 20
  let stolenBear := namedPermanent gDone "Grizzly Bears"
  -- 13010 LKI: if the amassed 2/2 Army dies in response to the reflexive trigger, its LKI power (2) keeps the 2/2 target legal!
  let gLki1 := mustApply g1 ⟨0⟩ (.target (.permanent oppBear.id))
  let armyLki := namedPermanent gLki1 "Orc Army"
  let gLki2 := withRedMana (addToHand gLki1 lightningBolt ⟨1⟩) ⟨1⟩ 1
  let boltLki := handCardNamed gLki2 ⟨1⟩ "Lightning Bolt"
  let gLki3 := mustApply gLki2 ⟨0⟩ .pass
  let gLkiDone := Idle.settle (mustApply (mustApply (mustApply gLki3 ⟨1⟩ (.cast boltLki.id)) ⟨1⟩ (.target (.permanent armyLki.id))) ⟨1⟩ .pay) 20
  let stolenLki := namedPermanent gLkiDone "Grizzly Bears"
  hasPermLtr gDone ⟨0⟩ "Orc Army" &&
    gDone.controlledBy stolenBear ⟨0⟩ &&
    gDone.hasSimpleKeyword stolenBear .haste &&
    !hasPermLtr gLkiDone ⟨0⟩ "Orc Army" &&
    gLkiDone.controlledBy stolenLki ⟨0⟩ &&
    gLkiDone.hasSimpleKeyword stolenLki .haste

/-! ### 12. Hew the Entwood (12826, 13023) -/

#guard
  let g0 := clearLibLtr (addPermanent (addPermanent ltrMain mountain ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 testColorlessArtLtr ⟨0⟩) plains ⟨0⟩
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) hewTheEntwood ⟨0⟩) ⟨0⟩ 2
  let hew := handCardNamed g0 ⟨0⟩ "Hew the Entwood"
  let mtn := namedPermanent g0 "Mountain"
  let fst := namedPermanent g0 "Forest"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast hew.id)) ⟨0⟩ .pay)
  -- Sacrifice both lands on resolution (13023)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[mtn.id, fst.id])
  let artId := (g2.objects.find? (fun o => g2.name o == "Stone Idol LTR")).get!.id
  let plnId := (g2.objects.find? (fun o => g2.name o == "Plains")).get!.id
  let gDone := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[artId, plnId])) 20
  let idol := namedPermanent gDone "Stone Idol LTR"
  let pln := namedPermanent gDone "Plains"
  -- Nonland enters UNTAPPED, land enters TAPPED
  !idol.status.tapped && pln.status.tapped && !onBattlefield gDone "Mountain" && !onBattlefield gDone "Forest"

/-! ### 13. Isildur's Fateful Strike (12928, 12943, 13001) -/

#guard
  -- 13001: Cannot cast without controlling a legendary creature or planeswalker
  let g0 := addPermanent ltrMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) isildursFatefulStrike ⟨0⟩) ⟨0⟩ 2
  let strike0 := handCardNamed g0 ⟨0⟩ "Isildur's Fateful Strike"
  let cantCast := isErrLtr (g0.apply ⟨0⟩ (.cast strike0.id))
  -- Add a legendary creature (and 6 cards to opponent's hand) -> CAN cast, destroys creature, opponent exiles 2 cards
  let g1 := addPermanent g0 frodoDeterminedHero ⟨0⟩ ⟨0⟩
  let g1 := addToHand (addToHand (addToHand (addToHand (addToHand (addToHand g1
    forest ⟨1⟩) forest ⟨1⟩) forest ⟨1⟩) forest ⟨1⟩) forest ⟨1⟩) forest ⟨1⟩
  let strike1 := handCardNamed g1 ⟨0⟩ "Isildur's Fateful Strike"
  let oppBear := namedPermanent g1 "Grizzly Bears"
  let g2 := passBoth (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast strike1.id)) ⟨0⟩ (.target (.permanent oppBear.id))) ⟨0⟩ .pay)
  let h1 := (g2.player ⟨1⟩).hand
  let gDone := Idle.settle (mustApply g2 ⟨1⟩ (.choosePermanents #[h1[0]!, h1[1]!])) 20
  cantCast && !onBattlefield gDone "Grizzly Bears" && (gDone.player ⟨1⟩).hand.size == 4

/-! ### 14. Long List of the Ents -/

#guard
  let g0 := withGreenMana (addToHand ltrMain longListOfTheEnts ⟨0⟩) ⟨0⟩ 1
  let ll := handCardNamed g0 ⟨0⟩ "Long List of the Ents"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ll.id)) ⟨0⟩ .pay))
  -- Chapter I: note Elf
  let elfIdx :=
    match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.subtype types ..)) =>
      (types.findIdx? (· == .elf)).getD 0
    | _ => 0
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode elfIdx)) 20
  -- Cast an Elf creature spell -> enters with a +1/+1 counter!
  let g3 := withGreenMana (addToHand (g2.addMana ⟨0⟩ .colorless 1) testElfTwoTwoLtr ⟨0⟩) ⟨0⟩ 1
  let elfCard := handCardNamed g3 ⟨0⟩ "Lothlorien Scout LTR"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast elfCard.id)) ⟨0⟩ .pay) 20
  let elfPerm := namedPermanent g4 "Lothlorien Scout LTR"
  -- Chapter II: Elf is excluded from available options; choose Goblin
  let saga4 := namedPermanent g4 "Long List of the Ents"
  let g5 := passBoth ((g4.addLoreCounters saga4 1).receivePriority ⟨0⟩)
  let (elfExcluded, gobIdx) :=
    match g5.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.subtype types ..)) =>
      (!types.contains CardSubtype.elf, (types.findIdx? (· == CardSubtype.goblin)).getD 0)
    | _ => (false, 0)
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ (.chooseMode gobIdx)) 20
  let saga6 := namedPermanent g6 "Long List of the Ents"
  -- LKI edge case: if Long List of the Ents is destroyed while Chapter II is on the stack,
  -- Chapter II still excludes previously noted Elf via LKI `notedCreatureTypes`!
  let gLki0 := (g4.addLoreCounters saga4 1).receivePriority ⟨0⟩
  let gLki0 := withWhiteMana (addToHand (gLki0.addMana ⟨0⟩ .colorless 1) testDestroyEnchLtr ⟨0⟩) ⟨0⟩ 1
  let disench := handCardNamed gLki0 ⟨0⟩ "Disenchant Helper LTR"
  let gLki1 := passBoth (mustApply (mustApply (mustApply gLki0 ⟨0⟩ (.cast disench.id)) ⟨0⟩ (.target (.permanent saga4.id))) ⟨0⟩ .pay)
  -- Saga is now in the graveyard; resolve Chapter II on the stack
  let gLki2 := passBoth gLki1
  let (lkiElfExcluded, lkiGobIdx) :=
    match gLki2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.subtype types ..)) =>
      (!types.contains CardSubtype.elf, (types.findIdx? (· == CardSubtype.goblin)).getD 0)
    | _ => (false, 0)
  let gLki3 := Idle.settle (mustApply gLki2 ⟨0⟩ (.chooseMode lkiGobIdx)) 20
  let gLki4 := withRedMana (addToHand (gLki3.addMana ⟨0⟩ .colorless 1) testGoblinTwoTwoLtr ⟨0⟩) ⟨0⟩ 1
  let gobCard := handCardNamed gLki4 ⟨0⟩ "Moria Goblin LTR"
  let gLki5 := Idle.settle (mustApply (mustApply gLki4 ⟨0⟩ (.cast gobCard.id)) ⟨0⟩ .pay) 20
  let lkiGobPerm := namedPermanent gLki5 "Moria Goblin LTR"
  let lkiOk := !onBattlefield gLki2 "Long List of the Ents" && lkiElfExcluded &&
    lkiGobPerm.status.counterCount .plusOnePlusOne == 1
  -- Two-chapter post-departure edge case: both Chapter II and Chapter III are on the stack when
  -- Long List of the Ents is destroyed! The first resolving chapter excludes Elf (noted while live)
  -- and notes Goblin; the second resolving chapter (still after the Saga left) MUST exclude BOTH
  -- Elf and Goblin so the same type can't be noted twice for the same Saga!
  let gTwo0 := (g4.addLoreCounters saga4 1).receivePriority ⟨0⟩
  let sagaTwo := namedPermanent gTwo0 "Long List of the Ents"
  let gTwo0 := (gTwo0.addLoreCounters sagaTwo 1).receivePriority ⟨0⟩
  let gTwo0 := withWhiteMana (addToHand (gTwo0.addMana ⟨0⟩ .colorless 1) testDestroyEnchLtr ⟨0⟩) ⟨0⟩ 1
  let disTwo := handCardNamed gTwo0 ⟨0⟩ "Disenchant Helper LTR"
  let gTwo1 := passBoth (mustApply (mustApply (mustApply gTwo0 ⟨0⟩ (.cast disTwo.id)) ⟨0⟩ (.target (.permanent saga4.id))) ⟨0⟩ .pay)
  -- Resolve the top chapter (Chapter III) after Saga left: Elf excluded, choose Goblin
  let gTwo2 := passBoth gTwo1
  let (twoFirstElfExcl, twoGobIdx) :=
    match gTwo2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.subtype types ..)) =>
      (!types.contains CardSubtype.elf, (types.findIdx? (· == CardSubtype.goblin)).getD 0)
    | _ => (false, 0)
  let gTwo3 := mustApply gTwo2 ⟨0⟩ (.chooseMode twoGobIdx)
  -- Resolve the second chapter (Chapter II) still on the stack: BOTH Elf and Goblin excluded!
  let gTwo4 := passBoth gTwo3
  let (twoSecondBothExcl, twoHumanIdx) :=
    match gTwo4.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.subtype types ..)) =>
      (!types.contains CardSubtype.elf && !types.contains CardSubtype.goblin,
       (types.findIdx? (· == CardSubtype.human)).getD 0)
    | _ => (false, 0)
  let twoRejectGoblin := isErrLtr (gTwo4.apply ⟨0⟩ (.chooseName "Goblin"))
  let gTwo5 := Idle.settle (mustApply gTwo4 ⟨0⟩ (.chooseMode twoHumanIdx)) 20
  let gTwo6 := withWhiteMana (addToHand (gTwo5.addMana ⟨0⟩ .colorless 1) testVanillaTwoTwoLtr ⟨0⟩) ⟨0⟩ 1
  let humCard := handCardNamed gTwo6 ⟨0⟩ "Bree Guard LTR"
  let gTwo7 := Idle.settle (mustApply (mustApply gTwo6 ⟨0⟩ (.cast humCard.id)) ⟨0⟩ .pay) 20
  let twoHumPerm := namedPermanent gTwo7 "Bree Guard LTR"
  let twoPostLeaveOk :=
    !onBattlefield gTwo2 "Long List of the Ents" && twoFirstElfExcl &&
    twoSecondBothExcl && twoRejectGoblin &&
    twoHumPerm.status.counterCount .plusOnePlusOne == 1
  elfPerm.status.counterCount .plusOnePlusOne == 1 && elfExcluded &&
    saga6.status.notedCreatureTypes == #[CardSubtype.elf, CardSubtype.goblin] && lkiOk && twoPostLeaveOk

/-! ### 15. Merry, Esquire of Rohan (12936) -/

#guard
  -- Attacking with Merry alone does NOT draw; attacking with Merry + another legendary creature DOES draw
  let g0 := readyBfLtr (addPermanent ltrMain merryEsquireOfRohan ⟨0⟩ ⟨0⟩)
  let g0 := skipToPending g0 .declareAttackers 20
  let m0 := namedPermanent g0 "Merry, Esquire of Rohan"
  let gAlone := Idle.settle (mustApply g0 ⟨0⟩ (.declareAttackers #[m0.id])) 20
  let g1 := readyBfLtr (addPermanent (addPermanent ltrMain merryEsquireOfRohan ⟨0⟩ ⟨0⟩) frodoDeterminedHero ⟨0⟩ ⟨0⟩)
  let g1 := skipToPending g1 .declareAttackers 20
  let m1 := namedPermanent g1 "Merry, Esquire of Rohan"
  let f1 := namedPermanent g1 "Frodo, Determined Hero"
  let gPair := Idle.settle (mustApply g1 ⟨0⟩ (.declareAttackers #[m1.id, f1.id])) 20
  (gAlone.player ⟨0⟩).hand.isEmpty && (gPair.player ⟨0⟩).hand.size == 1

/-! ### 16. Phial of Galadriel (12828, 12888, 12921, 12980) -/

#guard
  -- 12828: Draw 2 with empty hand -> first draw becomes 2, second draw is 1 -> 3 total cards!
  let g0 := addPermanent ltrMain phialOfGaladriel ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) testDrawTwoLtr ⟨0⟩) ⟨0⟩ 1
  let div := handCardNamed g0 ⟨0⟩ "Divination LTR"
  let gA := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast div.id)) ⟨0⟩ .pay) 20
  -- 12921: Two Phials with empty hand + draw 1 -> 3 total cards!
  let gB0 := addPermanent (addPermanent (addPermanent ltrMain testNoLegLtr ⟨0⟩ ⟨0⟩)
    phialOfGaladriel ⟨0⟩ ⟨0⟩) phialOfGaladriel ⟨0⟩ ⟨0⟩
  let gB0 := withBlueMana (addToHand gB0 testDrawOneLtr ⟨0⟩) ⟨0⟩ 1
  let dr1 := handCardNamed gB0 ⟨0⟩ "Quick Draw LTR"
  let gB1 := passBoth (mustApply (mustApply gB0 ⟨0⟩ (.cast dr1.id)) ⟨0⟩ .pay)
  let gB :=
    match gB1.pending with
    | .chooseReplacement ⟨0⟩ _ => Idle.settle (mustApply gB1 ⟨0⟩ (.chooseMode 0)) 20
    | _ => Idle.settle gB1 20
  -- 12888 + 12980: Life gain at ≤5 life doubles (1 Phial: 3 -> +6 = 9) and quadruples (2 Phials: 3 -> +12 = 15)
  let gC0 := setLifeLtr (addPermanent ltrMain phialOfGaladriel ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let gC0 := withWhiteMana (addToHand gC0 testGainThreeLtr ⟨0⟩) ⟨0⟩ 1
  let sC := handCardNamed gC0 ⟨0⟩ "Salve LTR"
  let gC := Idle.settle (mustApply (mustApply gC0 ⟨0⟩ (.cast sC.id)) ⟨0⟩ .pay) 20
  let gD0 := setLifeLtr (addPermanent (addPermanent (addPermanent ltrMain testNoLegLtr ⟨0⟩ ⟨0⟩)
    phialOfGaladriel ⟨0⟩ ⟨0⟩) phialOfGaladriel ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let gD0 := withWhiteMana (addToHand gD0 testGainThreeLtr ⟨0⟩) ⟨0⟩ 1
  let sD := handCardNamed gD0 ⟨0⟩ "Salve LTR"
  let gD := Idle.settle (mustApply (mustApply gD0 ⟨0⟩ (.cast sD.id)) ⟨0⟩ .pay) 20
  (gA.player ⟨0⟩).hand.size == 3 && (gB.player ⟨0⟩).hand.size == 3 &&
    (gC.player ⟨0⟩).life == 9 && (gD.player ⟨0⟩).life == 15

/-! ### 17. Pippin, Guard of the Citadel (13018) & Éowyn, Fearless Knight (13026) -/

#guard
  -- Pippin: choose Instant -> target creature gains protection from instants until EOT (13018)
  let g0 := readyBfLtr (addPermanent (addPermanent ltrMain pippinGuardOfTheCitadel ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let pip := namedPermanent g0 "Pippin, Guard of the Citadel"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate pip.id 0)) ⟨0⟩ (.target (.permanent bear.id)))
  let instIdx :=
    match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.cardType opts _)) =>
      (opts.findIdx? (· == .instant)).getD 0
    | _ => 0
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode instIdx)) 20
  let bear2 := namedPermanent g2 "Grizzly Bears"
  let pipProt := g2.hasKeyword bear2 (fun | .protection (.cardType .instant) => true | _ => false)
  -- Éowyn (13026): exiles opponent's greater-power red creature -> legendary creatures gain protection from red
  let gE0 := addPermanent ltrMain testRedFiveFiveLtr ⟨1⟩ ⟨1⟩
  let gE0 := withRedMana (withWhiteMana (addToHand (gE0.addMana ⟨0⟩ .colorless 2) eowynFearlessKnight ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let eow := handCardNamed gE0 ⟨0⟩ "Éowyn, Fearless Knight"
  let drag := namedPermanent gE0 "Red Dragon LTR"
  let gE1 := passBoth (mustApply (mustApply gE0 ⟨0⟩ (.cast eow.id)) ⟨0⟩ .pay)
  let gE2 := Idle.settle (mustApply gE1 ⟨0⟩ (.target (.permanent drag.id))) 20
  let eowPerm := namedPermanent gE2 "Éowyn, Fearless Knight"
  let eowProt := gE2.hasKeyword eowPerm (fun | .protection (.color (.literal .red)) => true | _ => false)
  pipProt && !onBattlefield gE2 "Red Dragon LTR" && eowProt

/-! ### 18. Ringsight (12949, 13025) -/

#guard
  -- 13025: Nonlegendary green bear becomes Ring-bearer (legendary!) -> Ringsight can find green Elf card
  -- 12949: Colorless artifact card is NOT eligible even though you control a legendary creature
  let g0 := clearLibLtr (addPermanent ltrMain grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 testElfTwoTwoLtr ⟨0⟩) testColorlessArtLtr ⟨0⟩
  let g0 := withBlueMana (withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) ringsight ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let rs := handCardNamed g0 ⟨0⟩ "Ringsight"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rs.id)) ⟨0⟩ .pay)
  let elfId := (g1.objects.find? (fun o => g1.name o == "Lothlorien Scout LTR")).get!.id
  let idolId := (g1.objects.find? (fun o => g1.name o == "Stone Idol LTR")).get!.id
  let idolRejected := isErrLtr (g1.apply ⟨0⟩ (.choosePermanents #[idolId]))
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[elfId])) 20
  idolRejected && ((gDone.player ⟨0⟩).hand.any fun cid => (gDone.findObject? cid).any (fun o => gDone.name o == "Lothlorien Scout LTR"))

/-! ### 19. Rise of the Witch-king (12850, 13004) -/

#guard
  let g0 := addPermanent (addPermanent (addToGraveyard (addToGraveyard ltrMain testVanillaThreeThreeLtr ⟨0⟩)
    testVanillaOneOneLtr ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testVanillaTwoTwoLtr ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) riseOfTheWitchKing ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let rise := handCardNamed g0 ⟨0⟩ "Rise of the Witch-king"
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let guard1 := namedPermanent g0 "Bree Guard LTR"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rise.id)) ⟨0⟩ .pay)
  -- Simultaneous sacrifice choices in APNAP order (player 0 chooses Grizzly Bears, player 1 chooses Bree Guard)
  let g1 := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects _) => mustApply g1 ⟨0⟩ (.choosePermanents #[bear0.id])
    | _ => g1
  let g1 := match g1.pending with
    | .resolutionChoice ⟨1⟩ (.chooseObjects _) => mustApply g1 ⟨1⟩ (.choosePermanents #[guard1.id])
    | _ => g1
  -- Accept returning another permanent card from graveyard
  let g2 := mustApply g1 ⟨0⟩ .accept
  let trollGy := namedGraveyardCard g2 ⟨0⟩ "Troll Brute LTR"
  let bearGy := namedGraveyardCard g2 ⟨0⟩ "Grizzly Bears"
  -- Sacrificed Grizzly Bears cannot be returned ("another permanent card"); Troll Brute LTR CAN!
  let bearRejected := isErrLtr (g2.apply ⟨0⟩ (.choosePermanents #[bearGy.id]))
  let gDone := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[trollGy.id])) 20
  bearRejected && !onBattlefield gDone "Grizzly Bears" && !onBattlefield gDone "Bree Guard LTR" &&
    hasPermLtr gDone ⟨0⟩ "Troll Brute LTR"

/-! ### 20. Sauron, the Necromancer (12974, 12983) -/

#guard
  -- Case A (12983): Token is a 3/3 black Wraith with menace; when Sauron IS Ring-bearer, token survives end step!
  let g0 := readyBfLtr (addPermanent (addToGraveyard ltrMain grizzlyBears ⟨0⟩) sauronTheNecromancer ⟨0⟩ ⟨0⟩)
  let sauron := namedPermanent g0 "Sauron, the Necromancer"
  let g0 := setRingStageLtr g0 ⟨0⟩ 1 (some sauron.id)
  let g0 := skipToPending g0 .declareAttackers 20
  let bearGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.declareAttackers #[sauron.id])
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.card bearGy.id))) 20
  let tok := namedPermanent g2 "Grizzly Bears"
  let tokProps :=
    g2.snapshotPower tok == 3 && g2.snapshotToughness tok == 3 &&
    g2.hasSubtype tok .wraith && !g2.hasSubtype tok .bear &&
    (g2.colors tok).contains .black && !(g2.colors tok).contains .green &&
    g2.hasSimpleKeyword tok .menace
  let g3 := skipToPending g2 .declareBlockers 20
  let g4 := mustApply g3 ⟨1⟩ (.declareBlockers #[])
  let gKept := Idle.settle (skipTo g4 .end 60) 20
  -- Case B (12974): Another Sauron object becomes Ring-bearer -> delayed trigger checks ORIGINAL sourceId -> STILL exiles!
  let g5 := addPermanent g4 sauronTheNecromancer ⟨0⟩ ⟨0⟩
  let newSauron := (g5.permanentsOf ⟨0⟩).find? (fun o => g5.name o == "Sauron, the Necromancer" && o.id != sauron.id) |>.get!
  let g5 := setRingStageLtr g5 ⟨0⟩ 1 (some newSauron.id)
  let gExiled := Idle.settle (skipTo g5 .end 60) 20
  -- Case C (12974): Sauron DIES while he is your Ring-bearer -> delayed trigger STILL exiles the Wraith token!
  let gC0 := withBlackMana (addToHand (g4.addMana ⟨0⟩ .colorless 1) testDestroyCreatLtr ⟨0⟩) ⟨0⟩ 1
  let killSpell := handCardNamed gC0 ⟨0⟩ "Murder Helper LTR"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast killSpell.id)) ⟨0⟩ (.target (.permanent sauron.id))) ⟨0⟩ .pay) 20
  let gCExiled := Idle.settle (skipTo gC1 .end 60) 20
  tokProps && hasPermLtr gKept ⟨0⟩ "Grizzly Bears" && !hasPermLtr gExiled ⟨0⟩ "Grizzly Bears" &&
    !onBattlefield gC1 "Sauron, the Necromancer" && !hasPermLtr gCExiled ⟨0⟩ "Grizzly Bears"

/-! ### 21. Sharkey, Tyrant of the Shire (12885, 12950, 12951) -/

#guard
  let g0 := readyBfLtr (addPermanent (addPermanent ltrMain sharkeyTyrantOfTheShire ⟨0⟩ ⟨0⟩) testUtilityLandLtr ⟨1⟩ ⟨1⟩)
  let sharkey := namedPermanent g0 "Sharkey, Tyrant of the Shire"
  let oppLand := namedPermanent g0 "Shire Watchtower LTR"
  -- 12950: Sharkey gains only the NON-mana activated ability ({1}{W}, {T}: gain 2 life), NOT {T}: Add {C}
  let sharkeyActs := g0.activatedAbilitiesOf sharkey
  let hasNonMana := sharkeyActs.size == 1 && !sharkeyActs[0]!.isManaAbility
  -- Opponent's non-mana ability on Shire Watchtower is disabled, while mana ability still works
  let oppNonManaBlocked := isErrLtr (g0.apply ⟨1⟩ (.activate oppLand.id 1))
  -- 12951: Activate Sharkey's copied {1}{W} ability using {B}{B} (any type of mana!) -> gain 2 life
  let g1 := withBlackMana g0 ⟨0⟩ 2
  let gDone := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate sharkey.id 0)) ⟨0⟩ .pay) 20
  -- Case B: Blood Moon turns opponent's nonbasic utility land into a Mountain in Layer 4,
  -- stripping its printed nonmana ability -> Sharkey does NOT copy that removed ability!
  let gBm := addPermanent g0 testBloodMoonLtr ⟨1⟩ ⟨1⟩
  let sharkeyBm := namedPermanent gBm "Sharkey, Tyrant of the Shire"
  let bloodMoonStrippedOk := (gBm.activatedAbilitiesOf sharkeyBm).isEmpty
  -- Case C: A Layer-6 effect grants a nonmana activated ability to an opponent's basic land ->
  -- Sharkey DOES copy and activate that granted nonmana ability!
  let gGr0 := readyBfLtr (addPermanent (addPermanent (addPermanent ltrMain
    sharkeyTyrantOfTheShire ⟨0⟩ ⟨0⟩) forest ⟨1⟩ ⟨1⟩) testLandGrantNonManaLtr ⟨1⟩ ⟨1⟩)
  let sharkeyGr := namedPermanent gGr0 "Sharkey, Tyrant of the Shire"
  let grantedActs := gGr0.activatedAbilitiesOf sharkeyGr
  let gGr1 := gGr0.addMana ⟨0⟩ .colorless 1
  let gGrDone := Idle.settle (mustApply (mustApply gGr1 ⟨0⟩ (.activate sharkeyGr.id 0)) ⟨0⟩ .pay) 20
  let grantedNonManaOk :=
    grantedActs.size == 1 && !grantedActs[0]!.isManaAbility && (gGrDone.player ⟨0⟩).life == 23
  hasNonMana && oppNonManaBlocked && (gDone.player ⟨0⟩).life == 22 &&
    bloodMoonStrippedOk && grantedNonManaOk

/-! ### 22. Sméagol, Helpful Guide (12955, 12956) -/

#guard
  let g0 := clearLibLtr (addPermanent ltrMain grizzlyBears ⟨0⟩ ⟨0⟩) ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨1⟩) shock ⟨1⟩
  -- Kill player 0's Grizzly Bears BEFORE Sméagol enters (12955)
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 20
  -- Now add Sméagol after creature died -> end step STILL triggers Ring tempts you (12955)
  let g2 := addPermanent g1 smeagolHelpfulGuide ⟨0⟩ ⟨0⟩
  let gEnd := skipTo g2 .end 60
  let gTempt := passBoth gEnd
  let gDone := Idle.settle (mustApply gTempt ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let stolenForest := (gDone.permanentsOf ⟨0⟩).find? (fun o => gDone.name o == "Forest")
  let oppMilledShock := (gDone.player ⟨1⟩).graveyard.any fun cid =>
    (gDone.findObject? cid).any (fun o => gDone.name o == "Shock")
  stolenForest.any (·.status.tapped) && oppMilledShock

/-! ### 23. You Cannot Pass! (12994, 12995) -/

#guard
  -- Case A (12994 + 12995): Nonlegendary blocker blocked a Ring-bearer (legendary at block time),
  -- then the Ring-bearer stops being legendary -> You Cannot Pass! STILL targets & destroys blocker!
  let gA0 := readyBfLtr (addPermanent (addPermanent ltrMain testVanillaThreeThreeLtr ⟨0⟩ ⟨0⟩) testVanillaThreeThreeLtr ⟨1⟩ ⟨1⟩)
  let atkA := (gA0.permanentsOf ⟨0⟩)[0]!
  let blkA := (gA0.permanentsOf ⟨1⟩)[0]!
  let gA0 := setRingStageLtr gA0 ⟨0⟩ 1 (some atkA.id)
  let gA0 := skipToPending gA0 .declareAttackers 20
  let gA1 := mustApply gA0 ⟨0⟩ (.declareAttackers #[atkA.id])
  let gA2 := skipToPending gA1 .declareBlockers 20
  let gA3 := mustApply gA2 ⟨1⟩ (.declareBlockers #[(blkA.id, atkA.id)])
  -- Clear Ring-bearer (so atkA is NO LONGER legendary!) before casting You Cannot Pass! (12995)
  let gA4 := setRingStageLtr gA3 ⟨0⟩ 1 none
  let gA4 := withWhiteMana (addToHand gA4 youCannotPass ⟨0⟩) ⟨0⟩ 1
  let ycpA := handCardNamed gA4 ⟨0⟩ "You Cannot Pass!"
  let gADone := Idle.settle (mustApply (mustApply (mustApply gA4 ⟨0⟩ (.cast ycpA.id)) ⟨0⟩ (.target (.permanent blkA.id))) ⟨0⟩ .pay) 20
  -- Case B (12995 converse): Neither creature was legendary at block time; attacker becomes legendary AFTER blocking -> illegal!
  let gB0 := readyBfLtr (addPermanent (addPermanent ltrMain testVanillaTwoTwoLtr ⟨0⟩ ⟨0⟩) testVanillaThreeThreeLtr ⟨1⟩ ⟨1⟩)
  let atkB := namedPermanent gB0 "Bree Guard LTR"
  let blkB := namedPermanent gB0 "Troll Brute LTR"
  let gB0 := skipToPending gB0 .declareAttackers 20
  let gB1 := mustApply gB0 ⟨0⟩ (.declareAttackers #[atkB.id])
  let gB2 := skipToPending gB1 .declareBlockers 20
  let gB3 := mustApply gB2 ⟨1⟩ (.declareBlockers #[(blkB.id, atkB.id)])
  -- Now make atkB legendary AFTER blocking
  let gB4 := setRingStageLtr gB3 ⟨0⟩ 1 (some atkB.id)
  let gB4 := withWhiteMana (addToHand gB4 youCannotPass ⟨0⟩) ⟨0⟩ 1
  let ycpB := handCardNamed gB4 ⟨0⟩ "You Cannot Pass!"
  let rejectedAfter := isErrLtr ((gB4.apply ⟨0⟩ (.cast ycpB.id)).bind fun g' =>
    g'.apply ⟨0⟩ (.target (.permanent blkB.id)))
  -- Case C (12994 + 12995): Legendary token enters blocking an UNBLOCKED nonlegendary attacker
  -- (emits only `becameBlocked`, not `blockersDeclared`), then dies before You Cannot Pass! is
  -- cast -> You Cannot Pass! STILL targets & destroys the nonlegendary attacker!
  let gC0 := addToHand (readyBfLtr (addPermanent ltrMain testVanillaThreeThreeLtr ⟨0⟩ ⟨0⟩)) testCallLegendaryBlockerLtr ⟨1⟩
  let atkC := namedPermanent gC0 "Troll Brute LTR"
  let gC1 := mustApply (skipToPending gC0 .declareAttackers 20) ⟨0⟩ (.declareAttackers #[atkC.id])
  let gC2 := mustApply (skipToPending gC1 .declareBlockers 20) ⟨1⟩ (.declareBlockers #[])
  -- Defending player casts Call Legendary Blocker LTR during declare blockers step
  let gC3 := withWhiteMana (mustApply gC2 ⟨0⟩ .pass) ⟨1⟩ 1
  let callLeg := handCardNamed gC3 ⟨1⟩ "Call Legendary Blocker LTR"
  let gC4Cast := mustApply (mustApply (mustApply gC3 ⟨1⟩ (.cast callLeg.id)) ⟨1⟩ (.target (.permanent atkC.id))) ⟨1⟩ .pay
  let gC4 := mustApply (mustApply gC4Cast ⟨1⟩ .pass) ⟨0⟩ .pass
  -- Kill the legendary Haldir token before casting You Cannot Pass! at atkC
  let legTok := namedPermanent gC4 "Haldir"
  let gC5 := withRedMana (addToHand gC4 shock ⟨0⟩) ⟨0⟩ 1
  let shC := handCardNamed gC5 ⟨0⟩ "Shock"
  let gC6 := passBoth (mustApply (mustApply (mustApply gC5 ⟨0⟩ (.cast shC.id)) ⟨0⟩ (.target (.permanent legTok.id))) ⟨0⟩ .pay)
  let gC7 := withWhiteMana (addToHand gC6 youCannotPass ⟨0⟩) ⟨0⟩ 1
  let ycpC := handCardNamed gC7 ⟨0⟩ "You Cannot Pass!"
  let gCDone := passBoth (mustApply (mustApply (mustApply gC7 ⟨0⟩ (.cast ycpC.id)) ⟨0⟩ (.target (.permanent atkC.id))) ⟨0⟩ .pay)
  let unblockedAddedLegOk := !onBattlefield gC6 "Haldir" && !onBattlefield gCDone "Troll Brute LTR"
  -- Case D (12995): Nonlegendary token enters blocking an ALREADY-blocked nonlegendary attacker
  -- (`addedBlockers`), then becomes legendary later -> attacker is NOT retroactively legal!
  let gD0 := addToHand (readyBfLtr (addPermanent (addPermanent ltrMain testVanillaThreeThreeLtr ⟨0⟩ ⟨0⟩) testVanillaTwoTwoLtr ⟨1⟩ ⟨1⟩)) testCallBlockerLtr ⟨1⟩
  let atkD := namedPermanent gD0 "Troll Brute LTR"
  let blkD := namedPermanent gD0 "Bree Guard LTR"
  let gD1 := mustApply (skipToPending gD0 .declareAttackers 20) ⟨0⟩ (.declareAttackers #[atkD.id])
  let gD2 := mustApply (skipToPending gD1 .declareBlockers 20) ⟨1⟩ (.declareBlockers #[(blkD.id, atkD.id)])
  let gD3 := withWhiteMana (mustApply gD2 ⟨0⟩ .pass) ⟨1⟩ 1
  let callSap := handCardNamed gD3 ⟨1⟩ "Call Blocker LTR"
  let gD4Cast := mustApply (mustApply (mustApply gD3 ⟨1⟩ (.cast callSap.id)) ⟨1⟩ (.target (.permanent atkD.id))) ⟨1⟩ .pay
  let gD4 := mustApply (mustApply gD4Cast ⟨1⟩ .pass) ⟨0⟩ .pass
  let sapTok := namedPermanent gD4 "Saproling"
  -- Make the added Saproling token legendary AFTER it entered blocking
  let gD5 := setRingStageLtr gD4 ⟨1⟩ 1 (some sapTok.id)
  let gD5 := withWhiteMana (addToHand gD5 youCannotPass ⟨0⟩) ⟨0⟩ 1
  let ycpD := handCardNamed gD5 ⟨0⟩ "You Cannot Pass!"
  let addedLaterLegRejected := isErrLtr ((gD5.apply ⟨0⟩ (.cast ycpD.id)).bind fun g' =>
    g'.apply ⟨0⟩ (.target (.permanent atkD.id)))
  -- Case E (12994 + 12995): Already-legendary token enters blocking an ALREADY-blocked nonlegendary
  -- attacker (`addedBlockers`), then dies -> attacker IS legal and destroyed!
  let gE0 := addToHand (readyBfLtr (addPermanent (addPermanent ltrMain testVanillaThreeThreeLtr ⟨0⟩ ⟨0⟩) testVanillaTwoTwoLtr ⟨1⟩ ⟨1⟩)) testCallLegendaryBlockerLtr ⟨1⟩
  let atkE := namedPermanent gE0 "Troll Brute LTR"
  let blkE := namedPermanent gE0 "Bree Guard LTR"
  let gE1 := mustApply (skipToPending gE0 .declareAttackers 20) ⟨0⟩ (.declareAttackers #[atkE.id])
  let gE2 := mustApply (skipToPending gE1 .declareBlockers 20) ⟨1⟩ (.declareBlockers #[(blkE.id, atkE.id)])
  let gE3 := withWhiteMana (mustApply gE2 ⟨0⟩ .pass) ⟨1⟩ 1
  let callLegE := handCardNamed gE3 ⟨1⟩ "Call Legendary Blocker LTR"
  let gE4Cast := mustApply (mustApply (mustApply gE3 ⟨1⟩ (.cast callLegE.id)) ⟨1⟩ (.target (.permanent atkE.id))) ⟨1⟩ .pay
  let gE4 := mustApply (mustApply gE4Cast ⟨1⟩ .pass) ⟨0⟩ .pass
  let legTokE := namedPermanent gE4 "Haldir"
  let gE5 := withRedMana (addToHand gE4 shock ⟨0⟩) ⟨0⟩ 1
  let shE := handCardNamed gE5 ⟨0⟩ "Shock"
  let gE6 := passBoth (mustApply (mustApply (mustApply gE5 ⟨0⟩ (.cast shE.id)) ⟨0⟩ (.target (.permanent legTokE.id))) ⟨0⟩ .pay)
  let gE7 := withWhiteMana (addToHand gE6 youCannotPass ⟨0⟩) ⟨0⟩ 1
  let ycpE := handCardNamed gE7 ⟨0⟩ "You Cannot Pass!"
  let gEDone := passBoth (mustApply (mustApply (mustApply gE7 ⟨0⟩ (.cast ycpE.id)) ⟨0⟩ (.target (.permanent atkE.id))) ⟨0⟩ .pay)
  let addedPreLegOk := !onBattlefield gE6 "Haldir" && !onBattlefield gEDone "Troll Brute LTR"
  !hasPermLtr gADone ⟨1⟩ "Troll Brute LTR" && rejectedAfter &&
    unblockedAddedLegOk && addedLaterLegRejected && addedPreLegOk

/-! ### 24. Fear, Fire, Foes! (simultaneous single-batch damage) -/

#guard
  -- Casting Fear, Fire, Foes! for X = 2 deals 2 damage to target creature and 1 damage to each
  -- other creature with the same controller in ONE simultaneous damage batch, so a
  -- "Whenever one or more creatures you control are dealt damage" trigger fires ONCE (not twice).
  let g0 := addPermanent (addPermanent (addPermanent ltrMain
    testVanillaThreeThreeLtr ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) testDamageBatchWatcherLtr ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) fearFireFoes ⟨0⟩) ⟨0⟩ 1
  let fff := handCardNamed g0 ⟨0⟩ "Fear, Fire, Foes!"
  let troll := namedPermanent g0 "Troll Brute LTR"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fff.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.permanent troll.id))) ⟨0⟩ .pay
  let gDone := Idle.settle g1 30
  let trollAfter := namedPermanent gDone "Troll Brute LTR"
  let bearAfter := namedPermanent gDone "Grizzly Bears"
  trollAfter.status.damage == 2 && bearAfter.status.damage == 1 && (gDone.player ⟨1⟩).hand.size == 1

/-! ### 25. One Ring to Rule Them All (simultaneous mill evaluated once) -/

#guard
  -- Tarmogoyf LTR starts as a 1/2 (1 card type in graveyards: Creature).
  -- Top of player 0's library is an Artifact (new card type!), followed by 2 Forests;
  -- top of player 1's library is 3 Forests.
  -- Chapter I chooses Tarmogoyf LTR as Ring-bearer (power = 1), evaluates power ONCE, and mills
  -- BOTH players 1 card simultaneously (NOT 1 for player 0 and 2 for player 1 after the Artifact
  -- raises Tarmogoyf's power to 2).
  let g0 := clearLibLtr (clearLibLtr (addPermanent ltrMain testTarmogoyfLtr ⟨0⟩ ⟨0⟩) ⟨0⟩) ⟨1⟩
  let g0 := addToGraveyard g0 grizzlyBears ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) forest ⟨0⟩) testColorlessArtLtr ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨1⟩) forest ⟨1⟩) forest ⟨1⟩
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) oneRingToRuleThemAll ⟨0⟩) ⟨0⟩ 2
  let saga := handCardNamed g0 ⟨0⟩ "One Ring to Rule Them All"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast saga.id)) ⟨0⟩ .pay) 30
  let goyfAfter := namedPermanent gDone "Tarmogoyf LTR"
  -- Player 0 had 1 card in graveyard + 1 milled (Artifact) = 2; player 1 had 0 + 1 milled (Land) = 1;
  -- Tarmogoyf LTR is now 3/4 (Creature + Artifact + Land).
  (gDone.player ⟨0⟩).graveyard.size == 2 &&
    (gDone.player ⟨1⟩).graveyard.size == 1 &&
    (gDone.player ⟨0⟩).library.size == 2 &&
    (gDone.player ⟨1⟩).library.size == 2 &&
    gDone.snapshotPower goyfAfter == 3

end Mtg.Engine.LtrRulingTests.Part2
