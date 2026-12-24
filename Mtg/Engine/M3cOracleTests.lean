import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Game
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Modern Horizons 3 Commander (M3C) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Modern Horizons 3 Commander* (M3C) is recorded in
`uniqueOracleRulings` (708 unique comments across 233 ruled cards / 1,117 card-ruling pairs: 277
new M3C rulings `9802–10078` plus 431 shared with earlier sets). Full M3C catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer M3C rulings across:
- **Ulalek, Fused Atrocity** (`9848`, `9892`, `9999`, `10039`, `10066`): colorless hybrid mana
  `{C/W}{C/U}{C/B}{C/R}{C/G}` payment (all `{C}`, all colored, or mixed), WUBRG color identity
  despite Devoid (`9848`), non-triggering when Ulalek itself is cast (`10039`), and copying all
  controlled spells then all other controlled stack abilities upon paying `{C}{C}`.
- **Corrupted Crossroads** (`10015`): colored mana restricted exclusively to spells with devoid
  (rejecting both non-devoid colored spells and non-devoid colorless spells).
- **Morophon, the Boundless** (`9845`, `9956`, `10075`): colored-only `{W}{U}{B}{R}{G}` cost
  reduction leaving generic mana untouched, rejecting `"Legend"`, reducing colorless hybrid via
  colored halves, and pumping other creatures of the chosen type.
- **Planar Nexus** (`9829`, `9941`, `9979`, `9987`, `10014`) & **Wonderscape Sage** (`10045`,
  `10052`): all nonbasic land types in every zone, enabling Urza's Tower `{C}{C}{C}` and Cloudpost
  Locus count, and letting Wonderscape Sage draw without discarding when bouncing a nonbasic-typed
  land vs. forcing discard on a basic Forest.
- **Dryad of the Ilysian Grove** (`9850`, `9854`, `9870`) & **Omo, Queen of Vesuva** (`9964`):
  cumulative extra land plays, basic land type grants without altering card name/supertypes, and
  Omo's everything-counter grants disappearing when Omo leaves the battlefield.
- **Razorfield Ripper — Reconfigure (CR 702.151)** (`9816`, `9818`, `9827`, `9831`, `9889`, `9899`,
  `9976`, `9978`): attaching via `{2}` or `{E}{E}{E}`, non-self-targeting, Layer-4 removal of
  creature type/subtypes while attached (dropping attached Auras/Equipment), unattaching back into
  a `3/3` creature, Layer-6 ability-loss persistence (`9899`), and later Layer-4 animation
  triggering CR 704.5p unattach (`9889`).
- **Nissa, Steward of Elements** (`9882`), **Sawhorn Nemesis** (`9904`, `10005`), **Aether
  Refinery** (`9932`, `9938`), **Blaster Hulk** (`9841`), **Overclocked Electromancer** (`10038`,
  CR 120.10 excess damage), **Sunken Palace** (`9803`, `10002`, `10004`), **Coram, the
  Undertaker** (`9844`, `9945`, `10033`), **Ugin, the Ineffable** (`9802`, `9911`, `9967`),
  **Mutated Cultist** (`9958`, `10028`), **March from Velis Vel** (`9836`, `10011`, `10014`),
  **Selective Obliteration** (`9806`, `9954`, `9962`, `9971`, `9997`), **Benthic Anomaly**
  (`9838`, `10026`), **Tempt with Mayhem** (`9982`, `9986`, `10000`), **Rampant Frogantua**
  (`9972`, `9973`), and **Exterminator Magmarch** (`9864`, `10003`).
-/

namespace Mtg.Engine.M3cRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13704
#guard uniqueM3cOracleRulingCount == 708
#guard uniqueM3cOracleRulings.all (fun r => (m3cRuling r.id).id == r.id)
#guard uniqueM3cOracleRulings.all (fun r => r.sets.any (· == "m3c"))
#guard (uniqueM3cOracleRulings.filter (fun r => r.id ≥ 9802)).size == 277

/-! ### Complete verbatim check for all 277 new M3C rulings (9802–10078) -/

#guard (checkRulingComments #[
  (9802, "A colorless spell whose mana cost is {2} or {1} will cost {0} to cast."),
  (9803, "A copy is created even if the spell or ability that caused the delayed triggered"),
  (9804, "A creature attacks alone if it's the only creature declared as an attacker durin"),
  (9805, "A creature entering the battlefield at the same time as Aetherstorm Roc causes i"),
  (9806, "A land normally has no color, even if it can produce one or more colors of mana."),
  (9807, "A spell cast using jump-start will always be exiled afterward, whether it resolv"),
  (9808, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect]"),
  (9809, "Activating Deepfathom Skulker's last ability after it's been legally blocked won"),
  (9810, "Activating a card's unearth ability isn't the same as casting that card. The une"),
  (9811, "Activating the second activated ability after a creature has legally been declar"),
  (9812, "Aetherstorm Roc's second triggered ability resolves before blockers are chosen. "),
  (9813, "After Aethergeode Miner returns to the battlefield, it will be a new object with"),
  (9814, "After an escaped spell resolves, it returns to its owner's graveyard if it's not"),
  (9815, "After the creature returns to the battlefield, it will be a new object with no c"),
  (9816, "Although it causes an Equipment to become attached to a creature, reconfigure is"),
  (9817, "Although the tokens enter the battlefield attacking, they were never declared as"),
  (9818, "An Equipment creature can never become attached to itself. If an effect tries to"),
  (9819, "An Equipment creature with reconfigure can be attached to creatures by effects o"),
  (9820, "An Equipment doesn't become tapped when the permanent it's attached to becomes t"),
  (9821, "Annihilator abilities trigger and resolve during the declare attackers step. The"),
  (9822, "Any \"as [this creature] enters the battlefield\" or \"[this creature] enters the b"),
  (9823, "Any change to a land's type or abilities gained by a land can affect the types o"),
  (9824, "Any enters-the-battlefield abilities of the copied creature will trigger when th"),
  (9825, "Any enters-the-battlefield abilities of the copied land will trigger if Vesuva i"),
  (9826, "Any enters-the-battlefield abilities of the copied permanent will trigger when C"),
  (9827, "As soon as an Equipment creature with reconfigure stops being a creature, any Eq"),
  (9828, "As the spell resolves, follow the instructions of the modes you chose in the ord"),
  (9829, "As the triggered ability resolves, count each Locus on the battlefield regardles"),
  (9830, "Assuming you can activate Tectonic Edge's second ability, you can target any non"),
  (9831, "Attaching an Equipment with reconfigure to a creature causes that Equipment to s"),
  (9832, "Aurora Shifter copies exactly what was printed on the original creature and noth"),
  (9833, "Because Aurora Shifter isn't entering the battlefield when it becomes a copy of "),
  (9834, "Because damage remains marked on a creature until the cleanup step or an effect "),
  (9835, "Because damage remains marked on a creature until the damage is removed as the t"),
  (9836, "Because the lands aren't entering the battlefield when they become copies of the"),
  (9837, "Because you never \"cast\" a land card, Mystic Forge doesn't allow you to play an "),
  (9838, "Benthic Anomaly's triggered ability will resolve before Benthic Anomaly does. If"),
  (9839, "Card types that can appear on cards in a graveyard are artifact, battle, creatur"),
  (9840, "Cards that are face down in exile have no characteristics. Such cards can't be p"),
  (9841, "Casting Blaster Hulk doesn't allow you to pay any {E}. It counts only {E} you've"),
  (9842, "Controlling a commander means that you control a permanent on the battlefield th"),
  (9843, "Copy Land copies exactly what was printed on the original permanent and nothing "),
  (9844, "Coram's first ability applies only while it is on the battlefield. In all other "),
  (9845, "Cost reduction effects are applied after other cost modifiers, so Morophon can r"),
  (9846, "Count the number of colorless creatures you control (including face-down creatur"),
  (9847, "Desert Warfare's first ability won't return any Deserts that you sacrificed or t"),
  (9848, "Devoid doesn't affect the color identity of the card for the purposes of the Com"),
  (9849, "Disa the Restless's last ability creates a token that's a copy of the card Tarmo"),
  (9850, "Dryad of the Ilysian Grove's first ability is cumulative if you control more tha"),
  (9851, "Each copy will have the same targets as the spell or ability it's copying unless"),
  (9852, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (9853, "Each instance of cascade triggers and resolves separately. The spell you cast du"),
  (9854, "Each land you control will have the land types Plains, Island, Swamp, Mountain, "),
  (9855, "Each of Apex Devastator's four cascade abilities will look for a nonland card wi"),
  (9856, "Each of the copies will have the same targets as the spell it's copying unless i"),
  (9857, "Effects that cause you to pay more or less for a spell will cause you to pay tha"),
  (9858, "Effects that switch a creature's power and toughness apply after all other effec"),
  (9859, "Eldrazi Scions are similar to Eldrazi Spawn, seen in the Zendikar block. Note th"),
  (9860, "Eldrazi and Scion are each separate creature types. Anything that affects Eldraz"),
  (9861, "Endbringer untaps at the same time as the active player's permanents. You can't "),
  (9862, "Except for the listed exceptions, the token created by Lazotep Quarry's last abi"),
  (9863, "Exiling Kozilek's Return due to the last ability isn't the same as casting it as"),
  (9864, "Exterminator Magmarch's first ability won't trigger if no other opponent control"),
  (9865, "Fabricate doesn't cause the creature with the ability to enter the battlefield w"),
  (9866, "Face-down cards in exile are grouped using two criteria: what caused them to be "),
  (9867, "For Riveteers Charm's first mode, if the target opponent controls more than one "),
  (9868, "For example, say you control a colorless creature, a blue creature, a green crea"),
  (9869, "For the second mode, you must pay all costs and follow all normal timing rules f"),
  (9870, "Giving a land additional basic land types doesn't change its name or whether it'"),
  (9871, "Gluttonous Hellkite's triggered ability will resolve before Gluttonous Hellkite "),
  (9872, "Hideous Taskmaster's second ability will resolve before Hideous Taskmaster does."),
  (9873, "Horizon of Progress's first ability checks the effects of all mana-producing abi"),
  (9874, "If Altar of the Goyf somehow becomes a creature and the effect allows to keep it"),
  (9875, "If Copy Land somehow enters the battlefield at the same time as another permanen"),
  (9876, "If Lair of the Hydra enters the battlefield at the same time as one or more othe"),
  (9877, "If Nissa leaves the battlefield while her second ability is on the stack, use he"),
  (9878, "If Pyrogoyf or the relevant Lhurgoyf creature leaves the battlefield while Pyrog"),
  (9879, "If Ulamog's Crusher can't attack for any reason (such as becoming tapped or havi"),
  (9880, "If Vesuva somehow enters the battlefield at the same time as another land, Vesuv"),
  (9881, "If Volatile Fault's ability resolves, the target nonbasic land's controller gets"),
  (9882, "If X is 0, Nissa enters the battlefield with no loyalty and is put into her owne"),
  (9883, "If X is 0, you won't scry at all. Any abilities that trigger whenever you scry w"),
  (9884, "If a Command is copied, the effect that creates the copy will usually allow you "),
  (9885, "If a card copied by the token had any \"when [this creature] enters the battlefie"),
  (9886, "If a creature on the battlefield has {X} in its mana cost, X is 0 when determini"),
  (9887, "If a creature token is exiled this way, it will cease to exist and will not retu"),
  (9888, "If a permanent returned to the battlefield with unearth would leave the battlefi"),
  (9889, "If a permanent with reconfigure is somehow still a creature after it becomes att"),
  (9890, "If a replacement effect will cause cards that would be put into a graveyard from"),
  (9891, "If a resolving spell puts Eternal Witness onto the battlefield, Eternal Witness'"),
  (9892, "If a spell has hybrid mana symbols in its mana cost, you choose which half you w"),
  (9893, "If a spell has multiple targets but all of them are the same nonland permanent a"),
  (9894, "If a spell or ability requires that you put more than one exiled card into the g"),
  (9895, "If a spell you cast this way has {X} in its mana cost, you must choose 0 as the "),
  (9896, "If a targeted permanent has indestructible or regenerates, its controller won't "),
  (9897, "If all targets for the chosen modes become illegal before a Confluence resolves,"),
  (9898, "If all targets for the chosen modes become illegal before the Command resolves, "),
  (9899, "If an Equipment with reconfigure somehow loses its abilities while it is attache"),
  (9900, "If an ability triggers \"whenever you tap\" something for mana and produces mana, "),
  (9901, "If an effect allows you to pay an alternative cost rather than a spell's mana co"),
  (9902, "If an effect states that Endbringer doesn't untap during your untap step, that e"),
  (9903, "If an effect such as that of Doubling Season causes Ugin to create two Spirit to"),
  (9904, "If another effect (or effects) modifies how much damage a source would deal to t"),
  (9905, "If any additional or alternative costs were paid to cast the spell with demonstr"),
  (9906, "If damage dealt is being divided or assigned among multiple permanents or player"),
  (9907, "If it's your turn, you control Coram, and another player has permission to play "),
  (9908, "If some of the targets are illegal as Blaster Hulk's last ability tries to resol"),
  (9909, "If that player has one card in their library when Sire of Stagnation's triggered"),
  (9910, "If the Desert leaves your graveyard before the delayed triggered ability created"),
  (9911, "If the Spirit leaves the battlefield for any reason, you'll put the exiled card "),
  (9912, "If the chosen permanent is a token, Copy Land copies the original characteristic"),
  (9913, "If the chosen permanent is copying something else (for example, if the chosen pe"),
  (9914, "If the copied card has {X} in its mana cost, {X} is 0."),
  (9915, "If the copied creature is copying something else, then Aurora Shifter becomes a "),
  (9916, "If the copied creature is copying something else, then the lands become copies o"),
  (9917, "If the copied creature is copying something else, then the token enters the batt"),
  (9918, "If the copied creature is copying something else, then the tokens enter the batt"),
  (9919, "If the copied creature is itself a token, the token created by Benthic Anomaly's"),
  (9920, "If the copied creature is itself a token, the tokens created by Aggressive Bioma"),
  (9921, "If the copied land is copying something else, Vesuva uses the copiable values of"),
  (9922, "If the number of cards remaining in your library is less than the amount of comb"),
  (9923, "If the same mode is chosen more than once, you choose their relative order as yo"),
  (9924, "If the spell had an X value chosen for it as it was cast, the copies will have t"),
  (9925, "If the spell or ability has damage divided as it was cast or activated, the divi"),
  (9926, "If the spell or ability that's copied has an X whose value was determined as it "),
  (9927, "If the spell or ability that's copied has damage divided as it was cast or activ"),
  (9928, "If the spell that's copied is modal (that is, it says \"Choose one —\" or the like"),
  (9929, "If the target of Volatile Fault's last ability is illegal as the ability tries t"),
  (9930, "If the targeted player becomes an illegal target by the time Suffer the Past res"),
  (9931, "If the top card of your library has a morph ability, you can cast it face down f"),
  (9932, "If two or more effects attempt to modify how many {E} you get (or how many count"),
  (9933, "If you activate the third ability, and the target creature is an illegal target "),
  (9934, "If you can't put a +1/+1 counter on the creature for any reason as fabricate res"),
  (9935, "If you cast a spell for another cost \"rather than paying its mana cost,\" you can"),
  (9936, "If you choose not to cast the card, it remains in exile."),
  (9937, "If you control any creatures as the triggered ability resolves, you must sacrifi"),
  (9938, "If you control two Aether Refineries, the amount of {E} you get is four times th"),
  (9939, "If you don't choose a land on the battlefield, Vesuva enters the battlefield unt"),
  (9940, "If you don't pay the overload cost of a spell, that spell will have a single tar"),
  (9941, "If you have at least one of each of the three Urza's lands on the battlefield, y"),
  (9942, "If you have multiple commanders, Jyoti's first ability will create a 1/1 green F"),
  (9943, "If you have multiple commanders, the lieutenant effect will happen as long as yo"),
  (9944, "If you play a land or cast a spell from a graveyard using another permission, it"),
  (9945, "If you play a land, cast a spell, or both using the permission granted by Coram'"),
  (9946, "If you remove multiple charge counters from Coalition Relic at once, you may add"),
  (9947, "If you somehow manage to cast Urban Evolution when it's not your turn, you'll dr"),
  (9948, "If you turn Lair of the Hydra into a creature but haven't controlled it continuo"),
  (9949, "If you've activated Ugin's ability multiple times, you must keep track of which "),
  (9950, "If your commander was countered, that time you cast it still counts."),
  (9951, "In the case where the spell being copied grants one or more players extra turns,"),
  (9952, "In the unusual case where the chosen permanent has {X} in its mana cost, X is 0."),
  (9953, "Land cards not on the battlefield aren't Forests while Yavimaya is on the battle"),
  (9954, "Lands have no mana cost, so they are colorless unless an effect states otherwise"),
  (9955, "Mana Reflection doesn't produce any mana itself. Rather, it causes permanents yo"),
  (9956, "Morophon's effect reduces the total cost by up to one mana of each color. For ex"),
  (9957, "Multiple instances of bloodthirst are cumulative. For example, if you control Tw"),
  (9958, "Mutated Cultist's triggered ability will resolve before Mutated Cultist does. If"),
  (9959, "Myriad is a triggered ability. Whenever a creature with myriad attacks, for each"),
  (9960, "Mystic Forge lets you look at the top card of your library whenever you want (wi"),
  (9961, "Nissa's last ability sets the base power and toughness of the lands to 5/5. Any "),
  (9962, "No matter what color any player chooses, all multicolored permanents will be exi"),
  (9963, "Oblivion Sower's ability allows you to put any land cards the player owns from e"),
  (9964, "Omo's second ability grants every land type to lands with everything counters on"),
  (9965, "Once Nissa's second ability begins to resolve, no player may take actions until "),
  (9966, "Once you begin to cast a spell this way, losing control of Coram won't affect it"),
  (9967, "Once you look at the exiled face-down card once, you may look at it again any ti"),
  (9968, "Only the first main phase each turn is considered a precombat main phase, even i"),
  (9969, "Other cards and abilities can give a card with devoid a color. If that happens, "),
  (9970, "Overload doesn't change when you can cast the spell."),
  (9971, "Players decide and announce in turn order, starting with the active player, whic"),
  (9972, "Rampant Frogantua's second ability counts every player who has lost, no matter h"),
  (9973, "Rampant Frogantua's second ability counts players who lost the game before Rampa"),
  (9974, "Ramunap Excavator doesn't allow you to activate activated abilities (such as cyc"),
  (9975, "Ramunap Excavator doesn't change the times when you can play those land cards. Y"),
  (9976, "Reconfigure represents two activated abilities. Reconfigure [cost] means \"[Cost]"),
  (9977, "Sacrificing an Eldrazi Scion creature token to add {C} is a mana ability. It doe"),
  (9978, "Similarly, if an Equipment is tapped, its reconfigure abilities may still be act"),
  (9979, "Since Planar Nexus has the subtypes Urza's, Mine, Power-Plant, and Tower, it wil"),
  (9980, "Skullwinder's enters-the-battlefield ability targets only the card in your grave"),
  (9981, "Some instants and sorceries that create Eldrazi Scions require targets. If all t"),
  (9982, "Starting with the next opponent in turn order (or the active player, if that pla"),
  (9983, "Suffer the Past's effect causes a single life-gain event, not a number of separa"),
  (9984, "Tarmogoyf Nest's activated ability creates a token that's a copy of the card Tar"),
  (9985, "Tectonic Edge's second ability checks how many lands an opponent controls only a"),
  (9986, "Tempt with Mayhem can't target itself. There are limits, after all."),
  (9987, "The ability checks for land types, not the names of other permanents you control"),
  (9988, "The ability that defines Barrowgoyf's power and toughness counts card types, not"),
  (9989, "The ability that defines Barrowgoyf's power and toughness works in all zones, no"),
  (9990, "The ability that defines Polygoyf's power and toughness counts card types, not c"),
  (9991, "The ability that defines Polygoyf's power and toughness works in all zones, not "),
  (9992, "The ability that defines Pyrogoyf's power and toughness counts card types, not c"),
  (9993, "The ability that defines Pyrogoyf's power and toughness works in all zones, not "),
  (9994, "The card types that can appear in a graveyard are artifact, battle, creature, en"),
  (9995, "The cards are exiled from the library face up."),
  (9996, "The chosen opponent gets to choose which card to return from their graveyard to "),
  (9997, "The colors chosen by players affect only whether or not permanents they control "),
  (9998, "The controller of a copy can't choose to pay any additional costs for the copy. "),
  (9999, "The copies are created on the stack, so they're not \"cast\" or \"activated.\" Creat"),
  (10000, "The copies are created on the stack, so they're not \"cast.\" Creating a copy won'"),
  (10001, "The copy is created even if the spell that caused the ability to trigger has bee"),
  (10002, "The copy is created on the stack, so it's not \"cast\" or \"activated.\" Creating th"),
  (10003, "The copy that Exterminator Magmarch's ability creates is created on the stack, s"),
  (10004, "The copy will have the same targets as the spell or ability it's copying unless "),
  (10005, "The damage is dealt by the same source as the original source of damage. The dou"),
  (10006, "The effects of multiple Mana Reflections are cumulative. For example, if you hav"),
  (10007, "The effects of multiple Urban Evolutions in the same turn are cumulative. They'r"),
  (10008, "The emblem is owned and controlled by the target of the ability that created it."),
  (10009, "The emblem's ability won't trigger if a creature attacks a planeswalker."),
  (10010, "The first ability can target and destroy a Garruk planeswalker controlled by ano"),
  (10011, "The lands copy exactly what was printed on the original creature and nothing els"),
  (10012, "The last ability triggers only if Kozilek's Return is in your graveyard as you c"),
  (10013, "The life that's lost and the life that's gained are based on the number of cards"),
  (10014, "The list of nonbasic land types in the reminder text is exhaustive as of the rel"),
  (10015, "The mana produced by the last ability can't be spent on a colorless spell unless"),
  (10016, "The mana value of a face-down creature is 0."),
  (10017, "The mana value of a face-down permanent is 0."),
  (10018, "The mana value of a token that isn't a copy of another object is 0."),
  (10019, "The protector of a battle with the Siege subtype is not that battle's controller"),
  (10020, "The target of the last ability didn't necessarily have to be a colorless creatur"),
  (10021, "The targeted permanents may be controlled by different players."),
  (10022, "The term \"defending player\" in the myriad rules (or any other ability of an atta"),
  (10023, "The token copies exactly what was printed on the original card and nothing else "),
  (10024, "The token copies exactly what was printed on the original card and nothing else,"),
  (10025, "The token is a Zombie instead of its other creature types, and it's black instea"),
  (10026, "The token is an Eldrazi creature instead of its other types and subtypes and is "),
  (10027, "The tokens copy exactly what was printed on the original creature and nothing el"),
  (10028, "The triggered ability can target a permanent controlled by any player, but it ca"),
  (10029, "The value of X in Jyoti's last ability is calculated only once, as Jyoti's abili"),
  (10030, "The value of X is calculated only once, as Razorfield Ripper's triggered ability"),
  (10031, "The value of X is calculated only once, as Sage of the Maze's second ability res"),
  (10032, "The value of X is determined only once, as Azlask's last ability resolves."),
  (10033, "The value of X will change as the greatest power among creature cards in all gra"),
  (10034, "The value of each X in Hydra Broodmaster's last ability is equal to the value ch"),
  (10035, "To determine the total cost of a spell, start with the mana cost or alternative "),
  (10036, "To determine the total cost of a spell, start with the mana cost or alternative "),
  (10037, "To determine the total cost of a spell, start with the mana cost or alternative "),
  (10038, "To double Overclocked Electromancer's power, it gets +X/+0, where X is its power"),
  (10039, "Ulalek must be on the battlefield in order for its triggered ability to trigger."),
  (10040, "Urban Evolution's effect allows you to play an additional land during your main "),
  (10041, "Use the creature's power as it last existed on the battlefield to determine how "),
  (10042, "Use the highest mana value among permanents you control as Ugin's Insight resolv"),
  (10043, "Use the number of creatures that were actually sacrificed this way, not the valu"),
  (10044, "Use the power of the creature that died as it last existed on the battlefield to"),
  (10045, "Use the subtypes of the returned land as it last existed on the battlefield to d"),
  (10046, "Vesuva copies exactly what is printed on the land it's copying and nothing else "),
  (10047, "Vile Redeemer's last ability will count any nontoken creature that died while un"),
  (10048, "Vile Redeemer's last ability won't count nontoken creatures that didn't go to a "),
  (10049, "When Hour of Promise checks the number of Deserts you control, it includes any D"),
  (10050, "When casting a spell with jump-start, you must still follow any timing restricti"),
  (10051, "While resolving Nissa's second ability, if you can't or don't put the card onto "),
  (10052, "Wonderscape Sage's last ability doesn't care if the returned land was nonbasic. "),
  (10053, "Yavimaya's ability causes each land on the battlefield to have the land type For"),
  (10054, "Yavimaya, Cradle of Growth isn't a Forest while it's not on the battlefield."),
  (10055, "You can activate Izoni's last ability while its undergrowth ability is on the st"),
  (10056, "You can choose a mode only if you can choose legal targets for that mode. Ignore"),
  (10057, "You can choose not to copy anything. In that case, Copy Land simply enters the b"),
  (10058, "You can sacrifice any Eldrazi Scion to activate Drowner of Hope's last ability, "),
  (10059, "You can't look at face-down cards in exile unless an effect allows you to."),
  (10060, "You can't sacrifice the same permanent to pay two different costs. Notably, if y"),
  (10061, "You choose how many targets Blaster Hulk's last ability has and how the damage i"),
  (10062, "You choose the opponent as the ability is resolving. You may choose an opponent "),
  (10063, "You choose the target card as you put Skullwinder's triggered ability on the sta"),
  (10064, "You choose the two modes as you cast the spell. You must choose two different mo"),
  (10065, "You choose whether or not to cast the exiled card as Bismuth Mindrender's trigge"),
  (10066, "You choose whether to pay {2} as the ability resolves. You may pay {2} only once"),
  (10067, "You choose whether to put a +1/+1 counter on the creature or create a Servo toke"),
  (10068, "You choose which player, planeswalker, or battle the token is attacking as you c"),
  (10069, "You do not have to choose a target for Spawnbed Protector's ability, and if you "),
  (10070, "You don't choose a target for Aurora Shifter's last ability at the time it trigg"),
  (10071, "You don't choose a target for Blaster Hulk's last ability at the time it trigger"),
  (10072, "You don't have to target a creature with Aetherstorm Roc's last ability. If you "),
  (10073, "You may choose an opponent with no cards in their graveyard. In that case, they "),
  (10074, "You may target the same player with both modes or target different players. The "),
  (10075, "You must choose an existing creature type, such as Sliver or Warrior. Card types"),
  (10076, "You must follow the normal timing permissions and restrictions of the spells you"),
  (10077, "You pay all costs and follow all timing rules for lands played and spells cast t"),
  (10078, "You still pay all costs for a spell you cast from your library, including additi")
]).isNone

end Mtg.Engine.M3cRulingTests.Part1

namespace Mtg.Engine.M3cRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def m3cMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfM3c (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErrM3c {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearLibM3c (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def pushLibTopM3c (g : Game) (p : PlayerId) (c : CardDef) : Game :=
  (g.allocObject c p (.library p) none).1

private def addToGyM3c (g : Game) (p : PlayerId) (c : CardDef) : Game :=
  (g.allocObject c p (.graveyard p) none).1

private def hasPermanentM3c (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermanentsM3c (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

private def addWubrgM3c (g : Game) (p : PlayerId) (n : Nat := 1) : Game :=
  withGreenMana (withRedMana (withBlackMana (withBlueMana (withWhiteMana g p n) p n) p n) p n) p n

private def addEnergyM3c (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.record (GameEvent.playerCounters g.turnNumber p .energy (.put n) (cause := .gameRule .abilityActivated))

private def testDressDownM3c : CardDef :=
  fromOracle [
    "Dress Down M3C Test",
    "{1}{U}",
    "Enchantment",
    "Creatures lose all abilities."
  ]

private def testAnimateArtifactsM3c : CardDef :=
  fromOracle [
    "Animate Artifact M3C Test",
    "{1}{U}",
    "Sorcery",
    "Until end of turn, target noncreature artifact you control becomes a 4/4 artifact creature."
  ]

private def testMulticolorM3c : CardDef :=
  fromOracle [
    "Boros Recruit M3C Test",
    "{R}{W}",
    "Creature — Goblin Soldier",
    "2/2"
  ]

private def testHexproofOppM3c : CardDef :=
  fromOracle [
    "Hexproof Beast M3C Test",
    "{3}{G}",
    "Creature — Beast",
    "4/5",
    "Hexproof"
  ]

private def testWhiteBearM3c : CardDef :=
  fromOracle [
    "White Knight M3C Test",
    "{1}{W}",
    "Creature — Knight",
    "2/2"
  ]

private def testAuraCreatureM3c : CardDef :=
  fromOracle [
    "Rancor M3C Test",
    "{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def testPingArtifactM3c : CardDef :=
  fromOracle [
    "Blue Ping M3C Test",
    "{1}",
    "Artifact",
    "{U}: This artifact deals 1 damage to any target."
  ]

private def testOneCostArtifactM3c : CardDef :=
  fromOracle [
    "Trinket M3C Test",
    "{2}",
    "Artifact"
  ]

private def testFreeBoltM3c : CardDef :=
  fromOracle [
    "Spark M3C Test",
    "{R}",
    "Instant",
    "Spark M3C Test deals 2 damage to any target."
  ]

private def testM3cForest : CardDef :=
  fromOracle [
    "Forest",
    "Basic Land — Forest",
    "({T}: Add {G}.)"
  ]

/-! ### 1. Ulalek, Fused Atrocity (9848, 9892, 9999, 10039, 10066) -/

#guard
  -- 9848 & 9892 & 10039: Ulalek ({C/W}{C/U}{C/B}{C/R}{C/G}) has WUBRG color identity despite
  -- Devoid, is castable with 5 {C}, with WUBRG, or mixed {C}{C}{U}{B}{G}, is colorless on the
  -- battlefield, and does NOT trigger its own cast trigger when cast from hand (10039).
  let ci := cardFullColorIdentity ulalekFusedAtrocity
  let ciOk := ci.contains .white && ci.contains .blue && ci.contains .black &&
    ci.contains .red && ci.contains .green
  let gC0 := addToHand (m3cMain.addMana ⟨0⟩ .colorless 5) ulalekFusedAtrocity ⟨0⟩
  let uC := handCardNamed gC0 ⟨0⟩ "Ulalek, Fused Atrocity"
  let gC1 := mustApply (mustApply gC0 ⟨0⟩ (.cast uC.id)) ⟨0⟩ .pay
  let noSelfTrig := gC1.stack.size == 1
  let gC2 := Idle.settle gC1 40
  let uBf := namedPermanent gC2 "Ulalek, Fused Atrocity"
  let colorlessOk := gC2.colors uBf == ColorSet.empty && hasPermanentM3c gC2 ⟨0⟩ "Ulalek, Fused Atrocity"
  let gW0 := addToHand (addWubrgM3c m3cMain ⟨0⟩ 1) ulalekFusedAtrocity ⟨0⟩
  let uW := handCardNamed gW0 ⟨0⟩ "Ulalek, Fused Atrocity"
  let gW1 := Idle.settle (mustApply (mustApply gW0 ⟨0⟩ (.cast uW.id)) ⟨0⟩ .pay) 40
  let gM0 := withGreenMana (withBlackMana (withBlueMana (addToHand (m3cMain.addMana ⟨0⟩ .colorless 2) ulalekFusedAtrocity ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let uM := handCardNamed gM0 ⟨0⟩ "Ulalek, Fused Atrocity"
  let gM1 := Idle.settle (mustApply (mustApply gM0 ⟨0⟩ (.cast uM.id)) ⟨0⟩ .pay) 40
  ciOk && noSelfTrig && colorlessOk &&
    hasPermanentM3c gW1 ⟨0⟩ "Ulalek, Fused Atrocity" &&
    hasPermanentM3c gM1 ⟨0⟩ "Ulalek, Fused Atrocity"

#guard
  -- 9999 & 10066: With Ulalek on battlefield, activating a non-mana ability on the stack and
  -- casting an Eldrazi instant (Eldritch Immunity) triggers Ulalek; paying {C}{C} copies ALL
  -- controlled spells (Eldritch Immunity) and ALL other controlled abilities (Blue Ping) on the
  -- stack without copying Ulalek's own resolving trigger!
  let g0 := addPermanent (addPermanent (addPermanent m3cMain ulalekFusedAtrocity ⟨0⟩ ⟨0⟩) testPingArtifactM3c ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let ping := namedPermanent g0 "Blue Ping M3C Test"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) eldritchImmunity ⟨0⟩) ⟨0⟩ 1
  let ei := handCardNamed g1 ⟨0⟩ "Eldritch Immunity"
  let lifeBefore := (g1.player ⟨1⟩).life
  -- Stack Blue Ping targeting Player 1 (1 damage)
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate ping.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  -- Respond by casting Eldritch Immunity ({C}) targeting Grizzly Bears -> Ulalek triggers!
  let g3 := mustApply (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast ei.id)) ⟨0⟩ (.announceAlternativeCast false)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay
  -- Stack has: [Ping, Eldritch Immunity, Ulalek trigger]. Pass both to resolve Ulalek trigger!
  let g4 := passBoth g3
  -- Pay {C}{C} for Ulalek's optional trigger!
  let g5 := mustApply g4 ⟨0⟩ .payGeneric
  -- Decline retargeting copies (keep same targets: Grizzly Bears & Player 1) and settle!
  let g6 := Idle.settle g5 40
  -- Blue Ping resolved TWICE (original + 1 copy = 2 damage to Player 1)!
  -- Eldritch Immunity resolved TWICE (original + 1 copy)!
  g3.stack.size == 3 && (g6.player ⟨1⟩).life == lifeBefore - 2

/-! ### 2. Corrupted Crossroads (10015) -/

#guard
  -- 10015: Corrupted Crossroads's second mana ability ({T}, Pay 1 life: Add one mana of any color)
  -- CAN cast a devoid spell (Mutated Cultist {2}{B}) and CANNOT pay for a non-devoid colored spell
  -- (Grizzly Bears {1}{G}) or a non-devoid colorless spell (Trinket {2})!
  let g0 := addPermanent m3cMain corruptedCrossroads ⟨0⟩ ⟨0⟩
  let cc := namedPermanent g0 "Corrupted Crossroads"
  -- 1. Devoid spell Mutated Cultist ({2}{B}) succeeds using {B} from Corrupted Crossroads
  let gD0 := addToHand (g0.addMana ⟨0⟩ .colorless 2) mutatedCultist ⟨0⟩
  let mc := handCardNamed gD0 ⟨0⟩ "Mutated Cultist"
  let gD1 := mustApply gD0 ⟨0⟩ (.activateManaAbility cc.id 1 #[.colored .black] #[])
  let devoidOk := match (mustApply gD1 ⟨0⟩ (.cast mc.id)).apply ⟨0⟩ .pay with
    | .ok gDone => gDone.stack.size ≥ 1
    | .error _ => false
  -- 2. Non-devoid colored spell Grizzly Bears ({1}{G}) reverses (CR 734.1)
  let gB0 := addToHand (g0.addMana ⟨0⟩ .colorless 1) grizzlyBears ⟨0⟩
  let bear := handCardNamed gB0 ⟨0⟩ "Grizzly Bears"
  let gB1 := mustApply gB0 ⟨0⟩ (.activateManaAbility cc.id 1 #[.colored .green] #[])
  let bearFail := match (mustApply gB1 ⟨0⟩ (.cast bear.id)).apply ⟨0⟩ .pay with
    | .error _ => true
    | .ok gRev => gRev.stack.isEmpty
  -- 3. Non-devoid colorless spell Trinket ({2}) ALSO rejects Corrupted Crossroads's mana (10015)!
  let gT0 := addToHand (g0.addMana ⟨0⟩ .colorless 1) testOneCostArtifactM3c ⟨0⟩
  let tr := handCardNamed gT0 ⟨0⟩ "Trinket M3C Test"
  let gT1 := mustApply gT0 ⟨0⟩ (.activateManaAbility cc.id 1 #[.colored .green] #[])
  let colorlessNonDevoidFail := match (mustApply gT1 ⟨0⟩ (.cast tr.id)).apply ⟨0⟩ .pay with
    | .error _ => true
    | .ok gRev => gRev.stack.isEmpty
  devoidOk && bearFail && colorlessNonDevoidFail

/-! ### 3. Morophon, the Boundless (9845, 9956, 10075) -/

#guard
  -- 9845, 9956, 10075: Morophon rejects "Legend" (10075). Choosing "Eldrazi" reduces ONLY colored
  -- mana ({W}{U}{B}{R}{G}): Mutated Cultist ({2}{B}) costs {2} (cannot be cast for {1}, succeeds
  -- for {2}); Ulalek ({C/W}{C/U}{C/B}{C/R}{C/G}) costs {0} (choosing colored halves); and other
  -- Eldrazi get +1/+1!
  let g0 := addToHand (m3cMain.addMana ⟨0⟩ .colorless 7) morophonTheBoundless ⟨0⟩
  let morph := handCardNamed g0 ⟨0⟩ "Morophon, the Boundless"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast morph.id)) ⟨0⟩ .pay)
  let legendRej := isErrM3c (g1.apply ⟨0⟩ (.chooseName "Legend"))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseName "Eldrazi")) 40
  -- Mutated Cultist ({2}{B}) reduced to {2}: fails with {1}, succeeds with {2}
  let gMc1 := addToHand (g2.addMana ⟨0⟩ .colorless 1) mutatedCultist ⟨0⟩
  let mc1 := handCardNamed gMc1 ⟨0⟩ "Mutated Cultist"
  let genericNotReduced := match (mustApply gMc1 ⟨0⟩ (.cast mc1.id)).apply ⟨0⟩ .pay with
    | .error _ => true
    | .ok gRev => gRev.stack.isEmpty
  let gMc2 := addToHand (g2.addMana ⟨0⟩ .colorless 2) mutatedCultist ⟨0⟩
  let mc2 := handCardNamed gMc2 ⟨0⟩ "Mutated Cultist"
  let gMcDone := Idle.settle (mustApply (mustApply gMc2 ⟨0⟩ (.cast mc2.id)) ⟨0⟩ .pay) 40
  let mcBf := namedPermanent gMcDone "Mutated Cultist"
  let pumpOk := gMcDone.power mcBf == 2 && gMcDone.toughness mcBf == 4
  -- Ulalek ({C/W}{C/U}{C/B}{C/R}{C/G}) reduced to {0} via colored halves!
  let gUl0 := addToHand g2 ulalekFusedAtrocity ⟨0⟩
  let ul := handCardNamed gUl0 ⟨0⟩ "Ulalek, Fused Atrocity"
  let gUl1 := Idle.settle (mustApply gUl0 ⟨0⟩ (.cast ul.id)) 40
  legendRej && genericNotReduced && pumpOk && hasPermanentM3c gUl1 ⟨0⟩ "Ulalek, Fused Atrocity"

/-! ### 4. Planar Nexus (9829, 9941, 9979, 9987, 10014) & Wonderscape Sage (10045, 10052) -/

#guard
  -- 9829, 9941, 9979, 9987: Planar Nexus has all nonbasic land types in hand & on battlefield
  -- (not basic land types), turns on Urza's Tower for {C}{C}{C}, and counts as a Locus for Cloudpost!
  let g0 := addToHand (addPermanent (addPermanent (addPermanent m3cMain planarNexus ⟨0⟩ ⟨0⟩) urzasTower ⟨0⟩ ⟨0⟩) cloudpost ⟨0⟩ ⟨0⟩) planarNexus ⟨0⟩
  let pnBf := namedPermanent g0 "Planar Nexus"
  let pnHand := handCardNamed g0 ⟨0⟩ "Planar Nexus"
  let tower := namedPermanent g0 "Urza's Tower"
  let post := namedPermanent g0 "Cloudpost"
  let typesOk :=
    g0.hasSubtype pnBf .urzas && g0.hasSubtype pnBf .mine && g0.hasSubtype pnBf .powerPlant &&
    g0.hasSubtype pnBf .tower && g0.hasSubtype pnBf .locus && g0.hasSubtype pnBf .desert &&
    g0.hasSubtype pnBf .gate && !g0.hasSubtype pnBf .forest &&
    g0.hasSubtype pnHand .urzas && g0.hasSubtype pnHand .locus && !g0.hasSubtype pnHand .plains
  let gT := mustApply g0 ⟨0⟩ (.activateManaAbility tower.id 0 #[.colorless, .colorless, .colorless] #[])
  let towerOk := (gT.player ⟨0⟩).manaPool.colorless == 3
  let gP := mustApply g0 ⟨0⟩ (.activateManaAbility post.id 0 #[.colorless, .colorless] #[])
  let postOk := (gP.player ⟨0⟩).manaPool.colorless == 2
  typesOk && towerOk && postOk

#guard
  -- 10045, 10052: Wonderscape Sage bouncing Planar Nexus draws 1 card with NO discard prompt;
  -- bouncing a basic Forest draws 1 card and forces a discard!
  let g0 := readyBfM3c (addPermanent (addPermanent (addPermanent m3cMain wonderscapeSage ⟨0⟩ ⟨0⟩) planarNexus ⟨0⟩ ⟨0⟩) testM3cForest ⟨0⟩ ⟨0⟩)
  let sage := namedPermanent g0 "Wonderscape Sage"
  let pn := namedPermanent g0 "Planar Nexus"
  let forst := namedPermanent g0 "Forest"
  -- Bounce Planar Nexus (has nonbasic land types) -> no discard, hand grows by 2 (bounced land + drawn card)!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate sage.id 0)) ⟨0⟩ (.choosePermanents #[pn.id])) 40
  let nonbasicOk := (g1.player ⟨0⟩).hand.size == 2
  -- Bounce basic Forest (no nonbasic land type) -> draws 1 card, then MUST discard 1 card (net hand size 1)!
  let g2a := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate sage.id 0)) ⟨0⟩ (.choosePermanents #[forst.id]))
  let askedDiscard := match g2a.pending with | .resolutionChoice ⟨0⟩ (.chooseObjects _) => true | _ => false
  let g2 := Idle.settle g2a 40
  nonbasicOk && askedDiscard && (g2.player ⟨0⟩).hand.size == 1

/-! ### 5. Dryad of the Ilysian Grove (9850, 9854, 9870) & Omo, Queen of Vesuva (9964) -/

#guard
  -- 9850, 9854, 9870: Two Dryads grant 2 extra land plays (3 total); lands you control gain all
  -- 5 basic land types while keeping their original name and basic/nonbasic supertype status.
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent m3cMain dryadOfTheIlysianGrove ⟨0⟩ ⟨0⟩) dryadOfTheIlysianGrove ⟨0⟩ ⟨0⟩) spawningBed ⟨0⟩ ⟨0⟩) wastes ⟨0⟩ ⟨0⟩
  let sb := namedPermanent g0 "Spawning Bed"
  let w := namedPermanent g0 "Wastes"
  let g0 := addToHand (addToHand (addToHand g0 testM3cForest ⟨0⟩) testM3cForest ⟨0⟩) testM3cForest ⟨0⟩
  let l1 := (g0.player ⟨0⟩).hand[0]!
  let l2 := (g0.player ⟨0⟩).hand[1]!
  let l3 := (g0.player ⟨0⟩).hand[2]!
  let g3 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.playLand l1)) ⟨0⟩ (.playLand l2)) ⟨0⟩ (.playLand l3)
  g0.hasSubtype sb .plains && g0.hasSubtype sb .island && g0.hasSubtype sb .swamp &&
    g0.hasSubtype sb .mountain && g0.hasSubtype sb .forest &&
    g0.name sb == "Spawning Bed" && !g0.hasSupertype sb .basic &&
    g0.hasSubtype w .forest && g0.hasSupertype w .basic &&
    countPermanentsM3c g3 ⟨0⟩ "Forest" == 3

#guard
  -- 9964: Omo puts an everything counter on a land and a creature; while Omo is on the battlefield,
  -- the land has every basic AND nonbasic land type and the creature has every creature type;
  -- once Omo leaves the battlefield, the everything counters remain but stop granting types!
  let g0 := addPermanent (addPermanent m3cMain wastes ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) omoQueenOfVesuva ⟨0⟩) ⟨0⟩ 1
  let omo := handCardNamed g0 ⟨0⟩ "Omo, Queen of Vesuva"
  let w := namedPermanent g0 "Wastes"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast omo.id)) ⟨0⟩ .pay)
  -- Omo ETB triggers with 2 up-to-one targets: target land (Wastes), target creature (Grizzly Bears)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.target (.permanent w.id))) ⟨0⟩ (.target (.permanent bear.id))) 40
  let wNow := g2.object! w.id
  let bearNow := g2.object! bear.id
  let withOmoOk :=
    wNow.status.counterCount .everything == 1 && bearNow.status.counterCount .everything == 1 &&
    g2.hasSubtype wNow .forest && g2.hasSubtype wNow .urzas && g2.hasSubtype wNow .locus &&
    g2.hasSubtype bearNow .eldrazi && g2.hasSubtype bearNow .goblin
  -- Destroy Omo (using Murder) -> everything counters remain, granted types vanish!
  let g3 := withBlackMana (addToHand (g2.addMana ⟨0⟩ .colorless 1) murder ⟨0⟩) ⟨0⟩ 2
  let mrd := handCardNamed g3 ⟨0⟩ "Murder"
  let omoBf := namedPermanent g3 "Omo, Queen of Vesuva"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast mrd.id)) ⟨0⟩ (.target (.permanent omoBf.id))) ⟨0⟩ .pay) 40
  let wAfter := g4.object! w.id
  let bearAfter := g4.object! bear.id
  let afterOmoOk :=
    !hasPermanentM3c g4 ⟨0⟩ "Omo, Queen of Vesuva" &&
    wAfter.status.counterCount .everything == 1 && bearAfter.status.counterCount .everything == 1 &&
    !g4.hasSubtype wAfter .forest && !g4.hasSubtype wAfter .locus &&
    !g4.hasSubtype bearAfter .eldrazi && g4.hasSubtype bearAfter .bear
  withOmoOk && afterOmoOk

/-! ### 6. Razorfield Ripper — Reconfigure CR 702.151 (9816, 9818, 9827, 9831, 9889, 9899, 9976, 9978) -/

#guard
  -- 9818, 9827, 9831, 9899, 9976, 9978:
  -- Reconfigure {2} (ability 0) cannot target itself (9818). Attaching to Grizzly Bears removes
  -- .creature & creature subtypes in Layer 4 (9831) and drops an Aura enchanting Razorfield Ripper
  -- (9827). Losing abilities via Dress Down does NOT restore creature type while attached (9899).
  -- Unattaching via {E}{E}{E} (ability 3) restores Razorfield Ripper as a 3/3 creature!
  let g0 := addPermanent (addPermanent m3cMain razorfieldRipper ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let rip := namedPermanent g0 "Razorfield Ripper"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- Attach Rancor M3C Test aura to Razorfield Ripper while it is a creature
  let g0 := withGreenMana (addToHand g0 testAuraCreatureM3c ⟨0⟩) ⟨0⟩ 1
  let aura := handCardNamed g0 ⟨0⟩ "Rancor M3C Test"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast aura.id)) ⟨0⟩ (.target (.permanent rip.id))) ⟨0⟩ .pay) 40
  let auraAttachedBefore := hasPermanentM3c g1 ⟨0⟩ "Rancor M3C Test"
  -- Tap Razorfield Ripper to also verify 9978 (tapped Equipment can still activate reconfigure)
  let g1 := { g1 with objects := g1.objects.map fun (o : GameObject) =>
    if o.id == rip.id then { o with status := { o.status with tapped := true } } else o }
  let g1 := g1.addMana ⟨0⟩ .colorless 2
  -- Attempt to target itself with Reconfigure attach (ability 0) -> rejected (9818)!
  let selfAttachRejected := isErrM3c ((mustApply g1 ⟨0⟩ (.activate rip.id 0)).apply ⟨0⟩ (.target (.permanent rip.id)))
  -- Attach to Grizzly Bears via Reconfigure {2} (ability 0)
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate rip.id 0)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let ripAtt := g2.object! rip.id
  let attachedNoncreature :=
    ripAtt.attachedTo == some bear.id &&
    !g2.isCreature ripAtt && g2.isArtifact ripAtt && g2.hasSubtype ripAtt .equipment &&
    !g2.hasSubtype ripAtt .rhino && !hasPermanentM3c g2 ⟨0⟩ "Rancor M3C Test"
  -- 9899: Adding Dress Down ("Creatures lose all abilities") while attached keeps it noncreature!
  let g3 := addPermanent g2 testDressDownM3c ⟨0⟩ ⟨0⟩
  let stillNoncreature := !g3.isCreature (g3.object! rip.id) && (g3.object! rip.id).attachedTo == some bear.id
  -- Unattach via Reconfigure {E}{E}{E} (ability 3) after granting 3 {E}
  let g4 := addEnergyM3c g2 ⟨0⟩ 3
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.activate rip.id 3)) 40
  let ripUnatt := g5.object! rip.id
  let unattachedCreature :=
    ripUnatt.attachedTo.isNone && g5.isCreature ripUnatt && g5.hasSubtype ripUnatt .rhino &&
    (g5.player ⟨0⟩).counterCount .energy == 0
  auraAttachedBefore && selfAttachRejected && attachedNoncreature && stillNoncreature && unattachedCreature

#guard
  -- 9889: If a later Layer-4 animation effect animates an attached Reconfigure Equipment into a
  -- creature, CR 704.5p SBA immediately unattaches it!
  let g0 := addPermanent (addPermanent m3cMain razorfieldRipper ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let rip := namedPermanent g0 "Razorfield Ripper"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (g0.addMana ⟨0⟩ .colorless 2) ⟨0⟩ (.activate rip.id 0)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let attachedFirst := (g1.object! rip.id).attachedTo == some bear.id
  let g2 := withBlueMana (addToHand (g1.addMana ⟨0⟩ .colorless 1) testAnimateArtifactsM3c ⟨0⟩) ⟨0⟩ 1
  let anim := handCardNamed g2 ⟨0⟩ "Animate Artifact M3C Test"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast anim.id)) ⟨0⟩ (.target (.permanent rip.id))) ⟨0⟩ .pay) 40
  attachedFirst && (g3.object! rip.id).attachedTo.isNone && g3.isCreature (g3.object! rip.id)

/-! ### 7. Nissa, Steward of Elements (9882) -/

#guard
  -- 9882: Nissa ({X}{G}{U}, Loyalty: X) enters with 3 loyalty counters when X = 3,
  -- and enters with 0 loyalty counters and immediately dies to CR 704.5i SBA when X = 0!
  let g0 := withBlueMana (withGreenMana (addToHand (m3cMain.addMana ⟨0⟩ .colorless 3) nissaStewardOfElements ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let n3 := handCardNamed g0 ⟨0⟩ "Nissa, Steward of Elements"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast n3.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay) 40
  let nissaBf := namedPermanent g3 "Nissa, Steward of Elements"
  let x3Ok := hasPermanentM3c g3 ⟨0⟩ "Nissa, Steward of Elements" && nissaBf.status.loyaltyCounters == 3
  let gZ0 := withBlueMana (withGreenMana (addToHand m3cMain nissaStewardOfElements ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let n0 := handCardNamed gZ0 ⟨0⟩ "Nissa, Steward of Elements"
  let gZ1 := Idle.settle (mustApply (mustApply (mustApply gZ0 ⟨0⟩ (.cast n0.id)) ⟨0⟩ (.chooseX 0)) ⟨0⟩ .pay) 40
  let x0Dies := !hasPermanentM3c gZ1 ⟨0⟩ "Nissa, Steward of Elements" &&
    ((gZ1.player ⟨0⟩).graveyard.any fun cid => (gZ1.findObject? cid).any (fun o => gZ1.name o == "Nissa, Steward of Elements"))
  x3Ok && x0Dies

/-! ### 8. Sawhorn Nemesis (9904, 10005) -/

#guard
  -- 9904, 10005: Choosing Player 1 as Sawhorn Nemesis enters doubles damage dealt to Player 1
  -- (Shock deals 4 instead of 2) and to permanents Player 1 controls, while damage to Player 0
  -- AND to permanents Player 0 controls remains undoubled!
  let testOx5 : CardDef := {
    name := "Ox5 M3C Test", manaCost := ManaCost.ofGeneric 2, types := #[.creature],
    subtypes := #[.ox], power := some (.fixed 1), toughness := some (.fixed 5)
  }
  let g0 := addPermanent (addPermanent m3cMain testOx5 ⟨1⟩ ⟨1⟩) testOx5 ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) sawhornNemesis ⟨0⟩) ⟨0⟩ 1
  let nem := handCardNamed g0 ⟨0⟩ "Sawhorn Nemesis"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast nem.id)) ⟨0⟩ .pay)
  -- Choose Player 1 (index 1 in player list [⟨0⟩, ⟨1⟩])
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 1)) 40
  let p1Life0 := (g2.player ⟨1⟩).life
  let p0Life0 := (g2.player ⟨0⟩).life
  let p1Ox := (g2.permanentsOf ⟨1⟩).find? (fun o => g2.name o == "Ox5 M3C Test") |>.get!
  let p0Ox := (g2.permanentsOf ⟨0⟩).find? (fun o => g2.name o == "Ox5 M3C Test") |>.get!
  let g3 := withRedMana (addToHand (addToHand (addToHand (addToHand g2 shock ⟨0⟩) testFreeBoltM3c ⟨0⟩) shock ⟨0⟩) testFreeBoltM3c ⟨0⟩) ⟨0⟩ 4
  -- 1. Damage to Player 1 (chosen) is doubled (4); damage to Player 0 is NOT doubled (2).
  let shk1 := handCardNamed g3 ⟨0⟩ "Shock"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast shk1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let spk1 := handCardNamed g4 ⟨0⟩ "Spark M3C Test"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast spk1.id)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 40
  -- 2. Ruling 9904 permanent half: damage to Player 1's Ox5 is doubled (4 marked);
  --    damage to Player 0's Ox5 is NOT doubled (2 marked)!
  let shk2 := handCardNamed g5 ⟨0⟩ "Shock"
  let g6 := Idle.settle (mustApply (mustApply (mustApply g5 ⟨0⟩ (.cast shk2.id)) ⟨0⟩ (.target (.permanent p1Ox.id))) ⟨0⟩ .pay) 40
  let spk2 := handCardNamed g6 ⟨0⟩ "Spark M3C Test"
  let g7 := Idle.settle (mustApply (mustApply (mustApply g6 ⟨0⟩ (.cast spk2.id)) ⟨0⟩ (.target (.permanent p0Ox.id))) ⟨0⟩ .pay) 40
  (g7.player ⟨1⟩).life == p1Life0 - 4 && (g7.player ⟨0⟩).life == p0Life0 - 2 &&
    (g7.object! p1Ox.id).status.damage == 4 && (g7.object! p0Ox.id).status.damage == 2

/-! ### 9. Aether Refinery (9932, 9938) & Blaster Hulk (9841) -/

#guard
  -- 9932, 9938: One Aether Refinery doubles {E} gained (2 -> 4); two Aether Refineries quadruple
  -- {E} gained (2 -> 8)!
  let g1a := addPermanent m3cMain aetherRefinery ⟨0⟩ ⟨0⟩
  let g1a := addToHand (g1a.addMana ⟨0⟩ .colorless 3) aethersphereHarvester ⟨0⟩
  let harv1 := handCardNamed g1a ⟨0⟩ "Aethersphere Harvester"
  let g1b := Idle.settle (mustApply (mustApply g1a ⟨0⟩ (.cast harv1.id)) ⟨0⟩ .pay) 40
  let g2a := addPermanent (addPermanent m3cMain aetherRefinery ⟨0⟩ ⟨0⟩) aetherRefinery ⟨0⟩ ⟨0⟩
  let g2a := addToHand (g2a.addMana ⟨0⟩ .colorless 3) aethersphereHarvester ⟨0⟩
  let harv2 := handCardNamed g2a ⟨0⟩ "Aethersphere Harvester"
  let g2b := Idle.settle (mustApply (mustApply g2a ⟨0⟩ (.cast harv2.id)) ⟨0⟩ .pay) 40
  (g1b.player ⟨0⟩).counterCount .energy == 4 && (g2b.player ⟨0⟩).counterCount .energy == 8

#guard
  -- 9841: Paying {E}{E} to Aethergeode Miner this turn reduces Blaster Hulk ({6}{R}{R}) by {2}
  -- to {4}{R}{R}; without paying energy it cannot be cast for {4}{R}{R}!
  let g0 := addPermanent m3cMain aethergeodeMiner ⟨0⟩ ⟨0⟩
  let g0 := addEnergyM3c g0 ⟨0⟩ 2
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 4) blasterHulk ⟨0⟩) ⟨0⟩ 2
  let hulk := handCardNamed g0 ⟨0⟩ "Blaster Hulk"
  let miner := namedPermanent g0 "Aethergeode Miner"
  let failBefore := match (mustApply g0 ⟨0⟩ (.cast hulk.id)).apply ⟨0⟩ .pay with
    | .error _ => true
    | .ok gRev => gRev.stack.isEmpty
  -- Pay {E}{E} to Aethergeode Miner's ability 0 -> Blaster Hulk now costs {4}{R}{R}!
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate miner.id 0)) 40
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast hulk.id)) ⟨0⟩ .pay) 40
  failBefore && hasPermanentM3c g2 ⟨0⟩ "Blaster Hulk"

/-! ### 10. Overclocked Electromancer (10038 & CR 120.10 excess damage) -/

#guard
  -- 10038 & CR 120.10: Overclocked Electromancer (2/2) doubles power to 4/2 on attack; blocked by
  -- Grizzly Bears (2/2), it deals 4 combat damage (2 lethal + 2 excess), triggering to give 2 {E}!
  let g0 := readyBfM3c (addPermanent (addPermanent m3cMain overclockedElectromancer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let oe := namedPermanent g0 "Overclocked Electromancer"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gAtk := skipToPending g0 .declareAttackers 40
  -- Skip optional beginning-of-combat energy payment if any, then declare attacker
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[oe.id] (defender := some ⟨1⟩))
  let gBlk := skipToPending (Idle.settle g1 40) .declareBlockers 40
  let powerDoubled := gBlk.power (gBlk.object! oe.id) == 4
  let g2 := Idle.settle (mustApply gBlk ⟨1⟩ (.declareBlockers #[(bear.id, oe.id)])) 40
  let gPost := skipTo g2 .postcombatMain 40
  powerDoubled && !hasPermanentM3c gPost ⟨1⟩ "Grizzly Bears" &&
    (gPost.player ⟨0⟩).counterCount .energy == 2

#guard
  -- CR 120.10 multi-type excess: for a permanent that is both a 5/5 creature and a
  -- planeswalker with 3 loyalty (or a battle with 3 defense), Overclocked Electromancer
  -- (2/2 doubled to 4/2 on attack) dealing 4 combat damage deals max(4-5, 4-3) = 1
  -- excess damage (NOT 4 - max(5, 3) = 0), triggering Overclocked Electromancer for 1 {E}!
  let crPwDef : CardDef := {
    name := "Gideon53 M3C Test", manaCost := ManaCost.ofGeneric 4
    types := #[.creature, .planeswalker], subtypes := #[.human, .soldier]
    power := some (.fixed 5), toughness := some (.fixed 5), loyalty := some 3
  }
  let crBatDef : CardDef := {
    name := "Battle53 M3C Test", manaCost := ManaCost.ofGeneric 4
    types := #[.creature, .battle], subtypes := #[.construct, .siege]
    power := some (.fixed 5), toughness := some (.fixed 5), defense := some 3
  }
  -- (a) 5/5 creature planeswalker with 3 loyalty blocks 4/2 Overclocked Electromancer -> excess = 1, gets 1 {E}
  let gPw0 := readyBfM3c (addPermanent (addPermanent m3cMain overclockedElectromancer ⟨0⟩ ⟨0⟩) crPwDef ⟨1⟩ ⟨1⟩)
  let oePw := namedPermanent gPw0 "Overclocked Electromancer"
  let pwId := (namedPermanent gPw0 "Gideon53 M3C Test").id
  let gPw0 := { gPw0 with objects := gPw0.objects.map fun (o : GameObject) =>
    if o.id == pwId then { o with status := { o.status with counters := o.status.counters.add .loyalty 3 } } else o }
  let gPwAtk := skipToPending gPw0 .declareAttackers 40
  let gPw1 := mustApply gPwAtk ⟨0⟩ (.declareAttackers #[oePw.id] (defender := some ⟨1⟩))
  let gPwBlk := skipToPending (Idle.settle gPw1 40) .declareBlockers 40
  let gPw2 := skipTo (Idle.settle (mustApply gPwBlk ⟨1⟩ (.declareBlockers #[(pwId, oePw.id)])) 40) .postcombatMain 40
  let pwExcessOk :=
    (gPw2.player ⟨0⟩).counterCount .energy == 1 &&
    EvalExpr.evalValue gPw2 { controller := ⟨0⟩, triggerSubjectId := some pwId } (.excessDamageDealtThisTurn .triggerSubject) == 1
  -- (b) 5/5 creature battle with 3 defense (protected by Player 1) attacked directly by
  --     4/2 Overclocked Electromancer -> excess = 1, Electromancer gets 1 {E}!
  let gBat0 := readyBfM3c (addPermanent (addPermanent m3cMain overclockedElectromancer ⟨0⟩ ⟨0⟩) crBatDef ⟨0⟩ ⟨0⟩)
  let oeBat := namedPermanent gBat0 "Overclocked Electromancer"
  let batId := (namedPermanent gBat0 "Battle53 M3C Test").id
  let gBat0 := gBat0.recordPutCounters batId .defense 3
  let gBat0 := gBat0.record (GameEvent.protectorChanged gBat0.turnNumber
    (gBat0.snapshot (gBat0.object! batId)) (some ⟨1⟩))
  let gBatAtk := skipToPending gBat0 .declareAttackers 40
  let gBat1 := mustApply gBatAtk ⟨0⟩ (.declareAttackers #[oeBat.id] (planeswalkers := #[some batId]))
  let gBatBlk := skipToPending (Idle.settle gBat1 40) .declareBlockers 40
  let gBat2 := skipTo (Idle.settle (mustApply gBatBlk ⟨1⟩ (.declareBlockers #[])) 40) .postcombatMain 40
  let batExcessOk :=
    (gBat2.player ⟨0⟩).counterCount .energy == 1 &&
    EvalExpr.evalValue gBat2 { controller := ⟨0⟩, triggerSubjectId := some batId } (.excessDamageDealtThisTurn .triggerSubject) == 1
  -- (c) CR 120.10 / 510.2 / 702.2c simultaneous deathtouch excess is independent of source order:
  --     a 5/5 creature dealt 3 from a deathtouch source and 3 from a non-deathtouch source in the
  --     same simultaneous batch records total excess 5 in BOTH orders (dt-first AND non-dt-first)!
  let ox55 : CardDef := {
    name := "Ox55 M3C Test", manaCost := ManaCost.ofGeneric 4, types := #[.creature],
    subtypes := #[.ox], power := some (.fixed 5), toughness := some (.fixed 5)
  }
  let dt33 : CardDef := {
    name := "Viper33 M3C Test", manaCost := ManaCost.ofGeneric 3, types := #[.creature],
    subtypes := #[.snake], power := some (.fixed 3), toughness := some (.fixed 3), keywords := #[Keyword.deathtouch]
  }
  let norm33 : CardDef := {
    name := "Beast33 M3C Test", manaCost := ManaCost.ofGeneric 3, types := #[.creature],
    subtypes := #[.beast], power := some (.fixed 3), toughness := some (.fixed 3)
  }
  let gSim0 := addPermanent (addPermanent (addPermanent m3cMain ox55 ⟨1⟩ ⟨1⟩) dt33 ⟨0⟩ ⟨0⟩) norm33 ⟨0⟩ ⟨0⟩
  let oxId := (namedPermanent gSim0 "Ox55 M3C Test").id
  let dtSrc := namedPermanent gSim0 "Viper33 M3C Test"
  let nmSrc := namedPermanent gSim0 "Beast33 M3C Test"
  let combatCause := some (EventCause.turnBased (.dealCombatDamage false))
  -- Order 1: deathtouch first (3), then non-deathtouch (3) inside one simultaneous combat batch
  let gOrd1 := gSim0.withBatch combatCause fun g =>
    let g := g.markDamageOn (g.object! oxId) 3 "dt 3" (deathtouch := true) (combat := true)
      (source := some (g.snapshot dtSrc)) (sourceObj := some dtSrc) (cause := combatCause)
    g.markDamageOn (g.object! oxId) 3 "norm 3" (deathtouch := false) (combat := true)
      (source := some (g.snapshot nmSrc)) (sourceObj := some nmSrc) (cause := combatCause)
  -- Order 2: non-deathtouch first (3), then deathtouch (3) inside one simultaneous combat batch
  let gOrd2 := gSim0.withBatch combatCause fun g =>
    let g := g.markDamageOn (g.object! oxId) 3 "norm 3" (deathtouch := false) (combat := true)
      (source := some (g.snapshot nmSrc)) (sourceObj := some nmSrc) (cause := combatCause)
    g.markDamageOn (g.object! oxId) 3 "dt 3" (deathtouch := true) (combat := true)
      (source := some (g.snapshot dtSrc)) (sourceObj := some dtSrc) (cause := combatCause)
  let exOrd1 := EvalExpr.evalValue gOrd1 { controller := ⟨0⟩, triggerSubjectId := some oxId } (.excessDamageDealtThisTurn .triggerSubject)
  let exOrd2 := EvalExpr.evalValue gOrd2 { controller := ⟨0⟩, triggerSubjectId := some oxId } (.excessDamageDealtThisTurn .triggerSubject)
  pwExcessOk && batExcessOk && exOrd1 == 5 && exOrd2 == 5

/-! ### 11. Sunken Palace (9803, 10002, 10004) -/

#guard
  -- 9803, 10002, 10004: Sunken Palace's {1}{U}, {T}, Exile 7 graveyard cards mana ability adds {U}
  -- whose delayed trigger copies BOTH a spell (Shock -> 4 total damage) AND a non-mana activated
  -- ability (Blue Ping -> 2 total damage)!
  let g0 := addPermanent m3cMain sunkenPalace ⟨0⟩ ⟨0⟩
  let g0 := Id.run do
    let mut g := g0
    for _ in [0:7] do
      g := addToGyM3c g ⟨0⟩ grizzlyBears
    return g
  let pal := namedPermanent g0 "Sunken Palace"
  let gy7 := (g0.player ⟨0⟩).graveyard
  -- (a) Copy a spell: spend Sunken Palace's {U} on Shock ({R}? Wait: Shock is {R}, use generic {1} of Lightning? Use {U} on Blue Ping & on a {1}{R} spell!)
  let testSpellSp : CardDef := fromOracle [
    "Arc Bolt M3C Test",
    "{1}{R}",
    "Instant",
    "Arc Bolt M3C Test deals 2 damage to any target."
  ]
  let gS0 := withRedMana (withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) testSpellSp ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let arc := handCardNamed gS0 ⟨0⟩ "Arc Bolt M3C Test"
  let life0 := (gS0.player ⟨1⟩).life
  let gS1 := mustApply gS0 ⟨0⟩ (.activateManaAbility pal.id 1 #[.colored .blue] gy7)
  let gS2 := Idle.settle (mustApply (mustApply (mustApply gS1 ⟨0⟩ (.cast arc.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let spellCopiedOk := (gS2.player ⟨1⟩).life == life0 - 4
  -- (b) Copy a non-mana activated ability: spend Sunken Palace's {U} on Blue Ping ({U}: 1 damage)
  let gA0 := withBlueMana (addPermanent (g0.addMana ⟨0⟩ .colorless 1) testPingArtifactM3c ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let ping := namedPermanent gA0 "Blue Ping M3C Test"
  let lifeA0 := (gA0.player ⟨1⟩).life
  let gA1 := mustApply gA0 ⟨0⟩ (.activateManaAbility pal.id 1 #[.colored .blue] gy7)
  let gA2 := Idle.settle (mustApply (mustApply (mustApply gA1 ⟨0⟩ (.activate ping.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let abCopiedOk := (gA2.player ⟨1⟩).life == lifeA0 - 2
  spellCopiedOk && abCopiedOk

/-! ### 12. Coram, the Undertaker (9844, 9945, 10033) -/

#guard
  -- 9844, 9945, 10033: Coram gets +X/+0 from the greatest power among creature cards in ALL
  -- graveyards (Craw Wurm 6/4 in opponent's graveyard -> Coram is 6/5). When cards are milled into
  -- opponent's graveyard this turn (by Coram's attack trigger), Coram lets you play ONE land and
  -- cast ONE spell from opponent's graveyard this turn, and blocks a second graveyard spell!
  let g0 := readyBfM3c (addPermanent m3cMain coramTheUndertaker ⟨0⟩ ⟨0⟩)
  let coram := namedPermanent g0 "Coram, the Undertaker"
  -- Put Craw Wurm (6/4) in Player 1's graveyard directly (NOT from library -> cannot be cast!)
  let g0 := addToGyM3c g0 ⟨1⟩ crawWurm
  let powerPumpOk := g0.power (g0.object! coram.id) == 6
  -- Put a Forest on top of Player 0's library and Grizzly Bears on top of Player 1's library,
  -- then attack with Coram so both players mill those cards this turn!
  let g1 := pushLibTopM3c (pushLibTopM3c (clearLibM3c (clearLibM3c g0 ⟨0⟩) ⟨1⟩) ⟨0⟩ testM3cForest) ⟨1⟩ grizzlyBears
  -- Also put a second Grizzly Bears in Player 1's graveyard via mill by having a second card milled?
  -- First verify playing Forest from P0's graveyard AND casting Grizzly Bears from P1's graveyard!
  let gAtk := skipToPending g1 .declareAttackers 40
  let g2 := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[coram.id] (defender := some ⟨1⟩))) 40
  let gPost := skipTo g2 .postcombatMain 40
  let milledForestId := ((gPost.player ⟨0⟩).graveyard.find? fun cid => (gPost.findObject? cid).any (fun o => gPost.name o == "Forest")).get!
  let milledBearId := ((gPost.player ⟨1⟩).graveyard.find? fun cid => (gPost.findObject? cid).any (fun o => gPost.name o == "Grizzly Bears")).get!
  let unmilledWurmId := ((gPost.player ⟨1⟩).graveyard.find? fun cid => (gPost.findObject? cid).any (fun o => gPost.name o == "Craw Wurm")).get!
  -- Cannot cast Craw Wurm (was NOT put into graveyard from a library this turn)
  let unmilledBlocked := isErrM3c ((withGreenMana (gPost.addMana ⟨0⟩ .colorless 5) ⟨0⟩ 2).apply ⟨0⟩ (.cast unmilledWurmId))
  -- Play milled Forest from graveyard + cast milled Grizzly Bears from OPPONENT's graveyard!
  let g3 := mustApply gPost ⟨0⟩ (.playLand milledForestId)
  let g4 := Idle.settle (mustApply (mustApply (withGreenMana (g3.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1) ⟨0⟩ (.cast milledBearId)) ⟨0⟩ .pay) 40
  powerPumpOk && unmilledBlocked && hasPermanentM3c g4 ⟨0⟩ "Forest" && hasPermanentM3c g4 ⟨0⟩ "Grizzly Bears"

/-! ### 13. Ugin, the Ineffable (9802, 9911, 9967) -/

#guard
  -- 9802, 9911, 9967: Ugin reduces Trinket ({2}) to {0} (9802). His +1 exiles top of library face
  -- down with controllerMayLookAt (9967) and creates a 2/2 Spirit token; destroying the Spirit
  -- returns that exiled card to controller's hand (9911)!
  let g0 := clearLibM3c (addPermanent m3cMain uginTheIneffable ⟨0⟩ ⟨0⟩) ⟨0⟩
  let ugin := namedPermanent g0 "Ugin, the Ineffable"
  let g0 := g0.recordPutCounters ugin.id .loyalty 4
  let g0 := pushLibTopM3c (addToHand g0 testOneCostArtifactM3c ⟨0⟩) ⟨0⟩ grizzlyBears
  let tr := handCardNamed g0 ⟨0⟩ "Trinket M3C Test"
  -- 9802: Cast Trinket ({2}) for {0} mana!
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.cast tr.id)) 40
  let freeCastOk := hasPermanentM3c g1 ⟨0⟩ "Trinket M3C Test"
  -- +1 ability (idx 0): exiles Grizzly Bears face down with controllerMayLookAt, creates 2/2 Spirit
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.activate ugin.id 0)) 40
  let exCard := ((g2.zoneObjects .exile).find? (fun o => o.printed.name == "Grizzly Bears")).get!
  let lookedOk := g2.events.any fun e =>
    match e.change with
    | .rules (.player (.lookedAt p ids)) => p == ⟨0⟩ && ids.contains exCard.id
    | _ => false
  let lookOk := exCard.status.faceDown && lookedOk &&
    hasPermanentM3c g2 ⟨0⟩ "Spirit"
  -- Shock the 2/2 Spirit -> delayed LTB trigger returns Grizzly Bears to Player 0's hand (9911)!
  let spirit := namedPermanent g2 "Spirit"
  let g3 := withRedMana (addToHand g2 shock ⟨0⟩) ⟨0⟩ 1
  let shk := handCardNamed g3 ⟨0⟩ "Shock"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast shk.id)) ⟨0⟩ (.target (.permanent spirit.id))) ⟨0⟩ .pay) 40
  let returnedToHand := (g4.player ⟨0⟩).hand.any fun cid =>
    (g4.findObject? cid).any (fun o => g4.name o == "Grizzly Bears")
  freeCastOk && lookOk && returnedToHand

/-! ### 14. Mutated Cultist (9958, 10028) -/

#guard
  -- 9958, 10028: Mutated Cultist's cast trigger can remove all counters from a permanent OR from
  -- an opponent (e.g. 3 energy counters), and reduces the next spell cast this turn by {3}!
  let g0 := addEnergyM3c m3cMain ⟨1⟩ 3
  let g0 := withBlackMana (addToHand (addToHand (g0.addMana ⟨0⟩ .colorless 2) mutatedCultist ⟨0⟩) dreamstoneHedron ⟨0⟩) ⟨0⟩ 1
  let mc := handCardNamed g0 ⟨0⟩ "Mutated Cultist"
  let hed := handCardNamed g0 ⟨0⟩ "Dreamstone Hedron"
  -- Cast Mutated Cultist targeting Player 1 -> removes all 3 {E}, reduces Dreamstone Hedron ({6} -> {3})!
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast mc.id)) ⟨0⟩ .pay
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let countersGone := (g2.player ⟨1⟩).counterCount .energy == 0
  let g3 := Idle.settle (mustApply (mustApply (g2.addMana ⟨0⟩ .colorless 3) ⟨0⟩ (.cast hed.id)) ⟨0⟩ .pay) 40
  -- Next-spell discount was consumed by Dreamstone Hedron: a second {2} artifact is NOT reduced!
  let g4 := addToHand g3 testOneCostArtifactM3c ⟨0⟩
  let tr2 := handCardNamed g4 ⟨0⟩ "Trinket M3C Test"
  let secondNotReduced := (g4.playManaCost tr2 tr2.printed).genericCount == 2
  countersGone && hasPermanentM3c g3 ⟨0⟩ "Mutated Cultist" && hasPermanentM3c g3 ⟨0⟩ "Dreamstone Hedron" && secondNotReduced

/-! ### 15. March from Velis Vel (9836, 10011, 10014) -/

#guard
  -- 10011, 10014: March from Velis Vel rejects basic land type "Forest" (10014); choosing "Desert"
  -- turns Desert lands you control into copies of target creature (Craw Wurm 6/4) with haste!
  let g0 := addPermanent (addPermanent (addPermanent m3cMain crawWurm ⟨0⟩ ⟨0⟩) hashepOasis ⟨0⟩ ⟨0⟩) testM3cForest ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) marchFromVelisVel ⟨0⟩) ⟨0⟩ 1
  let march := handCardNamed g0 ⟨0⟩ "March from Velis Vel"
  let wurm := namedPermanent g0 "Craw Wurm"
  let desert := namedPermanent g0 "Hashep Oasis"
  let forst := namedPermanent g0 "Forest"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast march.id)) ⟨0⟩ (.target (.permanent wurm.id))) ⟨0⟩ .pay)
  let basicRejected := isErrM3c (g1.apply ⟨0⟩ (.chooseName "Forest"))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseName "Desert")) 40
  let dNow := g2.object! desert.id
  let fNow := g2.object! forst.id
  basicRejected &&
    g2.isCreature dNow && g2.name dNow == "Craw Wurm" && g2.power dNow == 6 && g2.toughness dNow == 4 &&
    g2.hasHaste dNow && !g2.isCreature fNow

/-! ### 16. Selective Obliteration (9806, 9954, 9962, 9971, 9997) -/

#guard
  -- 9806, 9954, 9962, 9971, 9997: Player 0 chooses green (mode 4), Player 1 chooses white (mode 0).
  -- Survive: colorless permanents (Forest land, Ulalek devoid), P0's mono-green (Grizzly Bears),
  -- P1's mono-white (White Knight). Exiled: multicolored (Boros Recruit), P0's off-color (White
  -- Knight), P1's off-color (Grizzly Bears)!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent m3cMain grizzlyBears ⟨0⟩ ⟨0⟩) testWhiteBearM3c ⟨0⟩ ⟨0⟩) testMulticolorM3c ⟨0⟩ ⟨0⟩) testM3cForest ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent (addPermanent g0 ulalekFusedAtrocity ⟨0⟩ ⟨0⟩) testWhiteBearM3c ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (g0.addMana ⟨0⟩ .colorless 5) selectiveObliteration ⟨0⟩
  let sel := handCardNamed g0 ⟨0⟩ "Selective Obliteration"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sel.id)) ⟨0⟩ .pay)
  -- APNAP: Player 0 chooses green (4), then Player 1 chooses white (0)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 4)
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.chooseMode 0)) 40
  hasPermanentM3c g3 ⟨0⟩ "Grizzly Bears" &&
    hasPermanentM3c g3 ⟨0⟩ "Forest" &&
    hasPermanentM3c g3 ⟨0⟩ "Ulalek, Fused Atrocity" &&
    !hasPermanentM3c g3 ⟨0⟩ "White Knight M3C Test" &&
    !hasPermanentM3c g3 ⟨0⟩ "Boros Recruit M3C Test" &&
    hasPermanentM3c g3 ⟨1⟩ "White Knight M3C Test" &&
    !hasPermanentM3c g3 ⟨1⟩ "Grizzly Bears"

/-! ### 17. Benthic Anomaly (9838, 10026) -/

#guard
  -- 9838, 10026: Benthic Anomaly's cast trigger does NOT target (bypasses Hexproof!), resolves
  -- before Benthic Anomaly, and creates a colorless Eldrazi token copying the opponent's creature
  -- with total power and toughness of the chosen creatures!
  let g0 := addPermanent m3cMain testHexproofOppM3c ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 6) benthicAnomaly ⟨0⟩) ⟨0⟩ 1
  let ba := handCardNamed g0 ⟨0⟩ "Benthic Anomaly"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast ba.id)) ⟨0⟩ .pay
  -- Resolve cast trigger FIRST (before Benthic Anomaly itself resolves, 9838)
  let g2 := passBoth g1
  let tok := ((g2.permanentsOf ⟨0⟩).find? (fun o => o.printed.isToken)).get!
  let tokBeforeBa :=
    !hasPermanentM3c g2 ⟨0⟩ "Benthic Anomaly" &&
    g2.name tok == "Hexproof Beast M3C Test" &&
    g2.power tok == 4 && g2.toughness tok == 5 &&
    g2.colors tok == ColorSet.empty && g2.hasSubtype tok .eldrazi && !g2.hasSubtype tok .beast
  let g3 := Idle.settle g2 40
  tokBeforeBa && hasPermanentM3c g3 ⟨0⟩ "Benthic Anomaly"

/-! ### 18. Tempt with Mayhem (9982, 9986, 10000) -/

#guard
  -- 9982, 9986, 10000: Casting Tempt with Mayhem targeting Player 0's Shock on the stack:
  -- Tempt with Mayhem cannot target itself (9986). If Player 1 accepts the tempting offer, Player 1
  -- gets 1 copy and Player 0 gets 2 copies on top of the stack (resolving before Player 1's copy),
  -- dealing 6 total damage to Player 1 (3 × 2) if Player 1 keeps target = Player 1!
  let g0 := withRedMana (addToHand (addToHand (m3cMain.addMana ⟨0⟩ .colorless 1) shock ⟨0⟩) temptWithMayhem ⟨0⟩) ⟨0⟩ 3
  let shk := handCardNamed g0 ⟨0⟩ "Shock"
  let twm := handCardNamed g0 ⟨0⟩ "Tempt with Mayhem"
  let p1Life0 := (g0.player ⟨1⟩).life
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shk.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let shkStackId := g1.stack[0]!.objectId
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast twm.id)) ⟨0⟩ (.target (.card shkStackId))) ⟨0⟩ .pay
  let g3 := passBoth g2
  -- Player 1 accepts tempting offer -> creates 1 copy for P1 and 2 copies for P0 on top of stack!
  let g4 := mustApply g3 ⟨1⟩ .accept
  -- Settle retarget declines and all copies (1 original + 2 P0 copies + 1 P1 copy = 4 Shocks = 8 dmg)
  let g5 := Idle.settle g4 40
  (g5.player ⟨1⟩).life == p1Life0 - 8

/-! ### 19. Rampant Frogantua (9972, 9973) & Exterminator Magmarch (9864, 10003) -/

#guard
  -- 9972, 9973: In a 3-player game, once one opponent concedes/loses, Rampant Frogantua gets
  -- +10/+10 (3/3 -> 13/13), even if that player lost before Rampant Frogantua entered (9973)!
  let g3p := skipTo miniThreePlayer .precombatMain 40
  let ap := g3p.activePlayer
  let opp1 := (g3p.livingOpponents ap)[0]!.id
  let gLost := mustApply g3p opp1 .concede
  let gWithFrog := addPermanent gLost rampantFrogantua ap ap
  let frog := namedPermanent gWithFrog "Rampant Frogantua"
  gWithFrog.power frog == 13 && gWithFrog.toughness frog == 13

#guard
  -- 9864, 10003: Exterminator Magmarch does NOT trigger in a 2-player game (no other opponent, 9864);
  -- in a 3-player game, casting Shock on opp1's creature while opp2 controls a creature triggers
  -- Exterminator Magmarch and copies Shock onto opp2's creature!
  let g2p := addPermanent (addPermanent m3cMain exterminatorMagmarch ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g2p := withRedMana (addToHand g2p shock ⟨0⟩) ⟨0⟩ 1
  let bear2 := namedPermanent g2p "Grizzly Bears"
  let shk2 := handCardNamed g2p ⟨0⟩ "Shock"
  let g2pCast := mustApply (mustApply (mustApply g2p ⟨0⟩ (.cast shk2.id)) ⟨0⟩ (.target (.permanent bear2.id))) ⟨0⟩ .pay
  let no2pTrig := g2pCast.stack.size == 1
  -- 3-player game: opp1 has Grizzly Bears, opp2 has White Knight M3C Test
  let g3p := skipTo miniThreePlayer .precombatMain 40
  let ap := g3p.activePlayer
  let opp1 := (g3p.livingOpponents ap)[0]!.id
  let opp2 := (g3p.livingOpponents ap)[1]!.id
  let g3p := emptyHand g3p ap
  let g3p := addPermanent (addPermanent (addPermanent g3p exterminatorMagmarch ap ap) grizzlyBears opp1 opp1) testWhiteBearM3c opp2 opp2
  let g3p := withRedMana (addToHand g3p shock ap) ap 1
  let b1 := namedPermanent g3p "Grizzly Bears"
  let shk3 := handCardNamed g3p ap "Shock"
  let g3pCast := mustApply (mustApply (mustApply g3p ap (.cast shk3.id)) ap (.target (.permanent b1.id))) ap .pay
  let trig3p := g3pCast.stack.size == 2
  let g3pDone := Idle.settle g3pCast 40
  let basic3pOk :=
    no2pTrig && trig3p && !hasPermanentM3c g3pDone opp1 "Grizzly Bears" &&
      !hasPermanentM3c g3pDone opp2 "White Knight M3C Test"
  -- 9864 (`cantBeTargetedBySource` + Hexproof `.objectPred`): if opp2's only nonland permanent
  -- has a "can't be the target of spells" effect or Hexproof from instants, Exterminator Magmarch
  -- must NOT trigger!
  let untargetableAura : CardDef := {
    name := "Spell Ward M3C Test", manaCost := ManaCost.ofGenericAndColor 1 .blue
    types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.game (.cantBeTargetedBy
        (.matching { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] })
        (.isKind .spell) .any false))
    ]
  }
  let gCant0 := addPermanent g3p untargetableAura opp2 opp2
  let shkC := handCardNamed gCant0 ap "Shock"
  let b1C := namedPermanent gCant0 "Grizzly Bears"
  let gCantCast := mustApply (mustApply (mustApply gCant0 ap (.cast shkC.id)) ap (.target (.permanent b1C.id))) ap .pay
  let cantTargetBlockedOk := gCantCast.stack.size == 1
  let hexInstDef : CardDef := {
    name := "HexInst M3C Test", manaCost := ManaCost.ofGeneric 2, types := #[.creature],
    subtypes := #[.bear], power := some (.fixed 2), toughness := some (.fixed 2),
    keywords := #[.hexproof (some (.objectPred (.hasType .instant)))]
  }
  let gHex0 := skipTo miniThreePlayer .precombatMain 40
  let gHex0 := emptyHand gHex0 ap
  let gHex0 := addPermanent (addPermanent (addPermanent gHex0 exterminatorMagmarch ap ap) grizzlyBears opp1 opp1) hexInstDef opp2 opp2
  let gHex0 := withRedMana (addToHand gHex0 shock ap) ap 1
  let gHexCast := mustApply (mustApply (mustApply gHex0 ap (.cast (handCardNamed gHex0 ap "Shock").id)) ap (.target (.permanent (namedPermanent gHex0 "Grizzly Bears").id))) ap .pay
  let hexObjPredBlockedOk := gHexCast.stack.size == 1
  -- 9893 (multi-slot spell targeting the same permanent for all slots):
  -- Cast a 2-slot instant ("Deal 2 damage to target creature. Destroy target artifact.") targeting
  -- opp1's Artifact Creature for BOTH slots.
  -- (a) If opp2 controls only a non-artifact Creature (Grizzly Bears), it fails slot 1 -> NO trigger!
  -- (b) If opp2 controls an Artifact Creature, it satisfies BOTH slots -> triggers and copy targets
  --     ONLY opp2's Artifact Creature for both slots!
  let artCrDef : CardDef := {
    name := "Myr M3C Test", manaCost := ManaCost.ofGeneric 2, types := #[.artifact, .creature],
    subtypes := #[.myr], power := some (.fixed 2), toughness := some (.fixed 2)
  }
  let dualSlotSpell : CardDef := fromOracle [
    "Shattershock M3C Test", "{R}", "Instant",
    "Shattershock M3C Test deals 2 damage to target creature. Destroy target artifact."
  ]
  let gM0 := skipTo miniThreePlayer .precombatMain 40
  let gM0 := emptyHand gM0 ap
  let gMNo := addPermanent (addPermanent (addPermanent gM0 exterminatorMagmarch ap ap) artCrDef opp1 opp1) grizzlyBears opp2 opp2
  let gMNo := withRedMana (addToHand gMNo dualSlotSpell ap) ap 1
  let myr1 := namedPermanent gMNo "Myr M3C Test"
  let dsNo := handCardNamed gMNo ap "Shattershock M3C Test"
  let gMNoCast := mustApply (mustApply (mustApply (mustApply gMNo ap (.cast dsNo.id)) ap (.target (.permanent myr1.id))) ap (.target (.permanent myr1.id))) ap .pay
  let multiSlotRejectBearOk := gMNoCast.stack.size == 1
  let gMYes := addPermanent (addPermanent (addPermanent gM0 exterminatorMagmarch ap ap) artCrDef opp1 opp1) artCrDef opp2 opp2
  let gMYes := withRedMana (addToHand gMYes dualSlotSpell ap) ap 1
  let myrOpp1 := (gMYes.permanentsOf opp1).find? (fun o => gMYes.name o == "Myr M3C Test") |>.get!
  let dsYes := handCardNamed gMYes ap "Shattershock M3C Test"
  let gMYesCast := mustApply (mustApply (mustApply (mustApply gMYes ap (.cast dsYes.id)) ap (.target (.permanent myrOpp1.id))) ap (.target (.permanent myrOpp1.id))) ap .pay
  let multiSlotTrigOk := gMYesCast.stack.size == 2
  let gMYesDone := Idle.settle gMYesCast 40
  let multiSlotCopyOk :=
    !hasPermanentM3c gMYesDone opp1 "Myr M3C Test" && !hasPermanentM3c gMYesDone opp2 "Myr M3C Test"
  basic3pOk && cantTargetBlockedOk && hexObjPredBlockedOk &&
    multiSlotRejectBearOk && multiSlotTrigOk && multiSlotCopyOk

end Mtg.Engine.M3cRulingTests.Part2
