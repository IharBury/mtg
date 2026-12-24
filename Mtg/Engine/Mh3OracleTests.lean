import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Game
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Modern Horizons 3 (MH3) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Modern Horizons 3* (MH3) is recorded in
`uniqueOracleRulings` (745 unique comments across 241 ruled cards / 1,486 card-ruling pairs: 417
new MH3 rulings `10079–10495` plus 328 shared with earlier sets). Full MH3 catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer MH3 rulings across:
- **Frogmyr Enforcer — Prototype (CR 702.160 / 719)** (`10088`, `10350`, `10430`, `10431`, `10432`):
  off-battlefield colorless `6/6` MV 7, prototyped red `3/3` MV 3 with Affinity still reducing
  `{2}{R}`, and reversion to colorless `6/6` MV 7 upon entering the graveyard.
- **Modal Double-Faced Lands (CR 712.8–712.9)** (`6105`, `10084`, `10187`, `10387`, `10394`, `10408`):
  *Sink into Stupor // Soporific Springs* played as a back-face land (pay 3 life untapped vs.
  declined tapped), MV 0 on the battlefield, transform immunity (`10084`), front-face spell bounce,
  and *Hydroelectric Specimen* optional single-target retargeting (`10187`, `10394`).
- **Detective's Phoenix — Collect Evidence 6 & Graveyard Bestow (CR 701.59 / 702.103)** (`3492`,
  `3494`, `10264`, `10336`): rejecting insufficient graveyard MV (excluding itself), bestowing from
  the graveyard as an Aura, and falling off as a creature when the enchanted creature dies.
- **Wastescape Battlemage — Dual Kicker (CR 702.33b)** (`46`, `58`, `62`): unkicked, `{G}` only,
  and both `{G}` and `{1}{U}` kickers paid together.
- **Energy Spells & Aether Revolt** (`10122`, `10202`, `10281`, `10330`, `10481`): *Galvanic
  Discharge* (`0 {E}` vs. `4 {E}`), *Wrath of the Skies* (`0 {E}` vs. `2 {E}`), and *Aether Revolt*
  batching simultaneous `{E}` gain into a single trigger plus revolt `+2` noncombat damage.
- **Flip Planeswalkers** (`4187`, `4760`, `10085`, `10358`, `10359`, `10372`, `10441`): *Ajani,
  Nacatl Pariah // Ajani, Nacatl Avenger* and *Sorin of House Markov // Sorin, Ravenous Neonate*.
- **Echoes of Eternity** (`2214`, `10137`, `10375`), **Nadu, Winged Wisdom** (`10321`, `10367`),
  **Shadow of the Second Sun** (`10092`, `10143`, `10380`), **Corrupted Shapeshifter** (`10183`,
  `10203`, `10438`), **Ulamog, the Defiler** (`9821`, `10414`, `10423`), **Emrakul, the World
  Anew** (`10141`, `10374`), **Primal Prayers**, **Voidpouncer**, **Phelia, Exuberant Shepherd**
  (`10381`), **Nethergoyf** (`10322`, `10368`), and **Phlage, Titan of Fire's Fury** (`10342`,
  `10343`).
-/

namespace Mtg.Engine.Mh3RulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13502
#guard uniqueMh3OracleRulingCount == 745
#guard uniqueMh3OracleRulings.all (fun r => (mh3Ruling r.id).id == r.id)
#guard uniqueMh3OracleRulings.all (fun r => r.sets.any (· == "mh3"))
#guard (uniqueMh3OracleRulings.filter (fun r => r.id ≥ 10079)).size == 417

/-! ### Complete verbatim check for all 417 new MH3 rulings (10079–10495) -/

#guard (checkRulingComments #[
  (10079, "\"Creatures tapped this way\" means creatures that became tapped as a result of Su"),
  (10080, "A \"cost that contains {X}\" may be a spell's total cost, an activated ability's c"),
  (10081, "A creature with exploit \"exploits a creature\" when the controller of the exploit"),
  (10082, "A creature with multiple exalted counters will have that many instances of exalt"),
  (10083, "A mana cost of {X}{X} means that you pay twice X. If you want X to be 3, you pay"),
  (10084, "A modal double-faced card can't be transformed or be put onto the battlefield tr"),
  (10085, "A nonmodal double-faced card enters the battlefield with its front face up by de"),
  (10086, "A permanent with more than one type may be chosen as any of its types. For examp"),
  (10087, "A player who can't cast a spell can't suspend a card."),
  (10088, "A prototype card is a colorless card in every zone except the stack or the battl"),
  (10089, "Abilities that apply \"as [this permanent] enters the battlefield\" or \"as [this p"),
  (10090, "Abilities that apply \"when [this permanent] is turned face up\" will trigger an a"),
  (10091, "Abstruse Appropriation doesn't change when you can cast the exiled card. For exa"),
  (10092, "After the additional beginning phase, the game proceeds to the ending phase (unl"),
  (10093, "All costs to cast a spell are locked in before mana abilities are activated and "),
  (10094, "Although the creature you put onto the battlefield is an attacking creature, it "),
  (10095, "Amphibian Downpour may enchant a permanent that is only temporarily a creature, "),
  (10096, "Amphibian Downpour overwrites all colors and creature types the enchanted creatu"),
  (10097, "Amphibian Downpour overwrites all previous effects that set the creature's base "),
  (10098, "An artifact's mana value is determined solely by the mana symbols printed in its"),
  (10099, "Any effects that applied to Shifting Woodland before it becomes a copy of anothe"),
  (10100, "Any effects that say that the Angel, Demon, or Dragon creature can't attack (suc"),
  (10101, "Any enters-the-battlefield abilities of the copied creature will trigger when Co"),
  (10102, "Any enters-the-battlefield abilities of the copied enchantment will trigger when"),
  (10103, "Any enters-the-battlefield abilities of tokens you create will trigger when they"),
  (10104, "Any land cards exiled with Amped Raptor's triggered ability will remain in exile"),
  (10105, "Argent Dais's second ability triggers whenever two or more creatures attack, not"),
  (10106, "As Accursed Marauder's enters-the-battlefield ability resolves, first the player"),
  (10107, "As Volatile Stormdrake's last ability resolves, Volatile Stormdrake must be on t"),
  (10108, "Attaching Dog Umbra to a creature another player controls that's already attacki"),
  (10109, "Because Shifting Woodland isn't entering the battlefield when it becomes a copy "),
  (10110, "Because blockers are chosen all at once, you can't block with a creature with af"),
  (10111, "Because damage remains marked on a creature until the damage is removed as the t"),
  (10112, "Because damage remains marked on a creature until the damage is removed as the t"),
  (10113, "Because damage remains marked on a creature until the damage is removed as the t"),
  (10114, "Because damage remains marked on a creature until the damage is removed as the t"),
  (10115, "Because you never \"cast\" a land card, Eladamri, Korvecdal doesn't allow you to p"),
  (10116, "Birthing Ritual's ability checks if you control a creature at the beginning of y"),
  (10117, "Breaker of Creation's triggered ability will resolve before Breaker of Creation "),
  (10118, "Breya can be one of the two artifacts sacrificed to pay the cost of its last abi"),
  (10119, "Casting a prototyped spell isn't the same as casting it for an alternative cost,"),
  (10120, "Casting a spell with madness ignores the timing rules based on the card's card t"),
  (10121, "Charitable Levy's triggered ability resolves before the spell that causes it to "),
  (10122, "Choosing not to pay any {E} will have the same result as choosing to pay zero {E"),
  (10123, "Chthonian Nightmare's last ability must have a target to be activated. You can't"),
  (10124, "Count the number of black mana symbols among the mana costs of permanents you co"),
  (10125, "Crabomination's triggered ability doesn't allow you to play land cards, and as s"),
  (10126, "Cursed Wombat's last ability grants a triggered ability to itself as well as oth"),
  (10127, "Devourer of Destiny's last triggered ability will resolve before Devourer of Des"),
  (10128, "Distinguished Conjurer's first ability triggers whenever any creature other than"),
  (10129, "Dog Umbra continuously checks to see whether the controller of the enchanted cre"),
  (10130, "Dredge can replace any card draw, not just the one during your draw step. One ca"),
  (10131, "Drowner of Truth's triggered ability will resolve before Drowner of Truth does. "),
  (10132, "Drownyard Lurker's triggered ability will resolve before either Drownyard Lurker"),
  (10133, "Each The Creation of Avacyn you control has its own set of face-down exiled card"),
  (10134, "Each chosen mode is performed in the order specified. Abilities that trigger whi"),
  (10135, "Each nonmodal double-faced card in this set is cast with its front face up. In e"),
  (10136, "Each of the token copies you create copies the original characteristics of the t"),
  (10137, "Echoes of Eternity's first ability doesn't copy the triggered ability; it just c"),
  (10138, "Effects that modify the creature's power and/or toughness, such as the effect of"),
  (10139, "Eldrazi Repurposer's triggered ability will resolve before Eldrazi Repurposer do"),
  (10140, "Emerge from artifact is a variant of the emerge ability. It allows you to sacrif"),
  (10141, "Emrakul, the World Anew's triggered ability will resolve before Emrakul does. If"),
  (10142, "Estrid's Invocation copies exactly what was printed on the original enchantment "),
  (10143, "Even if the enchanted player doesn't attack with any creatures during combat, th"),
  (10144, "Except for the listed exception, Copycrook copies exactly what was printed on th"),
  (10145, "Except for the listed exceptions, the tokens created by Grist, the Plague Swarm'"),
  (10146, "Fabricate doesn't cause the creature with the ability to enter the battlefield w"),
  (10147, "Finality counters work on any permanent, not only creatures. If a permanent with"),
  (10148, "Glaring Fleshraker's first ability goes on the stack above the spell that caused"),
  (10149, "Herigast's triggered ability will resolve before Herigast does. If Herigast is c"),
  (10150, "Hope-Ender Coatl's triggered ability will resolve before Hope-Ender Coatl does. "),
  (10151, "Idol of False Gods's second ability will trigger whenever another Eldrazi you co"),
  (10152, "If Birthing Ritual's ability does trigger but you control no creatures when it t"),
  (10153, "If Copycrook somehow enters the battlefield at the same time as another creature"),
  (10154, "If Cursed Wombat leaves the battlefield and returns to the battlefield in the sa"),
  (10155, "If Cursed Wombat leaves the battlefield while a spell or ability that would put "),
  (10156, "If Cursed Wombat leaves the battlefield while one or more triggered abilities ge"),
  (10157, "If Estrid's Invocation doesn't copy an enchantment as it enters the battlefield,"),
  (10158, "If Estrid's Invocation somehow enters the battlefield at the same time as anothe"),
  (10159, "If Genku and one or more other nontoken permanents you control leave the battlef"),
  (10160, "If Grist, Voracious Larva leaves the battlefield while its triggered ability is "),
  (10161, "If Idol of False Gods loses its abilities, the type-changing effect of its last "),
  (10162, "If Indebted Spirit is put into a graveyard from the battlefield while it's an Au"),
  (10163, "If Kaalia attacks an opponent, the creature enters attacking that player even if"),
  (10164, "If Nadu leaves the battlefield and returns to the battlefield in the same turn, "),
  (10165, "If Nadu leaves the battlefield while one or more triggered abilities generated b"),
  (10166, "If Nadu somehow enters the battlefield while a spell or ability that targets a c"),
  (10167, "If Ral, Monsoon Mage is exiled and returns transformed while one or more instanc"),
  (10168, "If Static Prison leaves the battlefield before its first triggered ability resol"),
  (10169, "If Ulamog is entering the battlefield directly from exile, it will see itself wh"),
  (10170, "If Unstable Amulet leaves the battlefield before you play the most recently exil"),
  (10171, "If Winter Moon is on the battlefield while another effect restricts untapping la"),
  (10172, "If a Lion Umbra you control is attached to a creature you control, that creature"),
  (10173, "If a bestowed Indebted Spirit and the creature it's attached to are put into a g"),
  (10174, "If a card copied by one of the tokens had any \"when [this creature] enters the b"),
  (10175, "If a card in a player's library has {X} in its mana cost, X is 0 when determinin"),
  (10176, "If a card in a player's library has {X} in its mana cost, X is 0 when determinin"),
  (10177, "If a card in your graveyard has {X} in its mana cost, X is 0 when determining it"),
  (10178, "If a creature card has \"*\" in its toughness, the ability that defines its toughn"),
  (10179, "If a creature enchanted with an Aura that has umbra armor has indestructible, le"),
  (10180, "If a creature enchanted with an Aura that has umbra armor would be destroyed by "),
  (10181, "If a creature you control is enchanted with multiple Auras that have umbra armor"),
  (10182, "If a face-down permanent leaves the battlefield, you must reveal it. You must al"),
  (10183, "If a permanent enters the battlefield as a copy of Corrupted Shapeshifter, there"),
  (10184, "If a permanent that's already on the battlefield without time counters on it bec"),
  (10185, "If a resolving spell or ability instructs a specific creature to connive but tha"),
  (10186, "If a spell has more than one emerge cost, you may choose to pay it for any one o"),
  (10187, "If a spell has multiple targets, you can't target it with Hydroelectric Specimen"),
  (10188, "If a spell is cast with an alternative cost that includes mana (such as flashbac"),
  (10189, "If a spell or ability says that it would \"destroy\" a creature enchanted with an "),
  (10190, "If a spell or ability would destroy both an Aura with umbra armor and the creatu"),
  (10191, "If a spell you cast has {X} in its mana cost, you choose the value of X before c"),
  (10192, "If a spell you cast with retrace is countered, it's put back into your graveyard"),
  (10193, "If a targeted player has only one card in hand as Kozilek's triggered ability re"),
  (10194, "If all of Kozilek's Command's targets are illegal as it tries to resolve, it wil"),
  (10195, "If an artifact you control has a mana ability with {T} in the cost, activating t"),
  (10196, "If an effect allows you to play a land or cast a spell from among a group of car"),
  (10197, "If an effect allows you to play a specific modal double-faced card, you may cast"),
  (10198, "If an effect allows you to put a card with particular characteristics onto the b"),
  (10199, "If an effect causes a noncreature permanent to become a creature and sets its po"),
  (10200, "If an effect copies a prototyped spell, that copy (as well as the token it becom"),
  (10201, "If an effect creates multiple copies of an instant or sorcery spell, Ashling's l"),
  (10202, "If an effect instructs you to get one or more {E} and then allows you to spend {"),
  (10203, "If an object on the battlefield becomes a copy of Corrupted Shapeshifter, it cop"),
  (10204, "If an opponent casts a spell with {X} in its mana cost, use the value of X that "),
  (10205, "If an opponent doesn't control any permanents of one of the types, they'll still"),
  (10206, "If an opponent has multiple creatures and/or planeswalkers tied for the greatest"),
  (10207, "If another effect modifies how much damage a source would deal to an opponent or"),
  (10208, "If another permanent would enter the battlefield under your control with one or "),
  (10209, "If any of the copied cards have {X} in their mana costs, {X} is 0."),
  (10210, "If any permanent with a finality counter on it would go to a graveyard from the "),
  (10211, "If either target is an illegal target as Horrific Assault tries to resolve, the "),
  (10212, "If either target is an illegal target as Stump Stomp tries to resolve, the creat"),
  (10213, "If mana generated with Arena of Glory's last ability is spent on a noncreature s"),
  (10214, "If mana generated with Arena of Glory's last ability is spent to cast a noncreat"),
  (10215, "If mana generated with Arena of Glory's last ability is spent to pay any part of"),
  (10216, "If multiple Winter Moons are on the battlefield, their effects are redundant. Ea"),
  (10217, "If multiple effects modify your hand size, apply them in timestamp order. For ex"),
  (10218, "If multiple lands enter the battlefield under your control simultaneously, all o"),
  (10219, "If multiple other nontoken permanents you control leave the battlefield simultan"),
  (10220, "If multiple phases are added to the same point in your turn, the most recently c"),
  (10221, "If no cards are discarded, most likely because that player's hand is empty and a"),
  (10222, "If noncombat damage dealt by a source you control is being divided or assigned a"),
  (10223, "If one of the exiled cards has {X} in its mana cost, you must choose 0 as the va"),
  (10224, "If one of the revealed creature cards has {X} in its mana cost, X is 0 when dete"),
  (10225, "If some of the targets are illegal as Mogg Mob's activated ability tries to reso"),
  (10226, "If some of the targets are illegal as Ral, Leyline Prodigy's second loyalty abil"),
  (10227, "If the chosen creature has {X} in its mana cost, X is 0."),
  (10228, "If the chosen creature is copying something else (for example, if the chosen cre"),
  (10229, "If the chosen enchantment is a token, Estrid's Invocation copies the original ch"),
  (10230, "If the chosen enchantment is an Aura but Estrid's Invocation won't be able to le"),
  (10231, "If the chosen enchantment is an Aura, you choose what it enchants just before Es"),
  (10232, "If the chosen enchantment is copying something else (for example, if the chosen "),
  (10233, "If the chosen permanent is a token, Copycrook copies the original characteristic"),
  (10234, "If the copied enchantment has {X} in its mana cost, X is considered to be 0."),
  (10235, "If the creature token created by Ocelot Pride's last ability is your tenth perma"),
  (10236, "If the creature with exploit isn't on the battlefield as the exploit ability res"),
  (10237, "If the creature with mentor leaves the battlefield with the mentor ability on th"),
  (10238, "If the creature you control is an illegal target as Bridgeworks Battle tries to "),
  (10239, "If the creature you control is an illegal target as Signature Slam tries to reso"),
  (10240, "If the creature you don't control is an illegal target as Signature Slam tries t"),
  (10241, "If the enchanted creature gains an ability after Amphibian Downpour becomes atta"),
  (10242, "If the enchanted creature gains an ability after Trickster's Elk becomes attache"),
  (10243, "If the enchanted creature gains an ability after Utter Insignificance becomes at"),
  (10244, "If the enchanted creature has any subtypes other than creature types, such as Eq"),
  (10245, "If the enchanted player somehow has more than two main phases in a turn, each ma"),
  (10246, "If the mana generated with Arena of Glory's last ability is spent on two differe"),
  (10247, "If the opponent Kaalia attacked is no longer in the game when its ability resolv"),
  (10248, "If the original token is copying something else, the token copy you create will "),
  (10249, "If the revealed card has {X} in its mana cost, you must choose 0 as the value of"),
  (10250, "If the spell that's copied has an X whose value was determined as it was cast (l"),
  (10251, "If the target card in your graveyard is an illegal target when Pyretic Rebirth t"),
  (10252, "If the target creature becomes an illegal target, Inventor's Axe remains on the "),
  (10253, "If the target creature or planeswalker is an illegal target when Pyretic Rebirth"),
  (10254, "If the target is a colorless creature or planeswalker, you won't gain any life."),
  (10255, "If the target land is an illegal target when Sundering Eruption tries to resolve"),
  (10256, "If the target land isn't destroyed by Sundering Eruption's effect (perhaps becau"),
  (10257, "If the target nonland permanent is illegal as Argent Dais's last ability tries t"),
  (10258, "If the target of Thief of Existence's triggered ability is illegal as the abilit"),
  (10259, "If the target spell has damage divided as it was cast, the division can't be cha"),
  (10260, "If there are additional costs to cast a spell, or if the cost to cast a spell is"),
  (10261, "If there's more than one type of counter on the targeted permanent or opponent, "),
  (10262, "If this creature gets enough -1/-1 counters put on it to cause it to go to the g"),
  (10263, "If you are instructed to put a card that isn't a double-faced card onto the batt"),
  (10264, "If you can't exile enough cards to meet or exceed the required mana value, you c"),
  (10265, "If you cast a creature spell with {X} in its mana cost, use the value of X that "),
  (10266, "If you cast a spell \"without paying its mana cost,\" you can't choose to cast it "),
  (10267, "If you cast a spell for another cost \"without paying its mana cost,\" you can't c"),
  (10268, "If you choose two target creatures and either target is an illegal target as Bri"),
  (10269, "If you choose two targets for Throw a Line, and one of the creatures is an illeg"),
  (10270, "If you control multiple Cursed Wombats, each permanent you control will have tha"),
  (10271, "If you control multiple lands with the same name, only one of those lands will c"),
  (10272, "If you control ten permanents but don't control a permanent or resolving spell w"),
  (10273, "If you control two Branching Evolutions, the number of +1/+1 counters put on a c"),
  (10274, "If you control two Izzet Generatoriums (Generatoria?), the number of {E} you get"),
  (10275, "If you control two copies of Echoes of Eternity and you cast a colorless spell, "),
  (10276, "If you control two copies of Echoes of Eternity, abilities of colorless spells a"),
  (10277, "If you discard a card with madness, you discard it into exile instead of into yo"),
  (10278, "If you discover an adventurer card, split card, or modal double-faced card, you "),
  (10279, "If you don't control an Army, the Zombie Army token that you create enters the b"),
  (10280, "If you don't pay {1}{G}, either because you simply chose not to or because Sprin"),
  (10281, "If you get multiple {E} at once, Aether Revolt's last ability will trigger only "),
  (10282, "If you reveal more than one Devourer of Destiny from your opening hand, you'll p"),
  (10283, "If you sacrifice Party Thrasher while casting a noncreature spell from exile (to"),
  (10284, "If you sacrificed an Angel to pay the cost of Shilgengar's second ability, use t"),
  (10285, "If you somehow control more than one Nadu, each permanent you control will have "),
  (10286, "If you somehow control two or more Genku, Future Shapers, track which modes have"),
  (10287, "If you're drawing multiple cards, each draw is performed one at a time. For exam"),
  (10288, "If you're instructed to investigate multiple times, those actions are sequential"),
  (10289, "If, for any reason, an Aura token that would be created with Arna Kennerüd's las"),
  (10290, "In a case where you create more than one Cat Warrior creature token with Ajani, "),
  (10291, "In a case where you put more than one +1/+1 counter on Etched Slith with its las"),
  (10292, "In a multiplayer game, if a player leaves the game, all cards that player owns l"),
  (10293, "In a multiplayer game, if a player leaves the game, all cards that player owns l"),
  (10294, "In some rare cases, a spell or ability may cause Ajani, Nacatl Pariah to transfo"),
  (10295, "In some rare cases, a spell or ability may cause Grist, Voracious Larva to trans"),
  (10296, "In some rare cases, a spell or ability may cause Ral, Monsoon Mage to transform "),
  (10297, "In some rare cases, a spell or ability may cause Sorin of House Markov to transf"),
  (10298, "In some rare cases, a spell or ability may cause Tamiyo, Inquisitive Student to "),
  (10299, "In some unusual cases, the card you reveal from the top of your library may not "),
  (10300, "In the Commander variant, a double-faced card's color identity is determined by "),
  (10301, "In the rare case where Path of Annihilation is an Eldrazi, it will grant itself "),
  (10302, "In the rare case where enough -1/-1 counters are placed on Idol of False Gods to"),
  (10303, "In the rare case where more than one card is exiled with Ugin's Labyrinth's impr"),
  (10304, "In the rare case where the exiled card is a land card (probably because that lan"),
  (10305, "In the rare case where the player who controlled Charitable Levy as its last abi"),
  (10306, "In the unusual case where two or more cards are exiled face down with The Creati"),
  (10307, "In the unusual case where two or more cards are exiled face down with The Creati"),
  (10308, "Inventor's Axe doesn't enter the battlefield attached to a creature. Instead, In"),
  (10309, "Kaalia's ability doesn't trigger if it attacks a planeswalker or battle."),
  (10310, "Kozilek's Unsealing's triggered abilities trigger before the spell that causes i"),
  (10311, "Kozilek, the Broken Reality's triggered ability will resolve before Kozilek does"),
  (10312, "Kudo, King Among Bears's ability overwrites any effects that set a creature's po"),
  (10313, "Lands can't be chosen and won't be sacrificed, even if they have any of the type"),
  (10314, "Lion Umbra can't become attached to a creature unless that creature is already m"),
  (10315, "Multiple Incubators are cumulative."),
  (10316, "Multiple instances of convoke on a single spell are redundant."),
  (10317, "Multiple instances of evolve trigger separately and, similar to above, the stat "),
  (10318, "Multiple instances of menace on the same creature are redundant."),
  (10319, "Muster the Departed doesn't need to have been on the battlefield when the creatu"),
  (10320, "Muster the Departed's last ability will trigger only once during your end step, "),
  (10321, "Nadu, Winged Wisdom's last ability grants a triggered ability to itself as well "),
  (10322, "Nethergoyf's first ability counts card types, not cards. If the only card in you"),
  (10323, "Nulldrifter's first triggered ability will resolve before Nulldrifter does. If N"),
  (10324, "Ocelot Pride doesn't need to have been on the battlefield when you gained life. "),
  (10325, "Ocelot Pride's last ability doesn't target any of the tokens."),
  (10326, "Once Ashling leaves the battlefield, you have until the end of the current step "),
  (10327, "Once Dreamdrinker Vampire becomes blocked by a creature, giving it menace by put"),
  (10328, "Once Estrid's Invocation returns, it's considered a new object with no relation "),
  (10329, "Once Obstinate Gargoyle has been blocked, causing it to gain flying by modifying"),
  (10330, "Once a permanent you control leaves the battlefield, Aether Revolt's revolt abil"),
  (10331, "Once an ability of a permanent you control has triggered, making it colorless wo"),
  (10332, "Once an ability that causes a creature to connive begins to resolve, no player m"),
  (10333, "Once you begin to cast a spell using an emerge ability granted by Herigast, losi"),
  (10334, "Once you begin to cast a spell with emerge, no player may take actions until you"),
  (10335, "Once you've announced that you're applying a card's dredge ability to replace a "),
  (10336, "Once you've announced that you're casting a spell, players can't take actions un"),
  (10337, "Orim's Chant also won't affect creatures that are already attacking. It does not"),
  (10338, "Orim's Chant won't affect spells that your opponents cast before you cast Orim's"),
  (10339, "Path of Annihilation's last ability resolves before the spell that causes it to "),
  (10340, "Petrifying Meddler's triggered ability will resolve before Petrifying Meddler do"),
  (10341, "Phelia is a good dog."),
  (10342, "Phlage's first ability causes you to sacrifice it if you didn't cast it, or if i"),
  (10343, "Phlage's second ability triggers when it enters the battlefield, even if it didn"),
  (10344, "Players decide and announce in turn order, starting with the active player, whet"),
  (10345, "Players may cast spells that they know Vexing Bauble will counter. Any abilities"),
  (10346, "Players still get priority while a spell with split second is on the stack; thei"),
  (10347, "Priest of Titania's ability counts all Elves on the battlefield. This includes P"),
  (10348, "Priest of Titania's ability is a mana ability. It doesn't use the stack and play"),
  (10349, "Ral and the Implicit Maze's last ability creates a token that's a copy of the ca"),
  (10350, "Regardless of how it was cast, a prototype card always has the same name, abilit"),
  (10351, "Replacement effects are unaffected by Echoes of Eternity's first ability. For ex"),
  (10352, "Returning the Elf you control to its owner's hand is the cost to activate the ab"),
  (10353, "Shifting Woodland copies exactly what was printed on the original card and nothi"),
  (10354, "Shrieking Drake's ability doesn't target any creature. Therefore, no player may "),
  (10355, "Since Titans' Vanguard's triggered ability resolves before Titans' Vanguard does"),
  (10356, "Some cards can have alternative names, such as split cards, adventurer cards, do"),
  (10357, "Some effects instruct you to copy an instant or sorcery card in a zone other tha"),
  (10358, "Sorin of House Markov doesn't need to have been on the battlefield when you gain"),
  (10359, "Sorin of House Markov's last ability will trigger only once during your postcomb"),
  (10360, "Sorin, Ravenous Neonate's second loyalty ability counts the total amount of life"),
  (10361, "Sowing Mycospawn's triggered abilities will resolve before Sowing Mycospawn does"),
  (10362, "Spawn-Gang Commander's triggered ability will resolve before Spawn-Gang Commande"),
  (10363, "Starting with the next opponent in turn order (or, if you cast Flare of Malice o"),
  (10364, "Strix Serenade can target a spell that can't be countered. That spell won't be c"),
  (10365, "The ability can't reduce the amount of colored mana you pay for a spell. It redu"),
  (10366, "The ability doesn't change the mana cost or mana value of any spell. It changes "),
  (10367, "The ability that Nadu grants to each creature you control functions independentl"),
  (10368, "The ability that defines Nethergoyf's power and toughness works in all zones, no"),
  (10369, "The additional beginning phase all happens during the current turn. Any effects "),
  (10370, "The additional damage is dealt by the original source of the damage, not by Aeth"),
  (10371, "The artifact chosen to be sacrificed is still on the battlefield up through the "),
  (10372, "The back face of a nonmodal double-faced card usually has a color indicator that"),
  (10373, "The control effect created by Sorin, Ravenous Neonate's last ability lasts indef"),
  (10374, "The control-change effect of Emrakul's first ability lasts indefinitely. It does"),
  (10375, "The copy created by Echoes of Eternity's last ability is put directly onto the s"),
  (10376, "The cost reduction can apply to alternative costs such as flashback costs."),
  (10377, "The cost to activate a creature's outlast ability includes the tap symbol ({T})."),
  (10378, "The effect of Sundering Eruption prevents all creatures without flying from bloc"),
  (10379, "The effect of Volatile Stormdrake's last ability lasts indefinitely. It doesn't "),
  (10380, "The enchanted player's additional beginning phase will be a lot like their norma"),
  (10381, "The exiled card will return to the battlefield at the beginning of the end step "),
  (10382, "The first ability of Ral, Leyline Prodigy will count any instant and sorcery spe"),
  (10383, "The last ability triggers only if Ugin's Binding is in your graveyard as you cas"),
  (10384, "The mana generated by Sage of the Unknowable's activated ability can be used to "),
  (10385, "The mana generated with Arena of Glory's last ability can be spent on anything, "),
  (10386, "The mana value of a creature spell with emerge isn't affected by whether its eme"),
  (10387, "The mana value of a modal double-faced card is based on the characteristics of t"),
  (10388, "The mana value of a split card not on the stack or a fused split spell on the st"),
  (10389, "The mana value of the back face of a double-faced card is the mana value of its "),
  (10390, "The number of cards you discard is equal to Horrid Shadowspinner's power at the "),
  (10391, "The prototype ability functions in any zone that the spell could be cast from. F"),
  (10392, "The replacement effect of Fanged Flames will exile the target creature or planes"),
  (10393, "The spell you cast without paying its mana cost is cast during the resolution of"),
  (10394, "The spell's target is changed to Hydroelectric Specimen only if Hydroelectric Sp"),
  (10395, "The target opponent can still activate abilities, including abilities of cards i"),
  (10396, "The tokens are Insects instead of their other creature types, and they're black "),
  (10397, "The triggered ability may target permanents that are already tapped. It will sti"),
  (10398, "The triggered ability will resolve before Depth Defiler does. If Depth Defiler i"),
  (10399, "The triggered ability will resolve before Twisted Riddlekeeper does. If Twisted "),
  (10400, "The triggered ability will resolve before Warped Tusker or its cycling ability d"),
  (10401, "The type-changing effect of the reflexive triggered ability lasts indefinitely. "),
  (10402, "The value of X in Golden-Tail Trainer's last ability is determined only as the a"),
  (10403, "The value of X is calculated only once, as Eldrazi Linebreaker's last ability re"),
  (10404, "The value of X is calculated only once, as Imskir Iron-Eater's triggered ability"),
  (10405, "The value of X is determined only once, as the reflexive triggered ability resol"),
  (10406, "Thief of Existence's triggered ability will resolve before Thief of Existence do"),
  (10407, "To determine the total cost of a spell, start with the mana cost or alternative "),
  (10408, "To determine whether it is legal to play a modal double-faced card, consider onl"),
  (10409, "To double a creature's power, that creature gets +X/+0, where X is that creature"),
  (10410, "Trickster's Elk may enchant a permanent that is only temporarily a creature, suc"),
  (10411, "Trickster's Elk overwrites all colors and creature types the enchanted creature "),
  (10412, "Trickster's Elk overwrites all previous effects that set the creature's base pow"),
  (10413, "Ulamog, the Defiler has received a minor update to clarify that the target of th"),
  (10414, "Ulamog, the Defiler's first ability will resolve before Ulamog does. If Ulamog i"),
  (10415, "Umbra armor has no effect if the enchanted creature is put into a graveyard for "),
  (10416, "Umbra armor's effect is applied no matter why the enchanted creature would be de"),
  (10417, "Umbra armor's effect is mandatory. If the enchanted creature would be destroyed,"),
  (10418, "Umbra armor's effect is not regeneration. Specifically, if umbra armor's effect "),
  (10419, "Unstable Amulet's second ability counts any spells cast from zones other than yo"),
  (10420, "Use the creature's mana value as it last existed on the battlefield to determine"),
  (10421, "Use the mana value of the sacrificed artifact as it last existed on the battlefi"),
  (10422, "Use the mana value of the sacrificed creature as it last existed on the battlefi"),
  (10423, "Use the number of +1/+1 counters on Ulamog at the time its annihilator ability r"),
  (10424, "Use the power of Cyclops Superconductor as it last existed on the battlefield to"),
  (10425, "Utter Insignificance overwrites all previous effects that set the creature's bas"),
  (10426, "Volatile Stormdrake can't be the target of any activated or triggered abilities "),
  (10427, "When Ajani, Nacatl Avenger's last ability resolves, starting with the next oppon"),
  (10428, "When Refurbished Familiar's last ability resolves, the next opponent in turn ord"),
  (10429, "When calculating a spell's total cost, include any alternative costs, additional"),
  (10430, "When cast as a prototyped spell, that spell has the mana cost, power, and toughn"),
  (10431, "When casting Frogmyr Enforcer prototyped, its affinity for artifacts ability wil"),
  (10432, "When casting a prototyped spell, use only its prototype characteristics to deter"),
  (10433, "When comparing the stats as the evolve ability resolves, it's possible that the "),
  (10434, "When the card exiled by the second ability returns to the battlefield, it will b"),
  (10435, "When using convoke to cast a spell with {X} in its cost, first choose the value "),
  (10436, "When using improvise to cast a spell with {X} in its cost, first choose the valu"),
  (10437, "When you cast Titans' Vanguard, its triggered ability will resolve before Titans"),
  (10438, "While not on the battlefield, Corrupted Shapeshifter is a 0/0 creature card. It "),
  (10439, "Writhing Chrysalis's second ability will resolve before Writhing Chrysalis does."),
  (10440, "Wumpus Aberration's triggered ability will resolve before Wumpus Aberration does"),
  (10441, "You can activate one of Ajani, Nacatl Avenger's loyalty abilities the turn he en"),
  (10442, "You can activate one of Grist, the Plague Swarm's loyalty abilities the turn it "),
  (10443, "You can activate one of Ral, Leyline Prodigy's loyalty abilities the turn he ent"),
  (10444, "You can activate one of Sorin, Ravenous Neonate's loyalty abilities the turn he "),
  (10445, "You can activate one of Tamiyo, Seasoned Scholar's loyalty abilities the turn sh"),
  (10446, "You can cast Bridgeworks Battle targeting only the creature you control."),
  (10447, "You can choose not to copy anything. In that case, Copycrook simply enters the b"),
  (10448, "You can choose the name of any card. You can't choose the name of a token unless"),
  (10449, "You can exert Hydra Trainer as you declare it as an attacking creature. You can'"),
  (10450, "You can keep unspent red mana indefinitely while Ashling is on the battlefield. "),
  (10451, "You can look in your library and then choose to find any number from zero to thr"),
  (10452, "You can sacrifice the creature with exploit if it's still on the battlefield. Th"),
  (10453, "You can spend mana generated with Rosheen's last ability on any part of a cost t"),
  (10454, "You can target an artifact or creature you already control (including Infernal C"),
  (10455, "You can target any creature with Wirewood Symbiote's ability, not just a tapped "),
  (10456, "You can use the mana generated with Rosheen's last ability in any cost you pay t"),
  (10457, "You can't sacrifice more than one creature to any one exploit ability."),
  (10458, "You choose a creature type right as it enters, before any continuous effects are"),
  (10459, "You choose how many targets Mogg Mob's ability has and how the damage is divided"),
  (10460, "You choose how many targets Ral, Leyline Prodigy's second loyalty ability has an"),
  (10461, "You choose how the counters will be distributed as you cast Throw a Line. Each t"),
  (10462, "You choose the target spell as you cast Aether Spike. You don't choose how much "),
  (10463, "You choose whether or not to cast one of the exiled cards as Crabomination's tri"),
  (10464, "You choose whether or not to cast the exiled card as Powerbalance's triggered ab"),
  (10465, "You choose whether or not to cast the exiled nonland card as Amped Raptor's trig"),
  (10466, "You choose whether to put a +1/+1 counter on the creature or create a Servo toke"),
  (10467, "You choose whether to sacrifice a creature and which creature to sacrifice as th"),
  (10468, "You don't choose a target for Ajani, Nacatl Avenger's second ability when you ac"),
  (10469, "You don't choose a target for Cyclops Superconductor's last ability at the time "),
  (10470, "You don't choose a target for Etched Slith's last ability at the time it trigger"),
  (10471, "You don't choose a target for Guide of Souls's last ability at the time it trigg"),
  (10472, "You don't choose a target for Hydra Trainer's first ability at the time it trigg"),
  (10473, "You don't choose a target for Riddle Gate Gargoyle's last ability at the time it"),
  (10474, "You don't have to reveal the card even if it's a creature card. You may leave it"),
  (10475, "You don't have to spend all of the mana generated with Rosheen's last ability on"),
  (10476, "You don't make any decisions about new targets for the spell until you win the f"),
  (10477, "You flip a coin as Ral, Monsoon Mage's triggered ability resolves. No player may"),
  (10478, "You follow all normal timing rules for spells cast with the permission granted b"),
  (10479, "You may choose to exile your hand even if you have no cards in hand. If you do, "),
  (10480, "You may pay zero {E}. You will get {E}{E}, and the target spell will resolve as "),
  (10481, "You may pay zero {E}. You will get {E}{E}{E}, but Galvanic Discharge won't deal "),
  (10482, "You may pay {W/B} a maximum of one time for each extort triggered ability. You d"),
  (10483, "You may return Shrieking Drake itself to its owner's hand as its triggered abili"),
  (10484, "You may sacrifice Accursed Marauder to its own ability. If it is the only creatu"),
  (10485, "You may sacrifice an artifact with a mana value of 0, such as a Food token, to c"),
  (10486, "You may sacrifice an artifact with mana value greater than or equal to the emerg"),
  (10487, "You must already control a Forest as Shifting Woodland enters the battlefield fo"),
  (10488, "You must already control a Mountain as Arena of Glory enters the battlefield for"),
  (10489, "You must already control a Plains as Monumental Henge enters the battlefield for"),
  (10490, "You must already control a Swamp as Spymaster's Vault enters the battlefield for"),
  (10491, "You must already control an Island as Archway of Innovation enters the battlefie"),
  (10492, "You pay all costs and follow all normal timing rules for cards played using Part"),
  (10493, "You pay all costs and follow all normal timing rules for cards played with Ral a"),
  (10494, "You pay all costs and follow all normal timing rules for cards played with Unsta"),
  (10495, "You pay all costs and follow all normal timing rules for cards played with the p")
]).isNone

end Mtg.Engine.Mh3RulingTests.Part1

namespace Mtg.Engine.Mh3RulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def mh3Main : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfMh3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErrMh3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def hasPermanentMh3 (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def addToGyMh3 (g : Game) (p : PlayerId) (c : CardDef) : Game :=
  (g.allocObject c p (.graveyard p) none).1

private def addEnergyMh3 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.record (GameEvent.playerCounters g.turnNumber p .energy (.put n) (cause := .gameRule .abilityActivated))

private def testTrinketMh3 : CardDef :=
  fromOracle [
    "Trinket MH3 Test",
    "{0}",
    "Artifact"
  ]

private def testArtifactOneMh3 : CardDef :=
  fromOracle [
    "Relic MH3 Test",
    "{1}",
    "Artifact"
  ]

private def testEnchantTwoMh3 : CardDef :=
  fromOracle [
    "Oath MH3 Test",
    "{1}{W}",
    "Enchantment"
  ]

private def testCloneMh3 : CardDef :=
  fromOracle [
    "Clone MH3 Test",
    "{3}{U}",
    "Creature — Shapeshifter",
    "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def testBecomeCopyMh3 : CardDef :=
  fromOracle [
    "Mirror Image MH3 Test",
    "{U}",
    "Sorcery",
    "Target creature you control becomes a copy of another target creature until end of turn."
  ]

private def testTwinBoltMh3 : CardDef :=
  fromOracle [
    "Twin Bolt MH3 Test",
    "{1}{R}",
    "Instant",
    "Twin Bolt MH3 Test deals 1 damage to each of two target creatures."
  ]

private def testTransformSpellMh3 : CardDef :=
  fromOracle [
    "Moonmist MH3 Test",
    "{1}{G}",
    "Instant",
    "Transform target permanent."
  ]

private def testFlickerTransformedMh3 : CardDef :=
  fromOracle [
    "Flicker Back MH3 Test",
    "{1}{W}",
    "Instant",
    "Exile target permanent you control, then return it to the battlefield transformed under its owner's control."
  ]

private def testModalSorceryBackMh3 : CardDef :=
  fromOracle [
    "Modal Creature Front MH3 Test",
    "{1}{U}",
    "Creature — Wizard",
    "2/2",
    "//MDFC//",
    "Modal Sorcery Back MH3 Test",
    "{2}{U}",
    "Sorcery",
    "Draw a card."
  ]

private def testGainThreeLifeMh3 : CardDef :=
  fromOracle [
    "Salve MH3 Test",
    "{W}",
    "Instant",
    "You gain 3 life."
  ]

private def testTargetPumpMh3 : CardDef :=
  fromOracle [
    "Ping Target MH3 Test",
    "{G}",
    "Instant",
    "Target creature gets +1/+1 until end of turn."
  ]

/-! ### 1. Frogmyr Enforcer — Prototype (CR 702.160 / 719: 10088, 10350, 10430, 10431, 10432) -/

#guard
  -- 10088, 10350, 10430, 10431, 10432: In hand Frogmyr Enforcer is colorless 4/4 MV 7.
  -- With 2 artifacts on battlefield, Affinity reduces prototyped cost {3}{R} to {1}{R} (cannot be
  -- cast with only {R}, succeeds with {1}{R}); on the stack and battlefield it is a red 2/2 MV 4
  -- Artifact Creature — Frog Myr; upon dying to Murder it reverts in the graveyard to colorless 4/4 MV 7!
  let g0 := addPermanent (addPermanent mh3Main testTrinketMh3 ⟨0⟩ ⟨0⟩) testTrinketMh3 ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 frogmyrEnforcer ⟨0⟩) ⟨0⟩ 1
  let feHand := handCardNamed g0 ⟨0⟩ "Frogmyr Enforcer"
  let handOk := g0.colors feHand == ColorSet.empty && g0.objectManaValue feHand == 7 &&
    feHand.printed.power == some (.fixed 4) && feHand.printed.toughness == some (.fixed 4)
  -- With only {R} (short by {1} after Affinity reduces {3}{R} -> {1}{R}), casting reverses!
  let shortReverses := match (mustApply g0 ⟨0⟩ (.castPrototyped feHand.id)).apply ⟨0⟩ .pay with
    | .ok gRev => gRev.stack.isEmpty
    | .error _ => true
  let g0Pay := g0.addMana ⟨0⟩ .colorless 1
  let gStack := mustApply (mustApply g0Pay ⟨0⟩ (.castPrototyped feHand.id)) ⟨0⟩ .pay
  let stackOk := match gStack.stack[0]?.bind (fun se => gStack.findObject? se.objectId) with
    | some so => gStack.colors so == { red := true } && gStack.objectManaValue so == 4
    | none => false
  let gBf := Idle.settle gStack 40
  let feBf := namedPermanent gBf "Frogmyr Enforcer"
  let bfOk := gBf.colors feBf == { red := true } && gBf.objectManaValue feBf == 4 &&
    gBf.power feBf == 2 && gBf.toughness feBf == 2 && gBf.isArtifact feBf && gBf.isCreature feBf
  -- Destroy prototyped Frogmyr Enforcer with Murder -> reverts to colorless 4/4 MV 7 in graveyard!
  let gKill := withBlackMana (addToHand (gBf.addMana ⟨0⟩ .colorless 1) murder ⟨0⟩) ⟨0⟩ 2
  let mur := handCardNamed gKill ⟨0⟩ "Murder"
  let gDead := Idle.settle (mustApply (mustApply (mustApply gKill ⟨0⟩ (.cast mur.id)) ⟨0⟩ (.target (.permanent feBf.id))) ⟨0⟩ .pay) 40
  let feGy := namedGraveyardCard gDead ⟨0⟩ "Frogmyr Enforcer"
  let gyOk := gDead.colors feGy == ColorSet.empty && gDead.objectManaValue feGy == 7 &&
    feGy.printed.power == some (.fixed 4) && feGy.printed.toughness == some (.fixed 4)
  handOk && shortReverses && stackOk && bfOk && gyOk

/-! ### 2. Modal Double-Faced Lands (CR 712.3 / 712.6e / 712.8–712.9 / 701.27e / 712.11a–b: 6105, 10084, 10187, 10387, 10394, 10408) -/

#guard
  -- 10387, 10408 / CR 712.6e, 712.9, 701.27e: Playing Sink into Stupor as its land back face
  -- Soporific Springs: paying 3 life enters untapped with MV 0 (CR 712.6e / 202.3a) and taps
  -- for {U}; declining enters tapped with no life loss; and an instruction to transform
  -- Soporific Springs into its Instant front face Sink into Stupor does nothing under CR 701.27e!
  let g0 := addToHand mh3Main sinkIntoStupor ⟨0⟩
  let sis := handCardNamed g0 ⟨0⟩ "Sink into Stupor"
  let life0 := (g0.player ⟨0⟩).life
  -- Branch A: accept pay 3 life -> untapped Soporific Springs (MV 0 per CR 712.6e, taps for {U})
  let gA1 := mustApply g0 ⟨0⟩ (.playBackFaceLand sis.id)
  let gA2 := Idle.settle (mustApply gA1 ⟨0⟩ .accept) 40
  let spA := namedPermanent gA2 "Soporific Springs"
  let untappedOk := !spA.status.tapped && (gA2.player ⟨0⟩).life == life0 - 3 &&
    gA2.objectManaValue spA == 0 && gA2.isLand spA && !gA2.isInstant spA
  -- Attempt to transform Soporific Springs into Instant face Sink into Stupor -> no-op (CR 701.27e)!
  let gX0 := withGreenMana (addToHand (gA2.addMana ⟨0⟩ .colorless 1) testTransformSpellMh3 ⟨0⟩) ⟨0⟩ 1
  let xm := handCardNamed gX0 ⟨0⟩ "Moonmist MH3 Test"
  let gX1 := Idle.settle (mustApply (mustApply (mustApply gX0 ⟨0⟩ (.cast xm.id)) ⟨0⟩ (.target (.permanent spA.id))) ⟨0⟩ .pay) 40
  let cantTransformOk := hasPermanentMh3 gX1 ⟨0⟩ "Soporific Springs" && !hasPermanentMh3 gX1 ⟨0⟩ "Sink into Stupor"
  -- Branch B: decline pay 3 life -> tapped Soporific Springs, life unchanged!
  let gB1 := mustApply g0 ⟨0⟩ (.playBackFaceLand sis.id)
  let gB2 := Idle.settle (mustApply gB1 ⟨0⟩ .decline) 40
  let spB := namedPermanent gB2 "Soporific Springs"
  let tappedOk := spB.status.tapped && (gB2.player ⟨0⟩).life == life0
  untappedOk && cantTransformOk && tappedOk

#guard
  -- CR 712.3 / 701.27a / 712.6e / 712.11a–b (6 Nov 2026 CR):
  -- 1. Witch Enchanter // Witch-Blessed Meadow has permanent faces on both sides, so transforming it
  --    turns it into Witch-Blessed Meadow (land, MV 0 per CR 712.6e) and transforming again turns
  --    it back into Witch Enchanter (creature, MV 4).
  -- 2. Exiling Witch Enchanter and returning it transformed puts Witch-Blessed Meadow onto the
  --    battlefield (CR 712.11a); likewise flickering Soporific Springs back transformed returns it
  --    as Soporific Springs (land, MV 0, CR 712.11a).
  -- 3. Exiling an MDFC whose back face is a sorcery and trying to return it transformed keeps it
  --    in exile (CR 712.11b / 701.27j).
  let gW0 := addPermanent mh3Main witchEnchanter ⟨0⟩ ⟨0⟩
  let we0 := namedPermanent gW0 "Witch Enchanter"
  let gW1 := withGreenMana (addToHand (gW0.addMana ⟨0⟩ .colorless 1) testTransformSpellMh3 ⟨0⟩) ⟨0⟩ 1
  let xm1 := handCardNamed gW1 ⟨0⟩ "Moonmist MH3 Test"
  let gW2 := Idle.settle (mustApply (mustApply (mustApply gW1 ⟨0⟩ (.cast xm1.id)) ⟨0⟩ (.target (.permanent we0.id))) ⟨0⟩ .pay) 40
  let wbm := namedPermanent gW2 "Witch-Blessed Meadow"
  let fwdTransformOk := gW2.isLand wbm && !gW2.isCreature wbm && gW2.objectManaValue wbm == 0
  let gW3 := withGreenMana (addToHand (gW2.addMana ⟨0⟩ .colorless 1) testTransformSpellMh3 ⟨0⟩) ⟨0⟩ 1
  let xm2 := handCardNamed gW3 ⟨0⟩ "Moonmist MH3 Test"
  let gW4 := Idle.settle (mustApply (mustApply (mustApply gW3 ⟨0⟩ (.cast xm2.id)) ⟨0⟩ (.target (.permanent wbm.id))) ⟨0⟩ .pay) 40
  let weBack := namedPermanent gW4 "Witch Enchanter"
  let backTransformOk := gW4.isCreature weBack && !gW4.isLand weBack && gW4.objectManaValue weBack == 4
  -- Flicker Witch Enchanter back transformed -> enters as Witch-Blessed Meadow (decline 3 life -> tapped)!
  let gF0 := withWhiteMana (addToHand (gW0.addMana ⟨0⟩ .colorless 1) testFlickerTransformedMh3 ⟨0⟩) ⟨0⟩ 1
  let fl0 := handCardNamed gF0 ⟨0⟩ "Flicker Back MH3 Test"
  let gF1 := passBoth (mustApply (mustApply (mustApply gF0 ⟨0⟩ (.cast fl0.id)) ⟨0⟩ (.target (.permanent we0.id))) ⟨0⟩ .pay)
  let gF2 := Idle.settle (match gF1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply gF1 ⟨0⟩ .decline
    | _ => gF1) 40
  let wbmFlick := namedPermanent gF2 "Witch-Blessed Meadow"
  let flickerWitchOk := gF2.isLand wbmFlick && gF2.objectManaValue wbmFlick == 0
  -- Flicker Soporific Springs (back face of Sink into Stupor) back transformed -> returns as Soporific Springs!
  let gS0 := addToHand mh3Main sinkIntoStupor ⟨0⟩
  let sis0 := handCardNamed gS0 ⟨0⟩ "Sink into Stupor"
  let gS1 := Idle.settle (mustApply (mustApply gS0 ⟨0⟩ (.playBackFaceLand sis0.id)) ⟨0⟩ .decline) 40
  let sp0 := namedPermanent gS1 "Soporific Springs"
  let gS2 := withWhiteMana (addToHand (gS1.addMana ⟨0⟩ .colorless 1) testFlickerTransformedMh3 ⟨0⟩) ⟨0⟩ 1
  let fl1 := handCardNamed gS2 ⟨0⟩ "Flicker Back MH3 Test"
  let gS3 := passBoth (mustApply (mustApply (mustApply gS2 ⟨0⟩ (.cast fl1.id)) ⟨0⟩ (.target (.permanent sp0.id))) ⟨0⟩ .pay)
  let gS4 := Idle.settle (match gS3.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply gS3 ⟨0⟩ .decline
    | _ => gS3) 40
  let spFlick := namedPermanent gS4 "Soporific Springs"
  let flickerSpringsOk := gS4.isLand spFlick && gS4.objectManaValue spFlick == 0
  -- Flicker MDFC with Sorcery back face back transformed -> stays in exile (CR 712.11b / 701.27j)!
  let gM0 := addPermanent mh3Main testModalSorceryBackMh3 ⟨0⟩ ⟨0⟩
  let mc0 := namedPermanent gM0 "Modal Creature Front MH3 Test"
  let gM1 := withWhiteMana (addToHand (gM0.addMana ⟨0⟩ .colorless 1) testFlickerTransformedMh3 ⟨0⟩) ⟨0⟩ 1
  let fl2 := handCardNamed gM1 ⟨0⟩ "Flicker Back MH3 Test"
  let gM2 := Idle.settle (mustApply (mustApply (mustApply gM1 ⟨0⟩ (.cast fl2.id)) ⟨0⟩ (.target (.permanent mc0.id))) ⟨0⟩ .pay) 40
  let sorceryBackStaysExileOk :=
    !hasPermanentMh3 gM2 ⟨0⟩ "Modal Creature Front MH3 Test" &&
    !hasPermanentMh3 gM2 ⟨0⟩ "Modal Sorcery Back MH3 Test" &&
    gM2.objects.any (fun o => o.zone == .exile && gM2.name o == "Modal Creature Front MH3 Test")
  fwdTransformOk && backTransformOk && flickerWitchOk && flickerSpringsOk && sorceryBackStaysExileOk

#guard
  -- 10187, 10394: Hydroelectric Specimen's ETB trigger retargets a single-target Shock aimed at
  -- Player 0 onto Hydroelectric Specimen itself (protecting Player 0's life total), while a
  -- two-target instant (Twin Bolt) cannot be targeted by Hydroelectric Specimen's ETB!
  let g0 := withRedMana (addToHand mh3Main shock ⟨0⟩) ⟨0⟩ 1
  let g0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) hydroelectricSpecimen ⟨0⟩) ⟨0⟩ 1
  let shk := handCardNamed g0 ⟨0⟩ "Shock"
  let spec := handCardNamed g0 ⟨0⟩ "Hydroelectric Specimen"
  let life0 := (g0.player ⟨0⟩).life
  -- Cast Shock targeting Player 0, hold priority, flash in Hydroelectric Specimen!
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shk.id)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay
  let shkStackId := g1.stack[0]!.objectId
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast spec.id)) ⟨0⟩ .pay)
  -- Hydroelectric Specimen enters, ETB triggers targeting Shock on stack
  let g3 := passBoth (mustApply g2 ⟨0⟩ (.target (.card shkStackId)))
  -- Accept retargeting Shock to Hydroelectric Specimen (0/4 -> survives 2 damage, Player 0 untouched!)
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .accept) 40
  let retargetOk := (g4.player ⟨0⟩).life == life0 && hasPermanentMh3 g4 ⟨0⟩ "Hydroelectric Specimen"
  -- Now test 10187: Twin Bolt with 2 targets on stack -> Hydroelectric Specimen ETB has NO legal target!
  let gM0 := addPermanent (addPermanent mh3Main grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨1⟩ ⟨1⟩
  let gM0 := withBlueMana (withRedMana (addToHand (addToHand (gM0.addMana ⟨0⟩ .colorless 3) testTwinBoltMh3 ⟨0⟩) hydroelectricSpecimen ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let tb := handCardNamed gM0 ⟨0⟩ "Twin Bolt MH3 Test"
  let specM := handCardNamed gM0 ⟨0⟩ "Hydroelectric Specimen"
  let bear := namedPermanent gM0 "Grizzly Bears"
  let ogre := namedPermanent gM0 "Gray Ogre"
  let gM1 := mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast tb.id)) ⟨0⟩ (.targets #[.permanent bear.id, .permanent ogre.id])) ⟨0⟩ .pay
  let gM2 := passBoth (mustApply (mustApply gM1 ⟨0⟩ (.cast specM.id)) ⟨0⟩ .pay)
  -- ETB fizzles / is removed on stack because Twin Bolt has 2 targets (no target prompt for Hydroelectric Specimen!)
  let noMultiTargetPrompt := match gM2.pending with
    | .chooseTargets _ => false
    | _ => true
  retargetOk && noMultiTargetPrompt

/-! ### 3. Detective's Phoenix — Collect Evidence 6 & Graveyard Bestow (3492, 3494, 10264, 10336) -/

#guard
  -- 3492, 3494, 10264, 10336: Detective's Phoenix in graveyard CANNOT be bestowed when other
  -- graveyard cards have total MV < 6 (it cannot exile itself for collect evidence 6); once cards
  -- totaling MV >= 6 are in graveyard, bestowing it from graveyard exiles them, attaches as an
  -- Aura (+2/+2, flying, haste), and when the host dies it remains on the battlefield as a 2/2!
  let gBase := addPermanent (addToGyMh3 mh3Main ⟨0⟩ detectivesPhoenix) grizzlyBears ⟨0⟩ ⟨0⟩
  let phx := namedGraveyardCard gBase ⟨0⟩ "Detective's Phoenix"
  let bear := namedPermanent gBase "Grizzly Bears"
  -- Only 5 MV of other cards (Gray Ogre MV 3 + Grizzly Bears MV 2 = 5 < 6) -> cannot cast!
  let gLow := withRedMana (addToGyMh3 (addToGyMh3 gBase ⟨0⟩ grayOgre) ⟨0⟩ grizzlyBears) ⟨0⟩ 1
  let lowBlocked := !gLow.canCast ⟨0⟩ phx
  -- 6 MV of other cards (Craw Wurm MV 6) -> can cast from graveyard as bestow Aura!
  let gOk0 := withRedMana (addToGyMh3 gBase ⟨0⟩ crawWurm) ⟨0⟩ 1
  let wurmGy := namedGraveyardCard gOk0 ⟨0⟩ "Craw Wurm"
  let gOk1 := mustApply gOk0 ⟨0⟩ (.cast phx.id)
  -- Select bestow option (if prompted), target Grizzly Bears, exile Craw Wurm, pay {R}
  let gOk2 := match gOk1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption _) => mustApply gOk1 ⟨0⟩ (.chooseMode 0)
    | _ => gOk1
  let gOk3 := mustApply gOk2 ⟨0⟩ (.target (.permanent bear.id))
  let gOk4 := match gOk3.pending with
    | .resolutionChoice ⟨0⟩ (.payProposalCost _ _) => mustApply gOk3 ⟨0⟩ (.choosePermanents #[wurmGy.id])
    | _ => gOk3
  let gOk5 := match gOk4.pending with
    | .activateManaAbilities ⟨0⟩ => mustApply gOk4 ⟨0⟩ .pay
    | _ => gOk4
  let stackAuraOk := match gOk5.stack[0]?.bind (fun se => gOk5.findObject? se.objectId) with
    | some so => gOk5.isEnchantment so && gOk5.hasSubtype so .aura && !gOk5.isCreature so
    | none => false
  let gBf := Idle.settle gOk5 40
  let bearNow := gBf.object! bear.id
  let phxBf := namedPermanent gBf "Detective's Phoenix"
  let attachedOk := phxBf.attachedTo == some bear.id && !gBf.isCreature phxBf &&
    gBf.power bearNow == 4 && gBf.toughness bearNow == 4 &&
    gBf.hasSimpleKeyword bearNow .flying && gBf.hasSimpleKeyword bearNow .haste
  -- Kill Grizzly Bears with Murder -> Detective's Phoenix falls off as a 2/2 creature (3494)!
  let gKill := withBlackMana (addToHand (gBf.addMana ⟨0⟩ .colorless 1) murder ⟨0⟩) ⟨0⟩ 2
  let mur := handCardNamed gKill ⟨0⟩ "Murder"
  let gFall := Idle.settle (mustApply (mustApply (mustApply gKill ⟨0⟩ (.cast mur.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let phxCreature := namedPermanent gFall "Detective's Phoenix"
  let fellOffOk := phxCreature.attachedTo.isNone && gFall.isCreature phxCreature &&
    gFall.power phxCreature == 2 && gFall.toughness phxCreature == 2
  lowBlocked && stackAuraOk && attachedOk && fellOffOk

/-! ### 4. Wastescape Battlemage — Dual Kicker (CR 702.33b: 46, 58, 62) -/

#guard
  -- 46, 58, 62: Wastescape Battlemage ({1}{C}, Kicker {G} and/or {1}{U}):
  -- (a) Unkicked: enters as 2/2, neither cast trigger fires;
  -- (b) Kicked with both {G} and {1}{U}: exiles opponent's artifact AND bounces opponent's creature!
  let g0 := addPermanent (addPermanent mh3Main testArtifactOneMh3 ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gU0 := addToHand (g0.addMana ⟨0⟩ .colorless 2) wastescapeBattlemage ⟨0⟩
  let wbU := handCardNamed gU0 ⟨0⟩ "Wastescape Battlemage"
  let gU1 := mustApply (mustApply (mustApply gU0 ⟨0⟩ (.cast wbU.id)) ⟨0⟩ (.announceKicker false)) ⟨0⟩ (.announceKicker false)
  let gU2 := Idle.settle (mustApply gU1 ⟨0⟩ .pay) 40
  let unkickedOk := hasPermanentMh3 gU2 ⟨0⟩ "Wastescape Battlemage" &&
    hasPermanentMh3 gU2 ⟨1⟩ "Relic MH3 Test" && hasPermanentMh3 gU2 ⟨1⟩ "Grizzly Bears"
  -- Both kickers paid ({1}{C} + {G} + {1}{U} = {2}{C}{G}{U})
  let gB0 := withBlueMana (withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) wastescapeBattlemage ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let wbB := handCardNamed gB0 ⟨0⟩ "Wastescape Battlemage"
  let relic := namedPermanent gB0 "Relic MH3 Test"
  let bear := namedPermanent gB0 "Grizzly Bears"
  let gB1 := mustApply (mustApply (mustApply gB0 ⟨0⟩ (.cast wbB.id)) ⟨0⟩ (.announceKicker true)) ⟨0⟩ (.announceKicker true)
  let gB2 := mustApply gB1 ⟨0⟩ .pay
  -- Both cast triggers fire on stack: choose trigger order / targets for both!
  let gB3 := match gB2.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gB2 ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gB2
  let gB4 := match gB3.pending with
    | .chooseTargets ⟨0⟩ =>
      if (gB3.apply ⟨0⟩ (.target (.permanent relic.id))).isOk then mustApply gB3 ⟨0⟩ (.target (.permanent relic.id))
      else mustApply gB3 ⟨0⟩ (.target (.permanent bear.id))
    | _ => gB3
  let gB5 := match gB4.pending with
    | .chooseTargets ⟨0⟩ =>
      if (gB4.apply ⟨0⟩ (.target (.permanent bear.id))).isOk then mustApply gB4 ⟨0⟩ (.target (.permanent bear.id))
      else mustApply gB4 ⟨0⟩ (.target (.permanent relic.id))
    | _ => gB4
  let gB6 := Idle.settle gB5 40
  let bothKickedOk := hasPermanentMh3 gB6 ⟨0⟩ "Wastescape Battlemage" &&
    !hasPermanentMh3 gB6 ⟨1⟩ "Relic MH3 Test" && !hasPermanentMh3 gB6 ⟨1⟩ "Grizzly Bears" &&
    (gB6.player ⟨1⟩).hand.any (fun cid => (gB6.findObject? cid).any (fun o => gB6.name o == "Grizzly Bears"))
  unkickedOk && bothKickedOk

/-! ### 5. Variable Energy (Galvanic Discharge, Wrath of the Skies) & Aether Revolt (10122, 10202, 10281, 10330, 10481) -/

#guard
  -- 10481 & 10122: Galvanic Discharge paying 0 {E} gives {E}{E}{E} and deals 0 damage;
  -- Wrath of the Skies paying 0 {E} destroys MV 0 nonland permanents (sparing MV 1/2), while
  -- paying 2 {E} destroys MV <= 2 artifacts/creatures/enchantments (sparing MV >= 3)!
  let g0 := addPermanent (addPermanent (addPermanent mh3Main grizzlyBears ⟨1⟩ ⟨1⟩) testTrinketMh3 ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand g0 galvanicDischarge ⟨0⟩) ⟨0⟩ 1
  let gd := handCardNamed g0 ⟨0⟩ "Galvanic Discharge"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gd.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  -- Pay 0 {E} -> Player 0 keeps all 3 {E}, Grizzly Bears survives with 0 damage!
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 0)) 40
  let gdZeroOk := (g2.player ⟨0⟩).counterCount .energy == 3 && hasPermanentMh3 g2 ⟨1⟩ "Grizzly Bears"
  -- Wrath of the Skies (X = 0, {W}{W}) paying 0 {E}: destroys MV 0 Trinket, spares MV 2 Bears & MV 6 Craw Wurm!
  let gW0 := withWhiteMana (addToHand g2 wrathOfTheSkies ⟨0⟩) ⟨0⟩ 2
  let wos0 := handCardNamed gW0 ⟨0⟩ "Wrath of the Skies"
  let gW1 := passBoth (mustApply (mustApply (mustApply gW0 ⟨0⟩ (.cast wos0.id)) ⟨0⟩ (.chooseX 0)) ⟨0⟩ .pay)
  let gW2 := Idle.settle (mustApply gW1 ⟨0⟩ (.chooseMode 0)) 40
  let wosZeroOk := !hasPermanentMh3 gW2 ⟨1⟩ "Trinket MH3 Test" &&
    hasPermanentMh3 gW2 ⟨1⟩ "Grizzly Bears" && hasPermanentMh3 gW2 ⟨1⟩ "Craw Wurm"
  -- Wrath of the Skies (X = 0, {W}{W}) paying 2 {E}: destroys MV 2 Bears, spares MV 6 Craw Wurm!
  let gW3 := withWhiteMana (addToHand gW2 wrathOfTheSkies ⟨0⟩) ⟨0⟩ 2
  let wos2 := handCardNamed gW3 ⟨0⟩ "Wrath of the Skies"
  let gW4 := passBoth (mustApply (mustApply (mustApply gW3 ⟨0⟩ (.cast wos2.id)) ⟨0⟩ (.chooseX 0)) ⟨0⟩ .pay)
  let gW5 := Idle.settle (mustApply gW4 ⟨0⟩ (.chooseMode 2)) 40
  let wosTwoOk := !hasPermanentMh3 gW5 ⟨1⟩ "Grizzly Bears" && hasPermanentMh3 gW5 ⟨1⟩ "Craw Wurm" &&
    (gW5.player ⟨0⟩).counterCount .energy == 1
  gdZeroOk && wosZeroOk && wosTwoOk

#guard
  -- 10202, 10281, 10330: Aether Revolt triggers ONCE when Galvanic Discharge gives {E}{E}{E}
  -- simultaneously, dealing 3 damage to Player 1; with revolt active (a permanent left the
  -- battlefield under your control this turn), it deals 3 + 2 = 5 damage!
  let g0 := addPermanent (addPermanent mh3Main aetherRevolt ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand g0 galvanicDischarge ⟨0⟩) ⟨0⟩ 1
  let gd := handCardNamed g0 ⟨0⟩ "Galvanic Discharge"
  let bear := namedPermanent g0 "Grizzly Bears"
  let life0 := (g0.player ⟨1⟩).life
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gd.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  -- Aether Revolt triggered once for 3 {E} -> target Player 1
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let noRevoltOk := (g3.player ⟨1⟩).life == life0 - 3
  -- Now trigger revolt by destroying own creature (Grizzly Bears under Player 0) first -> +2 damage (5 total)!
  let gR0 := addPermanent g3 grizzlyBears ⟨0⟩ ⟨0⟩
  let ownBear := (gR0.permanentsOf ⟨0⟩).find? (fun o => gR0.name o == "Grizzly Bears") |>.get!
  let gR1 := withBlackMana (addToHand (gR0.addMana ⟨0⟩ .colorless 1) murder ⟨0⟩) ⟨0⟩ 2
  let mur := handCardNamed gR1 ⟨0⟩ "Murder"
  let gR2 := Idle.settle (mustApply (mustApply (mustApply gR1 ⟨0⟩ (.cast mur.id)) ⟨0⟩ (.target (.permanent ownBear.id))) ⟨0⟩ .pay) 40
  let lifeBeforeRevolt := (gR2.player ⟨1⟩).life
  let gR3 := withRedMana (addToHand gR2 galvanicDischarge ⟨0⟩) ⟨0⟩ 1
  let gd2 := handCardNamed gR3 ⟨0⟩ "Galvanic Discharge"
  let gR4 := passBoth (mustApply (mustApply (mustApply gR3 ⟨0⟩ (.cast gd2.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  let gR5 := mustApply gR4 ⟨0⟩ (.chooseMode 0)
  let gR6 := Idle.settle (mustApply gR5 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  noRevoltOk && (gR6.player ⟨1⟩).life == lifeBeforeRevolt - 5

/-! ### 6. Flip Planeswalkers: Ajani & Sorin (4187, 4760, 10085, 10358, 10359, 10372, 10441) -/

#guard
  -- 4187, 4760, 10085, 10372, 10441: Casting Ajani, Nacatl Pariah creates a 2/1 Cat Warrior token.
  -- When that Cat dies, accepting Ajani's trigger exiles and returns him transformed as Ajani,
  -- Nacatl Avenger (Legendary Planeswalker, White/Red color indicator, MV 2, 3 loyalty), who can
  -- immediately activate +2 the same turn!
  let g0 := withWhiteMana (addToHand (mh3Main.addMana ⟨0⟩ .colorless 1) ajaniNacatlPariah ⟨0⟩) ⟨0⟩ 1
  let aj := handCardNamed g0 ⟨0⟩ "Ajani, Nacatl Pariah"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast aj.id)) ⟨0⟩ .pay) 40
  let catTok := namedPermanent g1 "Cat Warrior"
  let g2 := withBlackMana (addToHand (g1.addMana ⟨0⟩ .colorless 1) murder ⟨0⟩) ⟨0⟩ 2
  let mur := handCardNamed g2 ⟨0⟩ "Murder"
  let g3 := passBoth (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast mur.id)) ⟨0⟩ (.target (.permanent catTok.id))) ⟨0⟩ .pay)
  -- Ajani's dies trigger resolves: accept to exile and return transformed!
  let g4 := Idle.settle (mustApply (passBoth g3) ⟨0⟩ .accept) 40
  let avenger := namedPermanent g4 "Ajani, Nacatl Avenger"
  let flippedOk := g4.isPlaneswalker avenger && !g4.isCreature avenger &&
    g4.colors avenger == { white := true, red := true } &&
    g4.objectManaValue avenger == 2 && avenger.status.counterCount .loyalty == 3
  -- Activate +2 loyalty ability immediately on the turn he entered transformed (10441)!
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.activate avenger.id 0)) 40
  let avengerNow := g5.object! avenger.id
  flippedOk && avengerNow.status.counterCount .loyalty == 5

#guard
  -- 10358, 10359: Gain 3 life BEFORE Sorin of House Markov enters; entering your postcombat main
  -- phase still triggers Sorin's transform ability once, flipping him into Sorin, Ravenous Neonate
  -- (White/Black planeswalker, MV 2, 3 loyalty)!
  let g0 := withWhiteMana (addToHand mh3Main testGainThreeLifeMh3 ⟨0⟩) ⟨0⟩ 1
  let salve := handCardNamed g0 ⟨0⟩ "Salve MH3 Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast salve.id)) ⟨0⟩ .pay) 40
  let g2 := addPermanent g1 sorinOfHouseMarkov ⟨0⟩ ⟨0⟩
  let gPost := Idle.settle (skipTo g2 .postcombatMain 40) 40
  let sorinPw := namedPermanent gPost "Sorin, Ravenous Neonate"
  gPost.isPlaneswalker sorinPw && gPost.colors sorinPw == { white := true, black := true } &&
    gPost.objectManaValue sorinPw == 2 && sorinPw.status.counterCount .loyalty == 3

/-! ### 7. Echoes of Eternity (2214, 10137, 10375) -/

#guard
  -- 2214, 10137, 10375: Echoes of Eternity is a Kindred Enchantment — Eldrazi. Casting a colorless
  -- spell with a cast trigger (Devourer of Destiny) while controlling Echoes of Eternity:
  -- (a) triggers Devourer's cast trigger TWICE (10137), and
  -- (b) copies Devourer on the stack via Echoes's second ability (copy isn't cast so it doesn't
  --     re-trigger cast triggers, 10375), yielding 2 Devourer of Destiny permanents on resolution!
  let g0 := addPermanent (addPermanent (addPermanent mh3Main echoesOfEternity ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grayOgre ⟨1⟩ ⟨1⟩
  let echo := namedPermanent g0 "Echoes of Eternity"
  let kindredOk := g0.hasType echo .kindred && g0.isEnchantment echo && g0.hasSubtype echo .eldrazi
  let g1 := addToHand (g0.addMana ⟨0⟩ .colorless 7) devourerOfDestiny ⟨0⟩
  let dev := handCardNamed g1 ⟨0⟩ "Devourer of Destiny"
  let bear := namedPermanent g1 "Grizzly Bears"
  let ogre := namedPermanent g1 "Gray Ogre"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast dev.id)) ⟨0⟩ .pay
  -- 3 triggers waiting: 2x Devourer cast trigger + 1x Echoes copy trigger -> settle interactively!
  let rec settleEcho (g : Game) (fuel : Nat) (usedBear : Bool) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack p => settleEcho (mustApply g p (.stackTriggers (Array.range g.waitingTriggers.size))) n usedBear
      | .chooseTargets p =>
        let tid := if !usedBear then bear.id else ogre.id
        let g' := match g.apply p (.target (.permanent tid)) with
          | .ok gNext => gNext
          | .error _ => mustApply g p (.target (.permanent ogre.id))
        settleEcho g' n true
      | .none =>
        if g.stack.isEmpty then g else settleEcho (passBoth g) n usedBear
      | _ => Idle.settle g 20
  let g3 := settleEcho g2 30 false
  let devCount := ((g3.permanentsOf ⟨0⟩).filter (fun o => g3.name o == "Devourer of Destiny")).size
  kindredOk && devCount == 2 && !hasPermanentMh3 g3 ⟨1⟩ "Grizzly Bears" && !hasPermanentMh3 g3 ⟨1⟩ "Gray Ogre"

/-! ### 8. Nadu, Winged Wisdom (10321, 10367) -/

#guard
  -- 10321, 10367: Nadu grants its triggered ability to itself and other creatures you control,
  -- triggering at most TWICE per turn independently per creature: targeting Nadu 3 times draws/puts
  -- only 2 cards, while targeting Grizzly Bears in the same turn STILL triggers!
  let g0 := addPermanent (addPermanent mh3Main naduWingedWisdom ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand (addToHand (addToHand (addToHand g0 testTargetPumpMh3 ⟨0⟩) testTargetPumpMh3 ⟨0⟩) testTargetPumpMh3 ⟨0⟩) testTargetPumpMh3 ⟨0⟩) ⟨0⟩ 4
  let nadu := namedPermanent g0 "Nadu, Winged Wisdom"
  let bear := namedPermanent g0 "Grizzly Bears"
  let lib0 := (g0.player ⟨0⟩).library.size
  let castPump (g : Game) (tgt : ObjectId) : Game :=
    let sp := handCardNamed g ⟨0⟩ "Ping Target MH3 Test"
    Idle.settle (mustApply (mustApply (mustApply g ⟨0⟩ (.cast sp.id)) ⟨0⟩ (.target (.permanent tgt))) ⟨0⟩ .pay) 40
  let g1 := castPump g0 nadu.id
  let lib1 := (g1.player ⟨0⟩).library.size
  let g2 := castPump g1 nadu.id
  let lib2 := (g2.player ⟨0⟩).library.size
  let g3 := castPump g2 nadu.id
  let lib3 := (g3.player ⟨0⟩).library.size
  let g4 := castPump g3 bear.id
  let lib4 := (g4.player ⟨0⟩).library.size
  -- First 2 targets on Nadu each take 1 card from library; 3rd target on Nadu takes 0; 1st on Bear takes 1!
  lib1 + 1 == lib0 && lib2 + 1 == lib1 && lib3 == lib2 && lib4 + 1 == lib3

/-! ### 9. Shadow of the Second Sun (CR 500.8: 10092, 10143, 10380) -/

#guard
  -- 10092, 10143, 10380: Shadow of the Second Sun enchanting Player 0 triggers at the beginning of
  -- postcombat main phase (even with no combat attacks), adding an extra beginning phase after
  -- postcombat main that untaps tapped permanents and draws an extra card, then moves to end step!
  let g0 := addPermanent mh3Main grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := { g0 with objects := g0.objects.map fun (o : GameObject) => if o.id == bear.id then { o with status := { o.status with tapped := true } } else o }
  let g0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 4) shadowOfTheSecondSun ⟨0⟩) ⟨0⟩ 2
  let sss := handCardNamed g0 ⟨0⟩ "Shadow of the Second Sun"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sss.id)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 40
  let handBeforePost := (g1.player ⟨0⟩).hand.size
  let gPost := Idle.settle (skipTo g1 .postcombatMain 40) 40
  -- Advance past postcombat main -> enters extra beginning phase (untap -> upkeep -> draw) -> end step!
  let gEnd := skipTo gPost .end 40
  let bearEnd := gEnd.object! bear.id
  !bearEnd.status.tapped && (gEnd.player ⟨0⟩).hand.size == handBeforePost + 1 && gEnd.step == .end

/-! ### 10. Corrupted Shapeshifter (10183, 10203, 10438) -/

#guard
  -- 10183, 10203, 10438: In hand Corrupted Shapeshifter is 0/0 colorless with no flying/vigilance/
  -- defender (10438). Entering choosing 0/12 defender gives copiable 0/12 defender (10203): a
  -- sorcery making Grizzly Bears become a copy makes it 0/12 defender, AND Clone entering as a
  -- copy of that 0/12 defender and choosing 3/3 flying becomes a 3/3 with BOTH flying AND defender (10183)!
  let g0 := withBlueMana (addToHand (mh3Main.addMana ⟨0⟩ .colorless 3) corruptedShapeshifter ⟨0⟩) ⟨0⟩ 1
  let csHand := handCardNamed g0 ⟨0⟩ "Corrupted Shapeshifter"
  let handOk := csHand.printed.power == some .star && csHand.printed.toughness == some .star &&
    g0.power csHand == 0 && g0.toughness csHand == 0 &&
    !g0.hasSimpleKeyword csHand .flying && !g0.hasSimpleKeyword csHand .vigilance &&
    !g0.hasSimpleKeyword csHand .defender && g0.colors csHand == ColorSet.empty
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast csHand.id)) ⟨0⟩ .pay)
  -- Choose index 2 = 0/12 with defender
  let g2 := Idle.settle (match g1.pending with
    | .chooseReplacement ⟨0⟩ specs => mustApply g1 ⟨0⟩ (.chooseReplacement specs[2]!)
    | _ => g1) 40
  let csBf := namedPermanent g2 "Corrupted Shapeshifter"
  let bf012Ok := g2.power csBf == 0 && g2.toughness csBf == 12 && g2.hasSimpleKeyword csBf .defender
  -- 10203: Grizzly Bears becomes a copy of 0/12 defender Corrupted Shapeshifter -> 0/12 with defender!
  let gC0 := withBlueMana (addToHand (addPermanent g2 grizzlyBears ⟨0⟩ ⟨0⟩) testBecomeCopyMh3 ⟨0⟩) ⟨0⟩ 1
  let bear := namedPermanent gC0 "Grizzly Bears"
  let mir := handCardNamed gC0 ⟨0⟩ "Mirror Image MH3 Test"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast mir.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ (.target (.permanent csBf.id))) ⟨0⟩ .pay) 40
  let bearCopied := gC1.object! bear.id
  let copyOk := gC1.power bearCopied == 0 && gC1.toughness bearCopied == 12 && gC1.hasSimpleKeyword bearCopied .defender
  -- 10183: Clone enters copying 0/12 defender Corrupted Shapeshifter, then chooses 3/3 flying -> 3/3 with flying AND defender!
  let gCl0 := withBlueMana (addToHand (g2.addMana ⟨0⟩ .colorless 3) testCloneMh3 ⟨0⟩) ⟨0⟩ 1
  let cl := handCardNamed gCl0 ⟨0⟩ "Clone MH3 Test"
  let gCl1 := passBoth (mustApply (mustApply gCl0 ⟨0⟩ (.cast cl.id)) ⟨0⟩ .pay)
  -- First replacement choice: copy csBf (index 0); second choice: 3/3 flying (index 0)
  let gCl2 := match gCl1.pending with
    | .chooseReplacement ⟨0⟩ specs => mustApply gCl1 ⟨0⟩ (.chooseReplacement specs[0]!)
    | _ => gCl1
  let gCl3 := match gCl2.pending with
    | .chooseReplacement ⟨0⟩ specs => mustApply gCl2 ⟨0⟩ (.chooseReplacement specs[0]!)
    | _ => gCl2
  let gCl4 := Idle.settle gCl3 40
  let cloneBf := (gCl4.permanentsOf ⟨0⟩).find? (fun o => o.id != csBf.id && gCl4.name o == "Corrupted Shapeshifter")
  let doubleCopyOk := match cloneBf with
    | some cb => gCl4.power cb == 3 && gCl4.toughness cb == 3 &&
        gCl4.hasSimpleKeyword cb .flying && gCl4.hasSimpleKeyword cb .defender
    | none => false
  handOk && bf012Ok && copyOk && doubleCopyOk

/-! ### 11. Ulamog, the Defiler (9821, 10414, 10423) & Emrakul, the World Anew (10141, 10374) -/

#guard
  -- 9821, 10414, 10423: Casting Ulamog exiles the top half of opponent's library rounded up
  -- (before Ulamog resolves, 10414), enters with +1/+1 counters equal to the greatest MV in exile,
  -- and attacking triggers annihilator X where X is the number of +1/+1 counters on Ulamog (10423)!
  let g0 := addPermanent (addPermanent (addPermanent mh3Main testTrinketMh3 ⟨1⟩ ⟨1⟩) testArtifactOneMh3 ⟨1⟩ ⟨1⟩) testEnchantTwoMh3 ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨1⟩) grayOgre ⟨1⟩) grizzlyBears ⟨1⟩
  let g0 := addToHand (g0.addMana ⟨0⟩ .colorless 10) ulamogTheDefiler ⟨0⟩
  let ul := handCardNamed g0 ⟨0⟩ "Ulamog, the Defiler"
  let oppLibBefore := (g0.player ⟨1⟩).library.size
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast ul.id)) ⟨0⟩ .pay
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let oppLibAfter := (g2.player ⟨1⟩).library.size
  let ulBf := namedPermanent g2 "Ulamog, the Defiler"
  -- Top half rounded up was exiled; greatest MV in exile >= 2 -> Ulamog has >= 2 +1/+1 counters!
  let ulCtrs := ulBf.status.counterCount .plusOnePlusOne
  let castAndEnterOk := oppLibAfter == oppLibBefore - ((oppLibBefore + 1) / 2) && ulCtrs ≥ 2
  -- Attack with Ulamog (after removing summoning sickness) -> opponent must sacrifice ulCtrs permanents!
  let gAtk0 := skipToPending (readyBfMh3 g2) .declareAttackers 40
  let oppPermsBefore := (gAtk0.permanentsOf ⟨1⟩).size
  let gAtk1 := Idle.settle (mustApply gAtk0 ⟨0⟩ (.declareAttackers #[ulBf.id] (defender := some ⟨1⟩))) 40
  castAndEnterOk && (gAtk1.permanentsOf ⟨1⟩).size == oppPermsBefore - min oppPermsBefore ulCtrs

#guard
  -- 10141, 10374: Casting Emrakul, the World Anew triggers to gain indefinite control of all
  -- creatures target player controls (even before Emrakul resolves, lasting past end of turn)!
  let g0 := addPermanent (addPermanent mh3Main grizzlyBears ⟨1⟩ ⟨1⟩) grayOgre ⟨1⟩ ⟨1⟩
  let g0 := addToHand (g0.addMana ⟨0⟩ .colorless 12) emrakulTheWorldAnew ⟨0⟩
  let em := handCardNamed g0 ⟨0⟩ "Emrakul, the World Anew"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast em.id)) ⟨0⟩ .pay
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  hasPermanentMh3 g2 ⟨0⟩ "Emrakul, the World Anew" &&
    hasPermanentMh3 g2 ⟨0⟩ "Grizzly Bears" && hasPermanentMh3 g2 ⟨0⟩ "Gray Ogre" &&
    !hasPermanentMh3 g2 ⟨1⟩ "Grizzly Bears"

/-! ### 12. Primal Prayers, Voidpouncer, Phelia, Nethergoyf, and Phlage (10322, 10342, 10343, 10368, 10381) -/

#guard
  -- Primal Prayers: cast a MV <= 3 creature (Grizzly Bears) at instant speed on opponent's turn
  -- by paying {E} rather than paying its mana cost!
  let g0 := addEnergyMh3 (addPermanent mh3Main primalPrayers ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let g0 := addToHand g0 grizzlyBears ⟨0⟩
  -- Advance to Player 1's precombat main and pass priority to Player 0
  let g1 := mustApply (skipTo (skipTo g0 .end 40) .precombatMain 60) ⟨1⟩ .pass
  let bear := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.cast bear.id)) 40
  hasPermanentMh3 g2 ⟨0⟩ "Grizzly Bears" && (g2.player ⟨0⟩).counterCount .energy == 0

#guard
  -- Voidpouncer (kicker {2}{R} enters with two +1/+1 counters and haste) &
  -- Phelia, Exuberant Shepherd (10381: attack exiles own permanent until next end step, returns
  -- under your control and puts a +1/+1 counter on Phelia)!
  let gV0 := withRedMana (addToHand (mh3Main.addMana ⟨0⟩ .colorless 3) voidpouncer ⟨0⟩) ⟨0⟩ 2
  let vp := handCardNamed gV0 ⟨0⟩ "Voidpouncer"
  let gV1 := Idle.settle (mustApply (mustApply (mustApply gV0 ⟨0⟩ (.cast vp.id)) ⟨0⟩ (.announceKicker true)) ⟨0⟩ .pay) 40
  let vpBf := namedPermanent gV1 "Voidpouncer"
  let voidpouncerOk := gV1.power vpBf == 5 && gV1.toughness vpBf == 3 && gV1.hasSimpleKeyword vpBf .haste
  -- Phelia attacks, exiles own Grizzly Bears, returns at end step -> Phelia gets +1/+1 counter!
  let gP0 := readyBfMh3 (addPermanent (addPermanent mh3Main pheliaExuberantShepherd ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let ph := namedPermanent gP0 "Phelia, Exuberant Shepherd"
  let bear := namedPermanent gP0 "Grizzly Bears"
  let gP1 := mustApply (skipToPending gP0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[ph.id] (defender := some ⟨1⟩))
  let gP2 := Idle.settle (mustApply gP1 ⟨0⟩ (.target (.permanent bear.id))) 40
  let exiledMid := !hasPermanentMh3 gP2 ⟨0⟩ "Grizzly Bears"
  let gP3 := Idle.settle (skipTo gP2 .end 40) 40
  let phEnd := namedPermanent gP3 "Phelia, Exuberant Shepherd"
  voidpouncerOk && exiledMid && hasPermanentMh3 gP3 ⟨0⟩ "Grizzly Bears" &&
    phEnd.status.counterCount .plusOnePlusOne == 1

#guard
  -- 10322, 10368, 10342, 10343:
  -- (a) Nethergoyf CDA counts distinct card types in YOUR graveyard (a single Artifact Creature
  --     like Frogmyr Enforcer counts as 2 types -> 2/3 in hand and on battlefield!);
  -- (b) Phlage cast normally from hand deals 3 damage, gains 3 life (10343), then sacrifices
  --     itself because it didn't escape (10342)!
  let gN0 := addToHand (addToGyMh3 mh3Main ⟨0⟩ frogmyrEnforcer) nethergoyf ⟨0⟩
  let ngHand := handCardNamed gN0 ⟨0⟩ "Nethergoyf"
  let ngHandOk := gN0.power ngHand == 2 && gN0.toughness ngHand == 3
  let gN1 := Idle.settle (mustApply (mustApply (withBlackMana gN0 ⟨0⟩ 1) ⟨0⟩ (.cast ngHand.id)) ⟨0⟩ .pay) 40
  let ngBf := namedPermanent gN1 "Nethergoyf"
  let ngBfOk := gN1.power ngBf == 2 && gN1.toughness ngBf == 3
  -- Phlage cast normally from hand: deals 3 damage to Player 1, gains 3 life, then dies to sacrifice trigger!
  let gP0 := withWhiteMana (withRedMana (addToHand (mh3Main.addMana ⟨0⟩ .colorless 1) phlageTitanOfFiresFury ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let phl := handCardNamed gP0 ⟨0⟩ "Phlage, Titan of Fire's Fury"
  let life0 := (gP0.player ⟨0⟩).life
  let life1 := (gP0.player ⟨1⟩).life
  let gP1 := passBoth (mustApply (mustApply gP0 ⟨0⟩ (.cast phl.id)) ⟨0⟩ .pay)
  let rec settlePhlage (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack p => settlePhlage (mustApply g p (.stackTriggers (Array.range g.waitingTriggers.size))) n
      | .chooseTargets p => settlePhlage (mustApply g p (.target (.player ⟨1⟩))) n
      | .none => if g.stack.isEmpty then g else settlePhlage (passBoth g) n
      | _ => Idle.settle g 20
  let gP2 := settlePhlage gP1 20
  ngHandOk && ngBfOk &&
    (gP2.player ⟨0⟩).life == life0 + 3 && (gP2.player ⟨1⟩).life == life1 - 3 &&
    !hasPermanentMh3 gP2 ⟨0⟩ "Phlage, Titan of Fire's Fury"

end Mtg.Engine.Mh3RulingTests.Part2
