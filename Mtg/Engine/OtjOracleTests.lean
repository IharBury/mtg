import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OutlawsOfThunderJunction
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Outlaws of Thunder Junction (OTJ) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Outlaws of Thunder Junction* (OTJ) is recorded in
`uniqueOracleRulings` (385 unique comments across 217 ruled cards / 1,118 card-ruling pairs: 279
new OTJ rulings `10496–10774` plus 106 shared with earlier sets). Full OTJ catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer OTJ rulings across:
- **Plot (CR 702.170 / 116.2k)** (`10540`, `10574`, `10747`): plotting as a sorcery-speed special
  action, same-turn cast prohibition, later-turn free sorcery-speed cast, sorcery-speed-only
  restriction on plotted instants, and exile-zone `becomesPlotted` triggers (*Longhorn Sharpshooter*).
- **Outlaw (CR 700.12a)** (`10584`, `10709`): *Shoot the Sheriff* excluding all five outlaw types
  (Assassin, Mercenary, Pirate, Rogue, Warlock), and *Rakish Crew* simultaneous death triggers.
- **Doc Aurlock, Grizzled Genius** & **Fblthp, Lost on the Range**: hand-only plot reduction,
  graveyard/exile cast reduction, and plotting from the top of your library without hand-plot discounts.
- **Aven Interrupter** (`10603`): exiling a spell from the stack as plotted plus opponent
  graveyard/exile spell tax.
- **Obeka, Splitter of Seconds (CR 500.8)** (`10500`, `10580`): upkeep-only additional beginning
  phases (skipping untap and draw) and LIFO ordering with extra combat phases.
- **Eriette, the Beguiler (CR 611.2b)** (`10586`): Aura attach trigger, MV check, unattached-before-
  resolution no-op, and immediate control reversion upon Aura departure.
- **Assimilation Aegis** (`10511`, `10730`, `10736`): copying an exiled creature card while attached
  and reverting when unattached or moved.
- **Vraska, the Silencer (CR 205.3d)** (`10711`): returning an opponent's dead creature as ONLY a
  Treasure artifact (retaining supertypes & abilities, losing creature types/subtypes).
- **Step Between Worlds** (`10498`), **Hollow Marauder** (`10551`, `10732`), **Lilah, Undefeated
  Slickshot** (`10713`), **Satoru, the Infiltrator**, **Taii Wakeen, Perfect Shot**, **Steer Clear**
  (`10627`), **Ertha Jo, Frontier Mentor** (`10696`, `10698`), **Jace Reawakened**, **Terror of the
  Peaks**, **Geralf, the Fleshwright** (`10578`), and **Outlaw Stitcher**.
-/

namespace Mtg.Engine.OtjRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14458
#guard uniqueOtjOracleRulingCount == 385
#guard uniqueOtjOracleRulings.all (fun r => (otjRuling r.id).id == r.id)
#guard uniqueOtjOracleRulings.all (fun r => r.sets.any (· == "otj"))
#guard (uniqueOtjOracleRulings.filter (fun r => r.id ≥ 10496)).size == 279

/-! ### Complete verbatim check for all 279 new OTJ rulings (10496–10774) -/

#guard (checkRulingComments #[
  (10496, "A card, spell, or permanent is an outlaw if it has the Assassin, Mercenary, Pira"),
  (10497, "A permanent spell is an artifact, battle, creature, enchantment, or planeswalker"),
  (10498, "A player whose hand and/or graveyard contain no cards can still choose to shuffl"),
  (10499, "Abilities that trigger \"When [this creature] enters the battlefield\" or \"When [t"),
  (10500, "Abilities that trigger \"at the beginning of [your] upkeep\" will trigger at the b"),
  (10501, "Activating Resilient Roadrunner's last ability after it has become blocked by a "),
  (10502, "After the beginning phases containing the additional upkeep steps, the game proc"),
  (10503, "All abilities that trigger while Another Round is resolving are put on the stack"),
  (10504, "Although the tokens enter the battlefield attacking, they were never declared as"),
  (10505, "Annie Flash's second ability triggers if you cast it from any zone. It doesn't t"),
  (10506, "Any choices made when the ability resolves won't have been made yet when it's co"),
  (10507, "Any effects that applied to Lazav before it becomes a copy of another card will "),
  (10508, "Any enters-the-battlefield abilities of the copied creature will trigger when Vi"),
  (10509, "Any enters-the-battlefield abilities of the copied creature will trigger when th"),
  (10510, "Any enters-the-battlefield abilities of the copied token will trigger when the t"),
  (10511, "Any non-copy effects that applied to the creature Assimilation Aegis is attached"),
  (10512, "Any non-copy effects that applied to the first target creature before it becomes"),
  (10513, "Arid Archway will return itself to its owner's hand if you control no other land"),
  (10514, "At the beginning of your end step, Canyon Crab's ability will check to see if yo"),
  (10515, "At the beginning of your end step, Emergent Haunting's ability will check to see"),
  (10516, "At the beginning of your end step, Inventive Wingsmith's ability will check to s"),
  (10517, "At the beginning of your end step, Jem Lightfoote's ability will check to see if"),
  (10518, "At the beginning of your end step, Prairie Dog's triggered ability will check to"),
  (10519, "At the beginning of your end step, Wrangler of the Damned's last ability will ch"),
  (10520, "Beau's power and toughness change as the number of lands you control changes."),
  (10521, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (10522, "Breeches's triggered ability triggers without requiring a target. It sets up two"),
  (10523, "Bruse Tarl's ability doesn't allow you to play land cards that it exiles. But he"),
  (10524, "Cactarantula still costs only {1} less to cast if you control multiple Deserts."),
  (10525, "Cactarantula's last ability resolves before the spell or ability that caused it "),
  (10526, "Cactusfolk Sureshot's last ability affects only creatures you control at the tim"),
  (10527, "Changing the target or targets of a spell or ability won't affect whether or not"),
  (10528, "Count the number of Treasures you control as Gold Rush resolves to determine how"),
  (10529, "Creatures that deal first strike combat damage but lose first strike before regu"),
  (10530, "Doc Aurlock's abilities can't reduce the amount of colored mana you pay for a sp"),
  (10531, "Doc Aurlock's abilities don't change the mana cost or mana value of any spell. T"),
  (10532, "Double Down's ability and the copy it creates will resolve before the spell that"),
  (10533, "Double Down's ability doesn't trigger if an outlaw permanent is put onto the bat"),
  (10534, "Each of the new tokens copies the original characteristics of the appropriate to"),
  (10535, "Each of the tokens copies exactly what was printed on the original creature and "),
  (10536, "Each of the tokens created by Oko's last ability copies exactly what was printed"),
  (10537, "Emergent Haunting's first ability doesn't have a duration, which means it remain"),
  (10538, "Except for the listed exception, Oko copies exactly what was printed on the targ"),
  (10539, "Except for the listed exceptions, Visage Bandit copies exactly what was printed "),
  (10540, "Exiling a card using its plot ability is a special action. Once you announce you"),
  (10541, "Fleeting Reflection's first target can be a creature that's already untapped. It"),
  (10542, "Forsaken Miner's last ability triggers only if Forsaken Miner is in your graveya"),
  (10543, "Fortune's middle ability creates a delayed triggered ability that triggers at en"),
  (10544, "Full Steam Ahead affects only creatures you control at the time it resolves. Cre"),
  (10545, "Geralf's first ability will consider spells you cast before it was on the battle"),
  (10546, "Getaway Glamer's last mode can target any creature, even a creature that doesn't"),
  (10547, "Geyser Drake's last ability can't reduce the amount of colored mana you pay for "),
  (10548, "Geyser Drake's last ability doesn't change the mana cost or mana value of any sp"),
  (10549, "Great Train Heist's second mode affects only creatures you control at the time G"),
  (10550, "Hardbristle Bandit's last ability resolves before the spell or ability that caus"),
  (10551, "Hollow Marauder's first ability doesn't change its mana value, which is always 7"),
  (10552, "Honest Rutstein's last ability can't reduce the amount of colored mana you pay f"),
  (10553, "Honest Rutstein's last ability doesn't change the mana cost or mana value of any"),
  (10554, "If Assimilation Aegis leaves the battlefield before its first ability resolves, "),
  (10555, "If Baron Bertram Graywater enters under your control and is itself a token, its "),
  (10556, "If Bruse Tarl leaves the battlefield after other Oxen you control have dealt fir"),
  (10557, "If Caustic Bronco isn't on the battlefield as its triggered ability resolves, us"),
  (10558, "If Freestrider Commando is cast without paying its mana cost but you paid mana f"),
  (10559, "If Lassoed by the Law leaves the battlefield before its first triggered ability "),
  (10560, "If Mystical Tether leaves the battlefield before its triggered ability resolves,"),
  (10561, "If Sheriff of Safe Passage enters the battlefield under your control at the same"),
  (10562, "If Visage Bandit somehow enters the battlefield at the same time as another crea"),
  (10563, "If X is 0, you'll perform the process just once when Another Round resolves."),
  (10564, "If a card doesn't have a mana cost, its mana value is 0."),
  (10565, "If a card with no mana cost gains flashback equal to its mana cost, it has no fl"),
  (10566, "If a creature you control would enter the battlefield with a number of +1/+1 cou"),
  (10567, "If a plotted card has {X} in its mana cost, you must choose 0 as the value of X "),
  (10568, "If a spell has the kindred card type and one of the outlaw creature types, Doubl"),
  (10569, "If a spell is countered or it never resolves, Lilah, Undefeated Slickshot will n"),
  (10570, "If a spell or ability causes you to draw cards and then has you remove some from"),
  (10571, "If a spell or ability targets Cactarantula more than once, its last ability stil"),
  (10572, "If an ability is linked to a second ability, copies of that ability are also lin"),
  (10573, "If an ability refers to an outlaw or whether a player controls an outlaw, it's r"),
  (10574, "If an instant or a card with flash is plotted this way, you can still cast it on"),
  (10575, "If another effect modifies how much damage a source would deal, including preven"),
  (10576, "If any abilities trigger as you sacrifice permanents, those abilities won't be p"),
  (10577, "If either target becomes illegal after you cast Skulduggery but before it resolv"),
  (10578, "If multiple Zombies enter the battlefield under your control at the same time, G"),
  (10579, "If multiple legendary creatures enter the battlefield under your control at the "),
  (10580, "If multiple phases are added to the same point in your turn, the most recently c"),
  (10581, "If one of the target permanents is an illegal target when Shifting Grift resolve"),
  (10582, "If one of the two other target creatures leaves the battlefield before Betrayal "),
  (10583, "If one of these lands is your first, second, or third land, it enters the battle"),
  (10584, "If one or more outlaws you control die at the same time that Rakish Crew leaves "),
  (10585, "If one or more static abilities that apply to a creature entering the battlefiel"),
  (10586, "If the Aura you control becomes unattached from a nonland permanent (most likely"),
  (10587, "If the activated ability's cost contains a choice, such as a creature to sacrifi"),
  (10588, "If the affected permanent gains an ability after Stop Cold becomes attached to i"),
  (10589, "If the copied creature is a token, Oko copies the original characteristics of th"),
  (10590, "If the copied creature is a token, Visage Bandit copies the original characteris"),
  (10591, "If the copied creature is a token, the first target creature copies the original"),
  (10592, "If the copied creature is copying something else, then Oko becomes a copy of wha"),
  (10593, "If the copied creature is copying something else, then Visage Bandit enters the "),
  (10594, "If the copied creature is copying something else, then the first target creature"),
  (10595, "If the copied token has {X} in its mana cost, X is 0. (Most tokens don't have a "),
  (10596, "If the copied token is copying something else, then the new token enters the bat"),
  (10597, "If the creature Demonic Ruckus would enchant is an illegal target by the time th"),
  (10598, "If the creature Reach for the Sky would enchant is an illegal target by the time"),
  (10599, "If the creature you control leaves the battlefield before Betrayal at the Vault "),
  (10600, "If the game is restarted (by Karn Liberated), you can't cast Jace Reawakened in "),
  (10601, "If the mana cost of a card in your hand includes {X}, X is 0 for the purpose of "),
  (10602, "If the permanent spell you cast has {X} in its mana cost, you must choose 0 as t"),
  (10603, "If the plotted card's owner casts it, the spell has no relation to the spell tha"),
  (10604, "If the revealed card doesn't have a mana cost (because it's a land card, for exa"),
  (10605, "If the revealed card is a split card, that card's mana value is based on the com"),
  (10606, "If the revealed card's mana cost includes {X}, X is 0 for the purpose of determi"),
  (10607, "If the sacrificed creature had {X} in its mana cost, X is 0 for the purpose of d"),
  (10608, "If the same player controls both permanents involved in a single exchange when t"),
  (10609, "If the second target creature is an illegal target as Fleeting Reflection tries "),
  (10610, "If the spell you cast that caused Kellan, the Kid's last ability to trigger has "),
  (10611, "If the spell you cast that caused Kellan, the Kid's last ability to trigger is r"),
  (10612, "If the target creature has {X} in its mana cost, X is 0 for the purpose of deter"),
  (10613, "If the target creature is an illegal target as Consuming Ashes tries to resolve,"),
  (10614, "If the target creature is an illegal target as Eriette's Lullaby tries to resolv"),
  (10615, "If the target creature is an illegal target as Oko's first ability tries to reso"),
  (10616, "If the target opponent is an illegal target as Blood Hustler's activated ability"),
  (10617, "If the target permanent is an illegal target as Failed Fording tries to resolve,"),
  (10618, "If the top card of your library normally has plot, you may plot that card using "),
  (10619, "If there are fewer than three cards in your library, look at all of the cards in"),
  (10620, "If there are no creature cards exiled with Assimilation Aegis when its second ab"),
  (10621, "If there's only one card in your library as Marchesa's triggered ability resolve"),
  (10622, "If you cast High Noon, you've already cast at least one spell that turn (High No"),
  (10623, "If you cast a creature spell without paying its mana cost but you paid mana for "),
  (10624, "If you cast a spell that was countered, you can't cast another spell during the "),
  (10625, "If you cast an instant or sorcery with {X} in its mana cost and a flashback cost"),
  (10626, "If you cast an instant or sorcery with {X} in its mana cost and a flashback cost"),
  (10627, "If you controlled a Mount as you finished casting Steer Clear, it doesn't matter"),
  (10628, "If you don't sacrifice an artifact, you won't flip a coin, and neither delayed t"),
  (10629, "If you plot the top card of your library, you must exile that card and pay its p"),
  (10630, "If you raise Bristlepack Sentry's power to 4 or greater, it fulfills its own con"),
  (10631, "If you return an Aura this way, you choose what the Aura will enchant just befor"),
  (10632, "If you return an Aura to the battlefield this way, you choose what the Aura will"),
  (10633, "If you somehow exile a noncreature card with Assimilation Aegis's first ability "),
  (10634, "If you somehow exile multiple creature cards with the same Assimilation Aegis (p"),
  (10635, "If you win the flip, the copy created by Breeches's delayed triggered ability wi"),
  (10636, "If you're casting a plotted card from exile without paying its mana cost, you ca"),
  (10637, "In some unusual cases, Hell to Pay may have deathtouch. Even 1 damage dealt to a"),
  (10638, "In the rare case where +1/+1 counters can't be put on one or more creatures you "),
  (10639, "Jace Reawakened cares about how many turns you have taken, not necessarily how m"),
  (10640, "Laughing Jasper Flint's first ability applies to creatures you control but don't"),
  (10641, "Lazav copies exactly what was printed on the original card and nothing else. It "),
  (10642, "Like the effects of all modal spells, Rush of Dread's effects happen in order. I"),
  (10643, "Loan Shark's triggered ability will count any spells you've cast this turn, whic"),
  (10644, "Luxurious Locomotive's triggered ability counts each creature that crewed it thi"),
  (10645, "Magebane Lizard's ability resolves before the spell that caused it to trigger. I"),
  (10646, "Noncreature spells that were cast before Magebane Lizard entered the battlefield"),
  (10647, "Notably, Great Train Heist's first mode doesn't give you any additional main pha"),
  (10648, "Once Bristlepack Sentry has legally attacked, causing its last ability to not ap"),
  (10649, "Once Nimble Brigand has been blocked, committing a crime won't cause Nimble Brig"),
  (10650, "Once Outcaster Trailblazer's second ability has triggered, lowering the power of"),
  (10651, "Once Razzle-Dazzler has been blocked, casting your second spell for the turn won"),
  (10652, "Once a Mobile Homestead that came under your control this turn has legally attac"),
  (10653, "Once an exiled creature returns, it's considered a new object with no relation t"),
  (10654, "Once an outlaw that came under your control this turn has legally attacked, caus"),
  (10655, "Once you announce that you're casting Cactarantula, no player may take actions u"),
  (10656, "Outcaster Trailblazer's first ability isn't a mana ability. It uses the stack an"),
  (10657, "Outlaw Stitcher's ability will count all spells you've cast this turn except the"),
  (10658, "Outlaw is not a creature type. If an effect asks you to choose a creature type, "),
  (10659, "Outlaws' Fury affects only creatures you control at the time it resolves. Creatu"),
  (10660, "Players can't respond to this spell until it's been cast and all its costs have "),
  (10661, "Players decide and announce in turn order, starting with the active player, whet"),
  (10662, "Plot abilities are written \"Plot [cost],\" which means \"Any time you have priorit"),
  (10663, "Putting a land card onto the battlefield with Bonny Pall's last ability doesn't "),
  (10664, "Putting a land card onto the battlefield with Kellan's last ability doesn't coun"),
  (10665, "Putting a land card onto the battlefield with Mobile Homestead's triggered abili"),
  (10666, "Putting one or more land cards onto the battlefield with The Gitrog's triggered "),
  (10667, "Rodeo Pyromancers's ability isn't a mana ability. It uses the stack and can be r"),
  (10668, "Roxanne doesn't care about any restrictions or riders the artifact token put on "),
  (10669, "Scalestorm Summoner's ability triggers even if you don't control any creatures w"),
  (10670, "Selvala's last ability doesn't care what color or colors the creatures you contr"),
  (10671, "Selvala's last ability is a mana ability. It doesn't use the stack and can't be "),
  (10672, "Selvala's last ability looks at the creatures you control as it resolves to dete"),
  (10673, "Since the upkeep step can only occur during the beginning phase, getting one or "),
  (10674, "Slick Sequence checks only as it resolves whether you've cast another spell that"),
  (10675, "Spells that can't be countered can still be exiled by Aven Interrupter's trigger"),
  (10676, "Spells that were cast before Breeches entered the battlefield count. If Breeches"),
  (10677, "Spells that were cast before Brimstone Roundup entered the battlefield count. If"),
  (10678, "Spells that were cast before Iron-Fist Pulverizer entered the battlefield count."),
  (10679, "Spells that were cast before Kraum entered the battlefield count. If Kraum was t"),
  (10680, "Spells that were cast before Malcolm entered the battlefield count. If Malcolm w"),
  (10681, "Spells that were cast before Razzle-Dazzler entered the battlefield count. If Ra"),
  (10682, "Spells that were cast before Shackle Slinger entered the battlefield count. If S"),
  (10683, "Stagecoach Security's triggered ability affects only creatures you control at th"),
  (10684, "Taii Wakeen's first ability doesn't care about any damage already marked on a cr"),
  (10685, "Take for a Ride can target any creature, even one that's untapped or one you alr"),
  (10686, "That ability triggers only while Rodeo Pyromancers is on the battlefield. Notabl"),
  (10687, "The Aura or Equipment must be able to be legally attached to the creature you ch"),
  (10688, "The ability that defines Duelist of the Mind's power works in all zones, not jus"),
  (10689, "The additional X damage is dealt by the same source as the original source of da"),
  (10690, "The additional mana is produced by Roxanne, not by the artifact token that you t"),
  (10691, "The amount of damage Terror of the Peaks deals is the entering creature's power "),
  (10692, "The beginning phases containing the additional upkeep steps occur after the curr"),
  (10693, "The copy created by Jace Reawakened's last ability will have the same targets as"),
  (10694, "The copy is created in and cast from exile, so effects such as that of Aven Inte"),
  (10695, "The copy made by Breeches's delayed triggered ability is created on the stack, s"),
  (10696, "The copy made by Ertha Jo's triggered ability is created on the stack, so it's n"),
  (10697, "The copy made by Jace Reawakened's last ability is created on the stack, so it's"),
  (10698, "The copy will have the same targets as the ability it's copying unless you choos"),
  (10699, "The creature that the Aura or Equipment card returned by the third mode will ent"),
  (10700, "The delayed triggered ability doesn't target any creature. You choose which othe"),
  (10701, "The effect of Metamorphic Blast's first mode causes the target creature to lose "),
  (10702, "The effect of Metamorphic Blast's first mode will overwrite any previous effects"),
  (10703, "The effect of Smuggler's Surprise's last mode affects only creatures you control"),
  (10704, "The effects of Shifting Grift's modes last indefinitely. They don't wear off dur"),
  (10705, "The first target creature copies exactly what was printed on the other target cr"),
  (10706, "The game checks whether it is legal to cast a spell before costs are determined "),
  (10707, "The mana value of a split card in your hand is based on the combined mana cost o"),
  (10708, "The new token copies the original characteristics of the target token as stated "),
  (10709, "The only deputy in the Outlaws of Thunder Junction release is a Mercenary, so no"),
  (10710, "The permanent's owner chooses whether to put it on the top or bottom of their li"),
  (10711, "The returned card will lose any other subtypes and card types and will be only a"),
  (10712, "The second mode doesn't target any cards. You choose which ones you're returning"),
  (10713, "The spell will have all its normal effects before being exiled. If the spell's n"),
  (10714, "The value of X is determined as Armored Armadillo's activated ability resolves. "),
  (10715, "The value of X is determined as Congregation Gryff's ability resolves. As long a"),
  (10716, "The value of X is determined as Laughing Jasper Flint's last ability resolves."),
  (10717, "The value of X is determined as Railway Brawler's triggered ability resolves."),
  (10718, "The value of X is determined as Stubborn Burrowfiend's triggered ability resolve"),
  (10719, "The value of X is determined only once, as Dance of the Tumbleweeds resolves. Th"),
  (10720, "The value of X is determined only once, as Pillage the Bog resolves."),
  (10721, "The value of X is determined only once, as Rise of the Varmints resolves."),
  (10722, "The value of X is determined only once, as Thunder Salvo resolves."),
  (10723, "The value of X is determined only once, as Tumbleweed Rising resolves. If you do"),
  (10724, "Thunder Salvo will count any other spells you've cast this turn. It doesn't matt"),
  (10725, "Tokens exiled by the delayed triggered ability won't return to the battlefield. "),
  (10726, "Use the creature types of the sacrificed creature as it last existed on the batt"),
  (10727, "Use the mana value of the creature as it last existed on the battlefield to dete"),
  (10728, "Use the mana value of the sacrificed creature as it last existed on the battlefi"),
  (10729, "Use the power of the legendary creature as it last existed on the battlefield to"),
  (10730, "When Assimilation Aegis's second ability resolves, the creature Assimilation Aeg"),
  (10731, "When Beastbond Outcaster enters the battlefield, its triggered ability will chec"),
  (10732, "When Hollow Marauder's triggered ability resolves, the next target opponent in t"),
  (10733, "When Lazav becomes a copy of an exiled creature card, it's neither entering nor "),
  (10734, "When Oko becomes a copy of the target creature, he's neither entering nor leavin"),
  (10735, "When Tinybones Joins Up's first ability resolves, the next target player in turn"),
  (10736, "When the creature Assimilation Aegis is attached to becomes a copy of an exiled "),
  (10737, "When the first target creature becomes a copy of the other target creature, it's"),
  (10738, "While Oko is a copy of a creature, he isn't a planeswalker. He won't have his lo"),
  (10739, "While you control Fblthp, you can look at the top card of your library whenever "),
  (10740, "You can activate Prairie Dog's last ability multiple times in a single turn. If "),
  (10741, "You can cast Jace Reawakened during another player's first, second, or third tur"),
  (10742, "You can choose not to copy anything. In that case, Visage Bandit simply enters t"),
  (10743, "You can choose to sacrifice zero permanents. (That does sound an awful lot like "),
  (10744, "You can't cast Quick Draw unless you control a creature that's a legal target fo"),
  (10745, "You can't cast Skulduggery unless you choose both a creature you control and a c"),
  (10746, "You can't cast Throw from the Saddle unless you choose a creature you control an"),
  (10747, "You can't cast a plotted card on the same turn it became plotted. On any future "),
  (10748, "You can't choose to discard a card if you have no cards in hand. Similarly, you "),
  (10749, "You choose whether to cast the exiled card as The Key to the Vault's triggered a"),
  (10750, "You choose whether to cast the target nonland permanent card as Tinybones's trig"),
  (10751, "You choose whether to pay {B} as the triggered ability is resolving. Once the ab"),
  (10752, "You choose which ability the target creature gets as Rattleback Apothecary's tri"),
  (10753, "You choose which player, planeswalker, or battle each of the tokens is attacking"),
  (10754, "You don't choose a target for Ruthless Lawbringer's ability at the time it trigg"),
  (10755, "You don't choose a target for Unscrupulous Contractor's ability at the time it t"),
  (10756, "You don't have to choose a target for Gold Rush. However, if you do, and that cr"),
  (10757, "You don't have to choose a target for Mourner's Surprise. However, if you do, an"),
  (10758, "You don't have to choose the same creature both times for Calamity's triggered a"),
  (10759, "You don't have to choose the same set of creatures each time you repeat this pro"),
  (10760, "You don't have to control any of the target permanents."),
  (10761, "You may choose zero, one, two, or three targets for Boom Box's ability."),
  (10762, "You may spend the two mana added by the last ability on the same Mount or Vehicl"),
  (10763, "You may target a creature that is already tapped with Thunder Lasso's third abil"),
  (10764, "You may target a permanent that is already tapped with Harrier Strix's second ab"),
  (10765, "You pay all costs and follow all normal timing rules for a card played from exil"),
  (10766, "You pay all costs and follow all normal timing rules for a card played from exil"),
  (10767, "You pay all costs and follow all normal timing rules for cards played from exile"),
  (10768, "You pay all costs and follow all normal timing rules for cards played from exile"),
  (10769, "You pay all costs and follow all normal timing rules for cards played from exile"),
  (10770, "You pay all costs and follow all normal timing rules for cards played from exile"),
  (10771, "You pay all costs and follow all normal timing rules for spells cast from exile "),
  (10772, "You sacrifice the permanents as part of the resolution of Pitiless Carnage. It i"),
  (10773, "You'll only surveil 3 if you have no cards in hand when Plan the Heist resolves,"),
  (10774, "You're tapping an artifact token for mana only if you're activating a mana abili")
]).isNone

end Mtg.Engine.OtjRulingTests.Part1

namespace Mtg.Engine.OtjRulingTests.Part2

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def otjMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfOtj (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentOtj (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermanentsOtj (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

private def advanceToNextOwnMain (g : Game) (p : PlayerId) (fuel : Nat := 120) : Game :=
  let startTurn := g.turnNumber
  let rec go (cur : Game) (n : Nat) : Game :=
    match n with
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

private def testUpkeepLifeOtj : CardDef :=
  fromOracle [
    "Upkeep Shrine OTJ Test",
    "{1}{W}",
    "Enchantment",
    "At the beginning of your upkeep, you gain 1 life."
  ]

private def testAuraThreeOtj : CardDef :=
  fromOracle [
    "Binding Mark OTJ Test",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def testAuraOneOtj : CardDef :=
  fromOracle [
    "Tiny Mark OTJ Test",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def testExtraCombatOtj : CardDef :=
  fromOracle [
    "Seize Combat OTJ Test",
    "{R}",
    "Instant",
    "After this phase, there is an additional combat phase."
  ]

private def testPingActOtj : CardDef :=
  fromOracle [
    "Prodigal Ping OTJ Test",
    "{1}{R}",
    "Creature — Human Wizard",
    "1/1",
    "{T}: This creature deals 1 damage to any target."
  ]

private def testZeroCreatureOtj : CardDef :=
  fromOracle [
    "Zero Ornithopter OTJ Test",
    "{0}",
    "Artifact Creature — Thopter",
    "0/2"
  ]

private def testMountOtj : CardDef :=
  fromOracle [
    "Pony OTJ Test",
    "{1}{W}",
    "Creature — Horse Mount",
    "2/2"
  ]

private def testBigSpellOtj : CardDef :=
  fromOracle [
    "Colossus OTJ Test",
    "{5}{G}",
    "Creature — Wurm",
    "6/6"
  ]

private def testSmallSpellOtj : CardDef :=
  fromOracle [
    "Squire OTJ Test",
    "{1}{W}",
    "Creature — Human",
    "1/2"
  ]

private def testDestroyEnchantOtj : CardDef :=
  fromOracle [
    "Disenchant OTJ Test",
    "{1}{W}",
    "Instant",
    "Destroy target enchantment."
  ]

private def testDestroyCreatureOtj : CardDef :=
  fromOracle [
    "Doom OTJ Test",
    "{1}{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testMulticolorInstantOtj : CardDef :=
  fromOracle [
    "Izzet Spark OTJ Test",
    "{U}{R}",
    "Instant",
    "Draw a card."
  ]

/-! ### 1. Plot special action, same-turn prohibition, later-turn free cast & becomes-plotted trigger (CR 702.170 / 116.2k: 10540, 10574, 10747) -/

#guard
  -- Plot Slickshot Show-Off ({1}{R}) at sorcery speed; cannot cast same turn (10747); on next own turn cast free!
  let g0 := withRedMana (addToHand (otjMain.addMana ⟨0⟩ .colorless 1) slickshotShowOff ⟨0⟩) ⟨0⟩ 1
  let ss := handCardNamed g0 ⟨0⟩ "Slickshot Show-Off"
  let g1 := mustApply g0 ⟨0⟩ (.plot ss.id)
  let exCard? := g1.objects.find? (fun o => o.zone == .exile && g1.name o == "Slickshot Show-Off")
  let plottedOk := exCard?.any (fun o => o.status.plottedTurn == some g0.turnNumber && !o.status.faceDown)
  -- Same-turn cast from exile must fail (CR 702.170d / ruling 10747)
  let sameTurnBlocked :=
    match exCard? with
    | some o => match g1.apply ⟨0⟩ (.cast o.id) with | .error _ => true | .ok _ => false
    | none => false
  -- Advance to Player 0's next main phase and cast without paying mana cost (auto-completes since {0}!)
  let gNext := advanceToNextOwnMain g1 ⟨0⟩
  let gCast :=
    match exCard? with
    | some o => Idle.settle (mustApply gNext ⟨0⟩ (.cast o.id)) 40
    | none => gNext
  plottedOk && sameTurnBlocked && hasPermanentOtj gCast ⟨0⟩ "Slickshot Show-Off"

#guard
  -- 10540 + becomesPlotted exile trigger: plotting Longhorn Sharpshooter ({3}{R}) triggers its 2 damage to opponent!
  let g0 := withRedMana (addToHand (otjMain.addMana ⟨0⟩ .colorless 3) longhornSharpshooter ⟨0⟩) ⟨0⟩ 1
  let ls := handCardNamed g0 ⟨0⟩ "Longhorn Sharpshooter"
  let lifeBefore := (g0.player ⟨1⟩).life
  let g1 := mustApply g0 ⟨0⟩ (.plot ls.id)
  let g2 := mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))
  let g3 := Idle.settle g2 40
  (g3.player ⟨1⟩).life == lifeBefore - 2 &&
    g3.objects.any (fun o => o.zone == .exile && g3.name o == "Longhorn Sharpshooter" && o.status.plottedTurn == some g0.turnNumber)

#guard
  -- 10574 + 10603: Aven Interrupter exiles opponent's Shock (Instant) as plotted; on opponent's later turn,
  -- plotted Shock CANNOT be cast during combat (sorcery-speed-only even for instants!), CAN be cast in main phase
  -- (paying Aven Interrupter's {2} exile-cast tax!).
  let g0 := withRedMana (addToHand otjMain shock ⟨0⟩) ⟨0⟩ 1
  let g0 := withWhiteMana (addToHand (g0.addMana ⟨1⟩ .colorless 1) avenInterrupter ⟨1⟩) ⟨1⟩ 2
  let shk := handCardNamed g0 ⟨0⟩ "Shock"
  let aven := handCardNamed g0 ⟨1⟩ "Aven Interrupter"
  -- Player 0 casts Shock targeting Player 1, passes priority to Player 1
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shk.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let g2 := mustApply g1 ⟨0⟩ .pass
  let shockStackId := g2.stack[0]!.objectId
  -- Player 1 flashes in Aven Interrupter; its ETB exiles Shock as plotted!
  let g3 := mustApply (mustApply g2 ⟨1⟩ (.cast aven.id)) ⟨1⟩ .pay
  let g4 := passBoth g3
  let g5 := mustApply g4 ⟨1⟩ (.target (.card shockStackId))
  let g6 := Idle.settle g5 40
  let plottedShock? := g6.objects.find? (fun o => o.zone == .exile && g6.name o == "Shock")
  let plottedOk := plottedShock?.any (fun o => o.status.plottedTurn == some g0.turnNumber) &&
    (g6.player ⟨1⟩).life == (g0.player ⟨1⟩).life
  -- Advance to Player 0's next turn, skip to combat -> casting plotted Shock in combat must FAIL (10574)!
  let gNextMain := advanceToNextOwnMain g6 ⟨0⟩
  let gNextCombat := skipTo gNextMain .beginningOfCombat 40
  let combatBlocked :=
    match plottedShock? with
    | some ps => match (gNextCombat.addMana ⟨0⟩ .colorless 2).apply ⟨0⟩ (.cast ps.id) with | .error _ => true | .ok _ => false
    | none => false
  -- In Player 0's main phase with empty stack: without {2} tax it reverses, with {2} tax it resolves!
  let mainTaxOk :=
    match plottedShock? with
    | some ps =>
      let gNoTax := mustApply (mustApply gNextMain ⟨0⟩ (.cast ps.id)) ⟨0⟩ (.target (.player ⟨1⟩))
      let shortFails := match gNoTax.apply ⟨0⟩ .pay with | .ok gR => gR.stack.isEmpty | .error _ => true
      let gWithTax := gNextMain.addMana ⟨0⟩ .colorless 2
      let gRes := Idle.settle (mustApply (mustApply (mustApply gWithTax ⟨0⟩ (.cast ps.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
      shortFails && (gRes.player ⟨1⟩).life == (gNextMain.player ⟨1⟩).life - 2
    | none => false
  plottedOk && combatBlocked && mainTaxOk

/-! ### 2. Outlaw (CR 700.12a: 10584, 10709) — Shoot the Sheriff & Rakish Crew -/

#guard
  -- 10709: Shoot the Sheriff cannot target an outlaw (Mercenary/Rogue/Assassin/Pirate/Warlock), can target Bear!
  let g0 := addPermanent (addPermanent otjMain grizzlyBears ⟨1⟩ ⟨1⟩) hollowMarauder ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) shootTheSheriff ⟨0⟩) ⟨0⟩ 1
  let sts := handCardNamed g0 ⟨0⟩ "Shoot the Sheriff"
  let bear := namedPermanent g0 "Grizzly Bears"
  let rogue := namedPermanent g0 "Hollow Marauder"
  let gProp := mustApply g0 ⟨0⟩ (.cast sts.id)
  let outlawIllegal := match gProp.apply ⟨0⟩ (.target (.permanent rogue.id)) with | .error _ => true | .ok _ => false
  let gDone := Idle.settle (mustApply (mustApply gProp ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  outlawIllegal && !hasPermanentOtj gDone ⟨1⟩ "Grizzly Bears" && hasPermanentOtj gDone ⟨1⟩ "Hollow Marauder"

#guard
  -- 10584: Rakish Crew triggers when an outlaw you control dies (drains 1 life) and NOT when a non-outlaw dies.
  let g0 := addPermanent (addPermanent (addPermanent otjMain rakishCrew ⟨0⟩ ⟨0⟩) hollowMarauder ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (addToHand (addToHand (g0.addMana ⟨0⟩ .colorless 2) testDestroyCreatureOtj ⟨0⟩) testDestroyCreatureOtj ⟨0⟩) ⟨0⟩ 2
  let p0Life := (g0.player ⟨0⟩).life
  let p1Life := (g0.player ⟨1⟩).life
  let bear := namedPermanent g0 "Grizzly Bears"
  let rogue := namedPermanent g0 "Hollow Marauder"
  let d1 := handCardNamed g0 ⟨0⟩ "Doom OTJ Test"
  -- Kill Grizzly Bears -> no trigger
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast d1.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let noNonOutlaw := (g1.player ⟨0⟩).life == p0Life && (g1.player ⟨1⟩).life == p1Life
  -- Kill Hollow Marauder (Rogue = Outlaw) -> opponent loses 1, you gain 1!
  let d2 := handCardNamed g1 ⟨0⟩ "Doom OTJ Test"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast d2.id)) ⟨0⟩ (.target (.permanent rogue.id))) ⟨0⟩ .pay) 40
  noNonOutlaw && (g2.player ⟨0⟩).life == p0Life + 1 && (g2.player ⟨1⟩).life == p1Life - 1

/-! ### 3. Doc Aurlock & Fblthp — Hand-only Plot Discount vs Top-of-Library Plot -/

#guard
  -- Doc Aurlock reduces plotting Aloe Alchemist (Plot {1}{G}) from hand to {G}, AND does NOT reduce
  -- plotting a card from the top of the library via Fblthp, Lost on the Range!
  let g0 := addPermanent (addPermanent otjMain docAurlockGrizzledGenius ⟨0⟩ ⟨0⟩) fblthpLostOnTheRange ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand g0 aloeAlchemist ⟨0⟩) ⟨0⟩ 1
  let aloe := handCardNamed g0 ⟨0⟩ "Aloe Alchemist"
  -- Plot Aloe Alchemist from hand for just {G} (Doc Aurlock reduces {1}{G} by {2} -> {G});
  -- its exile `becomesPlotted` trigger fires, so pick a target and settle before plotting from top of library!
  let docPerm := namedPermanent g0 "Doc Aurlock, Grizzled Genius"
  let g1 := mustApply g0 ⟨0⟩ (.plot aloe.id)
  let g1 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent docPerm.id))) 40
  let handPlotOk := g1.objects.any (fun o => o.zone == .exile && g1.name o == "Aloe Alchemist" && o.status.plottedTurn.isSome) &&
    g1.power (g1.object! docPerm.id) == 5
  -- Put Grizzly Bears ({1}{G}) on top of Player 0's library: Fblthp grants Plot {1}{G} from top of library.
  -- Doc Aurlock only discounts plotting from HAND, so {G} alone must fail, while {1}{G} succeeds!
  let g2 := addToLibraryTop g1 grizzlyBears ⟨0⟩
  let topId := (g2.player ⟨0⟩).library.back!
  let g2OnlyG := withGreenMana g2 ⟨0⟩ 1
  let libNoDiscount := match g2OnlyG.apply ⟨0⟩ (.plot topId) with | .error _ => true | .ok _ => false
  let g2Full := g2OnlyG.addMana ⟨0⟩ .colorless 1
  let g3 := mustApply g2Full ⟨0⟩ (.plot topId)
  let libPlotOk := g3.objects.any (fun o => o.zone == .exile && g3.name o == "Grizzly Bears" && o.status.plottedTurn.isSome)
  handPlotOk && libNoDiscount && libPlotOk

#guard
  -- 10618 (Fblthp, Lost on the Range — dual plot costs):
  -- Longhorn Sharpshooter ({2}{R}, printed Plot {3}{R}) on top of Player 0's library with Fblthp on battlefield.
  -- Both plot costs ({3}{R} printed and {2}{R} granted by Fblthp) are offered and selectable!
  let g0 := addPermanent otjMain fblthpLostOnTheRange ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 longhornSharpshooter ⟨0⟩
  let topId := (g0.player ⟨0⟩).library.back!
  let topObj := g0.object! topId
  let c3r := ManaCost.ofGenericAndColor 3 .red
  let c2r := ManaCost.ofGenericAndColor 2 .red
  let bothCostsListed := g0.plotActionCosts ⟨0⟩ topObj == #[(c3r, 0), (c2r, 0)]
  -- 1) Pool {1}{R}: neither cost payable -> fails cleanly
  let gPool1R := withRedMana (g0.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1
  let unpayableFails := match gPool1R.apply ⟨0⟩ (.plot topId) with | .error _ => true | .ok _ => false
  -- 2) Pool {2}{R}: only Fblthp's mana-cost plot {2}{R} is payable -> default `Action.plot topId` succeeds!
  let gPool2R := withRedMana (g0.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1
  let gPlot2R := mustApply gPool2R ⟨0⟩ (.plot topId)
  let autoLibPlotOk := (gPlot2R.player ⟨0⟩).manaPool.isEmpty &&
    gPlot2R.objects.any (fun o => o.zone == .exile && gPlot2R.name o == "Longhorn Sharpshooter" && o.status.plottedTurn.isSome)
  -- 3) Pool {3}{R}: BOTH {3}{R} and {2}{R} are payable -> default `Action.plot topId` opens `.plotCost` choice!
  let gPool3R := withRedMana (g0.addMana ⟨0⟩ .colorless 3) ⟨0⟩ 1
  let gPrompt := mustApply gPool3R ⟨0⟩ (.plot topId)
  let promptOk := match gPrompt.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.plotCost cid opts)) =>
      cid == topId && opts == #[(c3r, 0), (c2r, 0)]
    | _ => false
  -- Choosing mode 0 pays printed plot cost {3}{R} (0 mana left)
  let gPickPrinted := mustApply gPrompt ⟨0⟩ (.chooseMode 0)
  let printedOk := (gPickPrinted.player ⟨0⟩).manaPool.isEmpty &&
    gPickPrinted.objects.any (fun o => o.zone == .exile && gPickPrinted.name o == "Longhorn Sharpshooter" && o.status.plottedTurn.isSome)
  -- Choosing mode 1 pays Fblthp's mana-cost plot {2}{R} (1 mana left in pool)
  let gPickFblthp := mustApply gPrompt ⟨0⟩ (.chooseMode 1)
  let fblthpOk := (gPickFblthp.player ⟨0⟩).manaPool.total == 1 &&
    gPickFblthp.objects.any (fun o => o.zone == .exile && gPickFblthp.name o == "Longhorn Sharpshooter" && o.status.plottedTurn.isSome)
  -- Declining cancels cleanly with Longhorn still on top of library and full {3}{R} intact
  let gDecline := mustApply gPrompt ⟨0⟩ .decline
  let declineOk := gDecline.pending == .none && (gDecline.player ⟨0⟩).manaPool.total == 4 &&
    (gDecline.player ⟨0⟩).library.back? == some topId
  -- Agent picks the cheaper Fblthp cost (mode 1)
  let agentCheapest := match Agent.choose gPrompt ⟨0⟩ with
    | some (.chooseMode 1) => true
    | _ => false
  bothCostsListed && unpayableFails && autoLibPlotOk && promptOk && printedOk && fblthpOk && declineOk && agentCheapest

/-! ### 4. Obeka, Splitter of Seconds — Additional Upkeep-Only Beginning Phases & LIFO Ordering (CR 500.8: 10500, 10580) -/

#guard
  -- 10500: Obeka (2/5) deals 2 combat damage -> 2 additional upkeep-only beginning phases after combat!
  -- Upkeep Shrine triggers twice (gain 2 life total), while hand size does NOT increase (draw step skipped!).
  let g0 := readyBfOtj (addPermanent (addPermanent otjMain obekaSplitterOfSeconds ⟨0⟩ ⟨0⟩) testUpkeepLifeOtj ⟨0⟩ ⟨0⟩)
  let obeka := namedPermanent g0 "Obeka, Splitter of Seconds"
  let life0 := (g0.player ⟨0⟩).life
  let hand0 := (g0.player ⟨0⟩).hand.size
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[obeka.id] (defender := some ⟨1⟩))
  let g2 := mustApply (skipToPending g1 .declareBlockers 20) ⟨1⟩ (.declareBlockers #[])
  -- Drive through combat damage, Obeka's trigger, both additional upkeep steps, into postcombatMain
  let rec drivePost (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | k + 1 =>
      if g.step == .postcombatMain && g.stack.isEmpty && g.pending == .none then g
      else drivePost (passBoth g) k
  let gEnd := drivePost g2 60
  (gEnd.player ⟨0⟩).life == life0 + 2 && (gEnd.player ⟨0⟩).hand.size == hand0

#guard
  -- 10580 (LIFO phase ordering): Obeka creates 2 upkeep-only beginning phases during combat damage step,
  -- then during end of combat Player 0 casts an instant adding an extra combat phase after this phase.
  -- The extra combat happens FIRST (before the 2 upkeep steps)!
  let g0 := readyBfOtj (addPermanent (addPermanent otjMain obekaSplitterOfSeconds ⟨0⟩ ⟨0⟩) testUpkeepLifeOtj ⟨0⟩ ⟨0⟩)
  let g0 := withRedMana (addToHand g0 testExtraCombatOtj ⟨0⟩) ⟨0⟩ 1
  let obeka := namedPermanent g0 "Obeka, Splitter of Seconds"
  let extraC := handCardNamed g0 ⟨0⟩ "Seize Combat OTJ Test"
  let life0 := (g0.player ⟨0⟩).life
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[obeka.id] (defender := some ⟨1⟩))
  let g2 := mustApply (skipToPending g1 .declareBlockers 20) ⟨1⟩ (.declareBlockers #[])
  -- Advance to endOfCombat (after Obeka's trigger resolved in combatDamage!)
  let gEoc := skipTo g2 .endOfCombat 30
  let gCast := Idle.settle (mustApply (mustApply gEoc ⟨0⟩ (.cast extraC.id)) ⟨0⟩ .pay) 20
  -- Next step after endOfCombat must be beginningOfCombat (extra combat FIRST!), NOT upkeep!
  let gNextPhase := passBoth gCast
  let extraCombatFirst := gNextPhase.step == .beginningOfCombat && (gNextPhase.player ⟨0⟩).life == life0
  -- Skipping attacks in extra combat then visits both Obeka upkeeps -> +2 life!
  let rec driveAll (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | k + 1 =>
      match g.pending with
      | .declareAttackers => driveAll (mustApply g g.activePlayer (.declareAttackers #[])) k
      | .none =>
        if g.step == .postcombatMain && g.stack.isEmpty then g
        else driveAll (passBoth g) k
      | _ => driveAll (Idle.settle g 10) k
  let gFinal := driveAll gNextPhase 60
  extraCombatFirst && (gFinal.player ⟨0⟩).life == life0 + 2

/-! ### 5. Eriette, the Beguiler — Aura Attach Control, MV Check & Unattach Reversion (CR 611.2b: 10586) -/

#guard
  -- Attaching a 3-MV Aura you control to opponent's 2-MV Bear triggers Eriette and steals Bear;
  -- destroying the Aura immediately reverts Bear's control to opponent!
  let g0 := addPermanent (addPermanent otjMain erietteTheBeguiler ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) testAuraThreeOtj ⟨0⟩) ⟨0⟩ 1
  let aura := handCardNamed g0 ⟨0⟩ "Binding Mark OTJ Test"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast aura.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let stolenOk := g1.controlledBy (g1.object! bear.id) ⟨0⟩
  -- Destroy the Aura -> Bear immediately returns to Player 1's control!
  let auraPerm := namedPermanent g1 "Binding Mark OTJ Test"
  let g1d := withWhiteMana (addToHand (g1.addMana ⟨0⟩ .colorless 1) testDestroyEnchantOtj ⟨0⟩) ⟨0⟩ 1
  let dis1 := handCardNamed g1d ⟨0⟩ "Disenchant OTJ Test"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1d ⟨0⟩ (.cast dis1.id)) ⟨0⟩ (.target (.permanent auraPerm.id))) ⟨0⟩ .pay) 40
  let revertedOk := g2.controlledBy (g2.object! bear.id) ⟨1⟩
  -- 10586: If the Aura is destroyed BEFORE Eriette's triggered ability resolves, control does NOT change!
  let g3 := withWhiteMana (addToHand (addToHand (g2.addMana ⟨0⟩ .colorless 3) testAuraThreeOtj ⟨0⟩) testDestroyEnchantOtj ⟨0⟩) ⟨0⟩ 2
  let aura2 := handCardNamed g3 ⟨0⟩ "Binding Mark OTJ Test"
  let g4 := passBoth (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast aura2.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  -- Eriette's trigger is now on the stack; destroy the Aura before resolving the trigger!
  let trigOnStack := !g4.stack.isEmpty
  let aura2Perm := namedPermanent g4 "Binding Mark OTJ Test"
  let dis2 := handCardNamed g4 ⟨0⟩ "Disenchant OTJ Test"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast dis2.id)) ⟨0⟩ (.target (.permanent aura2Perm.id))) ⟨0⟩ .pay) 40
  let noStealIfUnattached := trigOnStack && g5.controlledBy (g5.object! bear.id) ⟨1⟩
  -- MV check: attaching a 1-MV Aura to a 2-MV Bear must NOT trigger Eriette!
  let g6 := withWhiteMana (addToHand g5 testAuraOneOtj ⟨0⟩) ⟨0⟩ 1
  let tinyAura := handCardNamed g6 ⟨0⟩ "Tiny Mark OTJ Test"
  let g7 := Idle.settle (mustApply (mustApply (mustApply g6 ⟨0⟩ (.cast tinyAura.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let mvChecked := g7.controlledBy (g7.object! bear.id) ⟨1⟩
  stolenOk && revertedOk && noStealIfUnattached && mvChecked

/-! ### 6. Assimilation Aegis — Copy Exiled Creature While Attached & Revert on Move (10511, 10730, 10736) -/

#guard
  -- Cast Assimilation Aegis -> ETB exiles opponent's Craw Wurm (6/4); Equip to Bear -> Bear becomes 6/4 Craw Wurm!
  -- Re-equip to Gray Ogre -> Bear reverts to 2/2 Grizzly Bears, Gray Ogre becomes 6/4 Craw Wurm!
  let g0 := addPermanent (addPermanent (addPermanent otjMain grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) assimilationAegis ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let aegis := handCardNamed g0 ⟨0⟩ "Assimilation Aegis"
  let bear := namedPermanent g0 "Grizzly Bears"
  let ogre := namedPermanent g0 "Gray Ogre"
  let wurm := namedPermanent g0 "Craw Wurm"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast aegis.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent wurm.id))) 40
  let aegisPerm := namedPermanent g2 "Assimilation Aegis"
  -- Equip Assimilation Aegis ({2}) to Grizzly Bears
  let g3 := g2.addMana ⟨0⟩ .colorless 2
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.activate aegisPerm.id 0)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let bearCopied := g4.name (g4.object! bear.id) == "Craw Wurm" && g4.power (g4.object! bear.id) == 6 && g4.toughness (g4.object! bear.id) == 4
  -- Re-equip Assimilation Aegis ({2}) to Gray Ogre -> Bear reverts, Ogre becomes Craw Wurm!
  let g5 := g4.addMana ⟨0⟩ .colorless 2
  let g6 := Idle.settle (mustApply (mustApply (mustApply g5 ⟨0⟩ (.activate aegisPerm.id 0)) ⟨0⟩ (.target (.permanent ogre.id))) ⟨0⟩ .pay) 40
  let bearReverted := g6.name (g6.object! bear.id) == "Grizzly Bears" && g6.power (g6.object! bear.id) == 2
  let ogreCopied := g6.name (g6.object! ogre.id) == "Craw Wurm" && g6.power (g6.object! ogre.id) == 6
  bearCopied && bearReverted && ogreCopied

/-! ### 7. Vraska, the Silencer — Returned Creature Is Only a Treasure Artifact (CR 205.3d: 10711) -/

#guard
  -- 10711: Opponent's legendary creature (Obeka) dies -> pay {1} -> returns tapped under Player 0's control as
  -- ONLY a Treasure artifact (retains Legendary supertype & abilities, loses Creature type & subtypes, gains Treasure mana ability!).
  let g0 := addPermanent (addPermanent otjMain vraskaTheSilencer ⟨0⟩ ⟨0⟩) obekaSplitterOfSeconds ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) testDestroyCreatureOtj ⟨0⟩) ⟨0⟩ 1
  let obeka := namedPermanent g0 "Obeka, Splitter of Seconds"
  let doom := handCardNamed g0 ⟨0⟩ "Doom OTJ Test"
  let g1 := passBoth (passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast doom.id)) ⟨0⟩ (.target (.permanent obeka.id))) ⟨0⟩ .pay))
  -- Vraska's trigger resolves and prompts Player 0 to pay {1}
  let g2 := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply g1 ⟨0⟩ .accept
    | _ => g1
  let g3 := Idle.settle g2 40
  let ret? := (g3.permanentsOf ⟨0⟩).find? (fun o => g3.name o == "Obeka, Splitter of Seconds")
  match ret? with
  | none => false
  | some o =>
    o.status.tapped &&
    g3.isArtifact o && !g3.isCreature o &&
    g3.hasSubtype o .treasure && !g3.hasSubtype o .ogre && !g3.hasSubtype o .warlock &&
    g3.hasSupertype o .legendary &&
    (g3.activatedAbilitiesOf o).contains ActivatedAbility.manaTapSacrificeAnyColor

/-! ### 8. Step Between Worlds — Empty Hand & Graveyard Still Draws Seven (10498) -/

#guard
  -- 10498: Player 0 has EMPTY hand and EMPTY graveyard, chooses YES on Step Between Worlds -> still draws 7!
  -- Player 1 chooses NO -> keeps hand unchanged!
  let g0 := withBlueMana (addToHand (otjMain.addMana ⟨0⟩ .colorless 3) stepBetweenWorlds ⟨0⟩) ⟨0⟩ 2
  let g0 := addToHand g0 grizzlyBears ⟨1⟩
  let sbw := handCardNamed g0 ⟨0⟩ "Step Between Worlds"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sbw.id)) ⟨0⟩ .pay)
  -- Player 0 (empty hand + empty graveyard!) chooses YES (accept); Player 1 chooses NO (decline)
  let g2 := mustApply g1 ⟨0⟩ .accept
  let g3 := mustApply g2 ⟨1⟩ .decline
  -- Resolve random shuffle if library has >= 2 cards
  let g4 := Idle.settle g3 40
  (g4.player ⟨0⟩).hand.size == 7 && (g4.player ⟨1⟩).hand.size == 1 &&
    g4.objects.any (fun o => o.zone == .exile && g4.name o == "Step Between Worlds")

/-! ### 9. Hollow Marauder — Cost Reduction, MV Invariance & APNAP Discard-Draw (10551, 10732) -/

#guard
  -- 10551 + 10732: With 2 creature cards in graveyard, Hollow Marauder costs {4}{B} (MV still 7).
  -- Target opponent with empty hand -> controller draws 1; target opponent discarding MV 6 -> controller draws 0;
  -- target opponent discarding MV 2 -> controller draws 1!
  let g0 := addToGraveyard (addToGraveyard otjMain grizzlyBears ⟨0⟩) grayOgre ⟨0⟩
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 4) hollowMarauder ⟨0⟩) ⟨0⟩ 1
  let hm := handCardNamed g0 ⟨0⟩ "Hollow Marauder"
  let mvOk := g0.objectManaValue hm == 7
  -- Case A: Opponent has empty hand -> draw 1 card!
  let handBeforeA := (g0.player ⟨0⟩).hand.size - 1
  let gA1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast hm.id)) ⟨0⟩ .pay)
  let gA2 := Idle.settle (mustApply gA1 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let emptyHandDraws := (gA2.player ⟨0⟩).hand.size == handBeforeA + 1
  -- Case B: Opponent has MV 6 creature in hand -> discards it -> MV >= 4 so controller draws 0!
  let gB0 := addToHand g0 testBigSpellOtj ⟨1⟩
  let bigId := (handCardNamed gB0 ⟨1⟩ "Colossus OTJ Test").id
  let gB1 := passBoth (mustApply (mustApply gB0 ⟨0⟩ (.cast hm.id)) ⟨0⟩ .pay)
  let gB2 := passBoth (mustApply gB1 ⟨0⟩ (.target (.player ⟨1⟩)))
  let gB3 := Idle.settle (mustApply gB2 ⟨1⟩ (.choosePermanents #[bigId])) 40
  let mv6NoDraw := (gB3.player ⟨0⟩).hand.size == handBeforeA && (gB3.player ⟨1⟩).hand.isEmpty
  -- Case C: Opponent has MV 2 creature in hand -> discards it -> MV < 4 so controller draws 1!
  let gC0 := addToHand g0 testSmallSpellOtj ⟨1⟩
  let smallId := (handCardNamed gC0 ⟨1⟩ "Squire OTJ Test").id
  let gC1 := passBoth (mustApply (mustApply gC0 ⟨0⟩ (.cast hm.id)) ⟨0⟩ .pay)
  let gC2 := passBoth (mustApply gC1 ⟨0⟩ (.target (.player ⟨1⟩)))
  let gC3 := Idle.settle (mustApply gC2 ⟨1⟩ (.choosePermanents #[smallId])) 40
  let mv2Draws := (gC3.player ⟨0⟩).hand.size == handBeforeA + 1 && (gC3.player ⟨1⟩).hand.isEmpty
  mvOk && emptyHandDraws && mv6NoDraw && mv2Draws

/-! ### 10. Lilah, Undefeated Slickshot — Multicolored Instant Exiled & Plotted on Resolve (10713) -/

#guard
  let g0 := addPermanent otjMain lilahUndefeatedSlickshot ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (withRedMana (addToHand g0 testMulticolorInstantOtj ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let sp := handCardNamed g0 ⟨0⟩ "Izzet Spark OTJ Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay) 40
  g1.objects.any (fun o => o.zone == .exile && g1.name o == "Izzet Spark OTJ Test" && o.status.plottedTurn == some g0.turnNumber) &&
    (g1.player ⟨0⟩).hand.size == 1

/-! ### 11. Satoru, the Infiltrator — Nontoken 0-Mana Creature Draws 1, Paid Creature Draws 0 -/

#guard
  let g0 := addPermanent otjMain satoruTheInfiltrator ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (withGreenMana (g0.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1) testZeroCreatureOtj ⟨0⟩) grizzlyBears ⟨0⟩
  let zc := handCardNamed g0 ⟨0⟩ "Zero Ornithopter OTJ Test"
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  -- Cast 0-mana creature (no mana spent, completes immediately on cast!) -> Satoru triggers and draws 1 card!
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.cast zc.id)) 40
  let zeroDraws := (g1.player ⟨0⟩).hand.size == 2
  -- Cast Grizzly Bears with {1}{G} mana spent -> Satoru does NOT trigger!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 40
  let paidNoDraw := (g2.player ⟨0⟩).hand.size == 1
  zeroDraws && paidNoDraw

/-! ### 12. Taii Wakeen, Perfect Shot — Exact Toughness Noncombat Damage Draws a Card -/

#guard
  -- Grizzly Bears has toughness 2: Shock (2 noncombat dmg == 2) draws a card; Lightning Bolt (3 != 2) does not!
  let g0 := addPermanent (addPermanent otjMain taiiWakeenPerfectShot ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1
  let shk := handCardNamed g0 ⟨0⟩ "Shock"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shk.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let exactDraws := (g1.player ⟨0⟩).hand.size == 1
  -- Now put Craw Wurm (6/4, toughness 4) and hit with Lightning Bolt (3 noncombat dmg != 4) -> no draw!
  let g2 := withRedMana (addToHand (addPermanent g1 crawWurm ⟨1⟩ ⟨1⟩) lightningBolt ⟨0⟩) ⟨0⟩ 1
  let bolt := handCardNamed g2 ⟨0⟩ "Lightning Bolt"
  let wurm := namedPermanent g2 "Craw Wurm"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent wurm.id))) ⟨0⟩ .pay) 40
  exactDraws && (g3.player ⟨0⟩).hand.size == 1

/-! ### 13. Steer Clear — Cast-Time Mount Snapshot (10627) -/

#guard
  -- 10627: Steer Clear checks whether you controlled a Mount AS YOU CAST IT, even if the Mount leaves before resolution!
  let g0 := addPermanent (addPermanent otjMain testMountOtj ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand g0 steerClear ⟨0⟩) ⟨0⟩ 1
  -- Skip to Player 1's turn so Player 1's Craw Wurm attacks!
  let gP1Atk :=
    let rec go (cur : Game) (n : Nat) : Game :=
      match n with
      | 0 => cur
      | k + 1 =>
        if cur.activePlayer == ⟨1⟩ && cur.pending == .declareAttackers then cur
        else
          let nxt := match cur.pending with
            | .declareAttackers => mustApply cur cur.activePlayer (.declareAttackers #[])
            | .none => (cur.apply cur.priority .pass).toOption.getD cur
            | _ => Idle.settle cur 10
          go nxt k
    go (readyBfOtj g0) 80
  let wurm1 := namedPermanent gP1Atk "Craw Wurm"
  let mount1 := namedPermanent gP1Atk "Pony OTJ Test"
  let gBlk := mustApply gP1Atk ⟨1⟩ (.declareAttackers #[wurm1.id] (defender := some ⟨0⟩))
  let gPrio := mustApply (skipToPending gBlk .declareBlockers 10) ⟨0⟩ (.declareBlockers #[])
  let gPrio := mustApply gPrio ⟨1⟩ .pass
  let gCast := withBlackMana (withWhiteMana (addToHand (gPrio.addMana ⟨0⟩ .colorless 1) testDestroyCreatureOtj ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let sc1 := handCardNamed gCast ⟨0⟩ "Steer Clear"
  let doom1 := handCardNamed gCast ⟨0⟩ "Doom OTJ Test"
  let gOnStack := mustApply (mustApply (mustApply gCast ⟨0⟩ (.cast sc1.id)) ⟨0⟩ (.target (.permanent wurm1.id))) ⟨0⟩ .pay
  -- Destroy the Mount BEFORE Steer Clear resolves -> Steer Clear STILL deals 4 damage (kills 6/4 Craw Wurm)!
  let gNoMount := mustApply (mustApply (mustApply gOnStack ⟨0⟩ (.cast doom1.id)) ⟨0⟩ (.target (.permanent mount1.id))) ⟨0⟩ .pay
  let gDone := Idle.settle gNoMount 40
  !hasPermanentOtj gDone ⟨1⟩ "Craw Wurm"

/-! ### 14. Ertha Jo, Frontier Mentor — Copies Targeted Activated Ability (10696, 10698) -/

#guard
  let g0 := readyBfOtj (addPermanent (addPermanent otjMain erthaJoFrontierMentor ⟨0⟩ ⟨0⟩) testPingActOtj ⟨0⟩ ⟨0⟩)
  let pinger := namedPermanent g0 "Prodigal Ping OTJ Test"
  let life0 := (g0.player ⟨1⟩).life
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate pinger.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))
  let g2 := Idle.settle g1 40
  -- Original ping (1) + Ertha Jo's copy (1) = 2 damage!
  (g2.player ⟨1⟩).life == life0 - 2

/-! ### 15. Jace Reawakened — Turn 1–3 Cast Restriction & Plot-from-Hand +1 -/

#guard
  -- Player 0 is on their 1st turn -> cannot cast Jace Reawakened!
  let g0 := withBlueMana (addToHand otjMain jaceReawakened ⟨0⟩) ⟨0⟩ 2
  let jace := handCardNamed g0 ⟨0⟩ "Jace Reawakened"
  let blockedTurn1 := match g0.apply ⟨0⟩ (.cast jace.id) with | .error _ => true | .ok _ => false
  -- Advance to Player 0's 4th turn -> CAN cast Jace Reawakened!
  let gT2 := advanceToNextOwnMain g0 ⟨0⟩
  let gT3 := advanceToNextOwnMain gT2 ⟨0⟩
  let gT4 := advanceToNextOwnMain gT3 ⟨0⟩
  let gT4Mana := withBlueMana gT4 ⟨0⟩ 2
  let jace4 := handCardNamed gT4Mana ⟨0⟩ "Jace Reawakened"
  let gDone := Idle.settle (mustApply (mustApply gT4Mana ⟨0⟩ (.cast jace4.id)) ⟨0⟩ .pay) 40
  blockedTurn1 && hasPermanentOtj gDone ⟨0⟩ "Jace Reawakened"

/-! ### 16. Terror of the Peaks — Additional 3 Life Cost When Targeted -/

#guard
  let g0 := addPermanent otjMain terrorOfThePeaks ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1
  let totp := namedPermanent g0 "Terror of the Peaks"
  let shk := handCardNamed g0 ⟨0⟩ "Shock"
  let life0 := (g0.player ⟨0⟩).life
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shk.id)) ⟨0⟩ (.target (.permanent totp.id))) ⟨0⟩ .pay) 40
  (g1.player ⟨0⟩).life == life0 - 3

/-! ### 17. Geralf, the Fleshwright & Outlaw Stitcher — Zombie Count & Non-First Spell Count (10578) -/

#guard
  -- Outlaw Stitcher: cast 1st spell (Shock), then cast Outlaw Stitcher (2nd spell this turn) ->
  -- creates a 2/2 Zombie Rogue token with 2 * (2 - 1) = 2 +1/+1 counters (total 4/4)!
  let g0 := withRedMana (withBlueMana (addToHand (addToHand (otjMain.addMana ⟨0⟩ .colorless 3) shock ⟨0⟩) outlawStitcher ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let shk := handCardNamed g0 ⟨0⟩ "Shock"
  let st := handCardNamed g0 ⟨0⟩ "Outlaw Stitcher"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shk.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast st.id)) ⟨0⟩ .pay) 40
  let tok? := (g2.permanentsOf ⟨0⟩).find? (fun o => o.printed.isToken && g2.hasSubtype o .zombie)
  tok?.any (fun t => t.status.counterCount .plusOnePlusOne == 2 && g2.power t == 4 && g2.toughness t == 4)

end Mtg.Engine.OtjRulingTests.Part2
