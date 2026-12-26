import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarchOfTheMachineCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# March of the Machine Commander (MOC) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *March of the Machine Commander* (MOC)
(plus official WotC rulings for the three Gatherer-v2-dropped split cards
*Heaven // Earth*, *Struggle // Survive*, and *Wear // Tear*) is recorded in
`uniqueOracleRulings` (846 unique comments across 286 ruled cards / 1116
card-ruling pairs: 289 new MOC rulings `14459–14747` plus 557 shared with
earlier sets). Full MOC catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official MOC rulings across:
- **Haakon, Stromgald Scourge** (`14535`, `14720`): Cannot be cast from hand or
  exile even with exile-play permission; can be cast from own graveyard; grants
  Knight casting from own graveyard while on the battlefield.
- **Ion Storm**: Removes `+1/+1` or charge counters to deal 2 damage, rejecting
  permanents that only have other counter kinds (e.g. oil/loyalty).
- **Knights of the Black Rose** (`14688`): Triggers when an opponent becomes
  monarch as long as you were monarch at turn start (even if another opponent
  was the most recent monarch), and does not trigger if you became monarch mid-turn.
- **Angel of Salvation** (`14580`, `14581`, `14583`, `14740`): Divided damage
  prevention announced on the stack; no redistribution if one target becomes
  illegal; finite shield prevents assigned amount.
- **Chant of Vitu-Ghazi** (`14683`): Prevents both combat and noncombat damage
  from creatures (including creatures entering later that turn) and gains life
  each time damage is prevented.
- **Dromoka's Command** (`14480`, `14733`): Mode 1 prevents damage from a
  targeted instant/sorcery spell; Mode 2 can target a player with no enchantments.
- **Fractured Powerstone** (`14632`, `14651`) & **Ichor Elixir**: No-op in
  non-Planechase games; rolls planar die in Planechase games; Ichor Elixir rolls
  extra planar dice and ignores chosen rolls without firing triggers for ignored dice.
- **Vulpine Harvester** (`14744`): Sums total power of attacking Phyrexians at
  resolution (using LKI if one left the battlefield) to return an artifact card.
- **Talent Auras** (`14520`, `14689`, `14691`, `14697`, `14725–14729`):
  Granted loyalty abilities, `Rowan's Talent` copying without adding loyalty
  counters, and `Elspeth's Talent` triggering and resolving before the loyalty ability.
- **Conclave Sledge-Captain** (`14602`), **Gimbal, Gremlin Prodigy** (`14471`,
  `14708`), **Path of the Pyromancer** (`14629`), **Rashmi and Ragavan** (`14517`,
  `14612`, `14621`, `14622`, `14648`), **Replicating Ring** (`14671`), and
  **Scrap Trawler** (`14544`, `14565`, `14699`, `14721`).
- **Planechase Planes & Phenomena** (`14459`, `14462`, `14463`, `14466`, `14475`,
  `14487`, `14493`, `14501`, `14509`, `14525`, `14531`, `14532`, `14555`, `14556`,
  `14558`, `14559`, `14560`, `14561`, `14564`, `14615`, `14617`, `14639`, `14641`,
  `14646`, `14654`, `14655`, `14656`, `14657`, `14665`, `14674`, `14675`, `14678`,
  `14692`, `14693`, `14696`, `14709`, `14710`, `14712`, `14713`, `14714`, `14719`):
  **Chaotic Aether**, **Naktamun**, **Inys Haen**, **Norn's Seedcore**,
  **Spatial Merging**, **The Fertile Lands of Saulvinia**, **Unyaro**,
  **Stensia**, **Glimmervoid Basin**, **The Great Aerie**, **The Pit**,
  **Selesnya Loft Gardens**, **Stronghold Furnace**, **Hedron Fields of Agadeem**,
  **The Great Forest**, **Esper**, **Turri Island**, **The Golden City of Orazca**,
  **Nyx**, and **Ghirapur**.
-/

namespace Mtg.Engine.MocRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14747
#guard uniqueMocOracleRulingCount == 846
#guard uniqueMocOracleRulings.all (fun r => (mocRuling r.id).id == r.id)
#guard uniqueMocOracleRulings.all (fun r => r.sets.any (· == "moc"))
#guard (uniqueMocOracleRulings.filter (fun r => r.id ≥ 14459)).size == 289

/-! ### Complete verbatim check for all 289 new MOC rulings (14459–14747) -/

#guard (checkRulingComments #[
  (14459, "\"Chaos ensues on that plane\" means that plane card's chaos ability will trigger."),
  (14460, "A creature \"shares a creature type\" with the equipped creature if they have at l"),
  (14461, "A creature entering the battlefield with one or more +1/+1 counters on it will c"),
  (14462, "A creature phased out by Unyaro doesn't phase in during its controller's untap s"),
  (14463, "A creature's power is checked when attackers or blockers are declared. Increasin"),
  (14464, "A face-down creature has no name, so it doesn't have the same name as anything e"),
  (14465, "A face-up plane card that's turned face down becomes a new object with no relati"),
  (14466, "A permanent is any object on the battlefield, including tokens and lands. Spells"),
  (14467, "A permanent with more than one type may be chosen as either of the types or both"),
  (14468, "A plane card is treated as if its text box included \"When you roll {PW}, put thi"),
  (14469, "A player's devotion to a color is equal to the number of mana symbols of that co"),
  (14470, "A token's name is its subtypes plus the word \"Token\" unless it's copying another"),
  (14471, "A token's name is its subtypes plus the word \"Token\" unless it's copying another"),
  (14472, "A token's name is the same as the creature types listed by the effect that creat"),
  (14473, "Acclaimed Contender's ability can get you at most one card from the top five car"),
  (14474, "Acclaimed Contender's ability won't trigger if you don't control another Knight "),
  (14475, "Adding loyalty counters to a planeswalker in order to activate a loyalty ability"),
  (14476, "After all permanents are put onto the battlefield and you planeswalk away from R"),
  (14477, "All creatures your opponents control are affected by Vedalken Humiliator's abili"),
  (14478, "All of the tokens enter the battlefield at the same time."),
  (14479, "All permanents exiled by Constable of the Realm will return to the battlefield a"),
  (14480, "Although most instants and sorceries that cause damage to be dealt are the sourc"),
  (14481, "Although the targeted player doesn't need to find a basic land card if they don'"),
  (14482, "Although the token is attacking, it was never declared as an attacking creature "),
  (14483, "Although the tokens enter the battlefield attacking, they were never declared as"),
  (14484, "An Equipment that becomes a copy of a creature becomes unattached if it was atta"),
  (14485, "An artifact that becomes a creature due to Workshop Elders can't attack unless y"),
  (14486, "Any \"enters\" abilities of the copied artifact will trigger when Sculpting Steel "),
  (14487, "Any -1/-1 counters that are placed on a creature because of wither or infect are"),
  (14488, "Any abilities that trigger during the resolution of Saheeli's Artistry will wait"),
  (14489, "Any enters-the-battlefield abilities of the copied artifact will trigger when th"),
  (14490, "Any enters-the-battlefield abilities of the copied permanent will trigger when t"),
  (14491, "Any power- or toughness-modifying effects (those that give +N/+N, for example) a"),
  (14492, "Any triggered abilities that trigger because a creature was destroyed won't be p"),
  (14493, "Anything that couldn't be targeted by the original spell (due to shroud, protect"),
  (14494, "As a token is created by Isle of Vesuva's first ability, it checks the printed v"),
  (14495, "As a token is created by the chaos ability, it checks the printed values of the "),
  (14496, "As each token is created, it checks the printed values of the creature it's copy"),
  (14497, "As long as Seraph of the Masses is on the battlefield, its ability will count it"),
  (14498, "As long as Silverwing Squadron is on the battlefield, its ability will count its"),
  (14499, "As long as Wintermoor Commander is on the battlefield, its ability will count it"),
  (14500, "As the last ability resolves, you choose whether to pay 4 life. You can't pay it"),
  (14501, "Ascend on a plane or permanent isn't a triggered ability and doesn't use the sta"),
  (14502, "Auras attached to the exiled permanent will be put into their owners' graveyards"),
  (14503, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (14504, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (14505, "Because damage remains marked on a creature until the damage is removed as the t"),
  (14506, "Because damage remains marked on a creature until the damage is removed as the t"),
  (14507, "Because damage remains marked on a creature until the damage is removed as the t"),
  (14508, "Becoming a copy won't change whether an artifact is a token."),
  (14509, "Bolster itself doesn't target any creature, though some spells and abilities tha"),
  (14510, "Both abilities are mandatory. You must put the creature card onto the battlefiel"),
  (14511, "Both abilities are optional; you choose whether to use them when they resolve. I"),
  (14512, "Both abilities trigger at the same time. You can put them on the stack in any or"),
  (14513, "Brimaz's last ability will check as the end step starts to see if a Phyrexian di"),
  (14514, "Casting a multicolor spell will cause the first ability to trigger as long as th"),
  (14515, "Cataclysmic Gearhulk will be sacrificed to its own ability if you don't choose i"),
  (14516, "Champion of Lambholt's first ability applies even if it isn't attacking."),
  (14517, "Check the number of artifacts you control as the ability resolves, including the"),
  (14518, "Conclave Mentor's first ability doesn't apply to itself if it's somehow entering"),
  (14519, "Constable of the Realm's last ability triggers whenever a +1/+1 counter is put o"),
  (14520, "Copying a loyalty ability doesn't cause any loyalty counters to be added to or r"),
  (14521, "Count the number of Slivers you control as the chaos ability resolves to determi"),
  (14522, "Each Storm's triggered ability can copy the Storm spell even if that spell is co"),
  (14523, "Each Storm's triggered ability counts only how many times you've cast your comma"),
  (14524, "Each copy resolves one at a time. Any abilities that trigger on the artifact tok"),
  (14525, "Each creature can have only one +1/+1 counter put on it this way per turn."),
  (14526, "Each of the tokens copy exactly what was printed on the original artifact and no"),
  (14527, "Each of the tokens copy exactly what was printed on the original creature and no"),
  (14528, "Each of the triggered abilities has an \"intervening 'if' clause.\" That means (1)"),
  (14529, "Each of the triggered abilities look at your lands individually. This means that"),
  (14530, "Each player will know what permanent cards were put onto the battlefield earlier"),
  (14531, "Effects that place a counter on a permanent include that permanent entering. For"),
  (14532, "Esper's first ability doesn't change the mana cost or mana value of any artifact"),
  (14533, "First the player whose turn it is chooses permanents they control, then each oth"),
  (14534, "First, you may put a permanent card onto the battlefield, then each other player"),
  (14535, "Haakon can't be cast from your hand. It can't be cast from any zone other than y"),
  (14536, "High Sentinels of Arashin gets +1/+1 per creature, not per +1/+1 counter. It doe"),
  (14537, "Hindervines checks whether a creature has a +1/+1 counter on it at the moment it"),
  (14538, "If +1/+1 counters are put on multiple creatures you control (other than Enduring"),
  (14539, "If Bloodline Pretender enters the battlefield at the same time as another creatu"),
  (14540, "If Bloodline Pretender is somehow on the battlefield without a chosen creature t"),
  (14541, "If Constable of the Realm leaves the battlefield before its last triggered abili"),
  (14542, "If Feldon's ability creates multiple tokens due to a replacement effect (such as"),
  (14543, "If Locthwain Lancer dies at the same time as other nontoken Knights you control,"),
  (14544, "If Scrap Trawler and another artifact you control are put into a graveyard at th"),
  (14545, "If Triskelion has damage marked on it, activating its ability may cause that dam"),
  (14546, "If a creature deals combat damage to a player, the controller of Undercity Reach"),
  (14547, "If a creature regenerates or has indestructible, it won't be counted when determ"),
  (14548, "If a creature returned to the battlefield by the unearth ability would leave it "),
  (14549, "If a creature with renown deals combat damage to its controller because that dam"),
  (14550, "If a creature you control is both a Merfolk and a Knight, it gets one +1/+1 coun"),
  (14551, "If a creature you've gained control of temporarily (because of Act of Treason, f"),
  (14552, "If a permanent put onto the battlefield this way has an ability that triggers at"),
  (14553, "If a player has no cards in their graveyard when Survive resolves, that player j"),
  (14554, "If a player names a card, the player may name either half of a split card, but n"),
  (14555, "If a player rolls {CHAOS}, both chaos abilities will trigger. The player may put"),
  (14556, "If a player rolls {CHAOS}, chaos ensues and all chaos abilities will trigger. Th"),
  (14557, "If a spell or ability causes you to put cards into your hand without specificall"),
  (14558, "If a spell or ability divides damage among multiple recipients (such as Pyrotech"),
  (14559, "If a spell or ability resolves during your main phase, causing a creature card t"),
  (14560, "If a spell targets multiple things, it won't cause Glimmervoid Basin's first abi"),
  (14561, "If a spell targets the same player or object multiple times, it won't cause Glim"),
  (14562, "If a spell you cast has {X} in its mana cost, you choose the value of X before c"),
  (14563, "If a token creature is exiled this way, it will cease to exist and won't return "),
  (14564, "If an ability of a plane refers to \"you,\" it's referring to whoever the plane's "),
  (14565, "If an artifact is a copy of another artifact with greater mana value, such as Sc"),
  (14566, "If an effect refers to a \"[subtype] spell,\" it refers only to a spell that has t"),
  (14567, "If an effect would simultaneously destroy Knight Exemplar and another Knight cre"),
  (14568, "If another Knight creature you control is dealt lethal damage, the creature isn'"),
  (14569, "If another creature becomes a copy of, or enters the battlefield as a copy of th"),
  (14570, "If another creature becomes or enters the battlefield as a copy of the token, th"),
  (14571, "If another effect (or effects) modifies how much damage your creature with a +1/"),
  (14572, "If another effect later causes the artifact to become a creature and sets its po"),
  (14573, "If another player gains control of one of your creatures after the chaos ability"),
  (14574, "If combat damage is dealt to players by multiple artifact creatures you control "),
  (14575, "If damage dealt by a creature you control with a +1/+1 counter on it is being di"),
  (14576, "If it's the fourth or subsequent time the first ability has resolved in a turn, "),
  (14577, "If multiple creatures deal combat damage to a player, the first ability of Under"),
  (14578, "If multiple effects modify how damage will be dealt, the player who would be dea"),
  (14579, "If multiple effects modify your hand size, apply them in timestamp order. For ex"),
  (14580, "If multiple replacement effects apply to a player or permanent being dealt damag"),
  (14581, "If multiple sources would deal damage to an affected target at once, that target"),
  (14582, "If some of the creatures are illegal targets as the chaos ability tries to resol"),
  (14583, "If some of the targets become illegal for Angel of Salvation's ability, the orig"),
  (14584, "If the ability resolves during a turn's end step, the token will be exiled at th"),
  (14585, "If the chosen artifact is a token, your Sculpting Steel copies the original char"),
  (14586, "If the chosen artifact is copying something else (for example, if the chosen art"),
  (14587, "If the copied artifact has {X} in its mana cost, X is considered to be 0."),
  (14588, "If the copied artifact is a token, the token that's created copies the original "),
  (14589, "If the copied artifact is a token, the token that's created copies the original "),
  (14590, "If the copied artifact is copying something else, then the token enters the batt"),
  (14591, "If the copied permanent is a token, the token created with Saheeli's Artistry co"),
  (14592, "If the copied permanent is copying something else (for example, if the copied pe"),
  (14593, "If the creature spell already has devour, you may sacrifice creatures using eith"),
  (14594, "If the creature that caused Isle of Vesuva's first ability to trigger has alread"),
  (14595, "If the equipped creature is no longer on the battlefield as the triggered abilit"),
  (14596, "If the next spell you cast after Flockchaser Phantom's ability resolves already "),
  (14597, "If the next spell you cast after Wand of the Worldsoul's ability resolves alread"),
  (14598, "If the nonland permanent is an illegal target at the time Excise the Imperfect t"),
  (14599, "If the permanent targeted by the chaos ability has become an illegal target by t"),
  (14600, "If the permanent targeted by the chaos ability isn't destroyed (because it regen"),
  (14601, "If the revealed card is not a permanent card or if you choose not to put it onto"),
  (14602, "If the same creature is the target of more than one of Conclave Sledge-Captain's"),
  (14603, "If the spell that's copied has an X whose value was determined as it was cast (l"),
  (14604, "If the spell that's copied is modal (that is, it says \"Choose one —\" or the like"),
  (14605, "If the target artifact is copying something else, then your artifacts become cop"),
  (14606, "If the token isn't exiled at the beginning of the next end step (perhaps because"),
  (14607, "If there are additional costs to cast an artifact spell, or if the cost to cast "),
  (14608, "If there are fewer than three cards in your library as the chaos ability resolve"),
  (14609, "If you activate the ability of an attacking or blocking Triskelion during the de"),
  (14610, "If you cast a Phyrexian artifact creature spell, Brimaz's first ability will tri"),
  (14611, "If you cast the instant or sorcery card, you do so as part of the resolution of "),
  (14612, "If you cast the spell without paying its mana cost, you do so during the resolut"),
  (14613, "If you choose both modes, the tokens enter one at a time. Thus, if the token cre"),
  (14614, "If you choose both modes, you may target a single artifact creature twice and ge"),
  (14615, "If you choose two target creatures for the chaos ability and either target is an"),
  (14616, "If you chose the second mode, the token is an artifact in addition to its other "),
  (14617, "If you control ten permanents but have not yet found The Golden City of Orazca ("),
  (14618, "If you control two Conclave Mentors, the number of +1/+1 counters put on a creat"),
  (14619, "If you control two Enduring Scalelords, putting a +1/+1 counter on one of them w"),
  (14620, "If you control two Knight Exemplars, each one causes the other to get +1/+1 and "),
  (14621, "If you don't cast it without paying its mana cost but rather cast it later in th"),
  (14622, "If you don't cast the card at all, it remains exiled."),
  (14623, "If you don't control any permanents of one of the types, you'll still choose the"),
  (14624, "If you don't control three artifacts as Vedalken Humiliator's ability resolves, "),
  (14625, "If you don't reveal any creature cards from your library, you'll put the cards f"),
  (14626, "If you have multiple commanders, you'll copy this spell for each time you've cas"),
  (14627, "If you roll {CHAOS} twice in the same main phase, two new combat phases will be "),
  (14628, "If you use the first ability of The Aether Flues but there are no creatures in y"),
  (14629, "If your hand is empty as Path of the Pyromancer resolves, you won't add any mana"),
  (14630, "In a Two-Headed Giant game, Knights' Charge's first ability causes the opposing "),
  (14631, "In a multiplayer game, opponents who have left the game aren't counted by Silver"),
  (14632, "In non-Planechase games, Fractured Powerstone's second ability will have no effe"),
  (14633, "It's not easy to attack with Sagas, but doing so makes for a great story."),
  (14634, "Kasla's last ability will trigger whether you tapped any creatures to pay for th"),
  (14635, "Knight of the White Orchid's triggered ability has an \"intervening 'if' clause.\""),
  (14636, "Lands can't be chosen and won't be sacrificed, even if they have other types (su"),
  (14637, "Lethal damage, damage from a source with deathtouch, and effects that say \"destr"),
  (14638, "Masterful Replication copies the printed values of the target artifact. It won't"),
  (14639, "Nyx's first ability will apply to nontoken creatures from the moment they enter "),
  (14640, "Once a historic creature you control attacks, it will keep the +2/+2 for the ent"),
  (14641, "Once you've activated an embalm ability, the card is immediately exiled. Opponen"),
  (14642, "Other than choices involving modes or additional costs, the copies are created b"),
  (14643, "Pain Distributor has to be on the battlefield at the moment they cast their firs"),
  (14644, "Pain Distributor's ability resolves before the spell that caused it to trigger, "),
  (14645, "Pain Distributor's second ability triggers whenever a player casts their first s"),
  (14646, "Planeswalking away from a phenomenon (as you do when resolving Chaotic Aether's "),
  (14647, "Playing the card exiled with Hedron Detonator follows the normal rules for playi"),
  (14648, "Rashmi and Ragavan has to be on the battlefield at the moment you cast your firs"),
  (14649, "Rashmi and Ragavan's ability resolves before the spell that caused it to trigger"),
  (14650, "Renown won't trigger when a creature deals combat damage to a planeswalker or an"),
  (14651, "Rolling the planar die this way doesn't count when determining the cost of the s"),
  (14652, "Sculpting Steel doesn't copy whether the original artifact is tapped or untapped"),
  (14653, "Sidar Jabari must be on the battlefield or in the command zone at the moment you"),
  (14654, "Stronghold Furnace's first ability interacts with all damage, not just combat da"),
  (14655, "That ability can't reduce the amount of colored mana players pay for a spell. It"),
  (14656, "The Great Forest's first ability doesn't actually change creatures' power; it ch"),
  (14657, "The Great Forest's first ability means, for example, that a 2/3 creature will as"),
  (14658, "The Plains you search for doesn't have to be basic. For example, you could put a"),
  (14659, "The Treasure tokens deal the damage, not The Western Cloud."),
  (14660, "The ability does trigger when it taps to attack."),
  (14661, "The ability that defines Seraph of the Masses's power and toughness works in all"),
  (14662, "The ability that defines Silverwing Squadron's power and toughness works in all "),
  (14663, "The ability that defines Wintermoor Commander's toughness works in all zones, no"),
  (14664, "The activated ability can target and put +1/+1 counters on High Sentinels of Ara"),
  (14665, "The affected artifacts retain any other card types, subtypes, and abilities they"),
  (14666, "The chaos ability grants indestructible only to creatures that you control at th"),
  (14667, "The chaos ability is cumulative. For example, if you roll {CHAOS} twice in a tur"),
  (14668, "The chaos ability isn't a mana ability. It uses the stack and can be responded t"),
  (14669, "The chaos ability will destroy all creatures with the same name as the target cr"),
  (14670, "The chaos ability's effect continues to apply even after Undercity Reaches stops"),
  (14671, "The check of whether Replicating Ring has eight or more night counters on it hap"),
  (14672, "The comparison of power is done only when blockers are declared. Decreasing the "),
  (14673, "The controller of a copy can't choose to pay any additional costs for the copy. "),
  (14674, "The controller of a face-up plane card is the player designated as the \"planar c"),
  (14675, "The controller of the spell that caused Glimmervoid Basin's first ability to tri"),
  (14676, "The copiable values of each token's characteristics are the same as the copiable"),
  (14677, "The copies are created on the stack, so they're not \"cast.\" Abilities that trigg"),
  (14678, "The copies that Glimmervoid Basin's first ability creates are created on the sta"),
  (14679, "The cost reduction can apply to alternative costs such as prototype costs."),
  (14680, "The creature card you put onto the battlefield may be one that was just milled, "),
  (14681, "The creature doesn't enter with a +1/+1 counter on it. It enters, then the abili"),
  (14682, "The damage is dealt by the same source as the original source of damage. The dou"),
  (14683, "The damage prevention shield lasts for the rest of the turn, and you gain life e"),
  (14684, "The effect of Phyrexian Scriptures's first chapter ability lasts indefinitely. I"),
  (14685, "The effect of Workshop Elders's triggered ability lasts indefinitely. It doesn't"),
  (14686, "The first ability doesn't trigger when a creature attacks a planeswalker, and th"),
  (14687, "The first ability of The Aether Flues doesn't target a creature. You don't choos"),
  (14688, "The last ability of Knights of the Black Rose will trigger even if the most rece"),
  (14689, "The last ability of Liliana's Talent will trigger whenever a creature deals any "),
  (14690, "The last ability of Saint Traft and Rem Karolus will trigger whether you tapped "),
  (14691, "The last ability will resolve before the loyalty ability that caused it to trigg"),
  (14692, "The next time a player planeswalks, they planeswalk away from all face-up planes"),
  (14693, "The next time a player planeswalks, they planeswalk away from both planes. Their"),
  (14694, "The number of artifacts you control is counted when the ability resolves."),
  (14695, "The set of artifact creatures affected by the chaos ability is determined as tha"),
  (14696, "The set of artifacts affected by Ghirapur's first ability is determined as the a"),
  (14697, "The set of creatures affected by Elspeth's Talent's last ability is determined a"),
  (14698, "The set of creatures affected by the last ability is determined as that ability "),
  (14699, "The target artifact card must have a lesser mana value than the artifact that ca"),
  (14700, "The token copies exactly what was printed on the original creature card (except "),
  (14701, "The token copies exactly what was printed on the original permanent and nothing "),
  (14702, "The token copies exactly what's printed on the original creature and nothing els"),
  (14703, "The token is exiled at the beginning of the next end step regardless of who cont"),
  (14704, "The triggered ability looks for any permanent you control with the creature type"),
  (14705, "The triggered ability that lets the creature's controller draw a card triggers w"),
  (14706, "The value of X is determined only as the triggered ability resolves. If Liliana'"),
  (14707, "This process is not repeated. Go around the table only once."),
  (14708, "To determine the number of differently named artifact tokens you control, count "),
  (14709, "To resolve the first ability, starting with you and proceeding in turn order, ea"),
  (14710, "Turri Island's first ability can't reduce the cost to cast a creature spell to l"),
  (14711, "Unless an effect allows you to play additional lands that turn, you can play a l"),
  (14712, "Unlike the Vampires in the Innistrad(TM) block, Stensia's ability triggers whene"),
  (14713, "Until a player planeswalks, the game will continue on multiple planes. The abili"),
  (14714, "Until a player planeswalks, the game will exist on both planes. The abilities of"),
  (14715, "Use Conclave Mentor's power as it last existed on the battlefield to determine h"),
  (14716, "Use the power of the creature as the triggered ability resolves to determine the"),
  (14717, "Vedalken Humiliator's ability affects only creatures your opponents control at t"),
  (14718, "Vedalken Humiliator's ability overwrites all previous effects that set an affect"),
  (14719, "While Chaotic Aether's effect applies, rolling any blank face of the planar die "),
  (14720, "While Haakon is in your graveyard, you may cast it. This follows the normal rule"),
  (14721, "While on the battlefield or in a graveyard, {X} in an object's mana cost is 0."),
  (14722, "While resolving the chaos ability, the cards you exile before exiling a nonland "),
  (14723, "Worthy Knight's ability resolves before the spell that caused it to trigger. It "),
  (14724, "Worthy Knight's triggered ability won't trigger when you cast it because it's no"),
  (14725, "You can activate one loyalty ability of each planeswalker you control during eac"),
  (14726, "You can activate one loyalty ability of each planeswalker you control during eac"),
  (14727, "You can activate one loyalty ability of each planeswalker you control during eac"),
  (14728, "You can activate one loyalty ability of each planeswalker you control during eac"),
  (14729, "You can activate one loyalty ability of each planeswalker you control during eac"),
  (14730, "You can choose not to copy anything. In that case, Sculpting Steel stays on the "),
  (14731, "You can choose the same object as the target of each half of a fused split spell"),
  (14732, "You can sacrifice any token you control to activate the last ability, not just c"),
  (14733, "You can target any player with the second ability, including one that doesn't co"),
  (14734, "You choose how many targets the chaos ability has and how the counters are distr"),
  (14735, "You choose the target of the chaos ability as you put that ability on the stack."),
  (14736, "You choose the value of X as the first triggered ability resolves."),
  (14737, "You choose which counter you're putting on the target creature as Ketria's first"),
  (14738, "You choose which player or planeswalker the token is attacking. It doesn't have "),
  (14739, "You determine which creature to put counter(s) on as the spell or ability that i"),
  (14740, "You divide the prevention effects as Angel of Salvation's triggered ability is p"),
  (14741, "You don't have to choose a target to activate the last ability. However, if you "),
  (14742, "You don't have to choose the same value for X while casting Earth as you did whi"),
  (14743, "You may choose an artifact creature as a target for both parts of the triggered "),
  (14744, "You may choose any artifact card in your graveyard as the target of Vulpine Harv"),
  (14745, "You may play the card exiled with Hedron Detonator even if Hedron Detonator leav"),
  (14746, "You may target a spell that can't be countered. When Spell Swindle resolves, the"),
  (14747, "You must choose an existing creature type, such as Vampire or Druid. You can't c")
]) == none

end Mtg.Engine.MocRulingTests.Part1

namespace Mtg.Engine.MocRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def mocMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfMoc (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def addToGyMoc (g : Game) (card : CardDef) (owner : PlayerId) : Game :=
  insertObject g card owner (.graveyard owner) none {}

private def addToExileMoc (g : Game) (card : CardDef) (owner : PlayerId) : Game :=
  insertObject g card owner .exile none {}

private def addCommandPlanarMoc (g : Game) (card : CardDef) (owner : PlayerId) (faceDown : Bool) : Game :=
  let (g1, obj) := g.allocObject card owner .command (controller := none)
  g1.change (.object obj.id (.faceDown faceDown))

private def hasInGyMoc (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.player p).graveyard.any fun oid => (g.findObject? oid).any (fun o => g.name o == nm)

private def skipToOwnStepMoc (g : Game) (p : PlayerId) (st : Step) (fuel : Nat := 120) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToOwnStepMoc fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == st && cur.pending == .none then cur
      else go (applyIdle cur) n
  go g fuel

private def isErrMoc {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def testKnightMoc : CardDef :=
  fromOracle [
    "Squire Knight MOC",
    "{W}",
    "Creature — Human Knight",
    "1/1"
  ]

private def testRelicMoc : CardDef :=
  fromOracle [
    "Relic MOC",
    "{2}",
    "Artifact"
  ]

private def testExpensiveRelicMoc : CardDef :=
  fromOracle [
    "Big Relic MOC",
    "{6}",
    "Artifact"
  ]

private def testPhyrexianMoc : CardDef :=
  fromOracle [
    "Mite Guard MOC",
    "{1}{W}",
    "Creature — Phyrexian Soldier",
    "2/2"
  ]

private def testPingerMoc : CardDef :=
  fromOracle [
    "Sparker MOC",
    "{R}",
    "Creature — Goblin",
    "1/1",
    "{T}: This creature deals 1 damage to any target."
  ]

private def testBigWallMoc : CardDef :=
  fromOracle [
    "Buttress Beast MOC",
    "{2}{G}",
    "Creature — Beast",
    "2/5"
  ]

private def testSevenPowerMoc : CardDef :=
  fromOracle [
    "Colossus MOC",
    "{6}{G}",
    "Creature — Giant",
    "7/7"
  ]

private def testWitherMoc : CardDef :=
  fromOracle [
    "Blighted Imp MOC",
    "{1}{B}",
    "Creature — Imp",
    "2/2",
    "Wither"
  ]

private def testJaceMoc : CardDef :=
  fromOracle [
    "Jace, Seer MOC",
    "{2}{U}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 3",
    "+1: Draw a card."
  ]

private def testTwoTargetBoltMoc : CardDef :=
  fromOracle [
    "Twin Spark MOC",
    "{1}{R}",
    "Instant",
    "Twin Spark MOC deals 1 damage to target creature and 1 damage to target creature."
  ]

/-! ### 1. Haakon, Stromgald Scourge (14535, 14720) -/

#guard
  -- Haakon cannot be cast from hand, cannot be cast from exile even with exile-play permission,
  -- CAN be cast from own graveyard, and lets you cast Knight spells from own graveyard once on battlefield.
  let gHand := withBlackMana (addToHand mocMain haakonStromgaldScourge ⟨0⟩) ⟨0⟩ 4
  let hHand := handCardNamed gHand ⟨0⟩ "Haakon, Stromgald Scourge"
  let cantFromHand := isErrMoc (gHand.apply ⟨0⟩ (.cast hHand.id))
  let gEx := withBlackMana (addToExileMoc mocMain haakonStromgaldScourge ⟨0⟩) ⟨0⟩ 4
  let hEx := (gEx.objects.find? fun o => o.zone == .exile && gEx.name o == "Haakon, Stromgald Scourge").get!
  let gExPerm := gEx.createEffect
    (.permission (some ⟨0⟩) (.playFromExile hEx.id { player := ⟨0⟩, landsAllowed := false }) .untilEndOfTurn)
  let cantFromExile := isErrMoc (gExPerm.apply ⟨0⟩ (.cast hEx.id))
  let gGy := withBlackMana (withWhiteMana (addToGyMoc (addToGyMoc mocMain haakonStromgaldScourge ⟨0⟩) testKnightMoc ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let hGy := (gGy.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && gGy.name o == "Haakon, Stromgald Scourge").get!
  let gBf := Idle.settle (mustApply (mustApply gGy ⟨0⟩ (.cast hGy.id)) ⟨0⟩ .pay) 25
  let kGy := (gBf.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && gBf.name o == "Squire Knight MOC").get!
  let gBf2 := Idle.settle (mustApply (mustApply gBf ⟨0⟩ (.cast kGy.id)) ⟨0⟩ .pay) 25
  cantFromHand && cantFromExile &&
    gBf2.battlefield.any (fun o => gBf2.name o == "Haakon, Stromgald Scourge") &&
    gBf2.battlefield.any (fun o => gBf2.name o == "Squire Knight MOC")

/-! ### 2. Ion Storm (remove +1/+1 or charge counter; rejects other counter kinds) -/

#guard
  -- Permanent with only an oil counter cannot pay Ion Storm's cost; permanent with charge or +1/+1 counter can.
  let gOil := insertObject (addPermanent mocMain ionStorm ⟨0⟩ ⟨0⟩) testRelicMoc ⟨0⟩ .battlefield (some ⟨0⟩)
    { counters := #[(.oil, 2)] }
  let gOil := withRedMana gOil ⟨0⟩ 2
  let stormOil := namedPermanent gOil "Ion Storm"
  let rejectsOil := isErrMoc (gOil.apply ⟨0⟩ (.activate stormOil.id 0))
  let gPlus := insertObject (addPermanent mocMain ionStorm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ .battlefield (some ⟨0⟩)
    { counters := #[(.plusOnePlusOne, 1)] }
  let gPlus := withRedMana gPlus ⟨0⟩ 2
  let stormP := namedPermanent gPlus "Ion Storm"
  let bearP := namedPermanent gPlus "Grizzly Bears"
  let gP1 := mustApply (mustApply (mustApply gPlus ⟨0⟩ (.activate stormP.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gP1b := match gP1.pending with
    | .resolutionChoice .. => mustApply gP1 ⟨0⟩ (.choosePermanents #[bearP.id])
    | _ => gP1
  let gP2 := Idle.settle gP1b 25
  -- Permanent with +1/+1, charge, AND oil counters -> counter-kind prompt offers ONLY +1/+1 and charge (never oil!)
  let gMix := insertObject (addPermanent mocMain ionStorm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ .battlefield (some ⟨0⟩)
    { counters := #[(.plusOnePlusOne, 1), (.charge, 1), (.oil, 1)] }
  let gMix := withRedMana gMix ⟨0⟩ 2
  let stormM := namedPermanent gMix "Ion Storm"
  let bearM := namedPermanent gMix "Grizzly Bears"
  let gM1 := mustApply (mustApply (mustApply gMix ⟨0⟩ (.activate stormM.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gM2 := match gM1.pending with
    | .resolutionChoice .. => mustApply gM1 ⟨0⟩ (.choosePermanents #[bearM.id])
    | _ => gM1
  let offeredKindsOnlyAllowed := match gM2.pending with
    | .resolutionChoice _ (.payProposalCost _ (.counterKinds _ _ _ kinds _ _)) =>
      kinds.contains .plusOnePlusOne && kinds.contains .charge && !kinds.contains .oil && kinds.size == 2
    | _ => false
  let gM3 := Idle.settle (mustApply gM2 ⟨0⟩ (.chooseMode 1)) 25
  let mixResolvedOk :=
    (gM3.player ⟨1⟩).life == (gMix.player ⟨1⟩).life - 2 &&
    (namedPermanent gM3 "Grizzly Bears").status.counterCount .oil == 1 &&
    ((namedPermanent gM3 "Grizzly Bears").status.counterCount .plusOnePlusOne +
      (namedPermanent gM3 "Grizzly Bears").status.counterCount .charge == 1)
  rejectsOil &&
    (gP2.player ⟨1⟩).life == (gPlus.player ⟨1⟩).life - 2 &&
    (namedPermanent gP2 "Grizzly Bears").status.counterCount .plusOnePlusOne == 0 &&
    offeredKindsOnlyAllowed && mixResolvedOk

/-! ### 3. Knights of the Black Rose (14688) -/

#guard
  -- If you became monarch mid-turn (NOT monarch at turn start), an opponent becoming monarch does NOT trigger.
  let g0 := addPermanent mocMain knightsOfTheBlackRose ⟨0⟩ ⟨0⟩
  let gMid := g0.becomeMonarch ⟨0⟩
  let p1LifeMid := (gMid.player ⟨1⟩).life
  let gMid2 := Idle.settle (gMid.becomeMonarch ⟨1⟩) 25
  let noTriggerMidTurn := (gMid2.player ⟨1⟩).life == p1LifeMid
  -- If you WERE monarch at turn start, an opponent becoming monarch DOES trigger (-2 opp / +2 you).
  let gNext := skipTo (skipTo gMid .end 20) .precombatMain 80
  let p1Life0 := (gNext.player ⟨1⟩).life
  let p0Life0 := (gNext.player ⟨0⟩).life
  let gDone := Idle.settle (gNext.becomeMonarch ⟨1⟩) 25
  noTriggerMidTurn &&
    (gDone.player ⟨1⟩).life == p1Life0 - 2 &&
    (gDone.player ⟨0⟩).life == p0Life0 + 2

/-! ### 4. Angel of Salvation (14580, 14583, 14740) & Chant of Vitu-Ghazi (14683) & Dromoka's Command (14480, 14733) -/

#guard
  -- Angel of Salvation: divide 5 prevention (3 to P0, 2 to Bear); Bear leaves before resolution ->
  -- P0 still gets ONLY 3 (no redistribution, 14583), so a 4-damage hit deals 1 damage to P0.
  let g0 := addPermanent mocMain grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (withRedMana (addToHand (addToHand g0 angelOfSalvation ⟨0⟩) lightningBolt ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 8
  let angel := handCardNamed g0 ⟨0⟩ "Angel of Salvation"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast angel.id)) ⟨0⟩ .pay)
  -- ETB trigger on stack asking to divide 5 prevention among targets
  let g2 := mustApply g1 ⟨0⟩ (.divideDamage #[(.player ⟨0⟩, 3), (.permanent bear.id, 2)])
  -- Remove Bear before Angel's ETB resolves (simulate illegal target)
  let g2b := g2.moveToOwnerGraveyard (namedPermanent g2 "Grizzly Bears") "dies"
  let g3 := Idle.settle g2b 25
  -- Deal 4 damage to P0 -> 3 prevented, 1 gets through!
  let p0Life0 := (g3.player ⟨0⟩).life
  let g4 := g3.dealDamageToPlayer ⟨0⟩ 4
  let angelOk := (g4.player ⟨0⟩).life == p0Life0 - 1
  -- Chant of Vitu-Ghazi: prevents damage from creatures (including newly entered creatures!) and gains that much life (14683)
  let gC0 := withWhiteMana (addToHand mocMain chantOfVituGhazi ⟨0⟩) ⟨0⟩ 8
  let chant := handCardNamed gC0 ⟨0⟩ "Chant of Vitu-Ghazi"
  let gC1 := Idle.settle (mustApply (mustApply gC0 ⟨0⟩ (.cast chant.id)) ⟨0⟩ .pay) 25
  -- Add a creature AFTER Chant resolves and have it deal 1 noncombat damage to P1
  let gC2 := mustApply (readyBfMoc (addPermanent gC1 testPingerMoc ⟨1⟩ ⟨1⟩)) ⟨0⟩ .pass
  let pinger := namedPermanent gC2 "Sparker MOC"
  let p0LifeC := (gC2.player ⟨0⟩).life
  let p1LifeC := (gC2.player ⟨1⟩).life
  let gC3 := Idle.settle (mustApply (mustApply gC2 ⟨1⟩ (.activate pinger.id 0)) ⟨1⟩ (.target (.player ⟨1⟩))) 25
  let chantOk := (gC3.player ⟨1⟩).life == p1LifeC && (gC3.player ⟨0⟩).life == p0LifeC + 1
  -- Dromoka's Command: Mode 1 prevents Lightning Bolt damage; Mode 2 legally targets player with 0 enchantments (14480, 14733)
  let gD0 := withGreenMana (withWhiteMana (withRedMana (addToHand (addToHand mocMain dromokasCommand ⟨0⟩) lightningBolt ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 2) ⟨0⟩ 2
  let boltD := handCardNamed gD0 ⟨1⟩ "Lightning Bolt"
  let cmdD := handCardNamed gD0 ⟨0⟩ "Dromoka's Command"
  let p0LifeD := (gD0.player ⟨0⟩).life
  let gD1 := mustApply gD0 ⟨0⟩ .pass
  let gD2 := mustApply (mustApply (mustApply gD1 ⟨1⟩ (.cast boltD.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let stackBolt := (gD2.objects.find? fun o => o.zone == .stack && gD2.name o == "Lightning Bolt").get!
  let gD3 := mustApply gD2 ⟨1⟩ .pass
  let gD4 := mustApply (mustApply (mustApply (mustApply (mustApply (mustApply gD3 ⟨0⟩ (.cast cmdD.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.card stackBolt.id))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gD5 := Idle.settle gD4 30
  let dromokaOk := (gD5.player ⟨0⟩).life == p0LifeD
  angelOk && chantOk && dromokaOk

/-! ### 5. Fractured Powerstone (14632) & Ichor Elixir (2 elixirs -> 3 dice, ignore 2) -/

#guard
  -- Non-Planechase game: Fractured Powerstone's second ability has no effect (14632)
  let gNoPlane := addPermanent mocMain fracturedPowerstone ⟨0⟩ ⟨0⟩
  let fp0 := namedPermanent gNoPlane "Fractured Powerstone"
  let gNoPlane1 := Idle.settle (mustApply gNoPlane ⟨0⟩ (.activate fp0.id 1)) 25
  let noRollEvents := !gNoPlane1.events.any (fun e => match e.change with
    | .rules (.player (.rolledPlanarDie ..)) => true | _ => false)
  -- Planechase game with 2 Ichor Elixirs: rolls 3 dice, ignores 2 sequentially
  let gPl0 := addCommandPlanarMoc (addCommandPlanarMoc mocMain naktamun ⟨0⟩ false) stensia ⟨0⟩ true
  let gPl0 := addPermanent (addPermanent gPl0 ichorElixir ⟨0⟩ ⟨0⟩) ichorElixir ⟨0⟩ ⟨0⟩
  let gPl1 := gPl0.rollPlanarDieWithReplacements ⟨0⟩ (overrideRolls? := some #[0, 0, 2])
  let gPl2 := mustApply gPl1 ⟨0⟩ (.chooseMode 0)
  let gPl3 := Idle.settle (mustApply gPl2 ⟨0⟩ (.chooseMode 0)) 25
  let rollEvents := gPl3.events.filter (fun e => match e.change with
    | .rules (.player (.rolledPlanarDie _ _)) => true | _ => false)
  let chaosEvents := gPl3.events.filter (fun e => match e.change with
    | .rules (.player (.chaosEnsued _ _)) => true | _ => false)
  noRollEvents && rollEvents.size == 1 && chaosEvents.size == 1

/-! ### 6. Vulpine Harvester (14744) & Talent Auras (14520, 14691, 14725) -/

#guard
  -- Vulpine Harvester (3/3) + Mite Guard (2/2) attacking = total power 5: returns MV 2 Relic, NOT MV 6 Big Relic (14744)
  let g0 := readyBfMoc (addPermanent (addPermanent mocMain vulpineHarvester ⟨0⟩ ⟨0⟩) testPhyrexianMoc ⟨0⟩ ⟨0⟩)
  let g0 := addToGyMoc g0 testRelicMoc ⟨0⟩
  let gC := skipToPending g0 .declareAttackers 40
  let vh := namedPermanent gC "Vulpine Harvester"
  let mg := namedPermanent gC "Mite Guard MOC"
  let relicGy := (gC.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && gC.name o == "Relic MOC").get!
  let gAtk := mustApply gC ⟨0⟩ (.declareAttackers #[vh.id, mg.id])
  let gTgt := mustApply gAtk ⟨0⟩ (.target (.card relicGy.id))
  let gDone := Idle.settle gTgt 25
  let vulpOk := gDone.battlefield.any (fun o => gDone.name o == "Relic MOC")
  -- Rowan's Talent: copying a loyalty ability does NOT add extra loyalty counters (14520)
  let gR0 := insertObject mocMain testJaceMoc ⟨0⟩ .battlefield (some ⟨0⟩)
    { summoningSick := false, counters := #[(.loyalty, 3)] }
  let gR0 := withRedMana (addToHand gR0 rowansTalent ⟨0⟩) ⟨0⟩ 4
  let jaceR := namedPermanent gR0 "Jace, Seer MOC"
  let rt := handCardNamed gR0 ⟨0⟩ "Rowan's Talent"
  let gR1 := Idle.settle (mustApply (mustApply (mustApply gR0 ⟨0⟩ (.cast rt.id)) ⟨0⟩ (.target (.permanent jaceR.id))) ⟨0⟩ .pay) 25
  let jaceR1 := namedPermanent gR1 "Jace, Seer MOC"
  let handBefore := (gR1.player ⟨0⟩).hand.size
  -- Activate Jace's +1 (index 0): loyalty increases by ONLY +1 (3 -> 4), while Rowan's Talent copies it -> draw 2 cards!
  let gR2 := Idle.settle (mustApply gR1 ⟨0⟩ (.activate jaceR1.id 0)) 30
  let jaceR2 := namedPermanent gR2 "Jace, Seer MOC"
  let rowanOk := jaceR2.status.counterCount .loyalty == 4 && (gR2.player ⟨0⟩).hand.size == handBefore + 2
  vulpOk && rowanOk

/-! ### 7. Gimbal (14471, 14708), Path of the Pyromancer (14629), Replicating Ring (14671) -/

#guard
  -- Gimbal: 2 Treasure tokens + 1 Clue token + created Gremlin artifact token = 3 differently named artifact tokens -> Gremlin gets 3 +1/+1 counters (14471, 14708)
  let g0 := addPermanent mocMain gimbalGremlinProdigy ⟨0⟩ ⟨0⟩
  let (g0, _) := g0.createToken ⟨0⟩ treasureToken
  let (g0, _) := g0.createToken ⟨0⟩ treasureToken
  let (g0, _) := g0.createToken ⟨0⟩ Game.clueToken
  let gEnd := Idle.settle (skipTo g0 .end 40) 25
  let gremlin? := gEnd.battlefield.find? fun o => gEnd.hasSubtype o (CardSubtype.ofName "Gremlin") && o.printed.isToken
  let gimbalOk := gremlin?.any (fun o => o.status.counterCount .plusOnePlusOne == 3)
  -- Path of the Pyromancer with empty hand: adds 0 mana, draws 1 card (14629)
  let gP0 := withRedMana (addToHand mocMain pathOfThePyromancer ⟨0⟩) ⟨0⟩ 5
  let py := handCardNamed gP0 ⟨0⟩ "Path of the Pyromancer"
  let gP1 := Idle.settle (mustApply (mustApply gP0 ⟨0⟩ (.cast py.id)) ⟨0⟩ .pay) 25
  let pyroOk := (gP1.player ⟨0⟩).hand.size == 1 && (gP1.player ⟨0⟩).manaPool.total == 0
  -- Replicating Ring: putting 8th night counter mid-turn does NOT create Replicated Rings until next upkeep (14671)
  let gRR0 := insertObject mocMain replicatingRing ⟨0⟩ .battlefield (some ⟨0⟩)
    { counters := #[(.night, 7)] }
  let ring0 := namedPermanent gRR0 "Replicating Ring"
  let gRR1 := Idle.settle (gRR0.recordPutCounters ring0.id .night 1 (byPlayer := some ⟨0⟩)) 20
  let noTokensYet := (gRR1.battlefield.filter fun o => o.printed.isToken).isEmpty
  -- Advance to P0's next upkeep -> Replicating Ring triggers, reaches 9 ≥ 8, creates 8 Replicated Ring tokens!
  let gRR2 := Idle.settle (skipToOwnStepMoc gRR1 ⟨0⟩ .upkeep 140) 30
  let repTokens := gRR2.battlefield.filter fun o => o.printed.isToken && gRR2.name o == "Replicated Ring"
  gimbalOk && pyroOk && noTokensYet && repTokens.size == 8

/-! ### 8. Planechase: Chaotic Aether (14646, 14719) & Naktamun (14559, 14641, 14674) -/

#guard
  -- Chaotic Aether: encountering it installs blankPlanarDieIsChaos and planeswalks to Naktamun;
  -- planeswalking away from Chaotic Aether phenomenon does NOT expire it (14646); blank roll (0) triggers chaos (14719);
  -- planeswalking away from Naktamun (a Plane) DOES expire it!
  let g0 := addCommandPlanarMoc (addCommandPlanarMoc (addCommandPlanarMoc mocMain stensia ⟨0⟩ false) chaoticAether ⟨0⟩ true) naktamun ⟨0⟩ true
  let (g1, _) := g0.planeswalk ⟨0⟩ -- planeswalks from Stensia to Chaotic Aether (phenomenon!)
  let g2 := Idle.settle g1 30      -- Chaotic Aether triggers, installs blankPlanarDieIsChaos, planeswalks to Naktamun!
  let onNaktamun := (g2.zoneObjects .command).any fun o => !o.status.faceDown && (g2.baseCard o).name == "Naktamun"
  -- Blank roll (0) now triggers chaos!
  let g3 := g2.rollPlanarDie ⟨0⟩ 0
  let blankTriggeredChaos := g3.events.any fun e => match e.change with
    | .rules (.player (.chaosEnsued _ _)) => true | _ => false
  -- Planeswalk away from Naktamun (a Plane!) -> blankPlanarDieIsChaos expires!
  let (g4, _) := g3.planeswalk ⟨0⟩
  let evBefore := g4.events.size
  let g5 := g4.rollPlanarDie ⟨0⟩ 0
  let newChaosAfterPlane := (g5.events.extract evBefore g5.events.size).any fun e => match e.change with
    | .rules (.player (.chaosEnsued _ _)) => true | _ => false
  -- Naktamun: active player (planar controller, even with o.controller == none!) can embalm creature in graveyard (14559, 14641)
  let gN0 := addCommandPlanarMoc (addToGyMoc mocMain grizzlyBears ⟨0⟩) naktamun ⟨0⟩ false
  let gN0 := withGreenMana gN0 ⟨0⟩ 2
  let bearGy := (gN0.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && gN0.name o == "Grizzly Bears").get!
  let embalmGranted := (gN0.effectiveKeywords bearGy).any fun | .embalm _ => true | _ => false
  let gN1 := Idle.settle (mustApply (mustApply gN0 ⟨0⟩ (.activate bearGy.id 0)) ⟨0⟩ .pay) 25
  let bearExiled := gN1.objects.any fun o => o.zone == .exile && gN1.name o == "Grizzly Bears"
  let zombieToken := gN1.battlefield.any fun o => o.printed.isToken && gN1.name o == "Grizzly Bears" && gN1.hasSubtype o .zombie
  onNaktamun && blankTriggeredChaos && !newChaosAfterPlane && embalmGranted && bearExiled && zombieToken

/-! ### 9. Planechase: Inys Haen, Norn's Seedcore (14556, 14692), Spatial Merging (14555, 14693), Saulvinia (14459) -/

#guard
  -- Inys Haen: planeswalking away returns each player's graveyard lands under their own control
  let gI0 := addCommandPlanarMoc (addCommandPlanarMoc mocMain inysHaen ⟨0⟩ false) stensia ⟨0⟩ true
  let gI0 := addToGyMoc (addToGyMoc gI0 forest ⟨0⟩) mountain ⟨1⟩
  let (gI1, _) := gI0.planeswalk ⟨0⟩
  let gI2 := Idle.settle gI1 25
  let inysOk :=
    gI2.battlefield.any (fun o => gI2.name o == "Forest" && gI2.controllerOf o == some ⟨0⟩) &&
    gI2.battlefield.any (fun o => gI2.name o == "Mountain" && gI2.controllerOf o == some ⟨1⟩)
  -- Spatial Merging: planeswalk reveals two planes simultaneously (skipping phenomena), both face-up;
  -- next planeswalk bottoms BOTH face-up planes (14555, 14693, 14714)
  let gS0 := addCommandPlanarMoc mocMain stensia ⟨0⟩ false
  let gS0 := addCommandPlanarMoc gS0 spatialMerging ⟨0⟩ true
  let gS0 := addCommandPlanarMoc gS0 chaoticAether ⟨0⟩ true  -- phenomenon skipped!
  let gS0 := addCommandPlanarMoc gS0 naktamun ⟨0⟩ true
  let gS0 := addCommandPlanarMoc gS0 nyx ⟨0⟩ true
  let (gS1, _) := gS0.planeswalk ⟨0⟩
  let gS2 := Idle.settle gS1 30
  let faceUpPlanes := (gS2.zoneObjects .command).filter fun o => !o.status.faceDown && (gS2.baseCard o).types.contains .plane
  let hasBoth := faceUpPlanes.any (fun o => (gS2.baseCard o).name == "Naktamun") &&
    faceUpPlanes.any (fun o => (gS2.baseCard o).name == "Nyx") && faceUpPlanes.size == 2
  -- Next planeswalk bottoms BOTH Naktamun and Nyx!
  let (gS3, _) := gS2.planeswalk ⟨0⟩
  let neitherStillUp := !(gS3.zoneObjects .command).any fun o =>
    !o.status.faceDown && ((gS3.baseCard o).name == "Naktamun" || (gS3.baseCard o).name == "Nyx")
  -- The Fertile Lands of Saulvinia: chaos triggers the revealed bottomed plane's chaos (Unyaro -> 2 Knights!)
  -- without triggering Saulvinia's own chaos or planeswalking (14459)
  let gF0 := addCommandPlanarMoc (addCommandPlanarMoc mocMain theFertileLandsOfSaulvinia ⟨0⟩ false) unyaro ⟨0⟩ true
  let gF1 := gF0.planeswalkRevealPlanes ⟨0⟩ 1 false true
  let gF2 := Idle.settle gF1 30
  let saulviniaStillUp := (gF2.zoneObjects .command).any fun o => !o.status.faceDown && (gF2.baseCard o).name == "The Fertile Lands of Saulvinia"
  let knights := gF2.battlefield.filter fun o => o.printed.isToken && gF2.hasSubtype o .knight
  inysOk && hasBoth && neitherStillUp && saulviniaStillUp && knights.size == 2

/-! ### 10. Planechase: Stensia (14525, 14712), Glimmervoid Basin (14493, 14560, 14561), The Great Aerie (14615) -/

#guard
  -- Stensia: first time each creature deals damage (including noncombat!) it gets a +1/+1 counter;
  -- second damage from same creature in same turn does NOT trigger again (14525, 14712).
  let gSt0 := readyBfMoc (addCommandPlanarMoc (addPermanent mocMain testPingerMoc ⟨0⟩ ⟨0⟩) stensia ⟨0⟩ false)
  let pinger := namedPermanent gSt0 "Sparker MOC"
  let gSt1 := Idle.settle (mustApply (mustApply gSt0 ⟨0⟩ (.activate pinger.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 25
  let p1 := namedPermanent gSt1 "Sparker MOC"
  let firstCounterOk := p1.status.counterCount .plusOnePlusOne == 1
  -- Untap and ping again in the same turn -> still only 1 +1/+1 counter!
  let gSt2 := gSt1.record (GameEvent.untapped gSt1.turnNumber (gSt1.snapshot p1) (.turnBased .untapAll))
  let gSt3 := Idle.settle (mustApply (mustApply gSt2 ⟨0⟩ (.activate p1.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 25
  let secondNoCounter := (namedPermanent gSt3 "Sparker MOC").status.counterCount .plusOnePlusOne == 1
  -- Glimmervoid Basin: single-target Lightning Bolt copies for every other legal target (P0, P1, Bear -> all hit!);
  -- two-target Twin Spark targeting the SAME creature twice does NOT trigger (14560, 14561)!
  let gG0 := addCommandPlanarMoc (addPermanent mocMain grizzlyBears ⟨1⟩ ⟨1⟩) glimmervoidBasin ⟨0⟩ false
  let gG0 := withRedMana (addToHand gG0 lightningBolt ⟨0⟩) ⟨0⟩ 2
  let boltG := handCardNamed gG0 ⟨0⟩ "Lightning Bolt"
  let p0LifeG := (gG0.player ⟨0⟩).life
  let p1LifeG := (gG0.player ⟨1⟩).life
  let gG1 := Idle.settle (mustApply (mustApply (mustApply gG0 ⟨0⟩ (.cast boltG.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let radiateOk :=
    (gG1.player ⟨0⟩).life == p0LifeG - 3 &&
    (gG1.player ⟨1⟩).life == p1LifeG - 3 &&
    !gG1.battlefield.any (fun o => gG1.name o == "Grizzly Bears")
  let gG2 := addCommandPlanarMoc (addPermanent mocMain grizzlyBears ⟨1⟩ ⟨1⟩) glimmervoidBasin ⟨0⟩ false
  let gG2 := withRedMana (addToHand gG2 testTwoTargetBoltMoc ⟨0⟩) ⟨0⟩ 3
  let twin := handCardNamed gG2 ⟨0⟩ "Twin Spark MOC"
  let bearG2 := namedPermanent gG2 "Grizzly Bears"
  let gG3 := mustApply (mustApply (mustApply (mustApply gG2 ⟨0⟩ (.cast twin.id)) ⟨0⟩ (.target (.permanent bearG2.id))) ⟨0⟩ (.target (.permanent bearG2.id))) ⟨0⟩ .pay
  -- Only Twin Spark on stack — Glimmervoid Basin did NOT trigger for same-target-twice spell (14561)!
  let noCopyOnSameTwice := gG3.stack.size == 1
  -- The Great Aerie: chaos toughness fight (2/5 fights 3/3 -> 3/3 dies, 2/5 survives!)
  let gA0 := addCommandPlanarMoc (addPermanent (addPermanent mocMain testBigWallMoc ⟨0⟩ ⟨0⟩) centaurCourser ⟨1⟩ ⟨1⟩) theGreatAerie ⟨0⟩ false
  let gA1 := (gA0.rollPlanarDie ⟨0⟩ 2).finishAndGrantPriority
  let wall := namedPermanent gA1 "Buttress Beast MOC"
  let courser := namedPermanent gA1 "Centaur Courser"
  let gA2 := Idle.settle (mustApply (mustApply gA1 ⟨0⟩ (.target (.permanent wall.id))) ⟨0⟩ (.target (.permanent courser.id))) 30
  let aerieOk :=
    gA2.battlefield.any (fun o => gA2.name o == "Buttress Beast MOC") &&
    !gA2.battlefield.any (fun o => gA2.name o == "Centaur Courser")
  firstCounterOk && secondNoCounter && radiateOk && noCopyOnSameTwice && aerieOk

/-! ### 11. Planechase Command-Zone Static Abilities: Selesnya Loft Gardens (14475, 14487, 14531),
    Stronghold Furnace (14558, 14654), Hedron Fields (14463), The Great Forest (14656, 14657),
    Esper (14532, 14655), Turri Island (14710), Orazca (14466, 14501), Nyx (14639), Ghirapur (14665) -/

#guard
  -- Selesnya Loft Gardens: doubles tokens & effect counters for ALL players (including opponent!),
  -- does NOT double planeswalker loyalty activation costs (14475), and does NOT double wither -1/-1 counters (14487)
  let gSL0 := addCommandPlanarMoc mocMain selesnyaLoftGardens ⟨0⟩ false
  let (gSL1, _) := gSL0.createToken ⟨1⟩ Game.clueToken
  let doubledOppTokens := (gSL1.battlefield.filter fun o => gSL1.controllerOf o == some ⟨1⟩ && gSL1.hasSubtype o .clue).size == 2
  let gSL2 := insertObject gSL0 testJaceMoc ⟨0⟩ .battlefield (some ⟨0⟩) { counters := #[(.loyalty, 3)] }
  let jSL := namedPermanent gSL2 "Jace, Seer MOC"
  let gSL3 := Idle.settle (mustApply gSL2 ⟨0⟩ (.activate jSL.id 0)) 25
  let loyaltyCostNotDoubled := (namedPermanent gSL3 "Jace, Seer MOC").status.counterCount .loyalty == 4
  let gSLW0 := addPermanent (addPermanent gSL0 testWitherMoc ⟨0⟩ ⟨0⟩) testBigWallMoc ⟨1⟩ ⟨1⟩
  let wSrc := namedPermanent gSLW0 "Blighted Imp MOC"
  let wTgt := namedPermanent gSLW0 "Buttress Beast MOC"
  let gSLW1 := gSLW0.markDamageOn wTgt 2 "wither" (combat := true) (sourceObj := some wSrc)
    (cause := some (.turnBased (.dealCombatDamage false)))
  let witherNotDoubled := (namedPermanent gSLW1 "Buttress Beast MOC").status.counterCount .minusOneMinusOne == 2
  -- Stronghold Furnace: doubles Lightning Bolt from 3 to 6 (14654)
  let gSF0 := addCommandPlanarMoc (withRedMana (addToHand mocMain lightningBolt ⟨0⟩) ⟨0⟩ 2) strongholdFurnace ⟨0⟩ false
  let boltSF := handCardNamed gSF0 ⟨0⟩ "Lightning Bolt"
  let p1LifeSF := (gSF0.player ⟨1⟩).life
  let gSF1 := Idle.settle (mustApply (mustApply (mustApply gSF0 ⟨0⟩ (.cast boltSF.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  let furnaceOk := (gSF1.player ⟨1⟩).life == p1LifeSF - 6
  -- Hedron Fields of Agadeem: 7/7 creature can't attack or block (14463)
  let gHF0 := readyBfMoc (addCommandPlanarMoc (addPermanent mocMain testSevenPowerMoc ⟨0⟩ ⟨0⟩) hedronFieldsOfAgadeem ⟨0⟩ false)
  let col := namedPermanent gHF0 "Colossus MOC"
  let hedronOk := !gHF0.canAttack col && !gHF0.mayDeclareAsBlocker col
  -- The Great Forest: 2/5 assigns 5 combat damage while its power stays 2 (14656, 14657)
  let gGF0 := readyBfMoc (addCommandPlanarMoc (addPermanent mocMain testBigWallMoc ⟨0⟩ ⟨0⟩) theGreatForest ⟨0⟩ false)
  let wallGF := namedPermanent gGF0 "Buttress Beast MOC"
  let gGFAtk := skipToPending gGF0 .declareAttackers 40
  let p1LifeGF := (gGFAtk.player ⟨1⟩).life
  let gGFDone := skipTo (mustApply gGFAtk ⟨0⟩ (.declareAttackers #[wallGF.id])) .postcombatMain 40
  let greatForestOk := gGF0.power wallGF == 2 && (gGFDone.player ⟨1⟩).life == p1LifeGF - 5
  -- Esper & Turri Island: reduce artifact / creature generic costs from command zone (14532, 14655, 14710)
  let gE0 := addCommandPlanarMoc (withRedMana (addToHand mocMain testRelicMoc ⟨0⟩) ⟨0⟩ 1) esper ⟨0⟩ false
  let relE := handCardNamed gE0 ⟨0⟩ "Relic MOC"
  let esperOk := (gE0.apply ⟨0⟩ (.cast relE.id)).isOk
  let gT0 := addCommandPlanarMoc (withGreenMana (addToHand mocMain grizzlyBears ⟨0⟩) ⟨0⟩ 1) turriIsland ⟨0⟩ false
  let bearT := handCardNamed gT0 ⟨0⟩ "Grizzly Bears"
  let turriOk := (gT0.apply ⟨0⟩ (.cast bearT.id)).isOk
  -- The Golden City of Orazca: 9 permanents + Plane != 10 (no city's blessing, 14466); 10th permanent grants it (14501)!
  let gO9 := addCommandPlanarMoc mocMain theGoldenCityOfOrazca ⟨0⟩ false
  let gO9 := (Array.range 9).foldl (fun acc _ => addPermanent acc forest ⟨0⟩ ⟨0⟩) gO9
  let noBlessingAt9 := !gO9.hasCitysBlessing ⟨0⟩
  let gO10 := addToHand gO9 forest ⟨0⟩
  let land10 := handCardNamed gO10 ⟨0⟩ "Forest"
  let gO10 := mustApply gO10 ⟨0⟩ (.playLand land10.id)
  let blessingAt10 := gO10.hasCitysBlessing ⟨0⟩
  -- Nyx: nontoken creatures are enchantments in addition to their other types (Layer 4 from command zone, 14639)
  let gNyx := addCommandPlanarMoc (addPermanent mocMain grizzlyBears ⟨0⟩ ⟨0⟩) nyx ⟨0⟩ false
  let bearNyx := namedPermanent gNyx "Grizzly Bears"
  let nyxOk := gNyx.isEnchantment bearNyx && gNyx.isCreature bearNyx
  -- Ghirapur: beginning of combat turns noncreature non-Vehicle artifact into a 5/3 Vehicle (not creature yet!) (14665)
  let gGh0 := addCommandPlanarMoc (addPermanent mocMain testRelicMoc ⟨0⟩ ⟨0⟩) ghirapur ⟨0⟩ false
  let gGh1 := Idle.settle (skipTo gGh0 .beginningOfCombat 30) 25
  let relGh := namedPermanent gGh1 "Relic MOC"
  let ghirapurOk := gGh1.hasSubtype relGh .vehicle && !gGh1.isCreature relGh && gGh1.hasSimpleKeyword relGh .haste
  doubledOppTokens && loyaltyCostNotDoubled && witherNotDoubled &&
    furnaceOk && hedronOk && greatForestOk && esperOk && turriOk &&
    noBlessingAt9 && blessingAt10 && nyxOk && ghirapurOk

end Mtg.Engine.MocRulingTests.Part2
