import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Jumpstart2022
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Jumpstart 2022 (J22) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Jumpstart 2022* (J22) is recorded
in `uniqueOracleRulings` (996 unique comments across 474 ruled cards / 1,247
card-ruling pairs: 465 new J22 rulings `15644–16108` plus 531 shared with
earlier sets). Full J22 catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official J22 rulings across:
- **Karn Liberated** (`15653`, `15662`, `15676`, `15782`, `15884`, `15894`,
  `15902`, `15915`, `15938`, `15943`, `15944`, `16013`, `16018`): linked exile,
  non-Aura permanent filter, game restart resetting life/hands/mulligans/turn
  history, and putting kept exiled cards onto the battlefield before Turn 1.
- **Agrus Kos, Eternal Soldier** (`15670`, `15788`, `15811`, `15812`, `15999`,
  `16009`): ability-only trigger, only-target filter, skipping illegal targets,
  and copying for each other eligible creature.
- **Kenessos, Priest of Thassa** (`16047`): scry+1 replacement (scry 0
  unaffected), sea-monster put onto battlefield, and `optionalBottom` choice.
- **Yidaro, Wandering Monster** (`994`, `996`, `997`, `15862`, `16088`):
  cycling shuffle, empty-graveyard shuffle, and 4th-cycle battlefield entry.
- **Iridescent Hornbeetle** (`15750`, `15772`, `15897`): counting pre-entry,
  departed-creature, and ETB +1/+1 counters.
- **Barrin, Tolarian Archmage** (`15685`, `15780`, `15785`, `16016`, `16092`):
  ETB bounce and end-step draw gated on returning into controller's own hand.
- **Berg Strider** (`8620–8625`, `8657`, `15738`, `15953`, `15963`, `16007`):
  snow-mana `{S}` freeze vs. non-snow untap.
- **Trove of Temptation** (`15710`, `15773`, `15891`): opponent forced attack
  with planeswalker option and Treasure creation.
- **Master of the Wild Hunt** (`15663`, `15836`, `15932`, `16000`): tapping
  Wolves at resolution, `eachDealsPowerTo`, and `divideDamageAtResolution`.
- **Goblin Psychopath** (`15988`), **Ogre Battlecaster** (`16099`), **Weight of
  Conscience** (`15955`, `15981`), **Crypt Rats**, **Not Forgotten** (`16072`,
  `16093`), **Giant Ox**, **Pirated Copy** (`15673`, `15758`, `15815`, `15939`),
  **Gideon, Champion of Justice** (`15730`, `15747`, `15796`, `15828`), **Isu
  the Abominable** (`16026`, `16100`), **Brazen Cannonade**, **Cone of Flame**
  (`15709`, `15808`), **Emiel the Blessed** (`15718`, `16046`), **Multiple
  Choice** (`15714`, `15789`, `15909`, `16055`), **Hold for Questioning**
  (`15903`, `15965`), **Mizzix, Replica Rider** (`15677`, `15820`, `16097`),
  **Magnanimous Magistrate**, **So Tiny**, **Cellar Door**, **Vendilion
  Clique**, and **Zask, Skittering Swarmlord** (`16101`).
-/

namespace Mtg.Engine.J22RulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 16438
#guard uniqueJ22OracleRulingCount == 996
#guard uniqueJ22OracleRulings.all (fun r => (j22Ruling r.id).id == r.id)
#guard uniqueJ22OracleRulings.all (fun r => r.sets.any (· == "j22"))
#guard (uniqueJ22OracleRulings.filter (fun r => r.id ≥ 15644)).size == 465

/-! ### Complete verbatim check for all 465 new J22 rulings (15644–16108) -/

#guard (checkRulingCommentsExact #[
  (15644, "A \"blocking creature\" is one that has been declared as a blocker this combat, or one that was put onto the battlefield blocking this combat. Unless that creature leaves combat, it continues to be a blocking creature through the end of combat step, even if the creature or creatures it was blocking are no longer on the battlefield or have otherwise left combat."),
  (15645, "A Swamp is a land with the subtype Swamp, not any land with a mana ability that produces black mana."),
  (15646, "A creature dealt damage by Pillar of Flame that dies this turn will be exiled even if it wasn't the target of Pillar of Flame (because the damage was redirected somehow). If the target creature isn't dealt damage (most likely because the damage was prevented), it won't be exiled if it dies that turn."),
  (15647, "A creature dealt damage by Pillar of Flame will be exiled no matter why the creature would die that turn. It could have its toughness reduced to 0 or less or be destroyed by another spell or ability."),
  (15648, "A creature or planeswalker spell that can't be countered is a legal target for No Escape. The spell won't be countered when No Escape resolves, but you'll still scry 1."),
  (15649, "A creature that's a Wolf or Werewolf enters the battlefield with one +1/+1 counter if it would otherwise enter with no +1/+1 counters."),
  (15650, "A creature that's both a Wolf and a Werewolf gets only +1/+1 from Nightpack Ambusher's ability."),
  (15651, "A creature that's both a Wolf and a Werewolf receives only one additional +1/+1 counter from Arlinn's ability."),
  (15652, "A creature with lifelink dealing combat damage is a single life-gaining event. For example, if two creatures you control with lifelink deal combat damage at the same time, the ability will trigger twice. However, if a single creature with lifelink deals combat damage to multiple creatures, players, and/or planeswalkers at the same time (perhaps because it has trample or was blocked by more than one creature), the ability will trigger only once."),
  (15653, "A game that restarts immediately ends the preceding game. The players in that game then immediately begin a new game. No player wins, loses, or draws the original game as a result of Karn's ability."),
  (15654, "A land that becomes a creature because of Avalanche Caller's activated ability will retain any other supertypes, card types, subtypes, and abilities it had. In particular, it will be a snow creature land."),
  (15655, "A permanent that's both an artifact and an enchantment is only counted once."),
  (15656, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect].\" Some keyword abilities are activated abilities and will have colons in their reminder text. Triggered abilities (starting with \"when,\" \"whenever,\" or \"at\") are unaffected by the last ability of Edifice of Authority. Notably, exerting a creature isn't an activated ability."),
  (15657, "Activating Frostpeak Yeti's ability after it's already been blocked won't cause it to become unblocked."),
  (15658, "Activating the last ability of Alchemist's Vial targeting a creature that's already attacking or blocking won't cause that creature to stop attacking or blocking. It will prevent that creature from attacking or blocking in any additional combat phases the turn may have (although this is unusual)."),
  (15659, "Activating the last ability of Aquatic Incursion after a Merfolk has become blocked won't cause it to become unblocked."),
  (15660, "After the creature returns to the battlefield, it will be a new object with no connection to the creature that was exiled. It won't be in combat or have any additional abilities it may have had before it was exiled. Any +1/+1 counters on it or Auras attached to it are removed, and any Equipment will no longer be attached."),
  (15661, "After the enchanted creature is exiled, Caught in the Brights is put into its owner's graveyard."),
  (15662, "After the pregame procedure is complete but before the new game's first turn, Karn's ability finishes resolving and the cards left in exile are put onto the battlefield. If this causes any triggered abilities to trigger, those abilities are put onto the stack at the beginning of the first upkeep step."),
  (15663, "All Wolves you control are tapped as part of the activated ability's effect, not as a cost. Players may respond by attempting to tap or untap Wolves, or to create or remove them."),
  (15664, "Although players may respond to the activated ability, they can't respond to the paying of its activation cost. The creature card will already be exiled by the time anyone can respond."),
  (15665, "Although the tokens are attacking, they were never declared as attacking creatures (for purposes of abilities that trigger whenever a creature attacks, for example)."),
  (15666, "Although the tokens are attacking, they were never declared as attacking creatures (for the purposes of abilities that trigger whenever a creature attacks, for example)."),
  (15667, "An ability that triggers whenever you gain life \"for the first time each turn\" won't trigger if you gain life during a turn before the permanent with that ability is on the battlefield, even if you gain life again later in the turn."),
  (15668, "An artifact creature gains indestructible in addition to getting +2/+2, not instead of it."),
  (15669, "Anointer of Valor's triggered ability triggers when any creature attacks any player or planeswalker."),
  (15670, "Any creature you control that can't be targeted by the copied ability (due to protection abilities, targeting restrictions, or any other reason) is just ignored. No copy is created for that creature."),
  (15671, "Any effects that modify the target creature's power and/or toughness without setting them to a specific number or value will apply after its base power and toughness are set, regardless of the order in which those effects were created. The same is true of counters that modify its power and toughness."),
  (15672, "Any enters-the-battlefield abilities of the copied creature will trigger when Mirror Image enters the battlefield. Any \"as [this creature] enters the battlefield\" or \"[this creature] enters the battlefield with\" abilities of the chosen creature will also work."),
  (15673, "Any enters-the-battlefield abilities of the copied creature will trigger when Pirated Copy enters the battlefield. Any \"as [this creature] enters the battlefield\" or \"[this creature] enters the battlefield with\" abilities of the chosen creature will also work."),
  (15674, "Any enters-the-battlefield abilities of the copied creature will trigger when the token enters the battlefield. Any \"as [this permanent] enters the battlefield\" or \"[this permanent] enters the battlefield with\" abilities of the copied creature card will also work."),
  (15675, "Any loyalty counters on Sarkhan when his first ability resolves will remain on him while he's a creature. Because he's not a planeswalker at this time, damage dealt to him won't cause those counters to be removed."),
  (15676, "Any permanents put onto the battlefield with Karn's ability that entered the battlefield tapped will untap during their controller's first untap step."),
  (15677, "Any spell you cast will be copied if you pay the cost, not just one that requires targets."),
  (15678, "As Warcry Phoenix returns to the battlefield because of its triggered ability, you choose which opponent or opposing planeswalker it's attacking. It doesn't have to attack the same opponent or opposing planeswalker as your other attacking creatures."),
  (15679, "As each ability resolves, the amount of life you gain is equal to the appropriate creature's current toughness (if it's somehow still on the battlefield), or its toughness as it last existed on the battlefield (in all other cases)."),
  (15680, "As long as Revenant is in your graveyard, its ability will count itself."),
  (15681, "As long as Shambling Suit is on the battlefield, its ability will count itself, so it'll be at least 1/3."),
  (15682, "Assembly-Worker's ability can target any creature with the Assembly-Worker subtype, not only creatures named Assembly-Worker."),
  (15683, "Assuming the ferocious ability applies, if just the creature you control is an illegal target when Savage Punch tries to resolve, it won't get +2/+2 until end of turn. If the creature you control is a legal target but the creature you don't control isn't, the creature you control will get +2/+2 until end of turn."),
  (15684, "Banefire can be targeted by spells that try to counter it regardless of what the value of X is. If X is 5 or more, those spells will still resolve, but the part of their effect that would counter Banefire won't do anything. Any other effects those spells have will work as normal."),
  (15685, "Barrin's last ability checks the entire turn, even before Barrin was on the battlefield."),
  (15686, "Battle Squadron's last ability applies in all zones. While it's on the battlefield, it counts itself, so it'll be at least 1/1."),
  (15687, "Because damage remains marked on a creature until it's removed as the turn ends, nonlethal damage dealt to other Wolves and Werewolves you control may become lethal if Nightpack Ambusher leaves the battlefield during that turn."),
  (15688, "Because damage remains marked on a creature until the damage is removed as the turn ends, nonlethal damage dealt to the target creature may become lethal once its base toughness becomes 4."),
  (15689, "Because the effect of Destructive Tampering's second mode doesn't change the characteristics of any permanents, the set of creatures affected by it is constantly updated. Creatures without flying that enter the battlefield later in the turn won't be able to block."),
  (15690, "Being a Pirate and having the granted ability are part of the copiable values of Pirated Copy. If another creature enters the battlefield as or becomes a copy of Pirated Copy, it will copy whatever Pirated Copy is copying, be a Pirate in addition to its other types, and have \"Whenever this creature or another creature with the same name deals combat damage to a player, you draw a card.\""),
  (15691, "Blessed Spirits's ability will resolve before the enchantment spell that caused it to trigger."),
  (15692, "Bogardan Dragonheart doesn't lose any abilities when it becomes a Dragon."),
  (15693, "Bogardan Dragonheart's ability overwrites all previous effects that set its creature types, power, and/or toughness to specific values. Other effects that set these characteristics to specific values that start to apply after the ability resolves will overwrite that part of this effect."),
  (15694, "Broken Bond's effect doesn't count as playing a land. It can put a land card onto the battlefield even if you've already played your land for the turn."),
  (15695, "Can target itself."),
  (15696, "Cards that are put into your graveyard can be returned to your hand by the emblem's ability even if they were never in your hand."),
  (15697, "Chandra's last ability targets the player, not their creatures. A creature with hexproof may be dealt damage this way."),
  (15698, "Check the sacrificed creature's toughness as it last existed on the battlefield to determine how many Wolves you put onto the battlefield."),
  (15699, "Chillerpillar gaining flying after it becomes blocked won't remove the blocking creature from combat or cause Chillerpillar to become unblocked."),
  (15700, "Count the number of creatures you control as Outnumber resolves to determine how much damage Outnumber deals."),
  (15701, "Crippling Chill can target a creature that's already tapped. It still won't untap during its controller's next untap step."),
  (15702, "Damage dealt to an opponent causes that player to lose that much life."),
  (15703, "Deathbringer Regent's last ability destroys all creatures except Deathbringer Regent, including the five other creatures required for the ability to have an effect."),
  (15704, "Deciding to have the targeted creature block doesn't force you to attack with Turntimber Basilisk that turn. If Turntimber Basilisk doesn't attack, the targeted creature is free to block whichever creature its controller chooses, or block no creatures at all."),
  (15705, "Destroying a blocking creature won't cause any of the creatures it was blocking to become unblocked. They won't deal combat damage to the defending player or planeswalker (unless they have trample)."),
  (15706, "Discarding a card is part of the cost to activate Rummaging Goblin's ability. If you don't have a card in your hand, you can't pay this part of the cost and you can't activate the ability."),
  (15707, "Dread Slaver will return if it somehow dealt damage to itself and then dies."),
  (15708, "Each creature with lifelink dealing combat damage causes a separate life-gaining event. For example, if two creatures you control with lifelink deal combat damage at the same time, Ajani's Pridemate's ability will trigger twice. However, if a single creature you control with lifelink deals combat damage to multiple creatures, players, and/or planeswalkers at the same time (perhaps because it has trample or was blocked by more than one creature), the ability will trigger only once."),
  (15709, "Each of the three targets must be different. If there aren't three different legal targets available, you can't cast the spell."),
  (15710, "Each opponent only has to attack you or a planeswalker you control with one creature total, not one creature for you and one for each planeswalker you control. Other creatures are free to attack other players or other planeswalkers, or to not attack at all."),
  (15711, "Each time a creature dies, check whether Dread Slaver had dealt any damage to it at any time during that turn. If so, Dread Slaver's ability will trigger. It doesn't matter who controlled the creature or whose graveyard it was put into."),
  (15712, "Edifice of Authority can't be used to undo an attack or block once it has been declared. Its abilities must be activated no later than the beginning of combat step to stop a creature from attacking, and no later than the declare attackers step to stop a creature from blocking."),
  (15713, "Effects that cause you to lose life aren't prevented."),
  (15714, "Effects that increase or decrease costs are applied after you choose the value of X, and will not impact the results of the spell."),
  (15715, "Effects that modify Bogardan Dragonheart's power or toughness (such as the effects of Force of Virtue or Giant Growth) will apply no matter when they started to take effect. The same is true for counters that change its power or toughness (such as +1/+1 counters)."),
  (15716, "Effects that modify the target creature's power and/or toughness, such as the effect of Giant Growth or Glorious Anthem, will apply to the creature no matter when they started applying. The same is true for counters that affect the target creature's power and toughness and effects that switch its power and toughness."),
  (15717, "Eidolon of Rhetoric will look at the entire turn to see if a player has cast a spell yet that turn, even if Eidolon of Rhetoric wasn't on the battlefield when that spell was cast. Specifically, you can't cast Eidolon of Rhetoric and then cast another spell that turn."),
  (15718, "Emiel's second ability triggers whenever any creature other than itself enters the battlefield under your control, including those returned by its first ability."),
  (15719, "Engulfing Slagwurm's ability triggers and resolves during the declare blockers step. Creatures destroyed this way will not deal combat damage."),
  (15720, "Even if the ability of an attacking Engulfing Slagwurm destroys each creature blocking it, Engulfing Slagwurm won't deal combat damage to the player or planeswalker it's attacking unless it somehow gains trample."),
  (15721, "Even when it is on a creature, Treasure is an artifact type and not a creature type. Similarly, Dog is always a creature type and not an artifact type."),
  (15722, "Eyekite's effect applies even if you drew two or more cards only before Eyekite entered the battlefield."),
  (15723, "Feast on the Fallen checks only if an opponent lost life during the turn, not whether that player's life total decreased over the course of the turn. For example, if an opponent lost 2 life and then gained 8 life last turn, Feast on the Fallen's ability will trigger."),
  (15724, "Feast on the Fallen looks at the entire previous turn to determine whether its ability triggers or not. It doesn't matter whether Feast on the Fallen was on the battlefield when the opponent lost life."),
  (15725, "Ferocious abilities of instants and sorceries that don't use the word \"instead\" will provide an additional effect if you control a creature with power 4 or greater as they resolve."),
  (15726, "For Emancipation Angel's triggered ability, the permanent to return is chosen as the ability resolves. No player may take actions between the time you choose the permanent and the time it's returned to its owner's hand."),
  (15727, "Forced Worship's activated ability may only be activated if Forced Worship is on the battlefield. If it's no longer on the battlefield when the ability resolves, the ability has no effect."),
  (15728, "Frontier Mastodon's ferocious ability checks if you control a creature with power 4 or greater as Frontier Mastodon enters the battlefield. Because Frontier Mastodon isn't on the battlefield at this time, it won't count itself."),
  (15729, "Gaining control of a creature doesn't cause you to gain control of any Auras or Equipment attached to it. They'll remain attached, but an Aura's effect that affects \"you\" still affects its controller rather than you, the controller of an Equipment can activate its equip ability during their next main phase, and so on."),
  (15730, "Gideon, Champion of Justice's power and toughness are set to the number of loyalty counters on him when his second ability resolves. They won't change later in the turn if the number of loyalty counters on him changes."),
  (15731, "Gideon, Champion of Justice's second ability causes him to become a creature with the creature types Human and Soldier. He remains a planeswalker with the planeswalker type Gideon. (He also retains any other card types or subtypes he may have had.) Each subtype is correlated to the proper card type: Gideon is just a planeswalker type (not a creature type), and Human and Soldier are just creature types (not planeswalker types)."),
  (15732, "Goblin Warchief's effect reduces only generic mana in the cost of Goblin spells you cast. For example, it doesn't reduce the cost of Skirk Prospector below {R}."),
  (15733, "Golem Artisan can be the target of its own abilities."),
  (15734, "If Aerial Modification becomes unattached from a Vehicle that's attacking or blocking, that Vehicle will be removed from combat unless another effect (such as its crew ability) is also making it a creature."),
  (15735, "If Arlinn leaves the battlefield before her last ability resolves, most likely because she only had 2 loyalty when you activated the ability, the Wolf token won't enter the battlefield with a +1/+1 counter."),
  (15736, "If Bag of Holding is moved to exile when you sacrifice it (most likely due to Leyline of the Void's effect), it remains in exile. It won't be returned to your hand."),
  (15737, "If Bag of Holding leaves the battlefield, the items it contained are exiled forever (and, perhaps, scattered throughout the Astral Plane). If the same Bag of Holding card returns to the battlefield, it's considered a new object without access to the cards stored by the old object."),
  (15738, "If Berg Strider enters the battlefield without being cast, no mana was spent to cast it. The enters-the-battlefield ability may still tap the target, but that permanent won't be stopped from untapping during its controller's next untap step."),
  (15739, "If Bloodhaze Wolverine gains first strike after first-strike combat damage has been dealt, it will just deal regular combat damage."),
  (15740, "If Bristling Boar gains menace, it can't be blocked at all."),
  (15741, "If Caught in the Brights leaves the battlefield in response to its triggered ability, the resolving ability will exile the creature Caught in the Brights was enchanting as it left the battlefield."),
  (15742, "If Chandra's Pyrohelix targets two creatures and one becomes an illegal target, the remaining target is dealt 1 damage, not 2."),
  (15743, "If Clockwork Hydra leaves the battlefield while its trigger is on the stack, you can't remove a +1/+1 counter from it, so it won't deal damage."),
  (15744, "If Dread Slaver and a creature it was blocking or blocked by both die in combat, Dread Slaver's ability will trigger."),
  (15745, "If Emancipation Angel is still on the battlefield as its triggered ability resolves, you may return Emancipation Angel itself."),
  (15746, "If Engulfing Slagwurm's ability resolves and the other creature is not destroyed (perhaps because it has already left the battlefield or it regenerates), you'll still gain life equal to that creature's toughness."),
  (15747, "If Gideon, Champion of Justice becomes a creature due to his second ability, that doesn't count as having a creature enter. Gideon was already on the battlefield; he only changed his types. Abilities that trigger whenever a creature enters won't trigger."),
  (15748, "If Gideon, Champion of Justice becomes a creature the same turn he enters, you can't attack with him or use any of his {T} abilities (if he gains any)."),
  (15749, "If Hydra's Growth leaves the battlefield before its enters-the-battlefield triggered ability resolves, the creature it last enchanted before it left gets the +1/+1 counter."),
  (15750, "If Iridescent Hornbeetle leaves the battlefield before your end step, its ability won't trigger at all. You won't create any tokens."),
  (15751, "If Kiki-Jiki's ability creates multiple tokens due to a replacement effect (such as the one Doubling Season creates), you'll sacrifice each of them."),
  (15752, "If Marit Lage's Slumber leaves the battlefield before its last ability resolves, you won't be able to sacrifice it, so you won't create Marit Lage."),
  (15753, "If Mire Blight's ability triggers, the creature it was enchanting at that time is the one that will be destroyed when the ability resolves. It doesn't matter if Mire Blight leaves the battlefield or somehow becomes attached to another creature by that time."),
  (15754, "If Mirror Image somehow enters the battlefield at the same time as another creature, it can't become a copy of that creature. You may choose only a creature that's already on the battlefield."),
  (15755, "If Ninth Bridge Patrol is dealt lethal damage at the same time as another creature you control, it won't receive a counter from its ability in time to save it."),
  (15756, "If Ob Nixilis leaves the battlefield before his last ability resolves, most likely because he only had 2 loyalty when you activated the ability, his first ability won't exist to trigger when the creature's controller draws two cards."),
  (15757, "If Ornery Dilophosaur's power is raised to 4 or greater, its ability triggers when it attacks."),
  (15758, "If Pirated Copy doesn't enter the battlefield as a creature (such as by copying an artifact or land that became a creature), it doesn't become a Pirate, though it still has the granted triggered ability. It won't become a Pirate even if it later turns into a creature from another effect."),
  (15759, "If Pirated Copy somehow enters the battlefield at the same time as another creature, Pirated Copy can't become a copy of that creature. You may choose only a creature that's already on the battlefield."),
  (15760, "If Revenant is dealt lethal damage at the same time as another creature you control, both die at the same time. The other creature won't die in time to raise Revenant's toughness."),
  (15761, "If Sarkhan, the Dragonspeaker becomes a creature due to his first ability, that doesn't count as having a creature enter the battlefield. Sarkhan was already on the battlefield; he only changed his types. Abilities that trigger whenever a creature enters the battlefield won't trigger."),
  (15762, "If Skirsdag Supplicant's ability causes each player's life total to become 0 or less, the game ends in a draw."),
  (15763, "If Turntimber Basilisk's landfall ability triggers multiple times during the same turn, you can have multiple creatures block it that turn if able."),
  (15764, "If Warcry Phoenix enters the battlefield attacking, it wasn't declared as an attacking creature that turn. Abilities that trigger when a creature attacks won't trigger."),
  (15765, "If Weapon Rack has left the battlefield or has no +1/+1 counters on it by the time its activated ability resolves, you won't put a +1/+1 counter on the target creature. If the creature becomes an illegal target or can't have a +1/+1 counter put onto it for some other reason, you won't remove a +1/+1 counter from Weapon Rack."),
  (15766, "If Wicked Guardian leaves the battlefield before its triggered ability resolves, you may still have it deal 2 damage to another creature you control and draw a card."),
  (15767, "If Winter's Rest is destroyed while its enters-the-battlefield triggered ability is on the stack, the creature that it enchanted is tapped as that ability resolves."),
  (15768, "If a card in exile has {X} in its mana cost, X is considered to be 0."),
  (15769, "If a copied creature is a token that isn't a copy of something else, the copy copies the original characteristics of that token as stated by the effect that created it."),
  (15770, "If a copied creature is copying something else, the token you create will use the copiable values of the target creature. In most cases, it will just be a copy of whatever that creature is copying."),
  (15771, "If a copy is created, you control the copy. That copy is created on the stack, so it's not \"cast.\" Abilities that trigger when a player casts a spell won't trigger. The copy will then resolve like a normal spell, after players get a chance to cast spells and activate abilities."),
  (15772, "If a creature enters the battlefield under your control with +1/+1 counters on it, Iridescent Hornbeetle's ability counts those counters."),
  (15773, "If a creature isn't able to attack you or a planeswalker you control for any reason (such as being tapped as its controller's declare attackers step begins or being affected by \"summoning sickness\"), that creature doesn't have to attack. If no creatures a player controls are able to attack you or a planeswalker you control, Trove of Temptation's requirement has no effect during that combat. If there's a cost associated with having a creature attack, its controller isn't forced to pay that cost, so it doesn't have to attack in that case either."),
  (15774, "If a creature the defending player controls can't block the target creature for any reason (such as being tapped), then it doesn't block that creature. If there's a cost associated with having a creature block the attacking creature, the defending player isn't forced to pay that cost, so it doesn't have to block in that case either."),
  (15775, "If a creature token is exiled this way, it will cease to exist and won't return to the battlefield."),
  (15776, "If a creature was dealt damage but regenerated (which removes all damage from it), it will still be a legal target for the second mode of the triggered ability."),
  (15777, "If a creature without a +1/+1 counter on it becomes the target of a spell an opponent controls, putting a +1/+1 counter on it after that won't cause Swarm Shambler's middle ability to trigger."),
  (15778, "If a land card is exiled this way, you can play that land card until end of turn if you have any available land plays."),
  (15779, "If a permanent enters the battlefield as a copy of Sarkhan after his first ability has resolved, the copy will be a Sarkhan planeswalker. It will enter the battlefield with four loyalty counters, no matter how many loyalty counters are on the original Sarkhan. You'll then find yourself in the same situation described above."),
  (15780, "If a permanent wasn't put into your hand from the battlefield before your end step begins, Barrin's ability doesn't trigger at all."),
  (15781, "If a planeswalker you control is also a creature (most likely because it's Gideon), it will be counted twice as Ajani's first ability resolves."),
  (15782, "If a player leaves the game, all cards that player owns leave as well. If you leave the game, the permanents you control from Karn's ability are exiled."),
  (15783, "If a spell or ability causes you to put cards into your hand without specifically using the word \"draw,\" Eyekite's effect doesn't count them."),
  (15784, "If a spell targets a creature you control with a +1/+1 counter on it more than once, Swarm Shambler's ability triggers only once."),
  (15785, "If a token is returned to your hand, it's put there before it ceases to exist."),
  (15786, "If a token you control is exiled this way, it will cease to exist and won't return to the battlefield."),
  (15787, "If an Equipment becomes an artifact creature, it usually can't be attached to another creature. If it was attached to a creature, it becomes unattached."),
  (15788, "If an ability has multiple targets, but it's targeting Agrus Kos with all of them, the last ability triggers. In that case, each of the copies will also target only one of those creatures."),
  (15789, "If an effect allows you to cast Multiple Choice without paying its mana cost, you must choose 0 as the value of X. Cheating on tests is frowned upon."),
  (15790, "If an effect instructs you to draw multiple cards, Jace's first ability triggers after you draw whichever is the second one for the turn (if any). You choose a target for the ability after you've drawn all of the cards."),
  (15791, "If an effect refers to a Treasure, it means any Treasure artifact, not just a Treasure artifact token."),
  (15792, "If an enchantment creature enters the battlefield under your control, Pious Wayfarer's ability can target it."),
  (15793, "If another creature becomes a copy of, or enters the battlefield as a copy of, the token, that creature will copy the creature card the token is copying, except it will also have haste. However, you won't sacrifice the new copy at the beginning of the next end step."),
  (15794, "If another creature dies at the same time as Spiteful Prankster, Spiteful Prankster's last ability triggers for that creature."),
  (15795, "If another player gains control of either Murder Investigation or the enchanted creature (but not both), Murder Investigation will be enchanting an illegal permanent. The Aura will be put into its owner's graveyard as a state-based action."),
  (15796, "If damage that can't be prevented is dealt to Gideon, Champion of Justice after his second ability has resolved, that damage will have all applicable results: specifically, the damage is marked on Gideon (since he's a creature) and that damage causes that many loyalty counters to be removed from him (since he's a planeswalker). Even though he has indestructible, if Gideon, Champion of Justice has no loyalty counters on him, he's put into his owner's graveyard as a state-based action."),
  (15797, "If each creature the defending player controls can't block for any reason (such as being tapped), then Gaea's Protector isn't blocked. If there's a cost associated with blocking Gaea's Protector, the defending player isn't forced to pay that cost, so it doesn't have to be blocked in that case either."),
  (15798, "If each creature the defending player controls can't block for any reason (such as being tapped), then the affected creature isn't blocked. If there's a cost associated with blocking the affected creature, the defending player isn't forced to pay that cost, so it doesn't have to be blocked in that case either."),
  (15799, "If either or both targets are illegal when Pounce tries to resolve, no creature will deal or be dealt damage."),
  (15800, "If either target is an illegal target as Go for Blood resolves, no creature will deal or be dealt damage."),
  (15801, "If either target is an illegal target as Prey Upon resolves, no creature will deal or be dealt damage."),
  (15802, "If either target is an illegal target when Savage Punch tries to resolve, neither creature will deal or be dealt damage."),
  (15803, "If either target is an illegal target when Swift Kick tries to resolve, neither creature will deal or be dealt damage."),
  (15804, "If its target is illegal by the time Banefire tries to resolve, the spell isn't countered, but it doesn't resolve. The target won't be dealt damage."),
  (15805, "If just the creature you control is an illegal target when Swift Kick tries to resolve, it won't get +1/+0 until end of turn. If the creature you control is a legal target but the creature you don't control isn't, the creature you control will get +1/+0 until end of turn."),
  (15806, "If more than one non-Human creature enters the battlefield at the same time, Sage of the Falls's ability triggers that many times. You'll resolve the abilities one at a time—you won't draw that many cards at once and then discard that many cards."),
  (15807, "If multiple sources deal damage to Nested Ghoul simultaneously (because it was blocked by multiple creatures, for example), the ability will trigger for each source dealing damage to Nested Ghoul."),
  (15808, "If one or two of Cone of Flame's targets are illegal when it resolves, you can't change how much damage will be dealt to the remaining legal targets."),
  (15809, "If permanents you control become untapped during your untap step, Wake Thresher's ability will trigger that many times. However, since no player gets priority during the untap step, those abilities wait to be put on the stack until your upkeep starts. At that time, all your \"beginning of upkeep\" triggers will also trigger. You can put them and Wake Thresher's abilities on the stack in any order."),
  (15810, "If some of the targets become illegal for Kuldotha Flamefiend's ability, the original division of damage still applies, but the damage that would have been dealt to illegal targets isn't dealt at all. If all of the targets become illegal, you can't sacrifice an artifact."),
  (15811, "If the ability that's copied has an X whose value was determined as it was put on the stack, the copies have the same value of X."),
  (15812, "If the ability that's copied is modal (that is, it says \"Choose one —\" or the like), the copies will have the same mode. Their controller can't choose a different one."),
  (15813, "If the artifact was already a creature, its base power and toughness will each become 5. This overwrites any previous effects that set the creature's base power and toughness to specific values. Any power- or toughness-setting effects that start to apply after Skilled Animator's ability resolves will overwrite this effect."),
  (15814, "If the chosen creature is a token, Mirror Image copies the original characteristics of that token as stated by the effect that put the token onto the battlefield. Mirror Image doesn't become a token in this case."),
  (15815, "If the chosen creature is a token, Pirated Copy copies the original characteristics of that token as stated by the effect that put the token onto the battlefield. Pirated Copy is not a token, even when copying one."),
  (15816, "If the chosen creature is copying something else (for example, if the chosen creature is another Mirror Image), then Mirror Image enters the battlefield as whatever the chosen creature copied."),
  (15817, "If the chosen creature is copying something else, then Pirated Copy enters the battlefield as whatever the chosen creature is copying. It will also be a Pirate and have the granted ability."),
  (15818, "If the chosen target is an illegal target by the time Clockwork Hydra's triggered ability tries to resolve, the ability doesn't resolve. You don't remove a counter from Clockwork Hydra."),
  (15819, "If the copied artifact is a token, the token created with Cogwork Assembler copies the original characteristics of that token as stated by the effect that that created that token."),
  (15820, "If the copied spell is modal (that is, it says \"Choose one –\" or the like), the copy will have the same mode. You can't choose a different one."),
  (15821, "If the creature an opponent controls survives the fight but would die later in the turn for another reason, it will be exiled instead, whether your creature dealt it damage or not."),
  (15822, "If the creature this Aura would enchant is an illegal target by the time Winter's Rest resolves, the entire spell doesn't resolve. It won't enter the battlefield, so its ability won't trigger."),
  (15823, "If the creature you control becomes an illegal target (perhaps due to being destroyed by another spell or ability), Unnatural Aggression will resolve, but the target creature an opponent controls will neither deal nor receive any damage. If that creature would die later in the turn for another reason, it will be exiled instead."),
  (15824, "If the damage Wicked Guardian deals is prevented (perhaps because you chose for it to deal 2 damage to a creature with protection from black), you still draw a card."),
  (15825, "If the enchanted creature can't attack for any reason (such as being tapped or having come under that player's control that turn), then it doesn't attack. If there's a cost associated with having it attack, the player isn't forced to pay that cost, so it doesn't have to attack in that case either."),
  (15826, "If the entering creature is a Unicorn, you still have to pay {(g/w)} to put two +1/+1 counters on it."),
  (15827, "If the equipped creature becomes blocked by multiple creatures, Infiltration Lens's ability triggers that many times."),
  (15828, "If the first ability doesn't resolve (perhaps because the target opponent is an illegal target when the ability tries to resolve), you won't put any additional loyalty counters on Gideon, although the loyalty counter you put on him to activate the ability will remain."),
  (15829, "If the revealed card is a land, you can play it only if it's your turn and you haven't yet played a land this turn."),
  (15830, "If the target artifact or enchantment is an illegal target by the time Broken Bond tries to resolve, the spell doesn't resolve. You won't put a land card onto the battlefield."),
  (15831, "If the target creature is an illegal target by the time Chandra's second ability resolves, the ability doesn't resolve. No player is dealt damage. Similarly, if the target player is an illegal target by the time Chandra's last ability resolves, no creatures are dealt damage."),
  (15832, "If the target creature is an illegal target by the time Consign to the Pit tries to resolve, the spell doesn't resolve. No player is dealt damage. If the target is legal but not destroyed (most likely because it has indestructible), its controller is dealt damage."),
  (15833, "If the target creature is an illegal target by the time Crashing Tide tries to resolve, the spell doesn't resolve. You won't draw a card."),
  (15834, "If the target creature is an illegal target by the time Fungal Infection tries to resolve, the spell doesn't resolve. You won't create a Saproling token."),
  (15835, "If the target creature is an illegal target by the time Mantle of Tides's triggered ability tries to resolve, the ability won't resolve. Mantle of Tides remains attached to what it was attached to or remains unattached if it wasn't attached."),
  (15836, "If the target creature is an illegal target by the time Master of the Wild Hunt's ability tries to resolve, the ability doesn't resolve. You won't tap your Wolves, and nothing will deal or be dealt damage."),
  (15837, "If the target creature is an illegal target by the time Ob Nixilis's last ability tries to resolve, the ability doesn't resolve. No player draws two cards. If the target is legal but not destroyed (most likely because it has indestructible), its controller does draw two cards."),
  (15838, "If the target creature is an illegal target by the time Phalanx Tactics tries to resolve, the spell won't resolve. No creatures get +1/+1."),
  (15839, "If the target creature is an illegal target when Wicked Wolf's first ability tries to resolve, the ability doesn't resolve. If Wicked Wolf is no longer on the battlefield, the target creature won't deal or be dealt damage."),
  (15840, "If the target permanent becomes an illegal target, Leave in the Dust doesn't resolve and none of its effects happen. You won't draw a card."),
  (15841, "If the target permanent is an illegal target by the time Perilous Voyage resolves, the entire spell doesn't resolve. You won't scry."),
  (15842, "If the targeted creature is an illegal target by the time Feast of Blood resolves, the entire spell doesn't resolve. You don't gain life."),
  (15843, "If the targeted permanent or player is an illegal target by the time Goblin Artillery's ability would resolve, the entire ability doesn't resolve. You won't be dealt any damage."),
  (15844, "If there are no Knights to attach Shining Armor to when it enters the battlefield, it simply remains unattached."),
  (15845, "If there are no creatures to attach Rosethorn Halberd to when it enters the battlefield, it simply remains unattached."),
  (15846, "If there's a land card or Elf card in your graveyard, you must return one. You can't choose not to in order to draw a card."),
  (15847, "If you activate Tamiyo's third ability when she has eight loyalty counters on her, she'll be put into your graveyard before the emblem is created. She won't return to your hand."),
  (15848, "If you cast Ignite the Future from a zone other than a graveyard, you must pay the mana cost or an alternative cost for each spell cast this way. If you cast Ignite the Future from a graveyard, you may choose to cast each spell for its mana cost, an alternative cost, or without paying its mana cost."),
  (15849, "If you cast a card \"without paying its mana cost,\" you can't choose to cast it for any alternative costs and not pay that cost. You can, however, pay additional costs. If the card has any mandatory additional costs, such as that of Momentous Fall, you must pay those to cast the card."),
  (15850, "If you cast a creature spell that enters the battlefield as a copy of Deathbringer Regent, the enters-the-battlefield ability will trigger (assuming the \"five or more other creatures\" requirement is also met)."),
  (15851, "If you cast a spell \"without paying its mana cost,\" you can't choose to cast it for any alternative costs. You can, however, pay additional costs, such as kicker costs. If the card has any mandatory additional costs, such as that of Tormenting Voice, those must be paid to cast the card."),
  (15852, "If you cast a spell that was countered, Nightpack Ambusher's last ability doesn't trigger."),
  (15853, "If you cast this as normal during your main phase, it will enter the battlefield and you'll receive priority. If no abilities trigger because of this, you can activate its ability immediately, before any other player has a chance to remove it from the battlefield."),
  (15854, "If you choose a target creature and it's an illegal target by the time Scale the Heights tries to resolve, the spell doesn't resolve. You don't gain life, draw a card, or get to play an additional land."),
  (15855, "If you choose the second mode and the chosen target is an illegal target by the time Dread Presence's triggered ability tries to resolve, the ability doesn't resolve. You won't gain 2 life, and the ability won't change to the first mode."),
  (15856, "If you choose to have the targeted creature block but that creature isn't able to block Turntimber Basilisk (for example, because the targeted creature can block only creatures with flying), the requirement to block does nothing. The targeted creature is free to block whichever creature its controller chooses, or block no creatures at all."),
  (15857, "If you choose to pay {3}, a second triggered ability triggers. Players may respond to that reflexive triggered ability before the +1/+1 counter is put on the creature."),
  (15858, "If you control any tapped lands as Martyr's Soul enters the battlefield, its last ability doesn't trigger at all. If you control any tapped lands as the ability resolves, you won't put two +1/+1 counters on Martyr's Soul."),
  (15859, "If you control at least one artifact as Artificer's Epiphany resolves, you can't discard a card, even if you want to."),
  (15860, "If you control more than one Bag of Holding, you choose which one will hold the discarded card. Other Bags of Holding can't return that card."),
  (15861, "If you control zero artifacts, Welding Sparks deals 3 damage to the target creature."),
  (15862, "If you cycle Yidaro but it isn't in your graveyard as the triggered ability resolves, you can't put it onto the battlefield or shuffle it into your library. You'll still shuffle your library if you haven't cycled Yidaro four times this game."),
  (15863, "If you discard a card but that card is not in your graveyard as Bag of Holding's first ability resolves, that card remains wherever it has moved."),
  (15864, "If you don't actually sacrifice the Goblin (because it was removed from the battlefield before the ability resolved, for example), no damage is dealt."),
  (15865, "If you don't control a creature with power 4 or greater immediately after Ornery Dilophosaur attacks, its ability doesn't trigger. If you don't control one as the ability resolves, it has no effect. It doesn't have to be the same creature at both times, however."),
  (15866, "If you don't control ten or more snow permanents as your upkeep begins, the last ability won't trigger. No player may take any actions during a turn before the turn's upkeep begins."),
  (15867, "If you don't control ten snow permanents as the last ability resolves, you can't sacrifice Marit Lage's Slumber."),
  (15868, "If you don't control three or more creatures that share a creature type immediately after Littjara Kinseekers enters the battlefield, its ability doesn't trigger. If you don't control three or more as the ability resolves, you won't put a +1/+1 counter on Littjara Kinseekers or scry 1. The three shared-type creatures you control when the ability resolves don't have to be the same three you controlled when the ability triggered."),
  (15869, "If you don't play some or all of the exiled cards, those cards remain in exile."),
  (15870, "If you don't play the exiled card you chose, it remains exiled. The card you didn't choose remains exiled whether you play the chosen card or not."),
  (15871, "If you don't play the exiled card, it remains exiled."),
  (15872, "If you don't play the exiled card, it remains in exile."),
  (15873, "If you exile a land card with the raid ability, you may play that land only if you have any available land plays. Normally, this means you can play the land only if you haven't played a land yet that turn."),
  (15874, "If you have more than one of these, each effect triggers separately."),
  (15875, "If you lose control of all of your other snow permanents, then control a new one, the effect of Winter's Rest will apply to the enchanted creature again."),
  (15876, "If you put a permanent onto the battlefield with Tezzeret's emblem's ability, any triggered abilities of that permanent that trigger during your end step won't trigger during that same end step."),
  (15877, "If you reveal a card with mana value 0, such as a land card, you won't draw any cards. Otherwise, the card you revealed will be the first card you draw."),
  (15878, "If you sacrifice the Ordeal in some other way, its last ability will trigger."),
  (15879, "If you wish to play the exiled card, you must play it while the last ability of Djinn of Wishes is resolving. You can't play it later in the turn. A spell cast this way may be cast at a time you normally wouldn't be able to cast a spell of that type, but other restrictions (such as \"Cast this spell only during combat\") are enforced."),
  (15880, "If your Engulfing Slagwurm blocks or becomes blocked by multiple creatures, its ability triggers that many times. Each trigger will be associated with a specific creature. You choose which order to have the abilities resolve."),
  (15881, "If your life total is brought to 0 or less at the same time that a creature is dealt lethal damage, you lose the game before Spiteful Prankster's ability goes on the stack."),
  (15882, "If, during the declare blockers step, a creature is tapped or is affected by a spell or ability that says it can't block, then it doesn't block. If there's a cost associated with having that creature block, its controller isn't forced to pay that cost. If the player doesn't, the creature doesn't block in that case either."),
  (15883, "Ignite the Future doesn't change when you can play the exiled cards. For example, if you exile a sorcery card, you can cast it only during your main phase when the stack is empty. If you exile a land card, you can play it only during your main phase and only if you have an available land play remaining."),
  (15884, "In a Commander game, each player puts their commander into the command zone before shuffling their deck, unless it was exiled with Karn. In that case, the commander remains in exile and will be put onto the battlefield when Karn's ability finishes resolving."),
  (15885, "In a Two-Headed Giant game, Ajani's last ability exiles permanents as long as your team's life total is greater than your team's starting life total by 15 or more life."),
  (15886, "In a Two-Headed Giant game, Blisterspit Gremlin's first ability causes the opposing team to lose 2 life."),
  (15887, "In a Two-Headed Giant game, Drannith Stinger's first ability causes the opposing team to lose 2 life."),
  (15888, "In a Two-Headed Giant game, Glint-Horn Buccaneer's triggered ability causes the opposing team to be dealt 1 damage twice."),
  (15889, "In a Two-Headed Giant game, Skirsdag Supplicant's ability causes each player to lose 2 life, so each team loses a total of 4 life."),
  (15890, "In a Two-Headed Giant game, Spear Spewer's ability causes each team to lose 2 life."),
  (15891, "In a Two-Headed Giant game, each of your two opponents must attack you or a planeswalker you control with at least one creature if able. Attacking your teammate or a planeswalker your teammate controls doesn't satisfy Trove of Temptation's requirement."),
  (15892, "In a Two-Headed Giant game, life gained by your teammate won't cause Ajani's Pridemate's ability to trigger, even though it will cause your team's life total to increase."),
  (15893, "In a multiplayer game, a player may lose the game at the same time that their creatures die. If so, Bone Picker's cost reduction applies."),
  (15894, "In a multiplayer game, any player who left the game before it was restarted with Karn's ability won't be involved in the new game."),
  (15895, "In most cases, the land that becomes a creature will remain colorless. If another effect caused the land to have one or more colors, the resulting creature land will retain those colors."),
  (15896, "Inner Demon's triggered ability affects only non-Demon creatures on the battlefield at the time it resolves. Creatures that enter the battlefield later in the turn won't get -2/-2. Unless Inner Demon leaves the battlefield before that ability resolves, the enchanted creature won't get -2/-2."),
  (15897, "Iridescent Hornbeetle's ability counts the number of +1/+1 counters you've put on your creatures, even if that happened before Iridescent Hornbeetle was on the battlefield, and even if those creatures are no longer on the battlefield or under your control (and, in some rare cases, even if those creatures aren't creatures anymore)."),
  (15898, "Iron Bully can be the target of its own ability."),
  (15899, "It doesn't matter who controlled the permanent when it was put into a graveyard."),
  (15900, "It used to make Butterfly tokens. Now it makes Insect tokens named Butterfly."),
  (15901, "Jace's first ability can trigger only once each turn. It doesn't matter whether Jace was on the battlefield when the first card was drawn."),
  (15902, "Karn's first and third abilities are linked. Similarly, Karn's second and third abilities are linked. Only non-Aura permanent cards exiled by either of Karn's first two abilities will remain in exile when the game restarts."),
  (15903, "Loyalty abilities are a type of activated ability, so Hold for Questioning will prevent an enchanted planeswalker's loyalty abilities being activated."),
  (15904, "Lys Alana Huntmaster's ability will resolve before the Elf spell that caused it to trigger."),
  (15905, "Magmatic Channeler gets just +3/+1 from its first ability, no matter how many instant and sorcery cards are in your graveyard beyond the fourth."),
  (15906, "Mire Blight's ability triggers when the enchanted creature is dealt any kind of damage, not just combat damage."),
  (15907, "Mirror Image copies exactly what was printed on the original creature (unless that creature is copying something else or is a token; see below). It doesn't copy whether that creature is tapped or untapped, whether it has any counters on it or any Auras and Equipment attached to it, or any non-copy effects that have changed its power, toughness, types, color, or so on."),
  (15908, "Monstrous isn't an ability that a creature has. It's just something true about that creature. If the creature stops being a creature, loses its abilities, or loses its +1/+1 counters, it will continue to be monstrous."),
  (15909, "Multiple Choice doesn't have any targets."),
  (15910, "Naga Vitalist checks the effects of all mana-producing abilities of lands you control, but it doesn't check their costs or legality. For example, Spire of Industry says \"{T}, Pay 1 life: Add one mana of any color. Activate only if you control an artifact.\" If you control Spire of Industry and Naga Vitalist, you can tap Naga Vitalist for any color of mana. It doesn't matter whether you control an artifact, whether you can pay 1 life, or whether Spire of Industry is untapped."),
  (15911, "Naga Vitalist doesn't care about any restrictions or riders your lands put on the mana they produce, such as the one Cavern of Souls has. It just cares about types of mana."),
  (15912, "Nested Ghoul's ability will trigger if a source with infect deals damage to it."),
  (15913, "Nightpack Ambusher looks at the entire turn to see if you have cast a spell, even if Nightpack Ambusher wasn't on the battlefield when that spell was cast. Notably, you won't get a Wolf token during your end step if you cast Nightpack Ambusher during your turn."),
  (15914, "Ninth Bridge Patrol's ability doesn't care where the creature went or whether it's a creature in its new zone. It may have died, been exiled, returned to your hand, and so on. It won't trigger if an object remains on the battlefield but ceases to be a creature. It won't trigger if a creature phases out."),
  (15915, "No actions taken in the game that was restarted apply to the new game. For example, if you were dealt damage by Stigma Lasher in the original game, the effect that states you can't gain life doesn't carry over to the new game."),
  (15916, "No player may take actions between the time the creature returns to the battlefield and the time you put a +1/+1 counter on it."),
  (15917, "No player may take actions between the time you choose which creature (if any) is dealt damage and the time you draw a card if you chose one."),
  (15918, "Once Jace's last ability has resolved, its effect applies even if Jace has left the battlefield."),
  (15919, "Once Ornery Dilophosaur's ability has resolved, it keeps +2/+2 for the rest of the turn even if you no longer control a creature with power 4 or greater."),
  (15920, "Once Sinuous Vermin has been legally blocked by one creature, activating the monstrosity ability to give it menace won't change or undo that block."),
  (15921, "Once Tome Anima has become blocked, it won't become unblocked if you draw a second card."),
  (15922, "Once Weapon Rack runs out of +1/+1 counters, it remains on the battlefield. You can activate its last ability, but it won't do anything."),
  (15923, "Once a creature legally blocks War-Name Aspirant, changing that creature's power to 1 or less won't change or undo that block."),
  (15924, "Once a player has announced that they are activating the ability of a creature, Edifice of Authority can't be used to undo it. Its last ability must be activated before the player activates that creature's ability. The player may respond to Edifice of Authority's ability with the target creature's ability if able."),
  (15925, "Once the ability triggers, it doesn't matter how many creatures are still attacking when the ability resolves."),
  (15926, "Once the exiled creature you control returns, it's considered a new object with no relation to the object that it was. Auras attached to the exiled creatures will be put into their owners' graveyards. Equipment attached to the exiled creatures will become unattached and remain on the battlefield. Any counters on the exiled creatures will cease to exist."),
  (15927, "Once you announce that you're activating the activated ability, no player may take actions until the ability has been paid for. Notably, opponents can't try to remove one of your creature cards to stop you from exiling it."),
  (15928, "Once you announce that you're casting Crashing Tide, players can't try to remove your Merfolk to make it lose flash until you're done casting it. If it loses flash after it's been cast, it will still resolve if able."),
  (15929, "Once you announce that you're casting Lookout's Dispersal, no player may take other actions until the spell's been paid for. Notably, players can't try to raise the spell's cost by removing your Pirates."),
  (15930, "Once you announce that you're casting a spell, no player may take actions until the spell has been paid for. Notably, opponents can't try to change by how much a relic's cost is reduced."),
  (15931, "One permanent is sacrificed each time an opponent's source deals damage to Michiko Konda's controller. The amount of damage doesn't matter."),
  (15932, "Only a Wolf creature tapped as part of the ability's effect can be dealt damage by the target creature."),
  (15933, "Only one +1/+1 counter will be put on the target creature no matter how much life was lost."),
  (15934, "Only one creature is required to block Gaea's Protector. Other creatures may also block it, and are free to block other creatures or not block at all."),
  (15935, "Only one creature is required to block the affected creature. Other creatures may also block it and are free to block other creatures or not block at all."),
  (15936, "Ornery Dilophosaur gets just +2/+2, no matter how many creatures you control with power 4 or greater."),
  (15937, "Packsong Pup gets only one +1/+1 counter as its first ability resolves, no matter how many other Wolf or Werewolf creatures you control."),
  (15938, "Permanents put onto the battlefield due to Karn's ability will have been under the starting controller's control continuously since the beginning of that player's first turn. Creatures among them can attack and their activated abilities with {T} in the cost can be activated."),
  (15939, "Pirated Copy copies exactly what was printed on the original creature and nothing more (unless that creature is copying something else or is a token; see below), except it will also be a Pirate and have the granted ability. It doesn't copy whether that creature is tapped or untapped, whether it has any counters on it or Auras attached to it, or any non-copy effects that have changed its power, toughness, types, color, and so on."),
  (15940, "Pirated Copy's ability doesn't target the creature."),
  (15941, "Players can only respond once Goblin Grenade has been cast and all its costs have been paid. No one can try and destroy the Goblin to prevent you from casting Goblin Grenade."),
  (15942, "Players can respond only after Demon of Catastrophes has been cast and all its costs have been paid. No one can try to destroy the creature you sacrificed to prevent you from casting this spell."),
  (15943, "Players can't move cards between their deck and sideboard before the new game."),
  (15944, "Players won't have any counters or emblems they had in the original game."),
  (15945, "Playing a card this way follows the normal rules for playing the card. You must pay its costs, and you must follow all applicable timing rules. For example, if one of the cards is a creature card, you can cast that card only during your main phase while the stack is empty."),
  (15946, "Quarry Beetle's ability doesn't count as playing a land. It can return a land card to the battlefield even if you've already played as many lands as able this turn."),
  (15947, "Roar of Challenge doesn't give any creatures the ability to block the target creature. It just forces those creatures that are already able to block the creature to do so."),
  (15948, "Rooting Moloch gives you permission to play the card as a land or cast it as a spell. You can't cycle the exiled card."),
  (15949, "Roots of Wisdom doesn't target any cards in graveyards. You may return a land card or an Elf card that was just milled or one that was already there."),
  (15950, "Say you activate Gideon, Champion of Justice's second ability, and then an opponent gains control of him before combat. You may have any of your creatures attack Gideon, Champion of Justice (since he's still a planeswalker). Then Gideon, Champion of Justice may block (since he's a creature). He may block any eligible attacking creature, including one that's attacking him! During combat, he behaves as an attacked planeswalker and/or a blocking creature, as appropriate. For example, he deals combat damage to any creatures he's blocking, but he doesn't deal combat damage to any unblocked creatures that are attacking him."),
  (15951, "Self-Assembler's ability can find any creature card with the Assembly-Worker subtype, not only creature cards named Assembly-Worker. Notably, it can't find Mishra's Factory."),
  (15952, "Shadowborn Demon's enters-the-battlefield ability is mandatory. If you control the only non-Demon creature, you must choose it as the target."),
  (15953, "Similarly, if an effect copies the creature spell that becomes Berg Strider, no mana was spent to cast the copy. The target won't be stopped from untapping during its controller's next untap step."),
  (15954, "Since Goldhound is a creature, its {T} ability can't be activated the turn that it enters the battlefield or the turn a player gains control of it unless it has haste."),
  (15955, "Since the activated ability doesn't have a tap symbol in its cost, you can tap creatures that haven't been under your control since your most recent turn began to pay the cost."),
  (15956, "Skilled Animator doesn't remove any abilities the target artifact has."),
  (15957, "So Tiny continuously checks the enchanted creature's controller's graveyard to determine just how tiny the enchanted creature is."),
  (15958, "Some ferocious abilities that appear on instants and sorceries use the word \"instead.\" These spells have an upgraded effect if you control a creature with power 4 or greater as they resolve. For these, you only get the upgraded effect, not both effects."),
  (15959, "Sources that deal damage multiple times (such as creatures with double strike) will trigger Michiko Konda multiple times."),
  (15960, "Spark of Creativity doesn't change when you can play the exiled card. For example, if you exile a creature card without flash, you can cast it only during your main phase when the stack is empty."),
  (15961, "Spells that deal damage repeatedly trigger Michiko Konda's ability each time they deal damage. For example, a Glacial Ray spliced onto another Glacial Ray triggers the ability twice (once for each \"2 damage\" event from the Glacial Ray)."),
  (15962, "Spells that target more than one creature and/or planeswalker you control cost only {2} more to cast."),
  (15963, "Spending more than one snow mana to cast Berg Strider won't cause the artifact or creature to remain tapped for additional turns."),
  (15964, "Startling Development overwrites all previous effects that set the affected creatures' color, creature types, power, and/or toughness to specific values. Other effects that set these characteristics to specific values that start to apply after Startling Development resolves will overwrite that part of the effect."),
  (15965, "Static and triggered abilities are unaffected by Hold for Questioning."),
  (15966, "Storm Sculptor's last ability doesn't target the creature you'll return to hand. You choose one as the ability resolves. No player may take actions between the time you choose a creature to return and the time you do so."),
  (15967, "Storm Sculptor's last ability isn't optional. If Storm Sculptor is the only creature you control when the ability resolves, you'll have to return it to its owner's hand."),
  (15968, "Tamiyo's first ability tracks the permanent, but not its controller. If the permanent changes controllers before its first controller's next untap step has come around, then it won't untap during its new controller's next untap step."),
  (15969, "Tamiyo's third ability creates one emblem with two abilities."),
  (15970, "Tapped creatures, creatures that can't block as the result of an effect, creatures with unpaid costs to block (such as those from War Cadence), and creatures that aren't controlled by the defending player are exempt from effects that would require them to block. Such creatures can be targeted by Turntimber Basilisk's landfall ability, but the requirement to block does nothing."),
  (15971, "Taranika's triggered ability can target a creature that's already untapped. It still becomes 4/4 and gains indestructible."),
  (15972, "Taranika's triggered ability isn't optional. If your only other creatures are bigger than 4/4, you'll have to shrink one for the turn."),
  (15973, "The +0/+3 bonus is added as a triggered ability upon the casting/activating of a spell or ability which targets this card."),
  (15974, "The +1/+1 counter is put on the creature before blockers are declared and before combat damage is dealt."),
  (15975, "The +1/+1 counters on Weapon Rack won't affect it unless it somehow becomes a creature."),
  (15976, "The Circle of Loyalty's triggered ability resolves before the spell that caused it to trigger. It resolves even if that spell is countered."),
  (15977, "The Circle of Loyalty's triggered ability won't trigger when you cast it because it's not on the battlefield yet."),
  (15978, "The Elf Warrior creature token enters the battlefield as a 1/1 creature. Any abilities that trigger when a creature with a certain power or toughness enters the battlefield will see the token enter as a 1/1 creature."),
  (15979, "The Goblin you sacrifice to cast Goblin Grenade doesn't have to be a creature. For example, you could sacrifice Boggart Shenanigans (a kindred enchantment with the subtype Goblin)."),
  (15980, "The ability can target a tapped permanent. If the targeted permanent is already tapped when it resolves, that permanent just remains tapped and doesn't untap during its controller's next untap step."),
  (15981, "The ability exile the enchanted creature, but Weight of Conscience remains on the battlefield. The Aura will then be put into your graveyard as a state-based action."),
  (15982, "The ability of Ajani's Pridemate triggers just once for each life-gaining event, whether it's 1 life from Impassioned Orator or 4 life from Dawning Angel. If you gain an amount of life \"for each\" of something or \"equal to the number\" of something, that life is gained as one event and the ability of Ajani's Pridemate triggers only once."),
  (15983, "The ability of Chandra's Pyreling triggers just once per event for each opponent who is dealt noncombat damage by a source you control, regardless of how much damage that player is dealt. For example, if a sorcery you control deals 2 damage to each opponent in a four-player game, the ability will trigger three times."),
  (15984, "The ability that defines Revenant's power and toughness applies in all zones, not just the battlefield."),
  (15985, "The ability that defines Shambling Suit's power works in all zones, not just the battlefield."),
  (15986, "The ability triggers just once for each life-gaining event, whether it's 1 life from Drana's Emissary or 7 life from Nissa's Renewal."),
  (15987, "The ability triggers when Angelic Protector is chosen as a target for a spell or ability. The Protectors ability will be put on the stack above that spell or ability, and so resolve first."),
  (15988, "The ability triggers when it attacks or block and resolves before combat damage is assigned. This gives you a chance to possibly get rid of it before it hurts you."),
  (15989, "The activated ability doesn't cause the target snow land to become tapped or untapped."),
  (15990, "The activated ability overwrites all previous effects that set the target creature's base power and/or toughness to specific values. Other effects that set its base power and/or toughness that start to apply after Creeperhulk's ability resolves will overwrite Creeperhulk's effect."),
  (15991, "The affected creature doesn't lose any abilities when it becomes a Serpent."),
  (15992, "The bonus Muxus gets is determined only as its last ability resolves. Once that happens, the bonus won't change later in the turn even if the number of Goblins you control changes."),
  (15993, "The card exiled by the raid ability is exiled face up. Playing a card exiled with this ability follows the normal rules for playing the card. You must pay its costs, and you must follow all applicable timing rules. For example, if it's a creature card, you can cast it only during your main phase while the stack is empty."),
  (15994, "The card will return to the battlefield under your control only if it's still in the graveyard when the ability resolves. If it's not (perhaps because an ability like undying has already returned it to the battlefield), nothing happens."),
  (15995, "The cards are exiled face up."),
  (15996, "The check of whether the enchanted creature has three or more +1/+1 counters on it happens as part of the resolution of the attack triggered ability. If the third +1/+1 counter is put on the enchanted creature any other way, you won't sacrifice the Ordeal until the next time the creature attacks."),
  (15997, "The choice of creature type is made as Instruments of War enters the battlefield. Players can't take any actions between the time the choice is made and the time the appropriate creatures begin to get +1/+1."),
  (15998, "The comparison of power is performed only when blockers are declared. Increasing the power of a blocking creature (or decreasing the power of Howlgeist) after this point won't cause any creature to stop blocking or become unblocked."),
  (15999, "The controller of Agrus Kos controls all the copies, no matter which player controlled the original ability. That player chooses the order the copies are put on the stack. The original ability will be on the stack beneath those copies and will resolve last."),
  (16000, "The controller of the target creature doesn't divide that creature's damage as the ability is activated (since the Wolves that will receive that damage aren't targeted), so that player does so as the ability resolves. There is no time to react between the time a Wolf is chosen, the time damage is dealt to it, and the time it's destroyed for having been dealt lethal damage. If you want to put a regeneration shield on one of those Wolves, or target it with a damage-prevention spell, or anything else, you must do so before the ability resolves (and before you know which Wolves will be chosen and how much damage will be dealt to them)."),
  (16001, "The cost reduction ability reduces only the generic mana in the relic's cost. The colored mana must still be paid."),
  (16002, "The creature returns to the battlefield without a +1/+1 counter on it. Any abilities that trigger when a creature enters the battlefield will trigger or not as appropriate before it receives the +1/+1 counter and resolve after it has received that counter."),
  (16003, "The creature returns untapped unless another effect causes it to enter the battlefield tapped."),
  (16004, "The creature's controller, not Presence of Gond's controller, is the one who can activate the ability, so that's the player who will get the token."),
  (16005, "The creatures don't have to be attacking the same player or planeswalker."),
  (16006, "The defending player, not you, chooses which creature blocks Gaea's Protector."),
  (16007, "The enters-the-battlefield ability can target an artifact or creature an opponent controls that's already tapped. If snow mana was spent to cast Berg Strider, the target won't untap during its controller's next untap step."),
  (16008, "The last ability checks whether you have fewer than six creature cards in your graveyard when it would trigger. If you have six or more, it won't trigger at all. The ability will check again when it tries to resolve. If at that time you have six or more, the ability won't do anything."),
  (16009, "The last ability triggers whenever Agrus Kos, Eternal Soldier becomes the target of an ability that targets it and no other object or player. It doesn't matter who controls the ability."),
  (16010, "The middle ability of Glint-Horn Buccaneer is a triggered ability, not an activated ability. It doesn't allow you to discard a card whenever you want; rather, you need some other way of discarding a card, such as by activating its last ability."),
  (16011, "The number of artifacts you control is counted only as Welding Sparks resolves."),
  (16012, "The number of tapped creatures the player controls is determined when Tamiyo's second ability resolves."),
  (16013, "The number of times a player has cast their commander from the command zone resets to zero. The amount of combat damage dealt to players by each commander is reset to 0."),
  (16014, "The other Zombie doesn't have to block."),
  (16015, "The permanent can be untapped by other spells and abilities."),
  (16016, "The permanent that was returned to your hand doesn't have to still be there."),
  (16017, "The permission to play lands is cumulative with other effects that allow you to play additional lands, such as that of Nahiri's Lithoforming."),
  (16018, "The player who controlled the ability that restarted the game is the starting player in the new game. The new game starts like a game normally does: Each player shuffles their deck (except the cards left in exile by Karn's ability). Each player's life total becomes 20 (or the starting life total for whatever format you're playing). Players draw a hand of seven cards. Players may take mulligans. Players may take actions based on cards in their opening hands, such as those of Leylines."),
  (16019, "The reanimating effect of Demonic Gifts works only once. Once the creature dies and returns to the battlefield, it's a new object with no relation to the creature it was. If that new creature dies, it won't come back."),
  (16020, "The replacement effect from Ob Nixilis's Cruelty will exile the target creature if it would die this turn for any reason, not just immediately after Ob Nixilis's Cruelty resolves."),
  (16021, "The returned card won't be the target of any spells or abilities that targeted it before. Spells that don't target, such as Kaya's Wrath, may still affect it."),
  (16022, "The target creature will be on the battlefield when you create the Saproling token, even if it's about to die for having 0 toughness or lethal damage. Its abilities may affect the token's creation or trigger when the token enters the battlefield. Abilities that trigger this way will resolve after the target creature has died."),
  (16023, "The token copies exactly what was printed on the original artifact and nothing else (unless that artifact is copying something else or is a token; see below). It doesn't copy whether that artifact is tapped or untapped, whether it has any counters on it or Auras and Equipment attached to it, or any non-copy effects that have changed its power, toughness, types, color, or so on."),
  (16024, "The token copies exactly what was printed on the original creature (except that the copy also has haste) and nothing else (unless it's copying a creature that's a token or that's copying something else; see below). It doesn't copy whether the creature is tapped or untapped, whether it has any counters on it or Auras and/or Equipment attached to it, or any non-copy effects that changed its power, toughness, types, color, and so on. Most notably, if the target creature isn't normally a creature, the copy won't be a creature."),
  (16025, "The tokens created by Ajani's second ability are similar to the card Ajani's Pridemate, but they have no mana cost and their mana value is 0."),
  (16026, "The top card of your library is still in your library and not in your hand. You can't discard cards from the top of your library or activate abilities of cards on top of your library that normally work in your hand."),
  (16027, "The triggered ability is mandatory. You can't decline to draw the card and lose life, even if you want to."),
  (16028, "The triggered ability of Mantle of Tides can target the creature it's already attached to."),
  (16029, "The value of X needs to be determined both when the ability triggers (so you can choose a target) and again when the ability resolves (to check if that target is still legal). If the number of Faeries you control has decreased enough in that time to make the target illegal, Spellstutter Sprite's ability won't resolve (and the targeted spell will resolve as normal)."),
  (16030, "This is a triggered mana ability."),
  (16031, "Three creatures share a creature type if there's at least one creature type all three have, no matter what other creature types they have. For example, Littjara Kinseekers (which has all creature types), an Elf Warrior, and an Elf Wizard share a creature type because they're all Elves."),
  (16032, "Tivash's ability counts the total amount of life gained without considering any life you lost during that turn. For example, if you lost 3 life and gained 4 life earlier in the turn, you may pay 4 life to create a 4/4 Demon."),
  (16033, "To determine how many Soldier tokens are created, use the power of the enchanted creature as it last existed on the battlefield."),
  (16034, "To determine the total cost of an opponent's spell that targets a creature or planeswalker you control, start with the mana cost or alternative cost that player is paying, add any cost increases (such as that of Kasmina's effect), then apply any cost reductions. The mana value of the spell remains unchanged, no matter what the total cost to cast it was."),
  (16035, "To determine whether it can be countered and its damage can be prevented, Banefire checks the number you chose for X, not the amount of mana you actually spent or the amount of damage it will actually deal."),
  (16036, "Under normal circumstances, you can play a land card exiled with Act on Impulse only if you haven't played a land yet that turn."),
  (16037, "Urza's is a land subtype that has no inherent rules meaning. Other effects may refer to it."),
  (16038, "Use the permanent's mana value as it existed on the battlefield to determine whether you scry."),
  (16039, "Use the toughness of the creature as the last ability resolves to determine how much life you gain. If the Elf is no longer on the battlefield at that time, use its toughness from when it was last on the battlefield."),
  (16040, "Valor in Akros's ability affects only creatures you control at the time the ability resolves, including the creature that caused it to trigger. Creatures you begin to control later in the turn won't get +1/+1."),
  (16041, "Vampire Envoy's last ability will trigger if it becomes tapped for any reason, including attacking. However, if it enters the battlefield tapped for some reason, the ability won't trigger."),
  (16042, "Watertrap Weaver's ability can target a creature that's already tapped. That creature won't untap during its controller's next untap step."),
  (16043, "Whether you control another Zombie is checked only as you declare blockers. Marauding Boneslasher won't stop blocking if you don't control one later."),
  (16044, "Whether you control two or more Vampires is checked only as you try to move Feast of Blood to the stack as the first step of casting it. It doesn't matter whether you still control two or more Vampires as you finish casting Feast of Blood (in case you somehow sacrifice one to produce mana) or as Feast of Blood resolves."),
  (16045, "Whether you have at least 15 life more than your starting life total is determined as Ajani's last ability resolves."),
  (16046, "While resolving Emiel's triggered ability, you can't pay {(g/w)} more than once to put more counters on the creature."),
  (16047, "While resolving Kenessos, Priest of Thassa's last ability, you may choose to leave the card on top of your library."),
  (16048, "While resolving Relentless Pursuit, you could put no cards, a creature card, a land card, or a creature card and a land card into your hand."),
  (16049, "While resolving Wicked Guardian's triggered ability, you can't have it deal 2 damage multiple times or to multiple creatures to draw more cards."),
  (16050, "Wispweaver Angel's triggered ability can target another Wispweaver Angel. If so, the two Angels can loop in and out of exile as many times as you'd like before you choose to target another creature or not to use the triggered ability."),
  (16051, "You both draw and discard while Bag of Holding's second ability is resolving. No player may take any action—nor can anything else happen—until you've both drawn and discarded."),
  (16052, "You can activate Locthwain Gargoyle's ability multiple times during one turn, even if it already has flying."),
  (16053, "You can activate Wicked Wolf's last ability any number of times while its first ability is on the stack."),
  (16054, "You can activate Wicked Wolf's last ability even if it's already tapped."),
  (16055, "You can choose 0 as the value of X as you cast Multiple Choice, but it will have no effect when it resolves."),
  (16056, "You can choose to not copy anything. In that case, Pirated Copy enters the battlefield as a 0/0 Shapeshifter Pirate creature, and will probably die almost immediately, when state-based actions are next performed."),
  (16057, "You can enchant a permanent that is already tapped with Hold for Questioning. If you do, it doesn't become tapped again, but you will still investigate."),
  (16058, "You can remove any +1/+1 counters from Cruel Sadist to activate its second ability, not just those put on Cruel Sadist by its first ability."),
  (16059, "You can sacrifice Arms Dealer to activate its own ability."),
  (16060, "You can sacrifice any Goblin you control to activate Sling-Gang Lieutenant's activated ability, not just the ones its triggered ability creates. You can even sacrifice Sling-Gang Lieutenant itself."),
  (16061, "You can't cast Broken Bond unless you choose an artifact or enchantment as a target."),
  (16062, "You can't cast Hungry Flames unless you target both a creature and a player. If one target is illegal as Hungry Flames resolves, the spell deals damage to the remaining legal target."),
  (16063, "You can't cast Savage Punch unless you target both a creature you control and a creature you don't control."),
  (16064, "You can't cast Spark of Creativity without targeting a creature. If the creature becomes an illegal target for Spark of Creativity, none of its effects happen. You don't exile the top card of your library."),
  (16065, "You can't cast Swift Kick unless you target both a creature you control and a creature you don't control."),
  (16066, "You can't choose to pay any additional costs for the copy. However, effects based on any additional costs that were paid for the original spell are copied as though those same costs were paid for the copy too. For example, if you sacrifice a 3/3 creature to cast Fling, and you copy it, the copy of Fling will also deal 3 damage to its target."),
  (16067, "You can't pay less life than the amount of life you gained to create a smaller but less harmful Demon."),
  (16068, "You can't pay {3} more than once to put more than one +1/+1 counter on the attacking creature."),
  (16069, "You can't sacrifice more than one Goblin to get a greater effect."),
  (16070, "You choose a target creature as Scrounging Bandar's triggered ability is put onto the stack. You choose how many counters to move (if any) as that ability resolves. If that creature becomes an illegal target or if Scrounging Bandar has left the battlefield, you can't move any counters."),
  (16071, "You choose whether to pay for Emiel's triggered ability while it's resolving. If you do, no player may take other actions between the time you pay and the time the creature has one or two +1/+1 counters on it."),
  (16072, "You choose whether to put the target card on the top or bottom of its owner's library as Not Forgotten resolves."),
  (16073, "You choose whether to return a creature and which creature to return as the triggered ability resolves. This doesn't target any creature."),
  (16074, "You choose whether to sacrifice a nontoken creature and which creature to sacrifice when Feed the Pack's ability resolves."),
  (16075, "You choose which card you'll be allowed to play this turn while Magmatic Channeler's ability is resolving, but you must follow the normal timing permissions and restrictions for the card when you play it. If it's a land, you can't play it unless you have land plays available."),
  (16076, "You choose which players or planeswalkers the two tokens are attacking. They don't have to be attacking the same player or planeswalker that Leonin Warleader is attacking, and they can each be attacking different players and/or planeswalkers."),
  (16077, "You count the number of creature cards in your graveyard when the triggered ability resolves."),
  (16078, "You create just one Insect token, no matter how many +1/+1 counters the target creature has on it."),
  (16079, "You decide whether to have the targeted creature block Turntimber Basilisk this turn if able at the time the landfall ability resolves, not at the time Turntimber Basilisk attacks."),
  (16080, "You decide whether to pay {2} as the enters-the-battlefield ability resolves. If you do, you immediately create the Elf Warrior creature token and attach Elven Bow to it. No players may respond to your decision to pay or not, and no player may take actions during this process."),
  (16081, "You declare which player or planeswalker each token is attacking as you put it onto the battlefield. It doesn't have to be the same player or planeswalker Kessig Cagebreakers is attacking."),
  (16082, "You divide the damage as Kuldotha Flamefiend's triggered ability is put onto the stack, not as it resolves. Each target must be assigned at least 1 damage. You can't choose more than 4 targets and assign 0 damage to a target."),
  (16083, "You divide the damage as you cast Chandra's Pyrohelix, not as it resolves. Each target must be assigned at least 1 damage. In other words, as you cast Chandra's Pyrohelix, you choose whether to have it deal 2 damage to a single target, or deal 1 damage to each of two targets."),
  (16084, "You do your normal draw before this ability is put on the stack."),
  (16085, "You don't choose whether the target artifact creature gains flying, trample, or haste until Golem Artisan's second ability resolves."),
  (16086, "You don't choose whether to sacrifice an artifact or which artifact you're sacrificing until the ability resolves. Once you decide to sacrifice an artifact (or not), it's too late for players to respond."),
  (16087, "You don't choose which land to return to its owner's hand or whether to discard a card instead until you see the two cards you draw."),
  (16088, "You don't have to cycle the same physical card four times for Yidaro to get tired of being cycled and stomp onto the battlefield. Any cards named Yidaro, Wandering Monster will count."),
  (16089, "You don't play a land as Scale the Heights resolves; Scale the Heights fully resolves first and you draw a card, perhaps including a land you'll play later. If it's not your turn, you won't be able to play a land this turn at all."),
  (16090, "You draw a card and discard a card all while Sage of the Falls's ability is resolving. Nothing can happen between the two, and no player may choose to take actions."),
  (16091, "You draw a card and discard a card all while the ability is resolving. Nothing can happen between the two, and no player may choose to take actions."),
  (16092, "You draw only one card, no matter how many permanents were put into your hand from the battlefield during that turn."),
  (16093, "You get the Spirit token, not the owner of the target card."),
  (16094, "You may cast spells and activate abilities after the card has been drawn but before blockers are declared."),
  (16095, "You may choose Ironshell Beetle as the target of its own ability."),
  (16096, "You may choose zero targets. If you do, Kuldotha Flamefiend deals no damage, but you may sacrifice an artifact."),
  (16097, "You may only pay the cost once, as the triggered ability resolves. You can't pay it more than once to get additional copies."),
  (16098, "You must be able to target another spell to cast Condescend. Condescend can't target itself."),
  (16099, "You must cast the spell as Ogre Battlecaster's triggered ability resolves. You can't wait and cast it later."),
  (16100, "You must pay all costs and follow all timing rules for cards played from the top of your library this way. For example, you may play a snow land this way only while the stack is empty during one of your own main phases, and only if you haven't played a land yet this turn."),
  (16101, "You must pay all costs and follow all timing rules for cards played from your graveyard this way. For example, you may play a land this way only while the stack is empty during one of your own main phases, and only if you haven't played a land yet this turn."),
  (16102, "You must pay all costs to play the exiled card. You may pay alternative or additional costs. If the card has any mandatory additional costs, you must pay those."),
  (16103, "You must sacrifice exactly one creature to cast Demon of Catastrophes; you can't cast it without sacrificing a creature, and you can't sacrifice additional creatures."),
  (16104, "You need to gain life before the end step begins for the last ability to trigger."),
  (16105, "You put a loyalty counter on Gideon, Champion of Justice as part of the cost of activating the first ability. When that ability resolves, you count the number of creatures controlled by the target opponent and put that many additional loyalty counters on Gideon."),
  (16106, "You put just one +1/+1 counter on Littjara Kinseekers and scry 1, no matter how many extra trios of creatures that share a creature type you control."),
  (16107, "You scry 2 even if the spell's controller pays {X}."),
  (16108, "You scry 2 once after each opponent has moved the top cards of their library. You don't scry 2 for each opponent.")
]).isNone

end Mtg.Engine.J22RulingTests.Part1

namespace Mtg.Engine.J22RulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests

private def me : PlayerId := ⟨0⟩
private def opp : PlayerId := ⟨1⟩

private def j22Main : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) me) opp

private def stepToChoiceJ22 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ | .scry .. | .resolveRandom _ => g
    | _ => stepToChoiceJ22 (applyIdle g) n

private def applyRawJ22 (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! e

private def passBothRawJ22 (g : Game) : Game :=
  let g1 := applyRawJ22 g (g.rawActor.getD me) .pass
  applyRawJ22 g1 (g1.rawActor.getD me) .pass

private def testWalkerJ22 : CardDef :=
  fromOracle [
    "Test Walker J22",
    "{3}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 4",
    "+1: You gain 1 life."
  ]

private def testTapPumpAbilityJ22 : CardDef :=
  fromOracle [
    "Battle Mentor J22",
    "{1}{W}",
    "Creature — Human Soldier",
    "1/1",
    "{T}: Target creature gets +2/+2 until end of turn."
  ]

private def testDualTargetAbilityJ22 : CardDef :=
  fromOracle [
    "Twin Mentor J22",
    "{1}{W}",
    "Creature — Human Soldier",
    "1/1",
    "{T}: Up to two target creatures each get +1/+1 until end of turn."
  ]

private def testPumpSpellJ22 : CardDef :=
  fromOracle [
    "Solo Boost J22",
    "{W}",
    "Instant",
    "Target creature gets +2/+2 until end of turn."
  ]

private def testShroudCreatureJ22 : CardDef :=
  fromOracle [
    "Veiled Guard J22",
    "{1}{U}",
    "Creature — Illusion",
    "2/2",
    "Shroud"
  ]

private def testAuraJ22 : CardDef :=
  fromOracle [
    "Simple Aura J22",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def testSeaMonsterJ22 : CardDef :=
  fromOracle [
    "Abyssal Serpent J22",
    "{5}{U}",
    "Creature — Serpent",
    "6/6"
  ]

private def testPutCounterSpellJ22 : CardDef :=
  fromOracle [
    "Growth Spark J22",
    "{G}",
    "Instant",
    "Put two +1/+1 counters on target creature."
  ]

private def testEtbCounterCreatureJ22 : CardDef :=
  fromOracle [
    "Sporeling J22",
    "{1}{G}",
    "Creature — Fungus",
    "0/0",
    "This creature enters with two +1/+1 counters on it."
  ]

private def testExileGyJ22 : CardDef :=
  fromOracle [
    "Grave Exile J22",
    "{B}",
    "Instant",
    "Exile target card from a graveyard."
  ]

private def testAnimateLandJ22 : CardDef :=
  fromOracle [
    "Wake Land J22",
    "{G}",
    "Instant",
    "Target land becomes a 3/3 Elemental creature until end of turn. It's still a land."
  ]

private def testMountJ22 : CardDef :=
  fromOracle [
    "Plain Steed J22",
    "{2}{W}",
    "Creature — Horse Mount",
    "3/3",
    "Saddle 3"
  ]

private def testElfJ22 : CardDef :=
  fromOracle [
    "Wood Elf J22",
    "{G}",
    "Creature — Elf",
    "1/1"
  ]

private def testGoblinJ22 : CardDef :=
  fromOracle [
    "Cave Goblin J22",
    "{R}",
    "Creature — Goblin",
    "1/1"
  ]

private def testBigTargetJ22 : CardDef :=
  fromOracle [
    "Hill Ogre J22",
    "{3}{R}",
    "Creature — Ogre",
    "4/5"
  ]

private def testScryZeroJ22 : CardDef :=
  fromOracle [
    "Empty Gaze J22",
    "{U}",
    "Sorcery",
    "Scry 0."
  ]

private def testRetargetJ22 : CardDef :=
  fromOracle [
    "Shift Aim J22",
    "{R}",
    "Instant",
    "You may choose new targets for target spell or ability."
  ]

private def testWorshipJ22 : CardDef :=
  fromOracle [
    "Life Floor J22",
    "{3}{W}",
    "Enchantment",
    "If you control a creature, damage that would reduce your life total to less than 1 reduces it to 1 instead."
  ]

private def testPariahJ22 : CardDef :=
  fromOracle [
    "Redirect Ward J22",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "All damage that would be dealt to you is dealt to enchanted creature instead."
  ]

private def testBiteJ22 : CardDef :=
  fromOracle [
    "Fierce Bite J22",
    "{G}",
    "Instant",
    "Target creature you control deals damage equal to its power to target creature you don't control."
  ]

private def testBigBodyJ22 : CardDef :=
  fromOracle [
    "Colossus J22",
    "{5}{G}",
    "Creature — Giant",
    "6/6"
  ]

private def testEtbWitnessJ22 : CardDef :=
  fromOracle [
    "Entry Witness J22",
    "{1}{W}",
    "Creature — Human Cleric",
    "1/2",
    "Whenever another creature you control enters, you gain 2 life."
  ]

private def testPlatinumAngelJ22 : CardDef :=
  fromOracle [
    "Platinum Guard J22",
    "{7}",
    "Artifact Creature — Angel",
    "4/4",
    "Flying",
    "You can't lose the game and your opponents can't win the game."
  ]

/-! ### 1. Karn Liberated (Rulings 15653, 15662, 15676, 15782, 15902, 15938) -/

#guard
  -- +4 exiles from hand, -3 exiles a permanent (and an Aura), -14 restarts the game:
  -- non-Aura permanent cards exiled with Karn enter before Turn 1 under P0's control (untapped, not sick),
  -- while exiled Auras and Instants return to libraries instead!
  let g0 := enterPermanent j22Main karnLiberated me
  let g0 := addPermanent (addPermanent g0 grizzlyBears opp opp) hillGiant opp opp
  let g0 := addToHand (addToHand g0 shock opp) forest opp
  let karn := namedPermanent g0 "Karn Liberated"
  let sh := handCardNamed g0 opp "Shock"
  -- Bump Karn's loyalty so we can exercise +4, -3, -3, -14 cleanly
  let g0 := g0.addCounters karn .loyalty 20
  -- Activate +4 targeting opp (opp exiles Shock from hand — non-permanent card)
  let g1 := mustApply (mustApply g0 me (.activate karn.id 0)) me (.target (.player opp))
  let g1 := stepToChoiceJ22 g1 20
  let g1 := Idle.settle (mustApply g1 opp (.choosePermanents #[sh.id])) 20
  -- Advance to next P0 turn so we can activate -3 on Grizzly Bears (non-Aura permanent)
  let g2 := skipTo (skipTo g1 .end 30) .precombatMain 80
  let g2 := skipTo (skipTo g2 .end 30) .precombatMain 80
  let karn2 := namedPermanent g2 "Karn Liberated"
  let bear2 := namedPermanent g2 "Grizzly Bears"
  let g2 := Idle.settle (mustApply (mustApply g2 me (.activate karn2.id 1)) me (.target (.permanent bear2.id))) 30
  -- Advance to next P0 turn and activate -3 on Simple Aura J22 (attached to Hill Giant)
  let g3 := skipTo (skipTo g2 .end 30) .precombatMain 80
  let g3 := skipTo (skipTo g3 .end 30) .precombatMain 80
  let g3 := addAttachedAura g3 testAuraJ22 (namedPermanent g3 "Hill Giant") opp opp
  let karn3 := namedPermanent g3 "Karn Liberated"
  let aura3 := namedPermanent g3 "Simple Aura J22"
  let g3 := Idle.settle (mustApply (mustApply g3 me (.activate karn3.id 1)) me (.target (.permanent aura3.id))) 30
  -- Lower life totals before restart to verify life resets to 20
  let g3 := g3.loseLife me 7
  let g3 := g3.loseLife opp 9
  -- Advance to next P0 turn and activate -14 Restart!
  let g4 := skipTo (skipTo g3 .end 30) .precombatMain 80
  let g4 := skipTo (skipTo g4 .end 30) .precombatMain 80
  let karn4 := namedPermanent g4 "Karn Liberated"
  let gRestart := Idle.settle (mustApply g4 me (.activate karn4.id 2)) 80
  -- Complete opening mulligans (both keep) so postRestartEnter runs before Turn 1 begins!
  let gKept := skipTo gRestart .precombatMain 80
  let bearPost? := gKept.battlefield.find? (·.name == "Grizzly Bears")
  !gKept.over &&
    gKept.turnNumber == 1 &&
    (gKept.player me).life == 20 &&
    (gKept.player opp).life == 20 &&
    -- Grizzly Bears entered under P0's control before Turn 1 (untapped & no summoning sickness)
    bearPost?.any (fun b => gKept.controlledBy b me && !b.status.tapped && !b.status.summoningSick) &&
    -- Simple Aura J22 (an Aura!) and Shock (non-permanent) were NOT put onto the battlefield!
    !onBattlefield gKept "Simple Aura J22" &&
    !onBattlefield gKept "Shock" &&
    !onBattlefield gKept "Karn Liberated"

/-! ### 2. Agrus Kos, Eternal Soldier (Rulings 15670, 15788, 15811) -/

#guard
  -- Ability targeting ONLY Agrus Kos triggers; paying {1}{R/W} copies for Grizzly Bears and Battle Mentor,
  -- skipping Veiled Guard J22 (Shroud, Ruling 15670)!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent j22Main
    agrusKosEternalSoldier me me) grizzlyBears me me) testShroudCreatureJ22 me me) testTapPumpAbilityJ22 me me
  let g0 := withWhiteMana g0 me 2
  let agrus := namedPermanent g0 "Agrus Kos, Eternal Soldier"
  let mentor := namedPermanent g0 "Battle Mentor J22"
  let g1 := mustApply (mustApply g0 me (.activate mentor.id 0)) me (.target (.permanent agrus.id))
  let gOpt := stepToChoiceJ22 g1 20
  let sawOpt := match gOpt.pending with | .resolutionChoice _ (.chooseBool ..) => true | _ => false
  let gDone := Idle.settle (mustApply gOpt me .accept) 40
  sawOpt &&
    gDone.power (namedPermanent gDone "Agrus Kos, Eternal Soldier") == 5 &&
    gDone.power (namedPermanent gDone "Grizzly Bears") == 4 &&
    gDone.power (namedPermanent gDone "Battle Mentor J22") == 3 &&
    -- Shroud creature cannot be targeted -> ignored (Ruling 15670)
    gDone.power (namedPermanent gDone "Veiled Guard J22") == 2

#guard
  -- Spell targeting Agrus Kos does NOT trigger Agrus Kos; ability targeting Agrus Kos + another creature does NOT trigger!
  let g0 := addPermanent (addPermanent (addPermanent j22Main
    agrusKosEternalSoldier me me) grizzlyBears me me) testDualTargetAbilityJ22 me me
  let g0 := withWhiteMana (addToHand g0 testPumpSpellJ22 me) me 6
  let agrus := namedPermanent g0 "Agrus Kos, Eternal Soldier"
  let bear := namedPermanent g0 "Grizzly Bears"
  let spell := handCardNamed g0 me "Solo Boost J22"
  let gCast := mustApply (mustApply (mustApply g0 me (.cast spell.id)) me (.target (.permanent agrus.id))) me .pay
  let rec settleTrackBool (g : Game) (fuel : Nat) (seen : Bool) : Game × Bool :=
    match fuel with
    | 0 => (g, seen)
    | n + 1 =>
      let seen' := seen || match g.pending with | .resolutionChoice _ (.chooseBool ..) => true | _ => false
      if g.stack.isEmpty && g.pending == .none && !g.hasWaitingTriggers then (g, seen')
      else settleTrackBool (applyIdle g) n seen'
  let (gAfterSpell, sawSpellBool) := settleTrackBool gCast 30 false
  -- Now activate Twin Mentor targeting BOTH Agrus Kos and Grizzly Bears (not ONLY Agrus Kos)
  let twin := namedPermanent gAfterSpell "Twin Mentor J22"
  let gDual := mustApply (mustApply gAfterSpell me (.activate twin.id 0)) me (.targets #[.permanent agrus.id, .permanent bear.id])
  let (gAfterDual, sawDualBool) := settleTrackBool gDual 30 false
  !sawSpellBool && !sawDualBool &&
    gAfterDual.power (namedPermanent gAfterDual "Agrus Kos, Eternal Soldier") == 6 &&
    gAfterDual.power (namedPermanent gAfterDual "Grizzly Bears") == 3

/-! ### 3. Kenessos, Priest of Thassa (Ruling 16047) -/

#guard
  -- Scry 1 (Opt) becomes Scry 2 under Kenessos; Scry 0 stays Scry 0!
  let g0 := addPermanent j22Main kenessosPriestOfThassa me me
  let g0 := withBlueMana (addToHand (addToHand g0 opt me) testScryZeroJ22 me) me 4
  let optCard := handCardNamed g0 me "Opt"
  let gScry := stepToChoiceJ22 (mustApply (mustApply g0 me (.cast optCard.id)) me .pay) 20
  let scryN := match gScry.pending with | .scry _ n _ => n | _ => 0
  let gAfterOpt := Idle.settle (keepScry gScry) 20
  let szCard := handCardNamed gAfterOpt me "Empty Gaze J22"
  let gZero := Idle.settle (mustApply (mustApply gAfterOpt me (.cast szCard.id)) me .pay) 20
  scryN == 2 && !gZero.over

#guard
  -- Activated {3}{G/U}: Serpent on top can be put onto BF; non-sea-monster offers optionalBottom (accept=bottom, decline=top)!
  let g0 := addPermanent j22Main kenessosPriestOfThassa me me
  let g0 := withBlueMana (addToLibraryTop g0 testSeaMonsterJ22 me) me 4
  let ken := namedPermanent g0 "Kenessos, Priest of Thassa"
  let gChoice1 := stepToChoiceJ22 (mustApply (mustApply g0 me (.activate ken.id 0)) me .pay) 20
  let serpId := (gChoice1.player me).library.back!
  let gPut := Idle.settle (mustApply gChoice1 me (.choosePermanents #[serpId])) 20
  -- Non-sea-monster (Grizzly Bears) on top: offers optionalBottom!
  let gB0 := addPermanent j22Main kenessosPriestOfThassa me me
  let gB0 := withBlueMana (addToLibraryTop gB0 grizzlyBears me) me 4
  let kenB := namedPermanent gB0 "Kenessos, Priest of Thassa"
  let gOptBot := stepToChoiceJ22 (mustApply (mustApply gB0 me (.activate kenB.id 0)) me .pay) 20
  let isOptBot := match gOptBot.pending with | .resolutionChoice _ (.chooseBool _ _ _ _ (.optionalBottom ..) ..) => true | _ => false
  let gBottomed := Idle.settle (mustApply gOptBot me .accept) 20
  let gKeptTop := Idle.settle (mustApply gOptBot me .decline) 20
  onBattlefield gPut "Abyssal Serpent J22" &&
    isOptBot &&
    ((gBottomed.player me).library[0]?.map fun id => (gBottomed.object! id).name) == some "Grizzly Bears" &&
    ((gKeptTop.player me).library.back?.map fun id => (gKeptTop.object! id).name) == some "Grizzly Bears"

/-! ### 4. Yidaro, Wandering Monster (Rulings 994, 996, 997, 15862, 16088) -/

#guard
  -- Cycles 1-3 shuffle Yidaro into library from graveyard; 4th cycle puts Yidaro onto battlefield instead!
  -- Also Ruling 2: if exiled from graveyard before the cycling trigger resolves, library STILL shuffles!
  let cycleYidaro (g : Game) : Game :=
    let g := withRedMana (addToHand g yidaroWanderingMonster me) me 2
    let yc := handCardNamed g me "Yidaro, Wandering Monster"
    Idle.settle (mustApply (mustApply g me (.activate yc.id 0)) me .pay) 30
  let g1 := cycleYidaro j22Main
  let c1InLib := (g1.player me).library.any fun id => (g1.object! id).name == "Yidaro, Wandering Monster"
  let g2 := cycleYidaro g1
  let g3 := cycleYidaro g2
  -- 4th cycle puts Yidaro onto the battlefield (haste, trample, 8/8)!
  let g4 := cycleYidaro g3
  let onBf4 := onBattlefield g4 "Yidaro, Wandering Monster"
  -- Ruling 2: cycle Yidaro, respond with Grave Exile J22 exiling it from graveyard; trigger still shuffles library!
  let gR0 := withBlackMana (withRedMana (addToHand (addToHand j22Main yidaroWanderingMonster me) testExileGyJ22 me) me 2) me 1
  let ycR := handCardNamed gR0 me "Yidaro, Wandering Monster"
  let gCycStack := mustApply (mustApply gR0 me (.activate ycR.id 0)) me .pay
  let yGy := namedGraveyardCard gCycStack me "Yidaro, Wandering Monster"
  let exSpell := handCardNamed gCycStack me "Grave Exile J22"
  let shufBefore := (gCycStack.events.filter fun e => match e.change with | .rules (.player (.shuffled _ _)) => true | _ => false).size
  let gR1 := Idle.settle (mustApply (mustApply (mustApply gCycStack me (.cast exSpell.id)) me (.target (.card yGy.id))) me .pay) 40
  let shufAfter := (gR1.events.filter fun e => match e.change with | .rules (.player (.shuffled _ _)) => true | _ => false).size
  c1InLib && !onBattlefield g3 "Yidaro, Wandering Monster" &&
    onBf4 && shufAfter == shufBefore + 1

/-! ### 5. Iridescent Hornbeetle (Rulings 15750, 15772, 15897) -/

#guard
  -- Counts +1/+1 counters placed BEFORE Hornbeetle entered (2), on a creature that later died,
  -- AND ETB +1/+1 counters (Sporeling J22 enters with 2) -> total 4 Insect tokens at end step!
  let g0 := addPermanent j22Main grizzlyBears me me
  let g0 := withGreenMana (addToHand (addToHand g0 testPutCounterSpellJ22 me) testEtbCounterCreatureJ22 me) me 5
  let bear := namedPermanent g0 "Grizzly Bears"
  let gs := handCardNamed g0 me "Growth Spark J22"
  -- Put 2 +1/+1 counters on Grizzly Bears BEFORE Iridescent Hornbeetle is on the battlefield
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast gs.id)) me (.target (.permanent bear.id))) me .pay) 30
  -- Destroy Grizzly Bears so it is no longer on the battlefield
  let g1 := Idle.settle ((g1.destroyPermanent (namedPermanent g1 "Grizzly Bears")).receivePriority me) 20
  -- Cast Sporeling J22 (enters with 2 +1/+1 counters — CR 122.6 / Ruling 15897)
  let sp := handCardNamed g1 me "Sporeling J22"
  let g2 := Idle.settle (mustApply (mustApply g1 me (.cast sp.id)) me .pay) 30
  -- Now Iridescent Hornbeetle enters before end step
  let g3 := addPermanent g2 iridescentHornbeetle me me
  let gEnd := Idle.settle (skipTo g3 .end 30) 40
  let insects := gEnd.battlefield.filter fun o => gEnd.controlledBy o me && gEnd.hasSubtype o .insect && o.printed.isToken
  insects.size == 4

/-! ### 6. Barrin, Tolarian Archmage (Rulings 15685, 15780, 15785, 16016, 16092) -/

#guard
  -- Returning opponent's creature to OPPONENT'S hand does NOT trigger Barrin's end-step draw for P0;
  -- returning P0's own creature to P0's hand DOES draw 1 card at P0's end step!
  let g0 := addPermanent j22Main grizzlyBears opp opp
  let g0 := withBlueMana (addToHand g0 barrinTolarianArchmage me) me 3
  let bCard := handCardNamed g0 me "Barrin, Tolarian Archmage"
  let oppBear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (mustApply g0 me (.cast bCard.id)) me .pay
  let g1 := Idle.settle (mustApply (skipToPending g1 (.chooseTargets me) 20) me (.target (.permanent oppBear.id))) 30
  let handBeforeEnd := (g1.player me).hand.size
  let gEndNoDraw := Idle.settle (skipTo g1 .end 30) 30
  let noDrawOk := !onBattlefield g1 "Grizzly Bears" && (gEndNoDraw.player me).hand.size == handBeforeEnd
  -- Case B: return P0's own Grizzly Bears to P0's hand -> Barrin draws 1 card at end step!
  let gB0 := addPermanent j22Main grizzlyBears me me
  let gB0 := withBlueMana (addToHand gB0 barrinTolarianArchmage me) me 3
  let bCardB := handCardNamed gB0 me "Barrin, Tolarian Archmage"
  let myBear := namedPermanent gB0 "Grizzly Bears"
  let gB1 := mustApply (mustApply gB0 me (.cast bCardB.id)) me .pay
  let gB1 := Idle.settle (mustApply (skipToPending gB1 (.chooseTargets me) 20) me (.target (.permanent myBear.id))) 30
  let handBeforeEndB := (gB1.player me).hand.size
  let gEndDraw := Idle.settle (skipTo gB1 .end 30) 30
  noDrawOk && (gEndDraw.player me).hand.size == handBeforeEndB + 1

/-! ### 7. Berg Strider (Rulings 8620, 15738, 15953, 15963) -/

#guard
  -- Cast with Snow-Covered Island ({S} spent): opponent's tapped creature does NOT untap on opp's next untap step!
  let gSnow0 := addPermanent (addPermanent j22Main snowCoveredIsland me me) grizzlyBears opp opp
  let gSnow0 := addToHand (gSnow0.addMana me .colorless 4) bergStrider me
  let sci := namedPermanent gSnow0 "Snow-Covered Island"
  let gSnow0 := mustApply gSnow0 me (.tapForMana sci.id (.colored .blue))
  let bs := handCardNamed gSnow0 me "Berg Strider"
  let oppBear := namedPermanent gSnow0 "Grizzly Bears"
  let gSnow1 := mustApply (mustApply gSnow0 me (.cast bs.id)) me .pay
  let gSnow2 := Idle.settle (mustApply (skipToPending gSnow1 (.chooseTargets me) 20) me (.target (.permanent oppBear.id))) 30
  let gSnowOppMain := skipTo (skipTo gSnow2 .end 30) .precombatMain 60
  let staysTappedSnow := (namedPermanent gSnowOppMain "Grizzly Bears").status.tapped
  -- Cast with plain Island (no {S} spent): opponent's creature untaps normally on opp's next untap step!
  let gReg0 := addPermanent (addPermanent j22Main island me me) grizzlyBears opp opp
  let gReg0 := addToHand (gReg0.addMana me .colorless 4) bergStrider me
  let isl := namedPermanent gReg0 "Island"
  let gReg0 := mustApply gReg0 me (.tapForMana isl.id (.colored .blue))
  let bsR := handCardNamed gReg0 me "Berg Strider"
  let oppBearR := namedPermanent gReg0 "Grizzly Bears"
  let gReg1 := mustApply (mustApply gReg0 me (.cast bsR.id)) me .pay
  let gReg2 := Idle.settle (mustApply (skipToPending gReg1 (.chooseTargets me) 20) me (.target (.permanent oppBearR.id))) 30
  let gRegOppMain := skipTo (skipTo gReg2 .end 30) .precombatMain 60
  let untapsReg := !(namedPermanent gRegOppMain "Grizzly Bears").status.tapped
  staysTappedSnow && untapsReg

/-! ### 8. Trove of Temptation (Rulings 15710, 15773, 15891) -/

#guard
  -- P0 controls Trove of Temptation + Test Walker J22; on P1's combat, P1 MUST attack P0 or P0's planeswalker
  -- with at least one creature if able (empty attackers rejected; attacking P0 OR attacking P0's PW accepted!).
  -- Also P0's end step creates a Treasure token.
  let g0 := addPermanent (enterPermanent (addPermanent j22Main troveOfTemptation me me) testWalkerJ22 me) grizzlyBears opp opp
  let gEnd := Idle.settle (skipTo g0 .end 30) 30
  let hasTreasure := gEnd.battlefield.any fun o => gEnd.controlledBy o me && gEnd.hasSubtype o .treasure
  let gOppAtk := skipToPending gEnd .declareAttackers 60
  let oppBear := namedPermanent gOppAtk "Grizzly Bears"
  let pw := namedPermanent gOppAtk "Test Walker J22"
  let emptyRejected := !(gOppAtk.apply opp (.declareAttackers #[])).isOk
  let attackPlayerOk := (gOppAtk.apply opp (.declareAttackers #[oppBear.id])).isOk
  let attackPwOk := (gOppAtk.apply opp (.declareAttackers #[oppBear.id] (planeswalkers := #[some pw.id]))).isOk
  hasTreasure && emptyRejected && attackPlayerOk && attackPwOk

/-! ### 9. Master of the Wild Hunt (Rulings 15663, 15836, 15932, 16000) -/

#guard
  -- Activating {T} taps untapped Wolves at resolution (not as cost!), each deals its power (2+2=4)
  -- to Hill Ogre (4/5), and opp divides Hill Ogre's 4 damage among the two 2/2 Wolves via divideDamageAtResolution!
  let g0 := addPermanent (addPermanent j22Main masterOfTheWildHunt me me) testBigTargetJ22 opp opp
  -- Advance through two P0 upkeeps to create 2 Wolf tokens (2/2)
  let g1 := skipTo (skipTo g0 .end 30) .precombatMain 80
  let g1 := skipTo (skipTo g1 .end 30) .precombatMain 80
  let g1 := skipTo (skipTo g1 .end 30) .precombatMain 80
  let g1 := skipTo (skipTo g1 .end 30) .precombatMain 80
  let master := namedPermanent g1 "Master of the Wild Hunt"
  let ogre := namedPermanent g1 "Hill Ogre J22"
  let wolvesPre := g1.battlefield.filter fun o => g1.controlledBy o me && g1.hasSubtype o .wolf
  let gAct := mustApply (mustApply g1 me (.activate master.id 0)) me (.target (.permanent ogre.id))
  -- Ruling 15663: Wolves are NOT tapped yet while ability is on the stack!
  let wolvesStillUntapped := (gAct.battlefield.filter fun o => gAct.controlledBy o me && gAct.hasSubtype o .wolf).all (!·.status.tapped)
  -- Resolve ability -> pauses for opp to divide 4 damage among the 2 Wolves!
  let gDiv := stepToChoiceJ22 gAct 30
  let isDivPrompt := match gDiv.pending with | .resolutionChoice p (.chooseOption (.divideDamageAtResolution ..)) => p == opp | _ => false
  -- Opp assigns 2 damage to Wolf 0 (mode 0 twice) and 2 damage to Wolf 1 (mode 1 twice) -> both 2/2 Wolves die!
  let gD1 := mustApply gDiv opp (.chooseMode 0)
  let gD2 := mustApply gD1 opp (.chooseMode 0)
  let gD3 := mustApply gD2 opp (.chooseMode 1)
  let gDone := Idle.settle (mustApply gD3 opp (.chooseMode 1)) 30
  let wolvesPost := gDone.battlefield.filter fun o => gDone.controlledBy o me && gDone.hasSubtype o .wolf
  wolvesPre.size == 2 && wolvesStillUntapped && isDivPrompt &&
    wolvesPost.isEmpty &&
    (namedPermanent gDone "Hill Ogre J22").status.damage == 4

/-! ### 10. Goblin Psychopath (Ruling 15988) -/

#guard
  -- Attacking flips a coin: losing redirects its 5 combat damage to controller (P0=15, P1=20);
  -- winning deals 5 combat damage to opponent (P0=20, P1=15)!
  let g0 := addPermanent j22Main goblinPsychopath me me
  let gp := namedPermanent g0 "Goblin Psychopath"
  let gAtk := skipToPending g0 .declareAttackers 30
  let gDecl := mustApply gAtk me (.declareAttackers #[gp.id])
  -- Pass both priorities directly (without auto-rolling RNG) so the attack trigger pauses at chooseIndex 2
  let gFlip := passBothRawJ22 gDecl
  let isFlip := match gFlip.pending with | .resolveRandom (.chooseIndex 2) => true | _ => false
  -- Index 0 = win (heads), Index 1 = lose (tails)
  let gWin := skipTo (Idle.settle (mustApply gFlip me (.supplyIndex 0)) 40) .postcombatMain 40
  let gLose := skipTo (Idle.settle (mustApply gFlip me (.supplyIndex 1)) 40) .postcombatMain 40
  isFlip &&
    (gWin.player me).life == 20 && (gWin.player opp).life == 15 &&
    (gLose.player me).life == 15 && (gLose.player opp).life == 20

/-! ### 11. Ogre Battlecaster (Ruling 16099) -/

#guard
  -- Attacking targets Lightning Bolt (MV 1) in graveyard; accepting casts it by paying {R}{R} + {R} = 3{R},
  -- exiles it on resolution instead of graveyard, and reflexive trigger gives Ogre Battlecaster +1/+0 (4/3)!
  let g0 := addToGraveyard (addPermanent j22Main ogreBattlecaster me me) lightningBolt me
  let ogre := namedPermanent g0 "Ogre Battlecaster"
  let bolt := namedGraveyardCard g0 me "Lightning Bolt"
  let gAtk := withRedMana (skipToPending g0 .declareAttackers 30) me 3
  let gDecl := mustApply gAtk me (.declareAttackers #[ogre.id])
  let gTgt := mustApply (skipToPending gDecl (.chooseTargets me) 10) me (.target (.card bolt.id))
  let gOpt := stepToChoiceJ22 gTgt 20
  let gCastStart := mustApply gOpt me .accept
  let gBoltTarget := mustApply gCastStart me (.target (.player opp))
  let gDone := Idle.settle (mustApply gBoltTarget me .pay) 40
  (gDone.player opp).life == 17 &&
    gDone.power (namedPermanent gDone "Ogre Battlecaster") == 4 &&
    (gDone.objects.any fun o => o.name == "Lightning Bolt" && o.zone == .exile)

/-! ### 12. Weight of Conscience (Rulings 15955, 15981) -/

#guard
  -- Enchanted creature can't attack; activated ability rejects tapping Elf + Goblin (no shared type),
  -- succeeds tapping summoning-sick Elf + Changeling Universal Automaton, exiling enchanted creature!
  let g0 := addPermanent j22Main grizzlyBears opp opp
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := addAttachedAura g0 weightOfConscience bear me me
  let g0 := insertObject (insertObject g0 testElfJ22 me .battlefield (some me) { summoningSick := true })
    testGoblinJ22 me .battlefield (some me) { summoningSick := true }
  let woc := namedPermanent g0 "Weight of Conscience"
  -- Cannot activate with only Elf + Goblin (no shared creature type!)
  let rejectedNoShare := !(g0.apply me (.activate woc.id 0)).isOk
  -- Add summoning-sick Universal Automaton (Changeling: shares Elf with Wood Elf J22!)
  let g1 := insertObject g0 universalAutomaton me .battlefield (some me) { summoningSick := true }
  let elf := namedPermanent g1 "Wood Elf J22"
  let auto := namedPermanent g1 "Universal Automaton"
  let gAct := mustApply g1 me (.activate woc.id 0)
  let gPaid := if gAct.pending == .none then gAct else mustApply gAct me (.choosePermanents #[elf.id, auto.id])
  let gDone := Idle.settle gPaid 30
  -- Also verify enchanted creature cannot attack before exiling
  let gOppAtk := skipToPending (skipTo g0 .end 30) .declareAttackers 60
  let cantAtk := !(gOppAtk.apply opp (.declareAttackers #[bear.id])).isOk
  cantAtk && rejectedNoShare &&
    !onBattlefield gDone "Grizzly Bears" &&
    (gDone.objects.any fun o => o.name == "Grizzly Bears" && o.zone == .exile)

/-! ### 13. Crypt Rats (Spend only black mana on X) -/

#guard
  -- {X}: spend only black mana on X. With 2{G} only, X=2 is reversed per CR 602.2 / 734.1; with 2{B}, X=2 deals 2 to all!
  let gG := withGreenMana (addPermanent (addPermanent j22Main cryptRats me me) grizzlyBears opp opp) me 2
  let ratsG := namedPermanent gG "Crypt Rats"
  let gG1 := mustApply gG me (.activate ratsG.id 0)
  let gG2 := mustApply (mustApply gG1 me (.chooseX 2)) me .pay
  let greenX2Reversed := gG2.stack.isEmpty && gG2.log.any (fun s => mentions s "cannot pay {B}{B}")
  let gB := withBlackMana (addPermanent (addPermanent j22Main cryptRats me me) grizzlyBears opp opp) me 2
  let ratsB := namedPermanent gB "Crypt Rats"
  let gB1 := Idle.settle (mustApply (mustApply (mustApply gB me (.activate ratsB.id 0)) me (.chooseX 2)) me .pay) 30
  greenX2Reversed &&
    !onBattlefield gB1 "Crypt Rats" &&
    !onBattlefield gB1 "Grizzly Bears" &&
    (gB1.player me).life == 18 && (gB1.player opp).life == 18

/-! ### 14. Not Forgotten (Rulings 16072, 16093) -/

#guard
  -- Controller chooses top (mode 0) OR bottom (mode 1) of owner's library for target card in graveyard,
  -- and controller creates a 1/1 white Spirit token with flying!
  let g0 := withWhiteMana (addToHand (addToGraveyard j22Main shock opp) notForgotten me) me 2
  let nf := handCardNamed g0 me "Not Forgotten"
  let sh := namedGraveyardCard g0 opp "Shock"
  let gPrompt := stepToChoiceJ22 (mustApply (mustApply (mustApply g0 me (.cast nf.id)) me (.target (.card sh.id))) me .pay) 20
  let gTop := Idle.settle (mustApply gPrompt me (.chooseMode 0)) 20
  let gBot := Idle.settle (mustApply gPrompt me (.chooseMode 1)) 20
  let spiritsTop := gTop.battlefield.filter fun o => gTop.controlledBy o me && gTop.hasSubtype o .spirit
  let spiritsBot := gBot.battlefield.filter fun o => gBot.controlledBy o me && gBot.hasSubtype o .spirit
  ((gTop.player opp).library.back?.map fun id => (gTop.object! id).name) == some "Shock" &&
    ((gBot.player opp).library[0]?.map fun id => (gBot.object! id).name) == some "Shock" &&
    spiritsTop.size == 1 && spiritsBot.size == 1

/-! ### 15. Giant Ox (crews Vehicles by toughness, NOT Mounts) -/

#guard
  -- Giant Ox (0/6) CAN crew Aradara Express (Crew 4) solo, and CANNOT saddle Plain Steed J22 (Saddle 3) solo!
  let g0 := addPermanent (addPermanent (addPermanent j22Main giantOx me me) aradaraExpress me me) testMountJ22 me me
  let ox := namedPermanent g0 "Giant Ox"
  let expr := namedPermanent g0 "Aradara Express"
  let steed := namedPermanent g0 "Plain Steed J22"
  let gCrew := Idle.settle (mustApply (mustApply g0 me (.activate expr.id 0)) me (.choosePermanents #[ox.id])) 20
  let crewedOk := gCrew.isCreature (namedPermanent gCrew "Aradara Express")
  let saddleRejected := !(g0.apply me (.activate steed.id 0)).isOk
  crewedOk && saddleRejected

/-! ### 16. Pirated Copy (Rulings 1286, 15673, 15758, 15815, 15939) -/

#guard
  -- Copying Grizzly Bears makes it a Bear Pirate with combat-damage-to-player draw trigger;
  -- CR 205.3d (Ruling 15758): copying an animated Forest copies Forest (not a creature) and does NOT add Pirate!
  let g0 := addPermanent j22Main grizzlyBears me me
  let g0 := withBlueMana (addToHand g0 piratedCopy me) me 5
  let pc := handCardNamed g0 me "Pirated Copy"
  let gCast := stepToChoiceJ22 (mustApply (mustApply g0 me (.cast pc.id)) me .pay) 20
  let gCopied : Game :=
    match gCast.pending with
    | .chooseReplacement p choices => Idle.settle (mustApply gCast p (.chooseReplacement choices[0]!)) 30
    | _ => Idle.settle gCast 30
  let bears := gCopied.battlefield.filter (·.name == "Grizzly Bears")
  let hasPirateBear := bears.any fun b => gCopied.hasSubtype b .pirate && gCopied.hasSubtype b .bear
  -- CR 205.3d check: animate a Forest into a 3/3 Elemental creature, then cast Pirated Copy copying it!
  let gL0 := addPermanent j22Main forest me me
  let gL0 := withGreenMana (withBlueMana (addToHand (addToHand gL0 testAnimateLandJ22 me) piratedCopy me) me 5) me 1
  let f := namedPermanent gL0 "Forest"
  let wake := handCardNamed gL0 me "Wake Land J22"
  let gL1 := Idle.settle (mustApply (mustApply (mustApply gL0 me (.cast wake.id)) me (.target (.permanent f.id))) me .pay) 20
  let pcL := handCardNamed gL1 me "Pirated Copy"
  let gLCast := stepToChoiceJ22 (mustApply (mustApply gL1 me (.cast pcL.id)) me .pay) 20
  let gLCopied : Game :=
    match gLCast.pending with
    | .chooseReplacement p choices => Idle.settle (mustApply gLCast p (.chooseReplacement choices[0]!)) 30
    | _ => Idle.settle gLCast 30
  let copyLand? := gLCopied.battlefield.find? (fun o => o.id != f.id && o.name == "Forest")
  hasPirateBear &&
    copyLand?.any (fun cl => !gLCopied.isCreature cl && !gLCopied.hasSubtype cl .pirate)

/-! ### 17. Gideon, Champion of Justice (Rulings 15730, 15747, 15796, 15828) -/

#guard
  -- +1 adds 2 loyalty when opp controls 2 creatures (4+1+2=7); next turn 0 makes Gideon 7/7 Human Soldier
  -- planeswalker with indestructible; unpreventable Banefire (X=5) BOTH marks 5 damage AND removes 5 loyalty (7->2)!
  let g0 := enterPermanent (addPermanent (addPermanent j22Main grizzlyBears opp opp) hillGiant opp opp) gideonChampionOfJustice me
  let gid := namedPermanent g0 "Gideon, Champion of Justice"
  let g1 := Idle.settle (mustApply (mustApply g0 me (.activate gid.id 0)) me (.target (.player opp))) 30
  let loyAfterPlus := (namedPermanent g1 "Gideon, Champion of Justice").status.counterCount .loyalty
  let g2 := skipTo (skipTo g1 .end 30) .precombatMain 80
  let g2 := skipTo (skipTo g2 .end 30) .precombatMain 80
  let g2 := withRedMana (addToHand g2 banefire me) me 6
  let gid2 := namedPermanent g2 "Gideon, Champion of Justice"
  let gAnim := Idle.settle (mustApply g2 me (.activate gid2.id 1)) 30
  let gidAnim := namedPermanent gAnim "Gideon, Champion of Justice"
  let bf := handCardNamed gAnim me "Banefire"
  let gHit := Idle.settle (mustApply (mustApply (mustApply (mustApply gAnim me (.cast bf.id)) me (.chooseX 5)) me (.target (.permanent gidAnim.id))) me .pay) 30
  let gidHit := namedPermanent gHit "Gideon, Champion of Justice"
  loyAfterPlus == 7 &&
    gAnim.isCreature gidAnim && gAnim.isPlaneswalker gidAnim &&
    gAnim.power gidAnim == 7 && gAnim.toughness gidAnim == 7 &&
    -- Unpreventable damage both marks 5 damage AND removes 5 loyalty counters (Rulings 15796, 15828)
    gidHit.status.damage == 5 && gidHit.status.counterCount .loyalty == 2

/-! ### 18. Isu the Abominable (Rulings 16026, 16100) -/

#guard
  -- Allows playing Snow-Covered Island from library top, rejects playing non-snow Island from library top!
  let gSnow := addToLibraryTop (addPermanent j22Main isuTheAbominable me me) snowCoveredIsland me
  let topSnowId := (gSnow.player me).library.back!
  let canPlaySnow := (gSnow.apply me (.playLand topSnowId)).isOk
  let gPlain := addToLibraryTop (addPermanent j22Main isuTheAbominable me me) island me
  let topPlainId := (gPlain.player me).library.back!
  let cantPlayPlain := !(gPlain.apply me (.playLand topPlainId)).isOk
  canPlaySnow && cantPlayPlain

/-! ### 19. Brazen Cannonade, Cone of Flame, So Tiny, Emiel, Magnanimous Magistrate & Zask -/

#guard
  -- Brazen Cannonade: Raid exiles top card playable until end of combat on your next turn;
  -- playable during next turn's precombatMain, NO LONGER playable during next turn's postcombatMain!
  let g0 := addToLibraryTop (addPermanent (addPermanent j22Main brazenCannonade me me) grizzlyBears me me) shock me
  let bear := namedPermanent g0 "Grizzly Bears"
  let gAtk := skipToPending g0 .declareAttackers 30
  let gDecl := mustApply gAtk me (.declareAttackers #[bear.id])
  let gPost := Idle.settle (skipTo gDecl .postcombatMain 60) 30
  let exShock? := gPost.objects.find? (fun o => o.name == "Shock" && o.zone == .exile)
  -- Advance to P0's next precombatMain (Turn 3) -> Shock IS playable; then to P0's next postcombatMain -> expired!
  let gOppMain := skipTo (skipTo gPost .end 30) .precombatMain 60
  let gNextMain := withRedMana (skipTo (skipTo gOppMain .end 30) .precombatMain 60) me 1
  let canCastNextMain :=
    match exShock? with
    | some s => (gNextMain.apply me (.cast s.id)).isOk
    | none => false
  let gNextPost := withRedMana (skipTo gNextMain .postcombatMain 60) me 1
  let expiredNextPost :=
    match exShock? with
    | some s => !(gNextPost.apply me (.cast s.id)).isOk
    | none => false
  exShock?.isSome && canCastNextMain && expiredNextPost

#guard
  -- Cone of Flame deals 1, 2, 3 to three distinct targets; So Tiny scales -2/-0 -> -6/-0 at 7+ cards in gy!
  let g0 := addPermanent (addPermanent j22Main grizzlyBears opp opp) hillGiant opp opp
  let g0 := withRedMana (addToHand g0 coneOfFlame me) me 5
  let cf := handCardNamed g0 me "Cone of Flame"
  let bear := namedPermanent g0 "Grizzly Bears"
  let hg := namedPermanent g0 "Hill Giant"
  let g1 := mustApply (mustApply g0 me (.cast cf.id)) me (.target (.permanent bear.id))
  let g2 := mustApply g1 me (.target (.permanent hg.id))
  let g3 := mustApply g2 me (.target (.player opp))
  let gDone := Idle.settle (mustApply g3 me .pay) 30
  let coneOk :=
    (namedPermanent gDone "Grizzly Bears").status.damage == 1 &&
    (namedPermanent gDone "Hill Giant").status.damage == 2 &&
    (gDone.player opp).life == 17
  -- So Tiny: -2/-0 with <7 cards in controller's gy, -6/-0 with 7 cards in controller's gy!
  let gS0 := addPermanent j22Main hillGiant opp opp
  let gS0 := addAttachedAura gS0 soTiny (namedPermanent gS0 "Hill Giant") me me
  let pSmall := gS0.power (namedPermanent gS0 "Hill Giant")
  let gS7 := [0,1,2,3,4,5,6].foldl (fun g _ => addToGraveyard g shock opp) gS0
  let pBig := gS7.power (namedPermanent gS7 "Hill Giant")
  coneOk && pSmall == 1 && pBig == -3

#guard
  -- Emiel the Blessed, Magnanimous Magistrate (reprieve counters), and Zask (play land from gy)!
  let gE0 := addPermanent j22Main emielTheBlessed me me
  let gE0 := withGreenMana (withWhiteMana (addToHand gE0 grizzlyBears me) me 3) me 2
  let gb := handCardNamed gE0 me "Grizzly Bears"
  let gE1 := stepToChoiceJ22 (mustApply (mustApply gE0 me (.cast gb.id)) me .pay) 20
  let gE2 := Idle.settle (mustApply gE1 me .accept) 30
  let emielOk := (namedPermanent gE2 "Grizzly Bears").status.counterCount .plusOnePlusOne == 1
  -- Magnanimous Magistrate enters with 5 reprieve counters; when Grizzly Bears (MV 2) dies, remove 2 -> returns!
  let gM0 := enterPermanent (addPermanent j22Main grizzlyBears me me) magnanimousMagistrate me
  let mmPre := (namedPermanent gM0 "Magnanimous Magistrate").status.counterCount .reprieve
  let gM1 := stepToChoiceJ22 ((gM0.destroyPermanent (namedPermanent gM0 "Grizzly Bears")).receivePriority me) 20
  let gM2 := Idle.settle (mustApply gM1 me .accept) 30
  let magOk :=
    mmPre == 5 &&
    onBattlefield gM2 "Grizzly Bears" &&
    (namedPermanent gM2 "Magnanimous Magistrate").status.counterCount .reprieve == 3
    -- Zask, Skittering Swarmlord allows playing a Forest from graveyard!
  let gZ0 := addToGraveyard (addPermanent j22Main zaskSkitteringSwarmlord me me) forest me
  let fGy := namedGraveyardCard gZ0 me "Forest"
  let gZ1 := mustApply gZ0 me (.playLand fGy.id)
  let zaskOk := onBattlefield gZ1 "Forest"
  emielOk && magOk && zaskOk

/-! ### 20. Regression tests for PR review findings (Karn restart, Agrus Kos, Psychopath, Kothophed) -/

#guard
  -- Regression 1 (Karn restart history isolation): spells cast, turns taken, combat damage dealt,
  -- and Yidaro cycling count from before Karn's -14 restart must NOT leak into the restarted game,
  -- while the full `g.events` replay log stays intact.
  let g0 := enterPermanent (addPermanent j22Main grizzlyBears me me) karnLiberated me
  let g0 := g0.addCounters (namedPermanent g0 "Karn Liberated") .loyalty 20
  -- Cast Shock pre-restart
  let g1 := withRedMana (addToHand g0 shock me) me 1
  let sh := handCardNamed g1 me "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g1 me (.cast sh.id)) me (.target (.player opp))) me .pay) 30
  -- Deal combat damage to opp with Grizzly Bears pre-restart
  let gAtk := skipToPending g1 .declareAttackers 30
  let gPostCbt := skipTo (Idle.settle (mustApply gAtk me (.declareAttackers #[(namedPermanent gAtk "Grizzly Bears").id])) 40) .postcombatMain 40
  let envMe : EvalEnv := { controller := me }
  let dmgPreOk := EvalExpr.matchesPlayerFilter gPostCbt envMe
    { relation := .opponent, pred := .wasDealtCombatDamageThisGameBy (.hasType .creature) } opp
  -- Cycle Yidaro 3 times pre-restart
  let cycleY (g : Game) : Game :=
    let g := withRedMana (addToHand g yidaroWanderingMonster me) me 2
    let yc := handCardNamed g me "Yidaro, Wandering Monster"
    Idle.settle (mustApply (mustApply g me (.activate yc.id 0)) me .pay) 30
  let gCyc3 := cycleY (cycleY (cycleY gPostCbt))
  -- Advance to next P0 main phase so turnsTaken > 1, then activate Karn -14
  let gNext := skipTo (skipTo gCyc3 .end 30) .precombatMain 80
  let gNext := skipTo (skipTo gNext .end 30) .precombatMain 80
  let karnN := namedPermanent gNext "Karn Liberated"
  let gRestart := Idle.settle (mustApply gNext me (.activate karnN.id 2)) 80
  let gPost := skipTo gRestart .precombatMain 80
  let spellsPost := EvalExpr.evalValue gPost envMe (.playerMetric .spellsCastThisGame .you)
  let myTurnsPost := EvalExpr.evalValue gPost envMe (.playerMetric .turnsTakenThisGame .you)
  let oppTurnsPost := EvalExpr.evalValue gPost envMe (.playerMetric .turnsTakenThisGame (.matching .opponent .any))
  let dmgPostIsolated := !EvalExpr.matchesPlayerFilter gPost envMe
    { relation := .opponent, pred := .wasDealtCombatDamageThisGameBy (.hasType .creature) } opp
  -- Cycling Yidaro ONCE in the restarted game must NOT put it onto the battlefield!
  let gPostCyc1 := cycleY gPost
  dmgPreOk &&
    spellsPost == 0 &&
    myTurnsPost == 1 &&
    oppTurnsPost == 0 &&
    dmgPostIsolated &&
    !onBattlefield gPostCyc1 "Yidaro, Wandering Monster" &&
    gPost.currentGameEvents.size < gPost.events.size

#guard
  -- Regression 2 (Karn simultaneous post-restart battlefield entry):
  -- (a) Pirated Copy + Grizzly Bears exiled with Karn (+4 from hand) in EITHER order enter
  --     simultaneously, so Pirated Copy cannot choose Grizzly Bears to copy (CR 614.12 / 727.6):
  --     it enters as a 0/0 and goes to its owner's graveyard on SBA instead of becoming a 2/2 Bear!
  -- (b) Entry Witness + Grizzly Bears entering simultaneously DO see each other's ETB triggers.
  let runPair (firstCard secondCard : CardDef) : Game :=
    let g0 := enterPermanent (addToHand (addToHand j22Main firstCard opp) secondCard opp) karnLiberated me
    let g0 := g0.addCounters (namedPermanent g0 "Karn Liberated") .loyalty 30
    let k1 := namedPermanent g0 "Karn Liberated"
    let c1 := handCardNamed g0 opp firstCard.name
    let g1 := mustApply (mustApply g0 me (.activate k1.id 0)) me (.target (.player opp))
    let g1 := Idle.settle (mustApply (stepToChoiceJ22 g1 20) opp (.choosePermanents #[c1.id])) 30
    let g2 := skipTo (skipTo g1 .end 30) .precombatMain 80
    let g2 := skipTo (skipTo g2 .end 30) .precombatMain 80
    let k2 := namedPermanent g2 "Karn Liberated"
    let c2 := handCardNamed g2 opp secondCard.name
    let g2 := mustApply (mustApply g2 me (.activate k2.id 0)) me (.target (.player opp))
    let g2 := Idle.settle (mustApply (stepToChoiceJ22 g2 20) opp (.choosePermanents #[c2.id])) 30
    let g3 := skipTo (skipTo g2 .end 30) .precombatMain 80
    let g3 := skipTo (skipTo g3 .end 30) .precombatMain 80
    let k3 := namedPermanent g3 "Karn Liberated"
    let gRestart := Idle.settle (mustApply g3 me (.activate k3.id 2)) 80
    skipTo gRestart .precombatMain 80
  let gBearFirst := runPair grizzlyBears piratedCopy
  let gCopyFirst := runPair piratedCopy grizzlyBears
  let gWitness := runPair grizzlyBears testEtbWitnessJ22
  (gBearFirst.battlefield.filter (·.name == "Grizzly Bears")).size == 1 &&
    !onBattlefield gBearFirst "Pirated Copy" &&
    ((gBearFirst.player opp).graveyard.any fun id => (gBearFirst.object! id).name == "Pirated Copy") &&
    (gCopyFirst.battlefield.filter (·.name == "Grizzly Bears")).size == 1 &&
    !onBattlefield gCopyFirst "Pirated Copy" &&
    ((gCopyFirst.player opp).graveyard.any fun id => (gCopyFirst.object! id).name == "Pirated Copy") &&
    onBattlefield gWitness "Grizzly Bears" &&
    onBattlefield gWitness "Entry Witness J22" &&
    (gWitness.player me).life == 22

#guard
  -- Regression 5 (Agrus Kos copy-order choice, Ruling 15999):
  -- Controller chooses the order copies are pushed onto the stack (last listed resolves first),
  -- with the original ability remaining underneath on the stack.
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent j22Main
    agrusKosEternalSoldier me me) grizzlyBears me me) hillGiant me me) testTapPumpAbilityJ22 me me
  let g0 := withWhiteMana g0 me 2
  let agrus := namedPermanent g0 "Agrus Kos, Eternal Soldier"
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let mentor := namedPermanent g0 "Battle Mentor J22"
  -- Activate Battle Mentor targeting Agrus Kos; since Battle Mentor itself is also a creature we
  -- control, exclude Mentor by tapping/using a non-creature or just verify among the 3 copies!
  -- Actually Battle Mentor IS a legal target too (3 other creatures: Bear, Giant, Mentor)!
  let gOpt := stepToChoiceJ22 (mustApply (mustApply g0 me (.activate mentor.id 0)) me (.target (.permanent agrus.id))) 20
  let gOrder := mustApply gOpt me .accept
  let isOrderPrompt :=
    match gOrder.pending with
    | .resolutionChoice p (.orderObjects ids .stack _ true (some _)) =>
      p == me && ids.size == 3 && ids.contains bear.id && ids.contains giant.id && ids.contains mentor.id
    | _ => false
  -- Order A: [mentor, bear, giant] -> giant copy is on TOP and resolves FIRST!
  let gStackA := mustApply gOrder me (.choosePermanents #[mentor.id, bear.id, giant.id])
  let stackAOk := gStackA.stack.size == 4 &&
    gStackA.stack[0]!.targets == #[.permanent agrus.id] &&
    gStackA.stack[1]!.targets == #[.permanent mentor.id] &&
    gStackA.stack[2]!.targets == #[.permanent bear.id] &&
    gStackA.stack[3]!.targets == #[.permanent giant.id]
  let gStepA1 := passBoth gStackA
  let firstAIsGiant :=
    gStepA1.power (namedPermanent gStepA1 "Hill Giant") == 5 &&
    gStepA1.power (namedPermanent gStepA1 "Grizzly Bears") == 2 &&
    gStepA1.power (namedPermanent gStepA1 "Agrus Kos, Eternal Soldier") == 3
  -- Order B: [mentor, giant, bear] -> bear copy is on TOP and resolves FIRST!
  let gStackB := mustApply gOrder me (.choosePermanents #[mentor.id, giant.id, bear.id])
  let stackBOk := gStackB.stack.size == 4 &&
    gStackB.stack[0]!.targets == #[.permanent agrus.id] &&
    gStackB.stack[3]!.targets == #[.permanent bear.id]
  let gStepB1 := passBoth gStackB
  let firstBIsBear :=
    gStepB1.power (namedPermanent gStepB1 "Grizzly Bears") == 4 &&
    gStepB1.power (namedPermanent gStepB1 "Hill Giant") == 3 &&
    gStepB1.power (namedPermanent gStepB1 "Agrus Kos, Eternal Soldier") == 3
  -- Fully settling resolves original targeting Agrus Kos last (5/6).
  let gDoneA := Idle.settle gStepA1 40
  isOrderPrompt && stackAOk && firstAIsGiant && stackBOk && firstBIsBear &&
    gDoneA.power (namedPermanent gDoneA "Agrus Kos, Eternal Soldier") == 5

#guard
  -- Regression 6 (Agrus Kos `onlyTarget` on retargeting):
  -- (a) Retargeting one slot of a 2-target ability from (Bear, Giant) to (Agrus Kos, Giant)
  --     must NOT trigger Agrus Kos because Giant is still a target!
  -- (b) Retargeting a 1-target ability from Bear to Agrus Kos MUST trigger Agrus Kos!
  let rec settleTrackBool (g : Game) (fuel : Nat) (seen : Bool) : Game × Bool :=
    match fuel with
    | 0 => (g, seen)
    | n + 1 =>
      let seen' := seen || match g.pending with | .resolutionChoice _ (.chooseBool ..) => true | _ => false
      if g.stack.isEmpty && g.pending == .none && !g.hasWaitingTriggers then (g, seen')
      else settleTrackBool (applyIdle g) n seen'
  -- Case A: 2-target ability retargeted to (Agrus Kos, Giant)
  let gA0 := addPermanent (addPermanent (addPermanent (addPermanent j22Main
    agrusKosEternalSoldier me me) grizzlyBears me me) hillGiant me me) testDualTargetAbilityJ22 me me
  let gA0 := withWhiteMana (withRedMana (addToHand gA0 testRetargetJ22 me) me 2) me 2
  let agrusA := namedPermanent gA0 "Agrus Kos, Eternal Soldier"
  let bearA := namedPermanent gA0 "Grizzly Bears"
  let giantA := namedPermanent gA0 "Hill Giant"
  let twinA := namedPermanent gA0 "Twin Mentor J22"
  let gA1 := mustApply (mustApply gA0 me (.activate twinA.id 0)) me (.targets #[.permanent bearA.id, .permanent giantA.id])
  let abIdA := gA1.stack.back!.objectId
  let retgtA := handCardNamed gA1 me "Shift Aim J22"
  let gA2 := mustApply (mustApply (mustApply gA1 me (.cast retgtA.id)) me (.target (.card abIdA))) me .pay
  let gARet := stepToChoiceJ22 gA2 20
  -- Change slot 0 (Bear -> Agrus Kos), decline slot 1 (keeps Giant!)
  let gARet1 := mustApply gARet me (.choosePermanents #[agrusA.id])
  let gARet2 := mustApply gARet1 me .decline
  let (gADone, sawAgrusDual) := settleTrackBool gARet2 40 false
  -- Case B: 1-target ability retargeted from Bear to Agrus Kos
  let gB0 := addPermanent (addPermanent (addPermanent j22Main
    agrusKosEternalSoldier me me) grizzlyBears me me) testTapPumpAbilityJ22 me me
  let gB0 := withWhiteMana (withRedMana (addToHand gB0 testRetargetJ22 me) me 2) me 2
  let agrusB := namedPermanent gB0 "Agrus Kos, Eternal Soldier"
  let bearB := namedPermanent gB0 "Grizzly Bears"
  let mentorB := namedPermanent gB0 "Battle Mentor J22"
  let gB1 := mustApply (mustApply gB0 me (.activate mentorB.id 0)) me (.target (.permanent bearB.id))
  let abIdB := gB1.stack.back!.objectId
  let retgtB := handCardNamed gB1 me "Shift Aim J22"
  let gB2 := mustApply (mustApply (mustApply gB1 me (.cast retgtB.id)) me (.target (.card abIdB))) me .pay
  let gBRet := stepToChoiceJ22 gB2 20
  let gBRet1 := mustApply gBRet me (.choosePermanents #[agrusB.id])
  let (_, sawAgrusSingle) := settleTrackBool gBRet1 40 false
  !sawAgrusDual && sawAgrusSingle &&
    gADone.power (namedPermanent gADone "Agrus Kos, Eternal Soldier") == 4 &&
    gADone.power (namedPermanent gADone "Hill Giant") == 4 &&
    gADone.power (namedPermanent gADone "Grizzly Bears") == 2

#guard
  -- Regression 7 (Goblin Psychopath simultaneous multi-blocker damage & double strike):
  -- (a) Blocked by Grizzly Bears (2/2) + Hill Giant (3/3) and losing the flip: ALL 5 combat damage
  --     (2 + 3) is redirected to controller (P0=15, P1=20) and NEITHER blocker takes any damage!
  -- (b) With double strike and losing the flip: first-strike combat damage deals 5 to controller
  --     and consumes the "next time" replacement effect, so regular combat damage deals 5 to opp!
  -- Case A: multi-blocker
  let gA0 := addPermanent (addPermanent (addPermanent j22Main goblinPsychopath me me) grizzlyBears opp opp) hillGiant opp opp
  let gpA := namedPermanent gA0 "Goblin Psychopath"
  let bearA := namedPermanent gA0 "Grizzly Bears"
  let giantA := namedPermanent gA0 "Hill Giant"
  let gA1 := mustApply (skipToPending gA0 .declareAttackers 30) me (.declareAttackers #[gpA.id])
  let gAFlip := passBothRawJ22 gA1
  let gALose := mustApply gAFlip me (.supplyIndex 1)
  let gABlk := skipToPending gALose .declareBlockers 30
  let gABlkd := mustApply gABlk opp (.declareBlockers #[(bearA.id, gpA.id), (giantA.id, gpA.id)])
  let gAPost := skipTo (Idle.settle gABlkd 40) .postcombatMain 40
  let multiOk :=
    (gAPost.player me).life == 15 &&
    (gAPost.player opp).life == 20 &&
    onBattlefield gAPost "Grizzly Bears" &&
    onBattlefield gAPost "Hill Giant" &&
    (namedPermanent gAPost "Grizzly Bears").status.damage == 0 &&
    (namedPermanent gAPost "Hill Giant").status.damage == 0
  -- Case B: double strike unblocked
  let gB0 := addPermanent j22Main goblinPsychopath me me
  let gpB := namedPermanent gB0 "Goblin Psychopath"
  let gB0 := gB0.createEffect (.keywordsUntilEot gpB.id #[Keyword.doubleStrike])
  let gB1 := mustApply (skipToPending gB0 .declareAttackers 30) me (.declareAttackers #[gpB.id])
  let gBFlip := passBothRawJ22 gB1
  let gBPost := skipTo (Idle.settle (mustApply gBFlip me (.supplyIndex 1)) 60) .postcombatMain 60
  let dsOk := (gBPost.player me).life == 15 && (gBPost.player opp).life == 15
  multiOk && dsOk

#guard
  -- Regression 8 (Permanent->player redirected damage routes through normal player damage handling):
  -- With controller at 3 life + Worship (life floor at 1), Goblin Psychopath losing the flip
  -- leaves controller at 1 life in ALL three paths: (a) blocked combat, (b) unblocked combat,
  -- and (c) noncombat permanent damage (Fierce Bite) redirected to controller via `markDamageOn`!
  let setupWorship3 : Game :=
    let g := addPermanent (addPermanent (addPermanent j22Main goblinPsychopath me me) testWorshipJ22 me me) testBigTargetJ22 opp opp
    g.loseLife me 17
  -- Case A: blocked combat damage redirected to controller -> clamped at 1 life!
  let gA0 := setupWorship3
  let gpA := namedPermanent gA0 "Goblin Psychopath"
  let ogreA := namedPermanent gA0 "Hill Ogre J22"
  let gA1 := mustApply (skipToPending gA0 .declareAttackers 30) me (.declareAttackers #[gpA.id])
  let gALose := mustApply (passBothRawJ22 gA1) me (.supplyIndex 1)
  let gABlk := mustApply (skipToPending gALose .declareBlockers 30) opp (.declareBlockers #[(ogreA.id, gpA.id)])
  let gAPost := skipTo (Idle.settle gABlk 40) .postcombatMain 40
  -- Case B: unblocked combat damage redirected to controller -> clamped at 1 life!
  let gB0 := setupWorship3
  let gpB := namedPermanent gB0 "Goblin Psychopath"
  let gB1 := mustApply (skipToPending gB0 .declareAttackers 30) me (.declareAttackers #[gpB.id])
  let gBPost := skipTo (Idle.settle (mustApply (passBothRawJ22 gB1) me (.supplyIndex 1)) 40) .postcombatMain 40
  -- Case C: noncombat bite damage redirected to controller (combatOnly := false) -> clamped at 1 life!
  let gC0 := withGreenMana (addToHand setupWorship3 testBiteJ22 me) me 2
  let gpC := namedPermanent gC0 "Goblin Psychopath"
  let ogreC := namedPermanent gC0 "Hill Ogre J22"
  let gCRedir := gC0.createEffect
    (.replacement { id := { kind := .redirectDamage, object := some gpC.id, player := some me },
                    controller := some me, affectedPlayer := me,
                    kind := .redirectDamageFromSource gpC.id me (combatOnly := false) (nextTimeOnly := true) }
      .untilEndOfTurn)
  let biteC := handCardNamed gCRedir me "Fierce Bite J22"
  let gC2 := mustApply (mustApply gCRedir me (.cast biteC.id)) me (.target (.permanent gpC.id))
  let gC3 := Idle.settle (mustApply (mustApply gC2 me (.target (.permanent ogreC.id))) me .pay) 40
  (gAPost.player me).life == 1 &&
    (namedPermanent gAPost "Hill Ogre J22").status.damage == 0 &&
    (gBPost.player me).life == 1 &&
    (gC3.player me).life == 1 &&
    (namedPermanent gC3 "Hill Ogre J22").status.damage == 0

#guard
  -- Regression 9 (Unambiguous final redirection destination):
  -- Blocked Goblin Psychopath loses flip (blocker -> controller) and controller has Pariah
  -- attached to Colossus J22 (controller -> Colossus): ALL 5 damage goes to Colossus J22,
  -- controller takes 0 damage (stays at 20 life), and blocker takes 0 damage!
  let g0 := addPermanent (addPermanent (addPermanent j22Main goblinPsychopath me me) testBigBodyJ22 me me) grizzlyBears opp opp
  let col := namedPermanent g0 "Colossus J22"
  let g0 := addAttachedAura g0 testPariahJ22 col me me
  let gp := namedPermanent g0 "Goblin Psychopath"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (skipToPending g0 .declareAttackers 30) me (.declareAttackers #[gp.id])
  let gLose := mustApply (passBothRawJ22 g1) me (.supplyIndex 1)
  let gBlk := mustApply (skipToPending gLose .declareBlockers 30) opp (.declareBlockers #[(bear.id, gp.id)])
  let gPost := skipTo (Idle.settle gBlk 40) .postcombatMain 40
  (gPost.player me).life == 20 &&
    (gPost.player opp).life == 20 &&
    onBattlefield gPost "Grizzly Bears" &&
    (namedPermanent gPost "Grizzly Bears").status.damage == 0 &&
    (namedPermanent gPost "Colossus J22").status.damage == 5

#guard
  -- Regression 10 (Kothophed "owned by another player" includes teammates in 2HG):
  -- Self-owned permanent dying does NOT trigger; teammate-owned permanent dying DOES trigger;
  -- opponent-owned permanent dying DOES trigger!
  let g0 := skipTo miniTwoHeadedGiant .precombatMain 60
  let p0 := g0.activePlayer
  let pMate := (g0.livingPlayers.find? fun pl => pl.id != p0 && g0.areTeammates p0 pl.id).get!.id
  let pOpp := (g0.livingPlayers.find? fun pl => pl.id != p0 && !g0.areTeammates p0 pl.id).get!.id
  let g0 := addPermanent g0 kothophedSoulHoarder p0 p0
  let g0 := addPermanent (addPermanent (addPermanent g0 testElfJ22 p0 p0) testGoblinJ22 pMate pMate) grizzlyBears pOpp pOpp
  let hand0 := (g0.player p0).hand.size
  let life0 := (g0.player p0).life
  -- 1. Own permanent dies -> NO trigger!
  let g1 := Idle.settle ((g0.destroyPermanent (namedPermanent g0 "Wood Elf J22")).receivePriority p0) 30
  let selfNoTrig := (g1.player p0).hand.size == hand0 && (g1.player p0).life == life0
  -- 2. Teammate's permanent dies -> TRIGGERS (draws 1, loses 1 life)!
  let g2 := Idle.settle ((g1.destroyPermanent (namedPermanent g1 "Cave Goblin J22")).receivePriority p0) 30
  let mateTrig := (g2.player p0).hand.size == hand0 + 1 && (g2.player p0).life == life0 - 1
  -- 3. Opponent's permanent dies -> TRIGGERS (draws 1 more, loses 1 more life)!
  let g3 := Idle.settle ((g2.destroyPermanent (namedPermanent g2 "Grizzly Bears")).receivePriority p0) 30
  let oppTrig := (g3.player p0).hand.size == hand0 + 2 && (g3.player p0).life == life0 - 2
  selfNoTrig && mateTrig && oppTrig

#guard
  -- Regression 12 (Karn restart isolates `drewFromEmpty` and `beheldQualities`, CR 704.5b / 727):
  -- Attempting to draw from an empty library while protected by Platinum Guard J22 sets
  -- `drewFromEmpty me = true` without losing; restarting with Karn shuffles Platinum Guard away
  -- into a full rebuilt library and MUST NOT trigger a deck-out loss in the restarted game,
  -- and pre-restart `beheldQualities` must also reset to empty!
  let g0 := enterPermanent (addPermanent j22Main testPlatinumAngelJ22 me me) karnLiberated me
  let g0 := g0.addCounters (namedPermanent g0 "Karn Liberated") .loyalty 20
  -- Empty P0's library (moving library cards to graveyard) and attempt to draw 1 card while protected
  let libIds := (g0.player me).library
  let gEmpty := libIds.foldl (fun g id => (g.move id (.graveyard me) none).1) g0
  let gDrew := Idle.settle ((gEmpty.draw me 1).receivePriority me) 20
  let gBeheld := gDrew.record (GameEvent.beheld gDrew.turnNumber me .dragon (.oneShotEffect none none (some me)))
  let preDrewOk := !gBeheld.over && gBeheld.drewFromEmpty me && !(gBeheld.beheldQualities me).isEmpty
  -- Restart the game with Karn -14 (Platinum Guard J22 is shuffled into P0's rebuilt library!)
  let karn := namedPermanent gBeheld "Karn Liberated"
  let gRestart := Idle.settle (mustApply gBeheld me (.activate karn.id 2)) 80
  let gPost := skipTo gRestart .precombatMain 80
  preDrewOk &&
    !gPost.over &&
    !(gPost.player me).lost &&
    !(gPost.drewFromEmpty me) &&
    (gPost.beheldQualities me).isEmpty &&
    !(gPost.player me).library.isEmpty

end Mtg.Engine.J22RulingTests.Part2
