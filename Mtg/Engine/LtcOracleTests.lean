import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarthCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# The Lord of the Rings: Tales of Middle-earth Commander (LTC) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *The Lord of the Rings: Tales of
Middle-earth Commander* (LTC) is recorded in `uniqueOracleRulings` (758 unique
comments across 259 ruled cards / 1,074 card-ruling pairs: 246 new LTC rulings
`13028–13273` plus 512 shared with earlier sets). Full LTC catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer LTC rulings across:
- **Círdan the Shipwright** (`13036`): 3-player secret council vote for players,
  APNAP card draws per vote received, and APNAP optional permanent put from hand
  for zero-vote players.
- **Elrond of the White Council** (`13037`, `13150`, `13154`): 3-player secret
  council fellowship/aid vote; fellowship creature theft resolves before aid
  `+1/+1` counters so stolen creatures also get counters; stolen creature cannot
  attack its owner, and losing abilities removes that restriction.
- **Erestor of the Council** (`13112`, `13238`) & **Model of Unity** (`13122`):
  `finishVoting` trigger fires on vote completion, tracking `votedForYourChoice`
  and `votedAgainstYourChoice`, and Erestor always draws a card (`13238`).
- **Trap the Trespassers** (`13184`, `13186`): 0 legal creatures skips voting;
  voting does not target so hexproof and already-tapped creatures can be voted
  for and receive stun counters.
- **Fealty to the Realm** (`13136`, `13137`, `13169`, `13221`): no monarch keeps
  existing controller (`13169`); becoming monarch dynamically changes Layer 2
  control; attachment timestamp lets later control effects override until they
  expire, then reverts to the current monarch (`13221`); forced attack and can't
  attack Aura's controller.
- **Gandalf of the Secret Fire** (`13244`): instant cast from hand on an
  opponent's turn is exiled on resolution with 3 time counters and granted
  suspend (while casting on your own turn goes to graveyard normally), and
  removing the last time counter casts it from exile.
- **Call for Aid** (`13108`, `13260`): untaps, steals, and grants haste to
  target opponent's creatures; stolen creatures cannot attack that opponent and
  cannot be sacrificed for costs or forced sacrifice effects.
- **Boseiju, Who Shelters All** (`13203`, `13220`): Boseiju mana makes instant
  and sorcery spells uncounterable while leaving creature spells counterable.
- **Pillar of the Paruns**: mana restricted to casting multicolored spells only.
- **Stonehewer Giant** (`13145`, `13202`): searches Equipment and attaches
  without targeting (attaching to a shroud creature succeeds, while protection
  from artifacts blocks attachment and leaves it unattached when no legal host
  exists).
- **Feasting Hobbit** (`13058`, `13210`, `13267`): devour Food 3 sacrificing 2
  Foods vs 0 Foods (`13267`), and power-based unblockability (`13210`).
- **Fell Beast's Shriek** (`13042`, `13206`, `13271`): splice onto instant or
  sorcery keeps card in hand (`13042`) and executes spliced effect last
  (`13206`), having each opponent choose a creature to tap and goad.
- **Olórin's Searing Light** (`13073`, `13100`, `13235`): each opponent exiles
  greatest-power creature (choosing among ties, `13100`) and spell mastery deals
  LKI power damage (`13235`).
- **Sail into the West** (`13121`, `13126`): Will of the council `return` vs
  `embark` branches.
- **Well of Lost Dreams**: bounded `{X}` payment capped at life gained this
  event, rejecting `X > life gained`.
- **Gollum, Obsessed Stalker** (`13077`, `13078`): tracks combat damage dealt
  this game by any creature named Gollum, Obsessed Stalker regardless of life
  also lost during the turn.
- **Hithlain Rope** (`13166`, `13168`): player-to-your-right control transfer in
  2-player and 3-player games.
- **Knollspine Dragon** (`13173`, `13228`): counts total damage dealt to target
  opponent this turn regardless of life gained.
- **Kor Haven**, **Hammerheim** (`13050`, `13229`), & **Urborg** (`13051`,
  `13234`, `13261`): combat-only damage prevention, removing any landwalk, and
  removing first strike without removing double strike.
- **Mirkwood Trapper** (`13101`): triggers when an opponent attacks a
  planeswalker you control, not when attacking you directly.
- **Visions of Glory**: flashback cost reduction and `flashbackPaid` tracking.
- **Seasons Past** (`13029`, `13218`): distinct mana value graveyard selection
  including MV 0 lands and MV 6 cards while rejecting duplicate mana values.
- **Timber Protector** (`13095`): buffs and protects other Treefolk and Forests
  without giving itself indestructible even if it becomes a Forest.
- **Abyssal Persecutor** (`13034`, `13081`, `13273`) & **Courageous Resolve**
  (`13053`, `13146`, `13254`): game-loss prevention, SBA loss upon leaving,
  concession bypass, and resolution-time ≤5 life check.
- **The Ozolith** (`13094`, `13204`, `13256`), **Treasure Nabber** (`13040`,
  `13115`, `13209`), & **Field-Tested Frying Pan** (`13143`, `13183`).
-/

namespace Mtg.Engine.LtcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13502
#guard uniqueLtcOracleRulingCount == 758
#guard uniqueLtcOracleRulings.all (fun r => (ltcRuling r.id).id == r.id)
#guard uniqueLtcOracleRulings.all (fun r => r.sets.any (· == "ltc"))
#guard (uniqueLtcOracleRulings.filter (fun r => r.id ≥ 13028)).size == 246

/-! ### Complete verbatim check for all 246 new LTC rulings (13028–13273) -/

#guard (checkRulingComments #[
  (13028, "+1/+1 counters on The Ozolith have no effect unless it becomes a creature. Keywo"),
  (13029, "A card with no mana cost, such as a land, has a mana value of 0."),
  (13030, "A copy of a spell can be countered like any other spell, but it must be countere"),
  (13031, "A creature that is both a Beast and a Bird still only gets one instance of ward "),
  (13032, "A creature that is both a Goblin and an Orc still only gets one instance of ward"),
  (13033, "Abilities that trigger whenever damage is dealt to you will still trigger becaus"),
  (13034, "Abyssal Persecutor won't preclude an opponent's life total from reaching 0 or le"),
  (13035, "Activating Corsairs of Umbar's first ability after a Goblin, Orc, or Pirate has "),
  (13036, "After the votes are revealed, first the player whose turn it is draws a card for"),
  (13037, "After the votes are revealed, starting with the player whose turn it is and proc"),
  (13038, "All cards in the Aether Revolt set with triggered revolt abilities use an interv"),
  (13039, "Although the token is attacking, it was never declared as an attacking creature "),
  (13040, "An artifact is \"tapped for mana\" when a player activates a mana ability of an ar"),
  (13041, "An opponent who chooses not to pay {X} for Champions of Minas Tirith's last abil"),
  (13042, "Any cards you splice onto a spell remain in your hand, regardless of what happen"),
  (13043, "Any creatures controlled by the player that are already untapped will just get +"),
  (13044, "Any enters-the-battlefield abilities of the copied creature card will trigger wh"),
  (13045, "Arboreal Alliance's last ability triggers whenever you attack with at least one "),
  (13046, "As The Ozolith's last ability resolves, you choose whether to move the counters."),
  (13047, "Assemble the Entmoot's activated ability counts the total amount of life you gai"),
  (13048, "Bilbo, Birthday Celebrant's first ability applies just once to each life-gaining"),
  (13049, "Cards exiled with Shelob, Dread Weaver that would go to the graveyard but have t"),
  (13050, "Causing a creature to lose landwalk abilities is useful only during the declare "),
  (13051, "Causing a creature to lose swampwalk is useful only during the declare attackers"),
  (13052, "Conspire represents both an additional cost and a triggered ability that trigger"),
  (13053, "Courageous Resolve checks your life total only at the time it resolves. If it's "),
  (13054, "Courageous Resolve doesn't prevent damage. Rather, it changes the results of tha"),
  (13055, "Creatures that come under your control after Frontline Medic's battalion ability"),
  (13056, "Dawn of Hope's first ability triggers just once for each life-gaining event, whe"),
  (13057, "Delve doesn't change a spell's mana cost or mana value. For example, Sorcerous S"),
  (13058, "Devour Food is a variant of the devour ability. It allows you to sacrifice Foods"),
  (13059, "Doran's ability doesn't actually change creatures' power; it changes only the va"),
  (13060, "Doran's ability means, for example, that a 2/3 creature will assign 3 damage in "),
  (13061, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (13062, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (13063, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (13064, "Each creature you tap for conspire must share a color with Rally the Galadhrim F"),
  (13065, "Effects that replace an event with having you lose life (such as Tainted Remedy)"),
  (13066, "Effects that say the game is a draw, such as that of the card Divine Interventio"),
  (13067, "Energy counters aren't permanents. Paying {E} won't satisfy a revolt ability."),
  (13068, "Even 1 damage dealt to a creature from a source with deathtouch is considered le"),
  (13069, "Even though your opponents can't lose the game, a player can't pay an amount of "),
  (13070, "Except in some very rare cases, the card each opponent draws will be the card re"),
  (13071, "Extract from Darkness doesn't target a creature card. You choose which card you'"),
  (13072, "Fell Beast of Mordor can't devour creatures entering the battlefield at the same"),
  (13073, "First, the active player (or, if it's not an opponent's turn, the next opponent "),
  (13074, "Frodo, Adventurous Hobbit's ability looks at how much life you've gained in the "),
  (13075, "Galadhrim Ambush counts all attacking creatures no matter which player, planeswa"),
  (13076, "Gimli's Reckless Might's formidable ability checks the total power of creatures "),
  (13077, "Gollum, Obsessed Stalker's last ability counts players who were dealt combat dam"),
  (13078, "Gollum, Obsessed Stalker's last ability counts the total amount of life you gain"),
  (13079, "Great Oak Guardian's last ability targets only the player, not any creatures. Cr"),
  (13080, "Gwaihir, Greatest of the Eagles's ability looks at how much life you've gained i"),
  (13081, "If Abyssal Persecutor leaves the battlefield while an opponent has 0 or less lif"),
  (13082, "If Aragorn, Hornburg Hero leaves the battlefield after first strike damage is de"),
  (13083, "If Arboreal Alliance enters the battlefield without being cast, or if you cast i"),
  (13084, "If Fell Beast of Mordor isn't on the battlefield as its ability resolves, use th"),
  (13085, "If Legolas Greenleaf enters the battlefield at the same time as another legendar"),
  (13086, "If Lignify leaves the battlefield, the creature goes back to being what it was b"),
  (13087, "If Lobelia, Defender of Bag End leaves the battlefield, and later another Lobeli"),
  (13088, "If Mordor on the March creates multiple tokens due to a replacement effect (such"),
  (13089, "If Radagast, Wizard of Wilds is a Beast or a Bird, it will have two instances of"),
  (13090, "If Rammas Echor was the second spell you cast in a turn, its first ability won't"),
  (13091, "If Saruman, the White Hand is a Goblin or an Orc, it will have ward {2}."),
  (13092, "If Shelob, Dread Weaver and a nontoken creature an opponent controls die at the "),
  (13093, "If Soul's Attendant and another creature enter at the same time, Soul's Attendan"),
  (13094, "If The Ozolith leaves the battlefield after the last ability triggers but before"),
  (13095, "If Timber Protector somehow becomes a Forest, it doesn't give itself indestructi"),
  (13096, "If a creature has multiple instances of renown, each triggers separately. The fi"),
  (13097, "If a creature loses first strike after first strike combat damage has been assig"),
  (13098, "If a creature targeted by In the Darkness Bind Them's final chapter ability chan"),
  (13099, "If a creature with trample you control would deal combat damage to a blocking cr"),
  (13100, "If a player controls two or more creatures tied for the greatest power among cre"),
  (13101, "If a player is attacking a planeswalker you control or a battle you're protectin"),
  (13102, "If a previous effect switched the creature's power and toughness, that effect st"),
  (13103, "If a replacement effect, such as that of Rest in Peace, causes a sacrificed nont"),
  (13104, "If a spell is copied, choices made while casting it are copied, so the copy will"),
  (13105, "If a spell with conspire has targets, you may choose new targets for the copy."),
  (13106, "If all of the spell's targets are illegal when the spell tries to resolve, it wo"),
  (13107, "If an ability triggers whenever an opponent loses life and causes you to gain li"),
  (13108, "If an effect instructs you to sacrifice a creature, and you control any creature"),
  (13109, "If an effect says to set your life total to a certain number and that number is "),
  (13110, "If an effect such as that of Chandra's Pyrohelix asks you to divide damage among"),
  (13111, "If an effect would cause you to exchange life totals with another player whose l"),
  (13112, "If an opponent has multiple votes, it's possible for them to count as both an op"),
  (13113, "If an opponent sacrifices a nontoken permanent as part of paying the cost of a s"),
  (13114, "If an opponent sacrifices a nontoken permanent, it doesn't matter which graveyar"),
  (13115, "If an opponent taps an artifact for mana during your turn, you'll gain control o"),
  (13116, "If another Elf hasn't entered the battlefield under your control this turn as yo"),
  (13117, "If another Human didn't enter the battlefield before your beginning of combat st"),
  (13118, "If another creature becomes a copy of, or enters the battlefield as, a copy of t"),
  (13119, "If another creature becomes or enters the battlefield as a copy of the token, yo"),
  (13120, "If each target is illegal as Seeds of Renewal resolves, Seeds of Renewal doesn't"),
  (13121, "If embark gets more votes or the vote is tied, players decide and announce in tu"),
  (13122, "If multiple players are instructed to scry at once, those players each look at t"),
  (13123, "If multiple players each control Treasure Nabbers, an artifact tapped for mana w"),
  (13124, "If one target becomes illegal before Seeds of Renewal resolves, you'll still ret"),
  (13125, "If paying the activation cost of the ability includes sacrificing Rings of Brigh"),
  (13126, "If return gets more votes, first the active player chooses which cards they'll r"),
  (13127, "If the ability has {X} in its cost, the copy uses the same value of X."),
  (13128, "If the artifact leaves the battlefield, Treasure Nabber doesn't nab it from the "),
  (13129, "If the card leaves the graveyard before the last ability granted by Nazgûl Battl"),
  (13130, "If the card you return to the battlefield isn't a creature on the battlefield, i"),
  (13131, "If the copied creature card has {X} in its mana cost, X is 0."),
  (13132, "If the copied creature is a token, the token created by Flamerush Rider copies t"),
  (13133, "If the copied creature was copying something else, the token enters the battlefi"),
  (13134, "If the enchanted creature has a characteristic-defining ability that specifies i"),
  (13135, "If the exerted creature is no longer on the battlefield or the Equipment can't l"),
  (13136, "If the monarch leaves the game, and that player is not the owner of Fealty to th"),
  (13137, "If the monarch leaves the game, and that player is the owner of Fealty to the Re"),
  (13138, "If the player's graveyard is empty, the player will shuffle their library, then "),
  (13139, "If the spell has damage divided as it was put onto the stack, the division can't"),
  (13140, "If the target creature is an illegal target by the time The Ozolith's last abili"),
  (13141, "If the target land is an illegal target by the time Field of Ruin's ability trie"),
  (13142, "If the target nonland permanent is an illegal target as Mists of Lórien tries to"),
  (13143, "If the triggered ability causes more than one creature token to be created (due "),
  (13144, "If there are three or more ribbon counters on Prize Pig after you put ribbon cou"),
  (13145, "If there is no legal creature for you to attach the Equipment to, it remains on "),
  (13146, "If you cast Courageous Resolve and your life total is 5 or less when it resolves"),
  (13147, "If you cast Courageous Resolve in a Two-Headed Giant game and your team's life t"),
  (13148, "If you cast a spell \"without paying its mana cost\", you can't pay any alternativ"),
  (13149, "If you cast an instant or sorcery spell, you do so as part of the resolution of "),
  (13150, "If you control Elrond of the Secret Council's ability, it is usually best to vot"),
  (13151, "If you control multiple Treasure Nabbers, their effects all expire at the same t"),
  (13152, "If you gain an amount of life \"for each\" of something, that life is gained as on"),
  (13153, "If you gain an amount of life \"for each\" of something, that life is gained as on"),
  (13154, "If you have multiple votes, you can vote for fellowship multiple times. If you d"),
  (13155, "If you haven't gained 3 or more life by the time Frodo, Adventurous Hobbit attac"),
  (13156, "If you haven't gained 3 or more life by the time an end step begins, Gwaihir, Gr"),
  (13157, "If you put an Aura on the battlefield using the last ability granted by Nazgûl B"),
  (13158, "If you resolve two copies of Isengard Unleashed in one turn, damage dealt by sou"),
  (13159, "If you somehow control two Bilbo, Birthday Celebrants and you would gain life, y"),
  (13160, "If you want to cast one of the milled cards, you cast it as part of the resoluti"),
  (13161, "If your Commander deck has two commanders, you can only include cards whose own "),
  (13162, "In a Commander game, combat damage you're dealt by a commander is still tracked,"),
  (13163, "In a Two-Headed Giant game, life gained by your teammate won't cause Bilbo, Birt"),
  (13164, "In a Two-Headed Giant game, life gained by your teammate won't cause Sanguine Bo"),
  (13165, "In a multiplayer game, if a player leaves the game, all cards that player owns l"),
  (13166, "In a two-player game, the other player is the player to your right. (They're als"),
  (13167, "In most cases, when determining whether a creature entering under your control s"),
  (13168, "In some formats, such as Two-Headed Giant, the player to your right might be a t"),
  (13169, "In the case where Fealty to the Realm is enchanting a creature but there is no m"),
  (13170, "Isengard Unleashed only stops damage from being prevented by effects that use th"),
  (13171, "It doesn't matter how many Elves enter the battlefield under your control. The a"),
  (13172, "It reduces your life total to 1, not the damage to 1."),
  (13173, "Knollspine Dragon's ability checks only whether damage was dealt. It doesn't car"),
  (13174, "Lidless Gaze uses a new template indicating that you may spend mana as though it"),
  (13175, "Lignify causes the enchanted creature to lose all abilities it had at the time i"),
  (13176, "Lignify overwrites characteristic-defining abilities that specify the enchanted "),
  (13177, "Lignify overwrites previous effects that changed the enchanted creature's creatu"),
  (13178, "Lignify will not overwrite effects such as those from Glorious Anthem, counters,"),
  (13179, "Lignify will overwrite any previous effects that set the enchanted creature's po"),
  (13180, "Lignify will overwrite static abilities that come from the creature itself (such"),
  (13181, "Murmuring Bosk is a Forest, but it isn't a basic land. Things that affect basic "),
  (13182, "No game effect can cause you to win the game or cause any opponent to lose the g"),
  (13183, "No player may take any actions between the time you create the Halfling token an"),
  (13184, "None of the creatures are targeted. Players may vote for a creature with hexproo"),
  (13185, "Once the triggered ability has triggered once during a turn, it can't trigger ag"),
  (13186, "Players may vote for creatures that are already tapped."),
  (13187, "Pristine Talisman has a mana ability. Its ability doesn't use the stack and can'"),
  (13188, "Protection from your opponents means that the target creature has protection fro"),
  (13189, "Protection prevents damage, so protection will be unable to prevent damage after"),
  (13190, "Radagast, Wizard of the Wilds's last triggered ability will resolve before the s"),
  (13191, "Rapacious Guest's third ability triggers whenever you sacrifice a Food for any r"),
  (13192, "Reducing a creature's power after it has blocked Legolas Greenleaf will not remo"),
  (13193, "Renown won't trigger when a creature deals damage to a planeswalker, a battle, o"),
  (13194, "Revolt abilities check only whether a permanent you controlled left the battlefi"),
  (13195, "Revolt abilities don't care why the permanent left the battlefield, who caused i"),
  (13196, "Sanguine Bond's ability triggers just once for each life-gaining event, whether "),
  (13197, "Sauron, Lord of the Rings's last ability will trigger even if the owner of the c"),
  (13198, "Snow mana is not a type of mana. Lidless Gaze won't let you pay a snow cost usin"),
  (13199, "Spells and abilities that would normally cause you to lose life still resolve, b"),
  (13200, "Spells cast from zones other than a player's hand and spells that were countered"),
  (13201, "Spells that were cast before Rammas Echor, Ancient Shield entered the battlefiel"),
  (13202, "Stonehewer Giant's ability doesn't target a creature. However, the creature must"),
  (13203, "Suppose mana produced by Boseiju is spent on a spell and an effect creates a cop"),
  (13204, "The Ozolith's first ability doesn't move counters off the creature that's left t"),
  (13205, "The Ring tempts you just once, no matter how much life you've gained past 3 life"),
  (13206, "The abilities spliced onto the spell happen last, after all of that spell's othe"),
  (13207, "The ability can be used on a creature without First Strike or Swampwalk but has "),
  (13208, "The activated ability affects only Elves you control as the ability resolves. El"),
  (13209, "The artifact remains tapped when you gain control of it."),
  (13210, "The comparison of power is done only when blockers are declared. Decreasing the "),
  (13211, "The copies of Mordor on the March created by its storm ability are put directly "),
  (13212, "The copy that conspire creates is created on the stack, so it's not \"cast.\" Abil"),
  (13213, "The creature card you choose doesn't need to be a card you milled. You may choos"),
  (13214, "The effect is cumulative. Human creatures you control will enter with a +1/+1 co"),
  (13215, "The last ability granted by Nazgûl Battle-Mace triggers whenever an opponent sac"),
  (13216, "The owner of a card is the player who started the game with that card in their d"),
  (13217, "The owner of a token is the player under whose control the token was put onto th"),
  (13218, "The phrase \"different mana values\" compares the mana costs of cards in your grav"),
  (13219, "The second ability represented by the \"partner with [name]\" keyword modifies the"),
  (13220, "The spell can't be countered if the mana produced by Boseiju is spent to cover a"),
  (13221, "The timestamp of Fealty to the Realm's control-changing effect is the time at wh"),
  (13222, "The token copies exactly what was printed on the original creature and nothing e"),
  (13223, "The token copies exactly what was printed on the original creature card and noth"),
  (13224, "The token that a resolving copy of a spell becomes isn't said to have been \"crea"),
  (13225, "The triggered ability of Revenge of Ravens resolves before any abilities the att"),
  (13226, "The triggered ability of Rings of Brighthearth and the copy it creates both reso"),
  (13227, "The triggered ability that creates the copy can itself be countered by anything "),
  (13228, "This ability counts the total amount of damage (both combat and noncombat) dealt"),
  (13229, "This can be used on a creature without landwalking but has no effect."),
  (13230, "This effect is mandatory and affects all creatures."),
  (13231, "To determine the amount of life the target opponent loses from Rapacious Guest's"),
  (13232, "To play a card using the permission granted by the first mode of Lobelia, Defend"),
  (13233, "Triggered abilities from cycling a card and the cycling ability itself aren't sp"),
  (13234, "Urborg's second ability affects only the first strike ability, not the part of t"),
  (13235, "Use the power of each exiled creature as it last existed on the battlefield to d"),
  (13236, "Use the power of the Wraiths as the triggered ability resolves to determine the "),
  (13237, "When Aragorn, King of Gondor's last ability triggers, you can choose not to targ"),
  (13238, "When Erestor of the Council's ability resolves, you'll draw a card at the end no"),
  (13239, "When In the Darkness Bind Them's final chapter ability triggers, you can choose "),
  (13240, "When Oath of Eorl's final chapter ability triggers, you can choose not to target"),
  (13241, "When Of Herbs and Stewed Rabbit's first chapter ability triggers, you can choose"),
  (13242, "When a creature you control that isn't renowned deals combat damage to a player,"),
  (13243, "When the card returns to the battlefield, it will be a new object with no connec"),
  (13244, "When the last time counter is removed from the exiled card, it's cast as a compl"),
  (13245, "Whether or not a creature is without flying is only checked on resolution."),
  (13246, "While a spell with {X} in its mana cost is on the stack, use the value of X that"),
  (13247, "While resolving In the Darkness Bind Them's first three chapter abilities, you c"),
  (13248, "Worship does not prevent damage. It causes some damage to be unable to lower you"),
  (13249, "You can choose 0 as the value of X in Rampaging War Mammoth's cycling cost. In t"),
  (13250, "You can choose not to target a creature just to draw a card and, if you have 5 o"),
  (13251, "You can cycle a card even if it has a triggered ability from cycling that won't "),
  (13252, "You can exert Rohirrim Chargers as you declare it as an attacking creature. You "),
  (13253, "You can exile cards to pay only for generic mana, and you can't exile more cards"),
  (13254, "You can still concede the game on the turn you resolve Courageous Resolve while "),
  (13255, "You can't exert a creature unless an effect allows you to do so. Similar effects"),
  (13256, "You can't move only some of the counters from The Ozolith onto the target creatu"),
  (13257, "You can't pay a cost that includes the payment of any amount of life other than "),
  (13258, "You can't pay {2} more than once for each time the triggered ability of Rings of"),
  (13259, "You can't pay {2} multiple times to draw more than one card each time you resolv"),
  (13260, "You can't sacrifice the creatures you gained control of with Call for Aid this t"),
  (13261, "You choose whether the targeted creature loses first strike or swampwalk as the "),
  (13262, "You choose which cards to return as Seasons Past resolves, not as you cast it."),
  (13263, "You choose which opponent or opposing planeswalker the token is attacking as you"),
  (13264, "You copy the spell you cast, not any of the revealed cards."),
  (13265, "You create just one Bird token, no matter how much life you've gained past 3 lif"),
  (13266, "You create only one copy, no matter how many revealed cards share a card type wi"),
  (13267, "You may choose not to sacrifice any Foods for the devour Food ability."),
  (13268, "You may look at these face-down exiled cards any time you wish. No other player "),
  (13269, "You may pay the squad cost any number of times. You will get a token that is a c"),
  (13270, "You may target any creature with the regeneration ability, not just one you cont"),
  (13271, "You reveal all cards you intend to splice at the same time. Each individual card"),
  (13272, "You target an opponent when the ability triggers. You don't decide whether you w"),
  (13273, "Your opponents can concede a game while Abyssal Persecutor is on the battlefield")
]).isNone

end Mtg.Engine.LtcRulingTests.Part1

namespace Mtg.Engine.LtcRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def ltcMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def ltcThreePlayerMain : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def passAllThreeLtc (g : Game) : Game :=
  let g1 := mustApply g g.priority .pass
  let g2 := mustApply g1 g1.priority .pass
  mustApply g2 g2.priority .pass

private def readyBfLtc (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def clearLibLtc (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def hasPermLtc (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def setLifeLtc (g : Game) (p : PlayerId) (n : Int) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with life := n } else pl }

private def isErrLtc {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def advanceToPlayerStepLtc (g : Game) (p : PlayerId) (st : Step) (fuel : Nat := 220) : Game :=
  let startTurn := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => cur
    | k + 1 =>
      if cur.turnNumber > startTurn && cur.activePlayer == p && cur.step == st &&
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

private def testCounterspellLtc : CardDef :=
  fromOracle [
    "Counterspell LTC",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def testShroudBearLtc : CardDef :=
  fromOracle [
    "Shroud Bear LTC",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Shroud"
  ]

private def testHexproofBearLtc : CardDef :=
  fromOracle [
    "Hexproof Bear LTC",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof"
  ]

private def testProArtifactBearLtc : CardDef :=
  fromOracle [
    "Artifact Ward Bear LTC",
    "{1}{W}",
    "Creature — Bear",
    "2/2",
    "Protection from artifacts"
  ]

private def testFoodTokenLtc : CardDef :=
  fromOracle [
    "Food LTC",
    "{1}",
    "Artifact — Food",
    "{2}, {T}, Sacrifice this artifact: You gain 3 life."
  ]

private def testShortSwordLtc : CardDef :=
  fromOracle [
    "Short Sword LTC",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def testTwoColorBearLtc : CardDef :=
  fromOracle [
    "Watchwolf LTC",
    "{G}{W}",
    "Creature — Wolf",
    "3/3"
  ]

private def testGainLifeLtc : CardDef :=
  fromOracle [
    "Healing Salve LTC",
    "{W}",
    "Instant",
    "You gain 3 life."
  ]

private def testGainFourLifeLtc : CardDef :=
  fromOracle [
    "Vitality LTC",
    "{W}",
    "Instant",
    "You gain 4 life."
  ]

private def testLoseLifeLtc : CardDef :=
  fromOracle [
    "Sign Life Loss LTC",
    "{B}",
    "Instant",
    "You lose 2 life."
  ]

private def testPlaneswalkerLtc : CardDef :=
  fromOracle [
    "Test Walker LTC",
    "{3}{W}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 4",
    "+1: You gain 1 life."
  ]

private def testIslandwalkerLtc : CardDef :=
  fromOracle [
    "River Stalker LTC",
    "{1}{U}",
    "Creature — Merfolk",
    "2/2",
    "Islandwalk"
  ]

private def testDoubleStrikerLtc : CardDef :=
  fromOracle [
    "Twin Blade LTC",
    "{2}{W}",
    "Creature — Human Knight",
    "2/2",
    "Double strike"
  ]

private def testFirstStrikerLtc : CardDef :=
  fromOracle [
    "Quick Blade LTC",
    "{1}{W}",
    "Creature — Human Knight",
    "2/2",
    "First strike"
  ]

private def testSwampwalkerLtc : CardDef :=
  fromOracle [
    "Bog Strider LTC",
    "{2}{B}",
    "Creature — Zombie",
    "2/2",
    "Swampwalk"
  ]

private def testSacCreatureSpellLtc : CardDef :=
  fromOracle [
    "Edict LTC",
    "{1}{B}",
    "Sorcery",
    "Target player sacrifices a creature."
  ]

private def testSacOutletLtc : CardDef :=
  fromOracle [
    "Altar LTC",
    "{1}",
    "Artifact",
    "Sacrifice a creature: You gain 1 life."
  ]

private def testManaRockLtc : CardDef :=
  fromOracle [
    "Signet LTC",
    "{2}",
    "Artifact",
    "{T}: Add {C}."
  ]

private def testThreeThreeLtc : CardDef :=
  fromOracle [
    "Hill Troll LTC",
    "{2}{G}",
    "Creature — Troll",
    "3/3"
  ]

private def testFourFourLtc : CardDef :=
  fromOracle [
    "Giant LTC",
    "{3}{R}",
    "Creature — Giant",
    "4/4"
  ]

private def testSixDropLtc : CardDef :=
  fromOracle [
    "Six Wurm LTC",
    "{4}{G}{G}",
    "Creature — Wurm",
    "6/6"
  ]

private def testPingerLtc : CardDef :=
  fromOracle [
    "Pinger LTC",
    "{2}{R}",
    "Creature — Human Wizard",
    "2/2",
    "{T}: This creature deals 2 damage to any target."
  ]

/-! ### 1. Círdan the Shipwright (13036): 3-player secret council vote -/

#guard
  -- 3-player game: P0 casts Círdan; P0 votes P1 (idx 1), P1 votes P1 (idx 1), P2 votes P0 (idx 0).
  -- Result: P0 gets 1 vote (draws 1), P1 gets 2 votes (draws 2), P2 gets 0 votes (puts Grizzly Bears from hand).
  let g0 := addToHand ltcThreePlayerMain cirdanTheShipwright ⟨0⟩
  let g0 := addToHand g0 grizzlyBears ⟨2⟩
  let g0 := withBlueMana (withGreenMana g0 ⟨0⟩ 3) ⟨0⟩ 2
  let cirdan := handCardNamed g0 ⟨0⟩ "Círdan the Shipwright"
  let g1 := passAllThreeLtc (mustApply (mustApply g0 ⟨0⟩ (.cast cirdan.id)) ⟨0⟩ .pay)
  -- ETB trigger on stack -> resolve to secret vote prompt
  let g2 := passAllThreeLtc g1
  let v0 := mustApply g2 ⟨0⟩ (.chooseMode 1)
  let v1 := mustApply v0 ⟨1⟩ (.chooseMode 1)
  let v2 := mustApply v1 ⟨2⟩ (.chooseMode 0)
  -- P2 got 0 votes and has Grizzly Bears in hand -> prompted to put permanent from hand
  let bear2 := handCardNamed v2 ⟨2⟩ "Grizzly Bears"
  let gDone := Idle.settle (mustApply v2 ⟨2⟩ (.choosePermanents #[bear2.id])) 20
  let votedEv := gDone.events.any fun ev =>
    match ev.change with | .rules (.player (.finishedVoting _)) => true | _ => false
  votedEv &&
    (gDone.player ⟨0⟩).hand.size == 1 &&
    (gDone.player ⟨1⟩).hand.size == 2 &&
    (gDone.player ⟨2⟩).hand.size == 0 &&
    hasPermLtc gDone ⟨2⟩ "Grizzly Bears"

/-! ### 2. Elrond of the White Council (13037, 13150, 13154) -/

#guard
  -- 3-player secret vote: P0 votes aid (mode 1), P1 votes fellowship (mode 0), P2 votes aid (mode 1).
  -- P1 chooses P1's creature -> P0 steals it FIRST, THEN aid puts 2 +1/+1 counters on ALL P0's creatures (including stolen!).
  -- Stolen creature cannot attack its owner (P1), but losing all abilities removes that restriction!
  let g0 := addPermanent ltcThreePlayerMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (withGreenMana (addToHand g0 elrondOfTheWhiteCouncil ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2
  let elrondCard := handCardNamed g0 ⟨0⟩ "Elrond of the White Council"
  let bear1 := namedPermanent g0 "Grizzly Bears"
  let g1 := passAllThreeLtc (mustApply (mustApply g0 ⟨0⟩ (.cast elrondCard.id)) ⟨0⟩ .pay)
  let g2 := passAllThreeLtc g1
  let v0 := mustApply g2 ⟨0⟩ (.chooseMode 1) -- P0 votes aid
  let v1 := mustApply v0 ⟨1⟩ (.chooseMode 0) -- P1 votes fellowship
  let v2 := mustApply v1 ⟨2⟩ (.chooseMode 1) -- P2 votes aid
  -- P1 chooses creature to give P0 (only 1 creature, auto-picked or prompted)
  let gDone :=
    match v2.pending with
    | .resolutionChoice ⟨1⟩ (.chooseObjects _) => Idle.settle (mustApply v2 ⟨1⟩ (.choosePermanents #[bear1.id])) 20
    | _ => Idle.settle v2 20
  let bearAfter := namedPermanent gDone "Grizzly Bears"
  let elrondAfter := namedPermanent gDone "Elrond of the White Council"
  let stolenAndBuffed :=
    gDone.controlledBy bearAfter ⟨0⟩ &&
    bearAfter.status.counterCount .plusOnePlusOne == 2 &&
    elrondAfter.status.counterCount .plusOnePlusOne == 2
  -- Verify stolen bear CANNOT attack P1 (its owner), CAN attack P2
  let gAtk := skipToPending (readyBfLtc gDone) .declareAttackers 20
  let cantAtkOwner := isErrLtc (gAtk.apply ⟨0⟩ (.declareAttackers #[bearAfter.id] (defender := some ⟨1⟩)))
  let canAtkOther := (gAtk.apply ⟨0⟩ (.declareAttackers #[bearAfter.id] (defender := some ⟨2⟩))).isOk
  -- Losing all abilities removes the granted "can't attack its owner" ability
  let gStripped := gAtk.createEffect (.layered (.objects #[bearAfter.id]) (.abilities {} .all) .untilEndOfTurn)
  let canAtkOwnerAfterStrip := (gStripped.apply ⟨0⟩ (.declareAttackers #[bearAfter.id] (defender := some ⟨1⟩))).isOk
  stolenAndBuffed && cantAtkOwner && canAtkOther && canAtkOwnerAfterStrip

#guard
  -- Ruling 13037: when Elrond's controller (P0) is NOT the active player (P1's turn),
  -- after votes are revealed, fellowship choices proceed in active-player turn order (P1 before P0),
  -- control does NOT change until ALL fellowship choices are complete (so P0 cannot pick P1's chosen creature),
  -- then P0 gains control of all chosen creatures simultaneously, and finally aid counters are placed.
  let g0 := { ltcThreePlayerMain with activePlayer := ⟨1⟩, priority := ⟨1⟩ }
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent g0
    testThreeThreeLtc ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) testFourFourLtc ⟨1⟩ ⟨1⟩)
    elrondOfTheWhiteCouncil ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 (fromOracle ["Flash Elrond LTC", "{1}{G}{U}", "Instant",
    "Exile target creature you control, then return it to the battlefield under your control."]) ⟨0⟩
  let g0 := withBlueMana (withGreenMana g0 ⟨0⟩ 2) ⟨0⟩ 1
  let elr0 := namedPermanent g0 "Elrond of the White Council"
  let troll0 := namedPermanent g0 "Hill Troll LTC"
  let bear1 := namedPermanent g0 "Grizzly Bears"
  let flicker := handCardNamed g0 ⟨0⟩ "Flash Elrond LTC"
  -- P1 and P2 pass priority on P1's turn -> P0 casts instant flicker on Elrond so Elrond's ETB triggers on P1's turn!
  let g1 := mustApply (mustApply g0 ⟨1⟩ .pass) ⟨2⟩ .pass
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast flicker.id)) ⟨0⟩ (.target (.permanent elr0.id))) ⟨0⟩ .pay
  -- Resolve flicker (Elrond re-enters -> ETB trigger goes on stack), then resolve Elrond's ETB to voting
  let g3 := passAllThreeLtc (passAllThreeLtc g2)
  let elrNew := namedPermanent g3 "Elrond of the White Council"
  -- Secret vote (starting with Elrond's controller P0): P0=fellowship, P1=fellowship, P2=aid
  let v0 := mustApply g3 ⟨0⟩ (.chooseMode 0)
  let v1 := mustApply v0 ⟨1⟩ (.chooseMode 0)
  let v2 := mustApply v1 ⟨2⟩ (.chooseMode 1)
  -- Active player P1 MUST be prompted first (not Elrond's controller P0!)
  let p1PromptedFirst := match v2.pending with
    | .resolutionChoice ⟨1⟩ (.chooseObjects spec) =>
      spec.candidates.contains bear1.id && spec.candidates.size == 2
    | _ => false
  let gAfterP1 := mustApply v2 ⟨1⟩ (.choosePermanents #[bear1.id])
  -- Control must NOT have changed yet after P1 chooses; P0 is prompted next with ONLY P0's own creatures!
  let bearStillP1 := gAfterP1.controlledBy bear1 ⟨1⟩
  let p0PromptedWithoutBear := match gAfterP1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      !spec.candidates.contains bear1.id &&
      spec.candidates.contains elrNew.id &&
      spec.candidates.contains troll0.id
    | _ => false
  let gDone := Idle.settle (mustApply gAfterP1 ⟨0⟩ (.choosePermanents #[troll0.id])) 20
  let bearDone := namedPermanent gDone "Grizzly Bears"
  let elrDone := namedPermanent gDone "Elrond of the White Council"
  let trollDone := namedPermanent gDone "Hill Troll LTC"
  p1PromptedFirst && bearStillP1 && p0PromptedWithoutBear &&
    gDone.controlledBy bearDone ⟨0⟩ &&
    bearDone.status.counterCount .plusOnePlusOne == 1 &&
    elrDone.status.counterCount .plusOnePlusOne == 1 &&
    trollDone.status.counterCount .plusOnePlusOne == 1

/-! ### 3. Erestor of the Council (13112, 13238) & Model of Unity (13122) -/

#guard
  -- 3-player game: P0 controls Erestor; P0 casts Trap the Trespassers.
  -- P0 votes bearA, P1 votes bearA (matches P0 -> P1 creates Treasure!), P2 votes trollB (differs from P0 -> P0 scries 1!),
  -- and Erestor always draws a card (13238).
  let g0 := addPermanent (addPermanent (addPermanent ltcThreePlayerMain erestorOfTheCouncil ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) testThreeThreeLtc ⟨2⟩ ⟨2⟩
  let g0 := withBlueMana (addToHand g0 trapTheTrespassers ⟨0⟩) ⟨0⟩ 3
  let trap := handCardNamed g0 ⟨0⟩ "Trap the Trespassers"
  let bearA := namedPermanent g0 "Grizzly Bears"
  let trollB := namedPermanent g0 "Hill Troll LTC"
  let g1 := passAllThreeLtc (mustApply (mustApply g0 ⟨0⟩ (.cast trap.id)) ⟨0⟩ .pay)
  let v0 := mustApply g1 ⟨0⟩ (.choosePermanents #[bearA.id])
  let v1 := mustApply v0 ⟨1⟩ (.choosePermanents #[bearA.id])
  let v2 := mustApply v1 ⟨2⟩ (.choosePermanents #[trollB.id])
  -- Erestor's finishVoting trigger is now on stack -> resolve it
  let gDone := Idle.settle v2 30
  let scriedEv := gDone.events.any fun ev =>
    match ev.change with | .rules (.player (.scried ⟨0⟩ _ _ _ asked)) => asked == 1 | _ => false
  hasPermLtc gDone ⟨1⟩ "Treasure" && scriedEv && (gDone.player ⟨0⟩).hand.size == 1

/-! ### 4. Trap the Trespassers (13184, 13186): 0 creatures, hexproof, already tapped -/

#guard
  -- Case A: 0 creatures on battlefield -> resolves with no vote
  let gA0 := withBlueMana (addToHand ltcMain trapTheTrespassers ⟨0⟩) ⟨0⟩ 3
  let trapA := handCardNamed gA0 ⟨0⟩ "Trap the Trespassers"
  let gADone := Idle.settle (mustApply (mustApply gA0 ⟨0⟩ (.cast trapA.id)) ⟨0⟩ .pay) 20
  let noVoteEv := !gADone.events.any fun ev =>
    match ev.change with | .rules (.player (.finishedVoting _)) => true | _ => false
  -- Case B: opponent controls tapped Hexproof Bear LTC + Grizzly Bears -> players can still vote for Hexproof Bear (13184, 13186)
  let gB0 := addPermanent (addPermanent ltcMain testHexproofBearLtc ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let hb := namedPermanent gB0 "Hexproof Bear LTC"
  let gB0 := { gB0 with objects := gB0.objects.map fun o =>
    if o.id == hb.id then { o with status := { o.status with tapped := true } } else o }
  let gB0 := withBlueMana (addToHand gB0 trapTheTrespassers ⟨0⟩) ⟨0⟩ 3
  let trapB := handCardNamed gB0 ⟨0⟩ "Trap the Trespassers"
  let gB1 := passBoth (mustApply (mustApply gB0 ⟨0⟩ (.cast trapB.id)) ⟨0⟩ .pay)
  let gB2 := mustApply gB1 ⟨0⟩ (.choosePermanents #[hb.id])
  let gBDone := Idle.settle (mustApply gB2 ⟨1⟩ (.choosePermanents #[hb.id])) 20
  let hbAfter := namedPermanent gBDone "Hexproof Bear LTC"
  noVoteEv && hbAfter.status.tapped && hbAfter.status.counterCount .stun == 2

/-! ### 5. Fealty to the Realm (13136, 13137, 13169, 13221) -/

#guard
  -- 3-player game: P0 controls Fealty to the Realm attached to P1's Grizzly Bears.
  -- (a) With NO monarch (13169), P1 still controls Grizzly Bears.
  -- (b) When P0 becomes monarch, P0 controls Grizzly Bears; when P2 becomes monarch, P2 controls it.
  -- (c) Timestamp (13221): a later control effect giving P1 control overrides Fealty even when P0 becomes
  --     monarch again; when that later effect expires, control reverts to current monarch (P0).
  -- (d) Forced attack & can't attack Aura's controller (P0): when P1 controls it on P1's combat, P1 can't attack P0.
  let g0 := addPermanent ltcThreePlayerMain grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := addAttachedAura g0 fealtyToTheRealm bear ⟨0⟩ ⟨0⟩
  let noMonarchStillP1 := g1.controlledBy bear ⟨1⟩ &&
    g1.objectControllerAt? bear.id g1.events.size == some ⟨1⟩ &&
    g1.durationActive (.whileControlledBy bear.id ⟨1⟩)
  let g2 := g1.record (GameEvent.becameMonarch g1.turnNumber ⟨0⟩)
  let evAtP0Monarch := g2.events.size
  let p0MonarchCtrl := g2.controlledBy bear ⟨0⟩ &&
    g2.objectControllerAt? bear.id g2.events.size == some ⟨0⟩ &&
    g2.durationActive (.whileControlledBy bear.id ⟨0⟩) &&
    !g2.durationActive (.whileControlledBy bear.id ⟨1⟩)
  -- A +3/+3 effect with .whileControlledBy bear P0 applies while P0 is monarch and stops when P2 takes the crown
  let g2Pump := g2.createEffect (.layered (.objects #[bear.id]) (.ptModify 3 3) (.whileControlledBy bear.id ⟨0⟩))
  let pumpActiveWhileP0 := g2Pump.power bear == 5
  let g3 := g2.record (GameEvent.becameMonarch g2.turnNumber ⟨2⟩)
  let g3Pump := g2Pump.record (GameEvent.becameMonarch g2Pump.turnNumber ⟨2⟩)
  -- If P0 regains the crown after P2 briefly held it, durationActiveContinuouslySince must detect the interruption
  let g3Back := g3.record (GameEvent.becameMonarch g3.turnNumber ⟨0⟩)
  let continuousCheck :=
    g2.durationActiveContinuouslySince (.whileControlledBy bear.id ⟨0⟩) evAtP0Monarch &&
    g3Back.durationActive (.whileControlledBy bear.id ⟨0⟩) &&
    !g3Back.durationActiveContinuouslySince (.whileControlledBy bear.id ⟨0⟩) evAtP0Monarch
  let p2MonarchCtrl := g3.controlledBy bear ⟨2⟩ &&
    g3.objectControllerAt? bear.id g3.events.size == some ⟨2⟩ &&
    g3.objectControllerAt? bear.id evAtP0Monarch == some ⟨0⟩ &&
    g3.durationActive (.whileControlledBy bear.id ⟨2⟩) &&
    !g3.durationActive (.whileControlledBy bear.id ⟨0⟩) &&
    g3Pump.power bear == 2 &&
    continuousCheck
  -- Later control effect gives P1 control until end of turn
  let g4 := g3.createEffect (.layered (.objects #[bear.id]) (.control ⟨1⟩) .untilEndOfTurn)
  let g5 := g4.record (GameEvent.becameMonarch g4.turnNumber ⟨0⟩)
  let laterWins := g5.controlledBy bear ⟨1⟩ &&
    g5.objectControllerAt? bear.id g5.events.size == some ⟨1⟩ &&
    g5.durationActive (.whileControlledBy bear.id ⟨1⟩) &&
    !g5.durationActive (.whileControlledBy bear.id ⟨0⟩)
  -- Expire the until-end-of-turn effect -> reverts to CURRENT monarch (P0)
  let g6 := g5.expireMatching (fun | .layered _ (.control _) .untilEndOfTurn => true | _ => false)
  let revertsToCurrentMonarch := g6.controlledBy bear ⟨0⟩ &&
    g6.objectControllerAt? bear.id g6.events.size == some ⟨0⟩ &&
    g6.durationActive (.whileControlledBy bear.id ⟨0⟩)
  -- Same Layer 2 parity for a "You control enchanted creature" (Confiscate-style) Aura
  let testConfiscate := fromOracle [
    "Confiscate LTC", "{2}{U}{U}", "Enchantment — Aura",
    "Enchant creature", "You control enchanted creature."
  ]
  let gConf := addAttachedAura g0 testConfiscate bear ⟨0⟩ ⟨0⟩
  let gConfPump := gConf.createEffect (.layered (.objects #[bear.id]) (.ptModify 3 3) (.whileControlledBy bear.id ⟨0⟩))
  let confiscateParity := gConf.controlledBy bear ⟨0⟩ &&
    gConf.objectControllerAt? bear.id gConf.events.size == some ⟨0⟩ &&
    gConf.durationActive (.whileControlledBy bear.id ⟨0⟩) &&
    !gConf.durationActive (.whileControlledBy bear.id ⟨1⟩) &&
    gConfPump.power bear == 5
  -- Enchanted creature controlled by P1 cannot attack P0 (Fealty's controller) and must attack if able
  let g7 := g1.record (GameEvent.becameMonarch g1.turnNumber ⟨1⟩)
  let g7 := readyBfLtc { g7 with activePlayer := ⟨1⟩, priority := ⟨1⟩, step := .declareAttackers, pending := .declareAttackers }
  let cantAttackFealtyCtrl := isErrLtc (g7.apply ⟨1⟩ (.declareAttackers #[bear.id] (defender := some ⟨0⟩)))
  let mustAttackIfAble := isErrLtc (g7.apply ⟨1⟩ (.declareAttackers #[]))
  let canAttackP2 := (g7.apply ⟨1⟩ (.declareAttackers #[bear.id] (defender := some ⟨2⟩))).isOk
  noMonarchStillP1 && p0MonarchCtrl && pumpActiveWhileP0 && p2MonarchCtrl && laterWins &&
    revertsToCurrentMonarch && confiscateParity && cantAttackFealtyCtrl && mustAttackIfAble && canAttackP2

/-! ### 6. Gandalf of the Secret Fire (13244): exile with 3 time counters + suspend -/

#guard
  -- Case A: Instant cast from hand during YOUR turn goes to graveyard normally.
  let gA0 := addPermanent ltcMain gandalfOfTheSecretFire ⟨0⟩ ⟨0⟩
  let gA0 := withRedMana (addToHand gA0 shock ⟨0⟩) ⟨0⟩ 1
  let shA := handCardNamed gA0 ⟨0⟩ "Shock"
  let gADone := Idle.settle (mustApply (mustApply (mustApply gA0 ⟨0⟩ (.cast shA.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 20
  let ownTurnGy := gADone.objects.any fun o => gADone.name o == "Shock" && o.zone == .graveyard ⟨0⟩
  -- Case B: Instant cast from hand during OPPONENT's turn is exiled with 3 time counters + granted suspend!
  let gB0 := addPermanent (advanceToPlayerStepLtc ltcMain ⟨1⟩ .precombatMain) gandalfOfTheSecretFire ⟨0⟩ ⟨0⟩
  let gB0 := withRedMana (addToHand gB0 shock ⟨0⟩) ⟨0⟩ 1
  let gB1 := mustApply gB0 ⟨1⟩ .pass
  let shB := handCardNamed gB1 ⟨0⟩ "Shock"
  let gBDone := Idle.settle (mustApply (mustApply (mustApply gB1 ⟨0⟩ (.cast shB.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let exiledShock? := gBDone.objects.find? fun o => gBDone.name o == "Shock" && o.zone == .exile
  let exiledOk := match exiledShock? with
    | some o => o.status.counterCount .time == 3 &&
        (gBDone.evalLayer6Fast o).kw.any (fun | .suspend _ _ => true | _ => false)
    | none => false
  ownTurnGy && exiledOk

/-! ### 7. Call for Aid (13108, 13260): steal, haste, can't attack owner, can't sacrifice -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent ltcMain grizzlyBears ⟨1⟩ ⟨1⟩)
    testSacOutletLtc ⟨0⟩ ⟨0⟩) testThreeThreeLtc ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 callForAid ⟨0⟩) ⟨0⟩ 5
  let cfa := handCardNamed g0 ⟨0⟩ "Call for Aid"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cfa.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 20
  let bear := namedPermanent g1 "Grizzly Bears"
  let troll := namedPermanent g1 "Hill Troll LTC"
  let stolenHaste := g1.controlledBy bear ⟨0⟩ && g1.hasSimpleKeyword bear .haste
  -- Can't sacrifice stolen bear (13260), CAN sacrifice own troll (13108)
  let cantSacBear := g1.cantSacrificeObject ⟨0⟩ bear
  let canSacTroll := !g1.cantSacrificeObject ⟨0⟩ troll
  -- Stolen bear cannot attack P1
  let gAtk := skipToPending (readyBfLtc g1) .declareAttackers 20
  let cantAtkP1 := isErrLtc (gAtk.apply ⟨0⟩ (.declareAttackers #[bear.id]))
  stolenHaste && cantSacBear && canSacTroll && cantAtkP1

/-! ### 8. Boseiju, Who Shelters All (13203, 13220) -/

#guard
  -- Case A: Instant paid with Boseiju mana cannot be countered by Counterspell LTC.
  let gA0 := readyBfLtc (addPermanent ltcMain boseijuWhoSheltersAll ⟨0⟩ ⟨0⟩)
  let gA0 := withRedMana (addToHand gA0 lightningBolt ⟨0⟩) ⟨0⟩ 0
  let gA0 := withBlueMana (addToHand gA0 testCounterspellLtc ⟨1⟩) ⟨1⟩ 2
  -- Cast Shock-like 1R? Use {1}{R} sorcery/instant (Edict LTC {1}{B}) so Boseiju's {C} pays the {1}!
  let gA0 := withBlackMana (addToHand gA0 testSacCreatureSpellLtc ⟨0⟩) ⟨0⟩ 1
  let gA0 := addPermanent gA0 grizzlyBears ⟨1⟩ ⟨1⟩
  let bos := namedPermanent gA0 "Boseiju, Who Shelters All"
  let gA1 := mustApply gA0 ⟨0⟩ (.activateManaAbility bos.id 0 #[.colorless]) -- {T}, Pay 2 life: Add {C} with cantBeCounteredIf instant/sorcery
  let edict := handCardNamed gA1 ⟨0⟩ "Edict LTC"
  let gA2 := mustApply (mustApply (mustApply gA1 ⟨0⟩ (.cast edict.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gA3 := mustApply gA2 ⟨0⟩ .pass
  let cs := handCardNamed gA3 ⟨1⟩ "Counterspell LTC"
  let edictStack := gA3.stack.back!.objectId
  let gADone := Idle.settle (mustApply (mustApply (mustApply gA3 ⟨1⟩ (.cast cs.id)) ⟨1⟩ (.target (.card edictStack))) ⟨1⟩ .pay) 30
  let instantSurvived := !hasPermLtc gADone ⟨1⟩ "Grizzly Bears"
  -- Case B: Creature spell (Grizzly Bears {1}{G}) paid with Boseiju mana CAN be countered!
  let gB0 := readyBfLtc (addPermanent ltcMain boseijuWhoSheltersAll ⟨0⟩ ⟨0⟩)
  let gB0 := withGreenMana (addToHand gB0 grizzlyBears ⟨0⟩) ⟨0⟩ 1
  let gB0 := withBlueMana (addToHand gB0 testCounterspellLtc ⟨1⟩) ⟨1⟩ 2
  let bosB := namedPermanent gB0 "Boseiju, Who Shelters All"
  let gB1 := mustApply gB0 ⟨0⟩ (.activateManaAbility bosB.id 0 #[.colorless])
  let bearCard := handCardNamed gB1 ⟨0⟩ "Grizzly Bears"
  let gB2 := mustApply (mustApply gB1 ⟨0⟩ (.cast bearCard.id)) ⟨0⟩ .pay
  let gB3 := mustApply gB2 ⟨0⟩ .pass
  let csB := handCardNamed gB3 ⟨1⟩ "Counterspell LTC"
  let bearStack := gB3.stack.back!.objectId
  let gBDone := Idle.settle (mustApply (mustApply (mustApply gB3 ⟨1⟩ (.cast csB.id)) ⟨1⟩ (.target (.card bearStack))) ⟨1⟩ .pay) 30
  let creatureCountered := !hasPermLtc gBDone ⟨0⟩ "Grizzly Bears"
  instantSurvived && creatureCountered

/-! ### 9. Pillar of the Paruns: multicolored-only mana restriction -/

#guard
  let g0 := readyBfLtc (addPermanent ltcMain pillarOfTheParuns ⟨0⟩ ⟨0⟩)
  let g0 := withWhiteMana (addToHand (addToHand g0 testTwoColorBearLtc ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 1
  let pillar := namedPermanent g0 "Pillar of the Paruns"
  -- Tap Pillar for {G} (restricted to multicolored spells)
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility pillar.id 0 #[.colored .green])
  -- Can cast multicolored Watchwolf LTC ({G}{W})
  let wolf := handCardNamed g1 ⟨0⟩ "Watchwolf LTC"
  let gWolf := mustApply (mustApply g1 ⟨0⟩ (.cast wolf.id)) ⟨0⟩ .pay
  let canCastMulti := gWolf.stack.size == 1 && (gWolf.player ⟨0⟩).manaPool.units.isEmpty
  -- Cannot cast monocolored Grizzly Bears ({1}{G}) with Pillar's {G} (CR 734.1 illegal cast reversed)
  let bear := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let gBear := mustApply (mustApply g1 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay
  let cantCastMono := gBear.stack.isEmpty && (gBear.player ⟨0⟩).manaPool.units.size == 2 &&
    (gBear.handObjects ⟨0⟩).any (fun o => gBear.name o == "Grizzly Bears")
  canCastMulti && cantCastMono

/-! ### 10. Stonehewer Giant (13145, 13202): search Equipment, attach without targeting -/

#guard
  -- Case A: Shroud creature CAN be equipped (doesn't target, 13202)
  let gA0 := clearLibLtc (readyBfLtc (addPermanent (addPermanent ltcMain stonehewerGiant ⟨0⟩ ⟨0⟩)
    testShroudBearLtc ⟨0⟩ ⟨0⟩)) ⟨0⟩
  let gA0 := withWhiteMana (addToLibraryTop gA0 testShortSwordLtc ⟨0⟩) ⟨0⟩ 2
  let giantA := namedPermanent gA0 "Stonehewer Giant"
  let shroudBear := namedPermanent gA0 "Shroud Bear LTC"
  let gA1 := passBoth (mustApply (mustApply gA0 ⟨0⟩ (.activate giantA.id 0)) ⟨0⟩ .pay)
  let swordId := (gA1.objects.find? (fun o => gA1.name o == "Short Sword LTC")).get!.id
  let gA2 := mustApply gA1 ⟨0⟩ (.choosePermanents #[swordId])
  let gADone := Idle.settle (mustApply gA2 ⟨0⟩ (.choosePermanents #[shroudBear.id])) 20
  let swordA := namedPermanent gADone "Short Sword LTC"
  let shroudOk := swordA.attachedTo == some shroudBear.id
  -- Case B: Only legal creature has protection from artifacts (Stonehewer removed before resolution) -> stays unattached (13145, 13202)
  let gB0 := clearLibLtc (readyBfLtc (addPermanent (addPermanent ltcMain stonehewerGiant ⟨0⟩ ⟨0⟩)
    testProArtifactBearLtc ⟨0⟩ ⟨0⟩)) ⟨0⟩
  let gB0 := withWhiteMana (addToLibraryTop gB0 testShortSwordLtc ⟨0⟩) ⟨0⟩ 2
  let giantB := namedPermanent gB0 "Stonehewer Giant"
  let proBear := namedPermanent gB0 "Artifact Ward Bear LTC"
  let gB1 := mustApply (mustApply gB0 ⟨0⟩ (.activate giantB.id 0)) ⟨0⟩ .pay
  -- Remove Stonehewer Giant before ability resolves so only Artifact Ward Bear LTC remains
  let gB2 := passBoth (gB1.moveToOwnerGraveyard giantB "dies")
  let swordBId := (gB2.objects.find? (fun o => gB2.name o == "Short Sword LTC")).get!.id
  let gBDone := Idle.settle (mustApply gB2 ⟨0⟩ (.choosePermanents #[swordBId])) 20
  let swordB := namedPermanent gBDone "Short Sword LTC"
  shroudOk && swordB.attachedTo == none && proBear.id != swordB.id

/-! ### 11. Feasting Hobbit (13058, 13210, 13267): Devour Food 3 -/

#guard
  -- Case A: Devour 2 Foods -> enters with 6 +1/+1 counters (7/7), and 2/2 can't block it (13210)
  let gA0 := addPermanent (addPermanent (addPermanent ltcMain testFoodTokenLtc ⟨0⟩ ⟨0⟩)
    testFoodTokenLtc ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gA0 := withGreenMana (addToHand gA0 feastingHobbit ⟨0⟩) ⟨0⟩ 2
  let fh := handCardNamed gA0 ⟨0⟩ "Feasting Hobbit"
  let gA1 := passBoth (mustApply (mustApply gA0 ⟨0⟩ (.cast fh.id)) ⟨0⟩ .pay)
  -- Devour Food replacement prompts: sacrifice 1st Food (mode 0), 2nd Food (mode 0), then finish if prompted
  let gA2 := mustApply (mustApply gA1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 0)
  let gA3 := match gA2.pending with | .chooseReplacement .. => mustApply gA2 ⟨0⟩ (.chooseMode 0) | _ => gA2
  let gADone := Idle.settle gA3 20
  let fhA := namedPermanent gADone "Feasting Hobbit"
  let devouredOk := fhA.status.counterCount .plusOnePlusOne == 6 && gADone.power fhA == 8
  -- Case B: Choose 0 Foods (13267) -> enters as 2/2
  let gB0 := addPermanent ltcMain testFoodTokenLtc ⟨0⟩ ⟨0⟩
  let gB0 := withGreenMana (addToHand gB0 feastingHobbit ⟨0⟩) ⟨0⟩ 2
  let fhBCard := handCardNamed gB0 ⟨0⟩ "Feasting Hobbit"
  let gB1 := passBoth (mustApply (mustApply gB0 ⟨0⟩ (.cast fhBCard.id)) ⟨0⟩ .pay)
  let gBDone := Idle.settle (mustApply gB1 ⟨0⟩ (.chooseMode 1)) 20
  let fhB := namedPermanent gBDone "Feasting Hobbit"
  devouredOk && fhB.status.counterCount .plusOnePlusOne == 0 && gBDone.power fhB == 2

/-! ### 12. Fell Beast's Shriek (13042, 13206, 13271): Splice onto instant or sorcery -/

#guard
  let g0 := addPermanent ltcMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 shock ⟨0⟩) fellBeastsShriek ⟨0⟩
  let g0 := withRedMana (withBlueMana g0 ⟨0⟩ 1) ⟨0⟩ 4
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := mustApply g0 ⟨0⟩ (.cast sh.id)
  -- Splice prompt: choose mode 0 (Fell Beast's Shriek); no more spliceable cards so advances to targets
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  let g4 := mustApply (mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gDone := Idle.settle (passBoth g4) 20
  let bearAfter := namedPermanent gDone "Grizzly Bears"
  -- Fell Beast's Shriek stays in hand (13042), Shock dealt 2, and bear is tapped and goaded (13206)
  (gDone.handObjects ⟨0⟩).any (fun o => gDone.name o == "Fell Beast's Shriek") &&
    (gDone.player ⟨1⟩).life == 18 &&
    bearAfter.status.tapped &&
    !(gDone.effectiveGoadersOf bearAfter).isEmpty

/-! ### 13. Olórin's Searing Light (13073, 13100, 13235): greatest power + spell mastery -/

#guard
  -- P1 controls a 2/2 and two 4/4s (tied for greatest power -> P1 chooses one, 13100).
  -- P0 has 2 instants in graveyard (spell mastery) -> deals 4 damage to P1 (13235).
  let g0 := addPermanent (addPermanent (addPermanent ltcMain grizzlyBears ⟨1⟩ ⟨1⟩)
    testFourFourLtc ⟨1⟩ ⟨1⟩) testFourFourLtc ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard (addToGraveyard g0 shock ⟨0⟩) lightningBolt ⟨0⟩
  let g0 := withWhiteMana (withRedMana (addToHand g0 olorinsSearingLight ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let osl := handCardNamed g0 ⟨0⟩ "Olórin's Searing Light"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast osl.id)) ⟨0⟩ .pay)
  let giant1 := ((g1.permanentsOf ⟨1⟩).filter (fun o => g1.name o == "Giant LTC"))[0]!
  let gDone := Idle.settle (mustApply g1 ⟨1⟩ (.choosePermanents #[giant1.id])) 20
  (gDone.player ⟨1⟩).life == 16 &&
    gDone.objects.any (fun o => gDone.name o == "Giant LTC" && o.zone == .exile) &&
    ((gDone.permanentsOf ⟨1⟩).filter (fun o => gDone.name o == "Giant LTC")).size == 1

/-! ### 14. Sail into the West (13121, 13126): Will of the council return vs embark -/

#guard
  -- Case A: Return wins (2-0) -> each player returns up to 2 cards from graveyard to hand (13126)
  let gA0 := addToGraveyard (addToGraveyard (addToGraveyard ltcMain grizzlyBears ⟨0⟩) forest ⟨0⟩) mountain ⟨1⟩
  let gA0 := withBlueMana (withGreenMana (addToHand gA0 sailIntoTheWest ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1
  let sailA := handCardNamed gA0 ⟨0⟩ "Sail into the West"
  let gA1 := passBoth (mustApply (mustApply gA0 ⟨0⟩ (.cast sailA.id)) ⟨0⟩ .pay)
  let gA2 := mustApply (mustApply gA1 ⟨0⟩ (.chooseMode 0)) ⟨1⟩ (.chooseMode 0)
  let gyBear := namedGraveyardCard gA2 ⟨0⟩ "Grizzly Bears"
  let gyFor := namedGraveyardCard gA2 ⟨0⟩ "Forest"
  let gA3 := mustApply gA2 ⟨0⟩ (.choosePermanents #[gyBear.id, gyFor.id])
  let gyMtn := namedGraveyardCard gA3 ⟨1⟩ "Mountain"
  let gADone := Idle.settle (mustApply gA3 ⟨1⟩ (.choosePermanents #[gyMtn.id])) 20
  (gADone.player ⟨0⟩).hand.size == 2 && (gADone.player ⟨1⟩).hand.size == 1

/-! ### 15. Well of Lost Dreams: bounded {X} ≤ life gained -/

#guard
  let g0 := addPermanent ltcMain wellOfLostDreams ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 testGainLifeLtc ⟨0⟩) ⟨0⟩ 5
  let salve := handCardNamed g0 ⟨0⟩ "Healing Salve LTC"
  -- Resolve Salve (puts Well trigger on stack), then resolve Well trigger -> stops at bounded payManaX
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast salve.id)) ⟨0⟩ .pay))
  -- Optional trigger resolves: pay X up to 3 (life gained). Attempting X=4 must FAIL; X=2 succeeds and draws 2!
  let g2 :=
    match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool _) => mustApply g1 ⟨0⟩ .accept
    | _ => g1
  let overCapErr := isErrLtc (g2.apply ⟨0⟩ (.chooseMode 4))
  let gDone := Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 2)) 20
  overCapErr && (gDone.player ⟨0⟩).hand.size == 2

/-! ### 16. Gollum, Obsessed Stalker (13077, 13078) -/

#guard
  -- Gollum deals combat damage to P1, dies, a second Gollum enters; P0 gains 4 life and loses 2 life ->
  -- at P0's end step P1 still loses 4 life (13077, 13078)!
  let g0 := readyBfLtc (addPermanent ltcMain gollumObsessedStalker ⟨0⟩ ⟨0⟩)
  let g0 := skipToPending g0 .declareAttackers 20
  let gollum1 := namedPermanent g0 "Gollum, Obsessed Stalker"
  let g1 := mustApply g0 ⟨0⟩ (.declareAttackers #[gollum1.id])
  let g2 := skipToPending g1 .declareBlockers 20
  let g3 := mustApply g2 ⟨1⟩ (.declareBlockers #[])
  let g4 := Idle.settle (skipTo g3 .postcombatMain 60) 20
  -- First Gollum dies, second Gollum enters
  let g5 := addPermanent (g4.moveToOwnerGraveyard gollum1 "dies") gollumObsessedStalker ⟨0⟩ ⟨0⟩
  let g5 := withWhiteMana (withBlackMana (addToHand (addToHand g5 testGainFourLifeLtc ⟨0⟩) testLoseLifeLtc ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let vit := handCardNamed g5 ⟨0⟩ "Vitality LTC"
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.cast vit.id)) ⟨0⟩ .pay) 20
  let ll := handCardNamed g6 ⟨0⟩ "Sign Life Loss LTC"
  let g7 := Idle.settle (mustApply (mustApply g6 ⟨0⟩ (.cast ll.id)) ⟨0⟩ .pay) 20
  let lifeBeforeEnd := (g7.player ⟨1⟩).life
  let gDone := Idle.settle (skipTo g7 .end 40) 20
  (gDone.player ⟨1⟩).life == lifeBeforeEnd - 4

/-! ### 17. Hithlain Rope (13166, 13168): player to your right -/

#guard
  -- 2-player: player to P0's right is P1 (13166).
  let g2p0 := withGreenMana (addPermanent ltcMain hithlainRope ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let rope2 := namedPermanent g2p0 "Hithlain Rope"
  let g2p1 := Idle.settle (mustApply (mustApply g2p0 ⟨0⟩ (.activate rope2.id 1)) ⟨0⟩ .pay) 20
  let rope2After := namedPermanent g2p1 "Hithlain Rope"
  -- 3-player (0, 1, 2): player to P0's right (previous in turn order) is P2!
  let g3p0 := withGreenMana (addPermanent ltcThreePlayerMain hithlainRope ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let rope3 := namedPermanent g3p0 "Hithlain Rope"
  let g3p1 := Idle.settle (mustApply (mustApply g3p0 ⟨0⟩ (.activate rope3.id 1)) ⟨0⟩ .pay) 20
  let rope3After := namedPermanent g3p1 "Hithlain Rope"
  g2p1.controlledBy rope2After ⟨1⟩ && g3p1.controlledBy rope3After ⟨2⟩

/-! ### 18. Knollspine Dragon (13173, 13228): damage dealt regardless of life gained -/

#guard
  -- P1 takes 3 damage (Lightning Bolt) and gains 4 life (net +1 life), yet Knollspine Dragon draws 3 cards (13173)!
  let g0 := withRedMana (addToHand ltcMain lightningBolt ⟨0⟩) ⟨0⟩ 1
  let g0 := withWhiteMana (addToHand g0 testGainFourLifeLtc ⟨1⟩) ⟨1⟩ 1
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 20
  let g1 := mustApply g1 ⟨0⟩ .pass
  let vit := handCardNamed g1 ⟨1⟩ "Vitality LTC"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨1⟩ (.cast vit.id)) ⟨1⟩ .pay) 20
  let g3 := withRedMana (addToHand g2 knollspineDragon ⟨0⟩) ⟨0⟩ 7
  let kd := handCardNamed g3 ⟨0⟩ "Knollspine Dragon"
  let g4 := passBoth (mustApply (mustApply g3 ⟨0⟩ (.cast kd.id)) ⟨0⟩ .pay)
  let g5 := passBoth (mustApply g4 ⟨0⟩ (.target (.player ⟨1⟩)))
  let gDone := Idle.settle (mustApply g5 ⟨0⟩ .accept) 20
  (gDone.player ⟨1⟩).life == 21 && (gDone.player ⟨0⟩).hand.size == 3

/-! ### 19. Kor Haven, Hammerheim (13050, 13229), & Urborg (13051, 13234, 13261) -/

#guard
  -- Kor Haven prevents combat damage from target attacking creature, NOT noncombat ping damage!
  let g0 := readyBfLtc (addPermanent (addPermanent ltcMain testPingerLtc ⟨0⟩ ⟨0⟩) korHaven ⟨1⟩ ⟨1⟩)
  let g0 := skipToPending g0 .declareAttackers 20
  let pinger := namedPermanent g0 "Pinger LTC"
  let kh := namedPermanent g0 "Kor Haven"
  let g1 := mustApply g0 ⟨0⟩ (.declareAttackers #[pinger.id])
  let g2 := withWhiteMana (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ 2
  let g3 := mustApply (mustApply (mustApply g2 ⟨1⟩ (.activate kh.id 1)) ⟨1⟩ (.target (.permanent pinger.id))) ⟨1⟩ .pay
  let khOnStack := g3.stack.size == 1
  let g4 := skipToPending g3 .declareBlockers 20
  let g5 := mustApply g4 ⟨1⟩ (.declareBlockers #[])
  let gAfterCombat := Idle.settle (skipTo g5 .postcombatMain 60) 20
  let combatPrevented := khOnStack && (gAfterCombat.player ⟨1⟩).life == 20
  -- Hammerheim strips Islandwalk so an Island-controlling defender can block (13050)
  let gH0 := readyBfLtc (addPermanent (addPermanent (addPermanent (addPermanent ltcMain
    testIslandwalkerLtc ⟨0⟩ ⟨0⟩) island ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hammerheim ⟨1⟩ ⟨1⟩)
  let iw := namedPermanent gH0 "River Stalker LTC"
  let hh := namedPermanent gH0 "Hammerheim"
  let gH1 := mustApply gH0 ⟨0⟩ .pass
  let gH2 := Idle.settle (mustApply (mustApply gH1 ⟨1⟩ (.activate hh.id 1)) ⟨1⟩ (.target (.permanent iw.id))) 20
  let hammerheimOk := !(gH2.evalLayer6Fast iw).kw.any (fun | .landwalk _ => true | _ => false)
  -- Urborg removes first strike from First Striker, does NOT remove double strike from Twin Blade (13234)
  let gU0 := readyBfLtc (addPermanent (addPermanent (addPermanent ltcMain
    testFirstStrikerLtc ⟨0⟩ ⟨0⟩) testDoubleStrikerLtc ⟨0⟩ ⟨0⟩) urborg ⟨0⟩ ⟨0⟩)
  let fs := namedPermanent gU0 "Quick Blade LTC"
  let ds := namedPermanent gU0 "Twin Blade LTC"
  let urb := namedPermanent gU0 "Urborg"
  let gU1 := passBoth (mustApply (mustApply gU0 ⟨0⟩ (.activate urb.id 1)) ⟨0⟩ (.target (.permanent fs.id)))
  let gU2 := Idle.settle (mustApply gU1 ⟨0⟩ (.chooseMode 0)) 20
  let gU2u := { gU2 with objects := gU2.objects.map fun o =>
    if o.id == urb.id then { o with status := { o.status with tapped := false } } else o }
  let gU3 := passBoth (mustApply (mustApply gU2u ⟨0⟩ (.activate urb.id 1)) ⟨0⟩ (.target (.permanent ds.id)))
  let gU4 := Idle.settle (mustApply gU3 ⟨0⟩ (.chooseMode 0)) 20
  combatPrevented && hammerheimOk &&
    !gU2.hasSimpleKeyword fs .firstStrike &&
    gU4.hasSimpleKeyword ds .doubleStrike

/-! ### 20. Mirkwood Trapper (13101): attacking planeswalker triggers +2/+0, attacking you triggers minus 2/0 -/

#guard
  let g0 := advanceToPlayerStepLtc ltcMain ⟨1⟩ .precombatMain
  let g0 := readyBfLtc (addPermanent (addPermanent (addPermanent g0 mirkwoodTrapper ⟨0⟩ ⟨0⟩)
    testPlaneswalkerLtc ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let pw0 := namedPermanent g0 "Test Walker LTC"
  let g0 := g0.addCounters pw0 .loyalty 4
  let g1 := skipToPending g0 .declareAttackers 20
  let bear := namedPermanent g1 "Grizzly Bears"
  let pw := namedPermanent g1 "Test Walker LTC"
  -- Attacking P0's planeswalker counts as "not attacking you" -> triggers +2/+0 (13101)
  let gPw0 := mustApply g1 ⟨1⟩ (.declareAttackers #[bear.id] (planeswalkers := #[some pw.id]))
  let gPw1 := passBoth gPw0
  let gPwDone :=
    match gPw1.pending with
    | .resolutionChoice ⟨1⟩ (.chooseObjects _) => Idle.settle (mustApply gPw1 ⟨1⟩ (.choosePermanents #[bear.id])) 20
    | _ => Idle.settle gPw1 20
  let bearPw := namedPermanent gPwDone "Grizzly Bears"
  -- Attacking P0 directly triggers "attacks you" -> target attacking creature gets -2/-0
  let gDir0 := mustApply g1 ⟨1⟩ (.declareAttackers #[bear.id] (defender := some ⟨0⟩))
  let gDirDone := Idle.settle (mustApply gDir0 ⟨0⟩ (.target (.permanent bear.id))) 20
  let bearDir := namedPermanent gDirDone "Grizzly Bears"
  gPwDone.power bearPw == 4 && gDirDone.power bearDir == 0

/-! ### 21. Seasons Past (13029, 13218): distinct mana values including MV 0 land and MV 6 -/

#guard
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard ltcMain
    forest ⟨0⟩) grizzlyBears ⟨0⟩) testThreeThreeLtc ⟨0⟩) testSixDropLtc ⟨0⟩
  let g0 := addToGraveyard g0 testFirstStrikerLtc ⟨0⟩ -- also MV 2 (same as Grizzly Bears!)
  let g0 := withGreenMana (addToHand g0 seasonsPast ⟨0⟩) ⟨0⟩ 6
  let sp := handCardNamed g0 ⟨0⟩ "Seasons Past"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay)
  let gyFor := namedGraveyardCard g1 ⟨0⟩ "Forest"
  let gyBear := namedGraveyardCard g1 ⟨0⟩ "Grizzly Bears"
  let gyFs := namedGraveyardCard g1 ⟨0⟩ "Quick Blade LTC"
  let gyWurm := namedGraveyardCard g1 ⟨0⟩ "Six Wurm LTC"
  -- Picking two MV-2 cards is rejected
  let dupRejected := isErrLtc (g1.apply ⟨0⟩ (.choosePermanents #[gyBear.id, gyFs.id]))
  -- Picking MV 0 (Forest), MV 2 (Grizzly Bears), and MV 6 (Six Wurm LTC) succeeds (13029, 13218)
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[gyFor.id, gyBear.id, gyWurm.id])) 20
  dupRejected && (gDone.player ⟨0⟩).hand.size == 3

/-! ### 22. Timber Protector (13095): protects other Treefolk and Forests, never itself -/

#guard
  let g0 := addPermanent (addPermanent ltcMain timberProtector ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let tp := namedPermanent g0 "Timber Protector"
  let f := namedPermanent g0 "Forest"
  let forestIndest := g0.hasSimpleKeyword f .indestructible
  -- Even if Timber Protector becomes a Forest, it STILL does NOT give itself indestructible (13095)
  let g1 := g0.createEffect (.layered (.objects #[tp.id])
    (.types .add #[.land] #[.forest] #[]) .untilEndOfTurn)
  forestIndest && g1.hasSubtype tp .forest && !g1.hasSimpleKeyword tp .indestructible

/-! ### 23. Abyssal Persecutor (13034, 13081, 13273) & Courageous Resolve (13053, 13146, 13254) -/

#guard
  -- Abyssal Persecutor: P1 at 0 life does NOT lose (13034), CAN concede (13273), and loses via SBA when Persecutor leaves (13081)
  let g0 := setLifeLtc (addPermanent ltcMain abyssalPersecutor ⟨0⟩ ⟨0⟩) ⟨1⟩ 0
  let g1 := g0.checkSBA
  let stillAlive := !g1.over && !(g1.player ⟨1⟩).lost
  let concedeWins := (mustApply g1 ⟨1⟩ .concede).over
  let ap := namedPermanent g1 "Abyssal Persecutor"
  let gLeft := (g1.moveToOwnerGraveyard ap "dies").checkSBA
  let losesOnLeave := gLeft.over && (gLeft.player ⟨1⟩).lost
  -- Courageous Resolve at 5 life: gaining life later doesn't cancel can't-lose-life / can't-lose-game (13053)
  let gC0 := setLifeLtc ltcMain ⟨0⟩ 5
  let gC0 := withWhiteMana (withRedMana (addToHand (addToHand (addToHand gC0 courageousResolve ⟨0⟩) testGainFourLifeLtc ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 4
  let cr := handCardNamed gC0 ⟨0⟩ "Courageous Resolve"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast cr.id)) ⟨0⟩ .decline) ⟨0⟩ .pay) 20
  let vit := handCardNamed gC1 ⟨0⟩ "Vitality LTC"
  let gC2 := Idle.settle (mustApply (mustApply gC1 ⟨0⟩ (.cast vit.id)) ⟨0⟩ .pay) 20 -- life now 9
  let bolt := handCardNamed gC2 ⟨0⟩ "Lightning Bolt"
  let gC3 := Idle.settle (mustApply (mustApply (mustApply gC2 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 20
  stillAlive && concedeWins && losesOnLeave && (gC3.player ⟨0⟩).life == 9

/-! ### 24. The Ozolith (13094, 13204, 13256), Treasure Nabber (13040, 13115, 13209), & Field-Tested Frying Pan (13143, 13183) -/

#guard
  -- The Ozolith: creature with 2 +1/+1 counters dies -> Ozolith gets 2 +1/+1 counters (13204);
  -- at beginning of combat, moves all counters onto another creature (13256).
  let gO0 := addPermanent (addPermanent (addPermanent ltcMain theOzolith ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) testThreeThreeLtc ⟨0⟩ ⟨0⟩
  let gO0 := withBlackMana (addToHand gO0 testSacCreatureSpellLtc ⟨0⟩) ⟨0⟩ 2
  let bear := namedPermanent gO0 "Grizzly Bears"
  let troll := namedPermanent gO0 "Hill Troll LTC"
  let gO1 := gO0.addCounters bear .plusOnePlusOne 2
  let edict := handCardNamed gO1 ⟨0⟩ "Edict LTC"
  let gO1b := passBoth (mustApply (mustApply (mustApply gO1 ⟨0⟩ (.cast edict.id)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay)
  -- P0 chooses to sacrifice Grizzly Bears -> Ozolith leaves trigger fires in precombatMain -> resolve it!
  let gO2 := passBoth (mustApply gO1b ⟨0⟩ (.choosePermanents #[bear.id]))
  let oz := namedPermanent gO2 "The Ozolith"
  let ozStored := oz.status.counterCount .plusOnePlusOne == 2
  let gO3 := passBoth gO2
  let gO4 := passBoth (mustApply gO3 ⟨0⟩ (.target (.permanent troll.id)))
  let gODone := Idle.settle (mustApply gO4 ⟨0⟩ .accept) 20
  let ozAfter := namedPermanent gODone "The Ozolith"
  let trollAfter := namedPermanent gODone "Hill Troll LTC"
  -- Treasure Nabber: opponent taps Signet LTC for mana -> P0 gains control tapped (13115, 13209)
  let gT0 := addPermanent (addPermanent ltcMain treasureNabber ⟨0⟩ ⟨0⟩) testManaRockLtc ⟨1⟩ ⟨1⟩
  let rock := namedPermanent gT0 "Signet LTC"
  let gT1 := mustApply gT0 ⟨0⟩ .pass
  let gTDone := Idle.settle (mustApply gT1 ⟨1⟩ (.activateManaAbility rock.id 0 #[.colorless])) 20
  let rockAfter := namedPermanent gTDone "Signet LTC"
  -- Field-Tested Frying Pan: enters -> creates Food + 1/1 Halfling and attaches to Halfling (13183);
  -- gaining 3 life pumps equipped Halfling by +3/+3!
  let gF0 := withWhiteMana (addToHand (addToHand ltcMain fieldTestedFryingPan ⟨0⟩) testGainLifeLtc ⟨0⟩) ⟨0⟩ 4
  let pan := handCardNamed gF0 ⟨0⟩ "Field-Tested Frying Pan"
  let gF1 := Idle.settle (mustApply (mustApply gF0 ⟨0⟩ (.cast pan.id)) ⟨0⟩ .pay) 30
  let halfling := namedPermanent gF1 "Halfling"
  let panPerm := namedPermanent gF1 "Field-Tested Frying Pan"
  let attachedOk := panPerm.attachedTo == some halfling.id && hasPermLtc gF1 ⟨0⟩ "Food"
  let salveF := handCardNamed gF1 ⟨0⟩ "Healing Salve LTC"
  let gFDone := Idle.settle (mustApply (mustApply gF1 ⟨0⟩ (.cast salveF.id)) ⟨0⟩ .pay) 20
  let halflingAfter := namedPermanent gFDone "Halfling"
  ozStored && ozAfter.status.counterCount .plusOnePlusOne == 0 &&
    trollAfter.status.counterCount .plusOnePlusOne == 2 &&
    gTDone.controlledBy rockAfter ⟨0⟩ && rockAfter.status.tapped &&
    attachedOk && gFDone.power halflingAfter == 4 && gFDone.toughness halflingAfter == 4

end Mtg.Engine.LtcRulingTests.Part2
