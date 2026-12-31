import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.DominariaRemastered
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionBreakingNews
import Mtg.Engine.Catalog.RavnicaClueEdition
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Dominaria Remastered (DMR) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Dominaria Remastered* (DMR) is
recorded in `uniqueOracleRulings` (309 unique comments across 172 ruled cards /
486 card-ruling pairs: 157 new DMR rulings `15487–15643` plus 152 shared with
earlier sets; official Scryfall `wotc` rulings fill the 10 split cards whose
rulings Gatherer v2 drops). Full DMR catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official DMR rulings across:
- **Arboria** (`15501`, `15502`, `15503`, `15564`): attack restriction when
  no spell/nontoken permanent action occurred on defender's last turn,
  planeswalker exemption, countered spell & departed permanent still counting,
  opponent-caused permanent entry under defender's control NOT counting, and
  World rule (CR 704.5k).
- **Damping Sphere** (`15520`, `15552`): multi-mana land replacement (`Ancient
  Tomb` -> `{C}` while `Forest` stays `{G}`), `Forest` + `Nyxbloom Ancient` ->
  `{C}`, CR 616.1 interactive ordering with `Ancient Tomb` + `Nyxbloom Ancient`
  (`{C}{C}{C}` vs `{C}`), and spell tax counting spells cast earlier in the turn.
- **Phantom Flock & Phantom Nishoba** (`15551`, `15562`, `15563`): prevention
  at 0 +1/+1 counters under an anthem, unpreventable damage still dealing
  damage AND removing a +1/+1 counter, and simultaneous multi-blocker damage
  removing only one counter.
- **Cryptic Gateway** (`15609`, `15632`): tapping summoning-sick creatures of
  distinct types (Elf Wizard + Human Warrior) and restricting the hand pick to
  creatures sharing a type with EACH tapped creature (Elf Warrior only).
- **Dodecapod** (`15543`, `15567`): opponent-discard replacement onto the
  battlefield with two +1/+1 counters, still triggering discard triggers, vs.
  self-discard going to the graveyard.
- **Floodgate** (`15527`): state trigger on gaining flying (single stack entry,
  sacrifices) and LTB `floor(Islands/2)` damage skipping blue creatures & flyers.
- **Gauntlet of Power** (`15510`, `15533`): chosen color P/T boost, basic-land
  triggered mana doubling, lethal marked damage on departure, and no-color-chosen
  no-op behavior.
- **Maze of Ith** (`15578`, `15579`, `15599`, `15622`): no mana ability,
  targeting untapped vigilance attackers, preventing combat damage to & by the
  attacker while staying attacking, and post-combat-damage untap.
- **Battlefield Scrounger** (`15515`), **Wild Dogs** (`15620`), **Sulfuric
  Vortex**, **Fa'adiyah Seer** (`15555`), **Gamekeeper** (`15532`), **Rith, the
  Awakener** (`15635`), **Nightscape Familiar** (`15492`, `15512`, `15601`,
  `15610`), **Helm of Awakening**, **Recoil**, **Wormfang Drake** (`15540`,
  `15568`), **Worldgorger Dragon** (`15539`), **Faceless Butcher** (`15531`),
  **Arcades Sabboth** (`15504`), **Storm Entity** (`15605`), **Spiritmonger**
  (`15593`), **Illusion // Reality**, **Stand // Deliver**, **Time Stretch**,
  **Congregate** (`15518`), **Seton's Desire** (`15541`), **Flesh Reaver**
  (`15526`), **Gemstone Mine** (`15556`), **Lotus Blossom**, **Icatian
  Javelineers**, **Ichor Slick** (`15566`), **Coal Stoker** (`15516`, `15544`),
  **Dralnu's Crusade** (`15615`), **Tiana, Ship's Caretaker** (`15548`,
  `15549`, `15613`), **Veiled Serpent** (`15571`, `15573`, `15618`), **Vexing
  Sphinx** (`15588`), **Body Snatcher** (`15499`), **Crawlspace** (`15643`),
  and **Wall of Junk** (`15572`).
-/

namespace Mtg.Engine.DmrRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 16309
#guard uniqueDmrOracleRulingCount == 309
#guard uniqueDmrOracleRulings.all (fun r => (dmrRuling r.id).id == r.id)
#guard uniqueDmrOracleRulings.all (fun r => r.sets.any (· == "dmr"))
#guard (uniqueDmrOracleRulings.filter (fun r => r.id ≥ 15487)).size == 157

/-! ### Complete verbatim check for all 157 new DMR rulings (15487–15643) -/

#guard (checkRulingCommentsExact #[
  (15487, "A noncreature permanent that becomes a creature can attack and its {T} abilities can be activated only if its controller has continuously controlled that permanent since the beginning of their most recent turn. It doesn't matter how long the permanent has been a creature. Notably, if you turn a land into a creature on the turn it entered the battlefield, you won't be able to tap it for mana."),
  (15488, "A noncreature permanent that becomes a creature can attack, and its {T} abilities can be activated, only if its controller has continuously controlled that permanent since the beginning of their most recent turn. It doesn't matter how long the permanent has been a creature. Notably, if you turn Mishra's Factory into a creature on the turn it entered the battlefield, you won't be able to then activate its first or last abilities."),
  (15489, "A noncreature permanent that becomes a creature can attack, and its {T} abilities can be activated, only if its controller has continuously controlled that permanent since the beginning of their most recent turn. It doesn't matter how long the permanent has been a creature. Notably, if you turn Nantuko Monastery into a creature on the turn it entered the battlefield, you won't be able to tap it for mana."),
  (15490, "A noncreature permanent that becomes a creature can attack, and its {T} abilities can be activated, only if its controller has continuously controlled that permanent since the beginning of their most recent turn. It doesn't matter how long the permanent has been a creature. Notably, if you turn a land into a creature on the turn it entered the battlefield, you won't be able to tap it for mana."),
  (15491, "A spell that can't be countered is a legal target for Absorb. The spell won't be countered when Absorb resolves, but you'll still gain 3 life."),
  (15492, "A spell you cast that's blue and red costs {1} less, not {2} less."),
  (15493, "Activating the ability creates a replacement effect that acts like a shield, replacing the next time Goblin Turncoat would be destroyed that turn. This shield works against effects that try to destroy Goblin Turncoat or lethal damage that would be dealt to Goblin Turncoat."),
  (15494, "Activating the ability creates a replacement effect that acts like a shield, replacing the next time Nightscape Familiar would be destroyed that turn. This shield works against effects that try to destroy Nightscape Familiar or lethal damage that would be dealt to Nightscape Familiar."),
  (15495, "Activating the ability creates a replacement effect that acts like a shield, replacing the next time Spectral Lynx would be destroyed that turn. This shield works against effects that try to destroy Spectral Lynx or lethal damage that would be dealt to Spectral Lynx."),
  (15496, "Activating the regeneration ability creates a replacement effect that acts like a shield, replacing the next time Spiritmonger would be destroyed that turn. This shield works against effects that try to destroy Spiritmonger or lethal damage that would be dealt to Spiritmonger."),
  (15497, "After it becomes a creature, Mishra's Factory will still have all its abilities."),
  (15498, "After it becomes a creature, Nantuko Monastery will still have all its abilities."),
  (15499, "Although you can choose Body Snatcher itself as the target of its last ability, it will be exiled before it can be returned to the battlefield."),
  (15500, "Any ability that triggers whenever a card is cycled will trigger if you activate a forestcycling ability."),
  (15501, "Arboria doesn't stop creatures from attacking planeswalkers, regardless of what their controllers did or didn't do during their last turns."),
  (15502, "Arboria's effect cares about the actions taken by players, not their results. If a player cast a spell during their last turn but that spell was countered, that player may still be attacked. The same is true if a player put a nontoken permanent onto the battlefield during their last turn, but that permanent left the battlefield before their turn ended."),
  (15503, "Arboria's effect cares whether a player put a nontoken permanent onto the battlefield. It's unusual for an ability to care who put a permanent onto the battlefield, as opposed to under whose control it entered."),
  (15504, "As long as Arcades Sabboth is untapped and isn't attacking, it gets +0/+2 from its own third ability."),
  (15505, "Because damage remains marked on a creature until the damage is removed as the turn ends, nonlethal damage dealt to Mystic Enforcer may become lethal if the number of cards in your graveyard falls below seven."),
  (15506, "Because damage remains marked on a creature until the damage is removed as the turn ends, nonlethal damage dealt to Mystic Zealot may become lethal if the number of cards in your graveyard falls below seven."),
  (15507, "Because damage remains marked on a creature until the damage is removed as the turn ends, nonlethal damage dealt to Squirrels may become lethal if the number of cards in your graveyard falls below seven."),
  (15508, "Because damage remains marked on a creature until the damage is removed as the turn ends, nonlethal damage dealt to Vigilant Sentry may become lethal if the number of cards in your graveyard falls below seven."),
  (15509, "Because damage remains marked on a creature until the damage is removed as the turn ends, nonlethal damage dealt to Werebear may become lethal if the number of cards in your graveyard falls below seven."),
  (15510, "Because damage remains marked on a creature until the damage is removed as the turn ends, nonlethal damage dealt to a creature of the chosen color may become lethal if Gauntlet of Power leaves the battlefield during that turn."),
  (15511, "Because damage remains marked on a creature until the damage is removed as the turn ends, nonlethal damage dealt to white creatures you control may become lethal if the number of cards in your graveyard falls below seven or if Divine Sacrament leaves the battlefield."),
  (15512, "Can never affect the colored part of the cost."),
  (15513, "Casting Chaos after blockers have been declared won't cause any of those blocks to be undone."),
  (15514, "Chaos will stop any creature from being declared as a blocker that turn, including ones that weren't on the battlefield as Chaos resolved."),
  (15515, "Check the number of cards in your graveyard before activating the ability. If activating the ability causes that number to fall below seven, the ability still resolves as normal."),
  (15516, "Coal Stoker's ability isn't a mana ability. It uses the stack and can be responded to."),
  (15517, "Count the number of cards in your graveyard as Circular Logic resolves to determine how much the controller of the target spell has to pay. Circular Logic is still on the stack at that time. It doesn't count itself."),
  (15518, "Count the number of creatures as Congregate resolves to determine how much life is gained."),
  (15519, "Count the number of creatures named Cleric of the Forward Order you control as the ability resolves to determine how much life you gain. If the Cleric of the Forward Order with the ability that triggered is still on the battlefield, it will count itself."),
  (15520, "Damping Sphere's second ability counts spells that were cast during a turn even if Damping Sphere wasn't on the battlefield as they were cast. For example, if Damping Sphere itself is the third spell you cast in a turn, the next spell you cast costs {3} more to cast."),
  (15521, "Due to errata, you no longer shuffle your library."),
  (15522, "Effects that modify a creature's power and/or toughness without setting them to specific values will apply to the creature no matter when those effects began. The same is true for counters that change the creature's power and/or toughness."),
  (15523, "Ember Beast can't attack or block unless another creature is also assigned to attack or block at the same time. Notably, two Ember Beasts can attack or block together."),
  (15524, "Faceless Butcher's first ability isn't optional. If no other players control any creatures and you do, you must choose a creature you control as the target."),
  (15525, "Flametongue Kavu's ability can target itself. If it's the only creature on the battlefield as its ability triggers, its ability must target itself."),
  (15526, "Flesh Reaver's ability triggers whenever it deals any damage to a creature or opponent, not only combat damage."),
  (15527, "Floodgate's first triggered ability is a state trigger. It won't trigger again while the ability is on the stack, but if the ability is countered and Floodgate still has flying, it will trigger again immediately."),
  (15528, "Forestcycling is a variant of the cycling ability. Unlike cycling (which allows you to draw a card), forestcycling allows you to search your library for a Forest card. The card you find can be a basic Forest or any land card with the Forest land type."),
  (15529, "Goblin Turncoat can regenerate even if it isn't in combat, it's already tapped, or it's undamaged."),
  (15530, "If Faceless Butcher exiles a second Faceless Butcher, and then a third Faceless Butcher comes along and exiles the first one, the second one will return to the battlefield. If there are no other creatures on the battlefield, the second will exile the third one, returning the first one, and so on. If no one can stop the loop, the game will be a draw."),
  (15531, "If Faceless Butcher exiles a token creature, the token will cease to exist after being exiled. It won't return to the battlefield because of the second ability."),
  (15532, "If Gamekeeper is no longer in your graveyard as its triggered ability resolves, you can't choose to exile it. You won't reveal cards from your library."),
  (15533, "If Gauntlet of Power is somehow on the battlefield with no color chosen for its first ability, no creatures get +1/+1 and its last ability never triggers. It still won't affect colorless creatures or basic lands tapped for colorless mana."),
  (15534, "If Griffin Guide and the enchanted creature go to the graveyard at the same time, Griffin Guide's last ability will trigger."),
  (15535, "If Orim's Thunder is kicked, but the artifact or enchantment is an illegal target as Orim's Thunder tries to resolve, Orim's Thunder won't be able to determine the artifact or enchantment's mana value. No damage will be dealt to the target creature, even if it remained a legal target. If only the creature has become an illegal target, the artifact or enchantment will still be destroyed. (If both targets become illegal, Orim's Thunder won't resolve at all.)"),
  (15536, "If Orim's Thunder is kicked, it's the source of damage dealt to the target creature, not the artifact or enchantment."),
  (15537, "If Pashalik Mons and one or more other Goblins you control die at the same time, its ability will trigger for each of those creatures."),
  (15538, "If Serra Avatar is no longer in your graveyard when its triggered ability resolves, you still shuffle your library."),
  (15539, "If Worldgorger Dragon leaves the battlefield before its enters-the-battlefield ability resolves, the \"leaves-the-battlefield\" ability will trigger and resolve first. It won't return anything. Then the enters-the-battlefield ability will exile all other permanents you control indefinitely."),
  (15540, "If Wormfang Drake leaves the battlefield before its enters-the-battlefield ability resolves, the \"leaves-the-battlefield\" ability will trigger and resolve first. It won't return anything. Then the enters-the-battlefield ability will resolve. If you exile a creature you control, it will be exiled indefinitely. Wormfang Drake won't return it."),
  (15541, "If a creature the defending player controls can't block the enchanted creature for any reason (such as being tapped), then it doesn't block that creature. If there's a cost associated with having a creature block the enchanted creature, the defending player isn't forced to pay that cost, so it doesn't have to block in that case either."),
  (15542, "If a nontoken creature enters the battlefield as a copy of this creature, the copy's enters-the-battlefield ability will still trigger as long as you cast the spell that became that nontoken creature from your hand."),
  (15543, "If a spell or ability an opponent controls causes you to choose a card to discard and you discard Dodecapod, you'll put it onto the battlefield."),
  (15544, "If a token is created that's a copy of Coal Stoker, the token wasn't cast, and Coal Stoker's ability won't trigger. Similarly, if an effect copies Coal Stoker while it's on the stack, the copy becomes a token, but the copy was created on the stack and not cast from your hand, so the ability won't trigger in that case either."),
  (15545, "If an Aura is exiled with Worldgorger Dragon and then returns to the battlefield, the player who controls the Aura as it enters the battlefield chooses what it will enchant. An Aura put onto the battlefield this way doesn't target anything (so it could be attached to an opponent's permanent with hexproof, for example), but the Aura's enchant ability restricts what it can be attached to. If the Aura can't legally be attached to anything, it stays exiled. It can't enter the battlefield enchanting a permanent that enters the battlefield at the same time."),
  (15546, "If an Aura or Equipment is put into your graveyard during an end step, you'll be able to return it during the next end step, not the current one."),
  (15547, "If an Aura or Equipment leaves the graveyard after triggering Tiana's last ability, it won't be returned to its owner's hand as the delayed triggered ability resolves."),
  (15548, "If an Aura or Equipment you control is put into a graveyard at the same time as Tiana is, most likely because an effect destroyed all nonland permanents, you'll be able to return it to its owner's hand at the beginning of the next end step."),
  (15549, "If an Aura you control is put into a graveyard immediately after Tiana leaves the battlefield, most likely because Tiana left the battlefield but the Aura was put into the graveyard as a state-based action after it found itself not attached to anything, Tiana's last ability won't trigger."),
  (15550, "If an effect refers to a \"[subtype] spell\" or \"[subtype] card,\" it refers only to a spell or card that has that subtype. For example, Goblin War Party is a card that references and creates Goblins, but it isn't a Goblin card."),
  (15551, "If damage that would be dealt to this creature can't be prevented, the damage is dealt and a +1/+1 counter is removed from this creature."),
  (15552, "If multiple replacement effects would modify the mana an ability you control produces, choose one to apply. After that, determine if any others are applicable. A replacement effect can't apply to the same event more than once."),
  (15553, "If some of the targets become illegal, the original division of prevention effects still applies, but the effects that would have been created for illegal targets aren't created at all."),
  (15554, "If the affected creature gains an ability after Ovinize resolves, it will keep that ability."),
  (15555, "If the draw is replaced by another effect, none of the rest of Fa'adiyah Seer's ability applies, even if the draw is replaced by another draw (such as with Enduring Renewal)."),
  (15556, "If the last mining counter is removed from Gemstone Mine in some way other than activating its ability, Gemstone Mine won't be sacrificed (and its ability can't be activated)."),
  (15557, "If the opponent has no cards in hand, this has no effect."),
  (15558, "If the spell or ability that caused you to discard Dodecapod refers to \"the discarded card\" or similar, it refers to the Dodecapod on the battlefield."),
  (15559, "If the target creature is an illegal target by the time Undying Rage tries to resolve, it doesn't resolve. It's put into its owner's graveyard from the stack rather than from the battlefield, so its last ability won't trigger."),
  (15560, "If there are no other creatures on the battlefield when Man-o'-War enters the battlefield, its ability must target itself."),
  (15561, "If this card is sacrificed to pay part of a spell's cost, the cost reduction still applies."),
  (15562, "If this creature has no +1/+1 counters on it (but is still on the battlefield because something else is raising its toughness), damage that would be dealt to it is still prevented."),
  (15563, "If this creature would be dealt damage from multiple sources at the same time (say, because it's blocked by multiple creatures), all of the damage is prevented and only one +1/+1 counter is removed."),
  (15564, "If two or more permanents have the world supertype, all of them are put into their owners' graveyards except the one that has had the world supertype for the shortest amount of time. If there's a tie for the shortest amount of time, all world permanents are put into the graveyard."),
  (15565, "If you chose at least one target and all targets are illegal as Urborg Uprising tries to resolve, the spell won't resolve and you won't draw a card."),
  (15566, "If you cycle Ichor Slick, you may cast it for its madness cost. You choose whether or not to cast it with madness before you draw a card from the cycling ability."),
  (15567, "If you discard Dodecapod and put it onto the battlefield, you've still discarded it. Abilities that trigger whenever you discard a card will trigger."),
  (15568, "If you don't control any other creatures as the enters-the-battlefield ability resolves, you must sacrifice Wormfang Drake."),
  (15569, "If you don't want to unsummon a land, you can play this card then tap it for mana before the enters ability resolves. You may then choose to sacrifice it instead of unsummoning a land."),
  (15570, "If you put an Aura card onto the battlefield with Zur's ability, you choose what it will enchant as it enters the battlefield. An Aura put onto the battlefield this way doesn't target anything (so it could be attached to an opponent's permanent with hexproof, for example), but the Aura's enchant ability restricts what it can be attached to. If the Aura can't legally be attached to anything, it remains in your library."),
  (15571, "It changes into a creature even if the spell is countered."),
  (15572, "It only returns to owner's hand if it is still on the battlefield at end of combat."),
  (15573, "It triggers when the spell is cast, which means it becomes a creature before that spell resolves."),
  (15574, "Kamahl's last ability affects only creatures you control as it resolves. Creatures that come under your control after that point (including lands that become creatures) won't get the bonuses."),
  (15575, "Kjeldoran Gargoyle's triggered ability triggers when it deals any damage, not only combat damage."),
  (15576, "Krosan Restorer's activated abilities aren't mana abilities. They each use the stack and can be responded to. Notably, they can't be activated while you're casting a spell or activating another ability. If you want to use Krosan Restorer to add enough mana to pay for a spell or ability, you may tap land(s) you control, untap them with Krosan Restorer, and tap the lands again all before you start casting a spell or activating an ability."),
  (15577, "Lands that become creatures retain any other supertypes, card types, subtypes, and abilities they have."),
  (15578, "Maze of Ith can target an untapped attacking creature. It will still prevent the combat damage it would deal and be dealt."),
  (15579, "Maze of Ith doesn't have a mana ability. It doesn't tap for colorless mana."),
  (15580, "Nightscape Familiar can regenerate even if it isn't in combat, it's already tapped, or it's undamaged."),
  (15581, "Once Ember Beast has been declared as an attacker or blocker, it doesn't matter what happens to the other creature(s)."),
  (15582, "Once a player announces that they're casting a spell or activating an ability, no player may take other actions until the spell or ability has been paid for. Notably, other players can't try to tap that player's permanents to stop them from paying {T} or to stop them from producing enough mana."),
  (15583, "Once you activate the ability Vigilant Sentry gives itself, it doesn't matter what happens to the number of cards in your graveyard. That ability will still resolve even if that number drops below seven in response."),
  (15584, "Once you activate the last ability, it doesn't matter what happens to the number of cards in your graveyard. Nantuko Monastery will remain a creature that turn even if that number falls below seven."),
  (15585, "Other creatures assigned to attack alongside Ember Beast don't have to attack the same player or planeswalker. Other creatures assigned to block alongside Ember Beast don't have to block the same creature as Ember Beast."),
  (15586, "Ovinize overwrites all previous effects that set the creature's base power and toughness to specific values. Any power- or toughness-setting effects that start to apply after Ovinize resolves will overwrite this effect."),
  (15587, "Ovinomancer is a legal target for its own ability. Activating that ability will cause Ovinomancer to return to its owner's hand, so the ability will have an illegal target. It won't resolve, and no one will create a Sheep token."),
  (15588, "Paying cumulative upkeep is always optional. If it's not paid, the permanent with cumulative upkeep is sacrificed. Partial payments of the total cumulative upkeep cost can't be made. For example, if Vexing Sphinx has three age counters on it when its cumulative upkeep ability triggers, it gets another age counter and then its controller chooses to either discard four cards or sacrifice it."),
  (15589, "Paying cumulative upkeep is always optional. If it's not paid, the permanent with cumulative upkeep is sacrificed. Partial payments of the total cumulative upkeep cost can't be made. For example, if a permanent with \"cumulative upkeep {1}\" has three age counters on it when its cumulative upkeep ability triggers, it gets another age counter and then its controller chooses to either pay {4} or sacrifice the permanent."),
  (15590, "Radha's triggered ability is not a mana ability because it doesn't trigger from another mana ability. It goes on the stack and it can be responded to."),
  (15591, "Spectral Lynx can regenerate even if it isn't in combat, it's already tapped, or it's undamaged."),
  (15592, "Spiritmonger can regenerate even if it isn't in combat, it's already tapped, or it's undamaged."),
  (15593, "Spiritmonger's last ability causes it to become only the chosen color. It will no longer be the colors it was previously."),
  (15594, "Test of Endurance's ability will check your life total as your upkeep begins, before any player has the opportunity to take any actions. If you don't have 50 or more life at that time, the ability won't trigger at all. If the ability does trigger, it will check again as it tries to resolve. If your life total has fallen below 50 at that point, the ability won't have any effect."),
  (15595, "The ability is activated while this card is in the graveyard."),
  (15596, "The ability that defines Serra Avatar's power and toughness works in all zones, not only the battlefield."),
  (15597, "The ability that defines Terravore's power and toughness works in all zones, not only the battlefield."),
  (15598, "The ability to return to your hand can only be activated while this card is in your graveyard."),
  (15599, "The creature isn't removed from combat; it just has its damage prevented. It's still an attacking creature until the combat phase is complete."),
  (15600, "The cycling ability and the triggered ability are separate. If the triggered ability doesn't resolve (because, for example, it has been countered, or all of its targets have become illegal), the cycling ability will still resolve and you'll draw a card."),
  (15601, "The effect is cumulative."),
  (15602, "The enchanted creature is the source of both the damage ability and the resulting damage, not Quicksilver Dagger."),
  (15603, "The generic X cost is still considered generic even if there is a requirement that a specific color be used for it. For example, \"only black mana can be spent this way\". This distinction is important for effects which reduce the generic portion of a spell's cost."),
  (15604, "The lower cost is not optional like with some other cost reducers."),
  (15605, "The number of other spells cast this turn is determined as Storm Entity enters the battlefield. It will count spells that were cast while Storm Entity was on the stack. It will not count copies of spells that were created directly on the stack."),
  (15606, "The player makes all choices as the triggered ability resolves. They permanent they choose to return to its owner's hand, if any, isn't targeted by the ability."),
  (15607, "The triggered ability triggers when the enchanted creature deals any damage, not only combat damage."),
  (15608, "The two cards are exiled as the cost of Grim Lavamancer's ability is paid. Players can't respond to the paying of costs by trying to move those cards to another zone."),
  (15609, "The two creatures you tap to activate the ability don't necessarily have to share a creature type, but the creature card you put onto the battlefield must share a creature type with each of them. For example, you could tap an Elf Wizard and a Human Warrior to put an Elf Warrior card onto the battlefield."),
  (15610, "This can lower the cost to zero, but not below zero."),
  (15611, "This is not a draw."),
  (15612, "This land is of type \"Lair\" only; other subtypes have been removed. It is not a basic land."),
  (15613, "Tiana's last ability triggers and creates a delayed triggered ability that will let you return the Aura or Equipment during the next end step. It will do so even if Tiana leaves the battlefield before the next end step."),
  (15614, "To avoid confusion, reveal the card you draw before putting it with the rest of the cards in your hand."),
  (15615, "Under Dralnu's Crusade, Goblins are black only, not black in addition to any other colors. They are, however, Zombies in addition to their other creature types. As one enters the battlefield, it is already a black Goblin Zombie (and perhaps some other creature types) with +1/+1; it doesn't enter and then become a black Goblin Zombie and get +1/+1."),
  (15616, "Unlike lifelink, Kjeldoran Gargoyle's last ability is a triggered ability that goes on the stack and may be responded to. Notably, if Kjeldoran Gargoyle deals damage at the same time you're dealt enough damage to reduce your life total to 0 or less, you'll lose the game before you can gain any life."),
  (15617, "Unlike the lifelink ability, the ability of Spirit Link is a triggered ability that goes on the stack and may be responded to. Notably, if the enchanted creature deals damage at the same time you're dealt enough damage to reduce your life total to 0 or less, you'll lose the game before you can gain any life."),
  (15618, "When it turns into a creature, it is no longer an enchantment."),
  (15619, "Whitemane Lion's ability doesn't target any creature, therefore no player may take actions between the time you choose the creature to return and the time you return it."),
  (15620, "Wild Dogs's first ability will check life totals as your upkeep begins, before any player has the opportunity to take any actions. If no one player has more life than all other players at that time (i.e., if two or more players are tied for the most life), the ability won't trigger at all. If the ability does trigger, it will check again as it tries to resolve. If no player has more life than all others by that point, the ability won't have any effect. The player who had the most life as the ability triggered doesn't have to be the same player as the one who has the most life as the ability resolves."),
  (15621, "Will not trigger off itself being cast."),
  (15622, "You can activate Maze of Ith's ability targeting an attacking creature you control during the combat damage step or the end of combat step, even though it will already have dealt combat damage. This will untap the creature. The damage it dealt will be unaffected."),
  (15623, "You can activate the regeneration ability even if Goblin Turncoat isn't at risk of being destroyed. Sometimes you need to sacrifice Goblins. We understand."),
  (15624, "You can activate the regeneration ability even if Nightscape Familiar isn't at risk of being destroyed."),
  (15625, "You can activate the regeneration ability even if Spectral Lynx isn't at risk of being destroyed."),
  (15626, "You can activate the regeneration ability even if Spiritmonger isn't at risk of being destroyed."),
  (15627, "You can cast Urborg Uprising with no targets if you want to only draw a card."),
  (15628, "You can return a land that is tapped or untapped."),
  (15629, "You can sacrifice Pashalik Mons to pay the cost of its last ability."),
  (15630, "You can sacrifice any Goblin you control to activate Skirk Prospector's activated ability, including Skirk Prospector itself. Note that once you sacrifice Skirk Prospector, you won't be able to activate its ability again, so if you'd like to sacrifice multiple Goblins including Skirk Prospector for mana, be sure to sacrifice Skirk Prospector last."),
  (15631, "You can tap any untapped creature you control to activate Opposition's ability, even one you haven't controlled continuously since the beginning of your most recent turn."),
  (15632, "You can tap any untapped creatures you control to activate Cryptic Gateway's ability, even ones you haven't controlled continuously since the beginning of your most recent turn."),
  (15633, "You choose the target when Lightning Rift's ability is put on the stack, but you choose whether to pay the mana as the ability resolves. Once you make that choice, no player may take actions until the damage is dealt and the ability has finished resolving."),
  (15634, "You choose whether to discard a card or not as the enters-the-battlefield ability resolves."),
  (15635, "You choose whether to pay {2}{G} as Rith's ability resolves. Once you make that choice, no player may take actions until the Saprolings are created (if you paid) and the ability has finished resolving."),
  (15636, "You choose which creature you control to exile (if any) as the enters-the-battlefield ability resolves. Once you make that choice, no player may take actions until the chosen creature is exiled or Wormfang Drake is sacrificed and the ability has finished resolving."),
  (15637, "You choose which white or blue creature you control to return to its owner's hand as the first triggered ability resolves. That creature isn't targeted by the ability. You may choose Sawtooth Loon itself. If Sawtooth Loon is the only white or blue creature you control at that time, you must return it to its owner's hand."),
  (15638, "You divide the prevention effects as you cast Remedy, not as it resolves. Each target must be assigned at least 1 prevention \"shield.\" You can't choose more than five targets and assign none to a target."),
  (15639, "You draw a card and discard a card all while Jalum Tome's ability is resolving. Nothing can happen in between, and no player can choose to take actions."),
  (15640, "You lose the mana produced by Radha's ability before blockers are declared if you don't spend it first."),
  (15641, "You may return Whitemane Lion itself to its owner's hand as its triggered ability resolves. If you don't control any other creature, you must return it."),
  (15642, "You must sacrifice the creature if you still control it as the delayed triggered ability resolves."),
  (15643, "Your opponents can still attack planeswalkers you control with any number of creatures each combat.")
]).isNone

end Mtg.Engine.DmrRulingTests.Part1

namespace Mtg.Engine.DmrRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests

private def me : PlayerId := ⟨0⟩
private def opp : PlayerId := ⟨1⟩
private def opp2 : PlayerId := ⟨2⟩

private def dmrMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) me) opp

private def dmr3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) me) opp) opp2

private def stepToChoiceDmr (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ => g
    | _ => stepToChoiceDmr (applyIdle g) n

/-- Step through priority passes and stack resolution until the stack is empty
and a player receives priority, recording whether any `.chooseBool` resolution
prompt was ever offered along the way. -/
private def settleTrackingBoolPrompt (g : Game) (fuel : Nat) (sawBool : Bool := false) :
    Game × Bool :=
  match fuel with
  | 0 => (g, sawBool)
  | n + 1 =>
    let sawBool' :=
      sawBool || match g.pending with
        | .resolutionChoice _ (.chooseBool ..) => true
        | _ => false
    if g.over || (g.stack.isEmpty && g.pending == .none && !g.hasWaitingTriggers) then
      (g, sawBool')
    else
      settleTrackingBoolPrompt (applyIdle g) n sawBool'

private def testWalkerDmr : CardDef :=
  fromOracle [
    "Test Walker DMR",
    "{3}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 4",
    "+1: You gain 1 life."
  ]

private def testWorldDmr : CardDef :=
  fromOracle [
    "Second World DMR",
    "{2}{W}",
    "World Enchantment",
    "Creatures you control get +1/+1."
  ]

private def testAnthemDmr : CardDef :=
  fromOracle [
    "Honor Anthem DMR",
    "{1}{W}",
    "Enchantment",
    "Creatures you control get +1/+1."
  ]

private def testElfWizardDmr : CardDef :=
  fromOracle [
    "Sage Elf DMR",
    "{1}{G}",
    "Creature — Elf Wizard",
    "1/1"
  ]

private def testHumanWarriorDmr : CardDef :=
  fromOracle [
    "Foot Soldier DMR",
    "{1}{W}",
    "Creature — Human Warrior",
    "2/2"
  ]

private def testElfWarriorDmr : CardDef :=
  fromOracle [
    "Glade Guard DMR",
    "{2}{G}",
    "Creature — Elf Warrior",
    "3/3"
  ]

private def testPlainElfDmr : CardDef :=
  fromOracle [
    "Plain Elf DMR",
    "{G}",
    "Creature — Elf",
    "1/1"
  ]

private def testPlainHumanDmr : CardDef :=
  fromOracle [
    "Plain Human DMR",
    "{W}",
    "Creature — Human",
    "1/1"
  ]

private def testOppDiscardDmr : CardDef :=
  fromOracle [
    "Coerce Discard DMR",
    "{1}{B}",
    "Sorcery",
    "Target opponent discards a card."
  ]

private def testSelfDiscardDmr : CardDef :=
  fromOracle [
    "Self Discard DMR",
    "{B}",
    "Sorcery",
    "Discard a card."
  ]

private def testDiscardTriggerDmr : CardDef :=
  fromOracle [
    "Discard Watcher DMR",
    "{1}{B}",
    "Enchantment",
    "Whenever you discard a card, you gain 3 life."
  ]

private def testGrantFlyingDmr : CardDef :=
  fromOracle [
    "Jump DMR",
    "{U}",
    "Instant",
    "Target creature gains flying until end of turn."
  ]

private def testBlueBearDmr : CardDef :=
  fromOracle [
    "Blue Bear DMR",
    "{1}{U}",
    "Creature — Bear",
    "2/2"
  ]

private def testFlyerBearDmr : CardDef :=
  fromOracle [
    "Wind Drake DMR",
    "{2}{U}",
    "Creature — Drake",
    "2/2",
    "Flying"
  ]

private def testVigilanceAttackerDmr : CardDef :=
  fromOracle [
    "Vigilant Knight DMR",
    "{2}{W}",
    "Creature — Human Knight",
    "3/3",
    "Vigilance"
  ]

private def testExileGyDmr : CardDef :=
  fromOracle [
    "Grave Purge DMR",
    "{B}",
    "Instant",
    "Exile target card from a graveyard."
  ]

private def testBlueRedSpellDmr : CardDef :=
  fromOracle [
    "Izzet Bolt DMR",
    "{1}{U}{R}",
    "Instant",
    "Izzet Bolt DMR deals 2 damage to any target."
  ]

private def testRemoveCounterDmr : CardDef :=
  fromOracle [
    "Hex Strip DMR",
    "{1}{B}",
    "Instant",
    "Remove all counters from target permanent."
  ]

private def testGainLifeDmr : CardDef :=
  fromOracle [
    "Salve DMR",
    "{W}",
    "Instant",
    "You gain 4 life."
  ]

private def testDestroyAllNonlandDmr : CardDef :=
  fromOracle [
    "Planar Cleanse DMR",
    "{3}{W}{W}",
    "Sorcery",
    "Destroy all nonland permanents."
  ]

private def testEquipDmr : CardDef :=
  fromOracle [
    "Short Sword DMR",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def testGoblinDmr : CardDef :=
  fromOracle [
    "Red Goblin DMR",
    "{R}",
    "Creature — Goblin",
    "1/1"
  ]

private def testBlackSpellDmr : CardDef :=
  fromOracle [
    "Dark Spark DMR",
    "{B}",
    "Instant",
    "You gain 1 life."
  ]

private def testColorlessSpellDmr : CardDef :=
  fromOracle [
    "Spatial Spark DMR",
    "{C}",
    "Instant",
    "You gain 1 life."
  ]

private def testGreenArtifactDmr : CardDef :=
  fromOracle [
    "Emerald Relic DMR",
    "{1}{G}",
    "Artifact"
  ]

private def testStepColorArtTokensDmr : CardDef :=
  fromOracle [
    "Color Forge DMR",
    "{1}{G}",
    "Sorcery",
    "Choose a color, then create a 1/1 green Saproling creature token for each artifact of that color."
  ]

private def testEntryColorArtTokensDmr : CardDef :=
  fromOracle [
    "Chromatic Loom DMR",
    "{2}",
    "Artifact",
    "As this artifact enters, choose a color.",
    "{T}: Create a 1/1 green Saproling creature token for each artifact of the chosen color."
  ]

/-! ### 1. Arboria (Rulings 15501, 15502, 15503, 15564) -/

#guard
  -- Ruling 15501: P1 hasn't taken a turn yet -> cannot attack P1, CAN attack P1's planeswalker!
  let g0 := addPermanent (addPermanent dmrMain arboria me me) grizzlyBears me me
  let g0 := enterPermanent g0 testWalkerDmr opp
  let bear := namedPermanent g0 "Grizzly Bears"
  let pw := namedPermanent g0 "Test Walker DMR"
  let gAtk := skipToPending g0 .declareAttackers 30
  let blockedPlayer := !(gAtk.apply me (.declareAttackers #[bear.id])).isOk
  let allowedPw := (gAtk.apply me (.declareAttackers #[bear.id] (planeswalkers := #[some pw.id]))).isOk
  blockedPlayer && allowedPw

#guard
  -- Ruling 15502: P1 casts a spell during P1's turn and P0 counters it -> P1 CAN still be attacked on P0's next turn!
  let g0 := addPermanent (addPermanent dmrMain arboria me me) grizzlyBears me me
  let gP1 := skipTo (skipTo g0 .end 20) .precombatMain 60
  let gP1 := withRedMana (addToHand gP1 shock opp) opp 1
  let gP1 := withBlueMana (addToHand gP1 counterspell me) me 2
  let sh := handCardNamed gP1 opp "Shock"
  let gStack := mustApply (mustApply (mustApply gP1 opp (.cast sh.id)) opp (.target (.player me))) opp .pay
  let stackSh := gStack.objects.find? (fun o => o.zone == .stack && o.name == "Shock") |>.get!
  let gP0Prio := mustApply gStack opp .pass
  let cs := handCardNamed gP0Prio me "Counterspell"
  let gCountered := Idle.settle (mustApply (mustApply (mustApply gP0Prio me (.cast cs.id)) me (.target (.card stackSh.id))) me .pay) 40
  let gNextP0 := skipToPending (skipTo gCountered .end 30) .declareAttackers 80
  let bear := namedPermanent gNextP0 "Grizzly Bears"
  (gNextP0.apply me (.declareAttackers #[bear.id])).isOk

#guard
  -- Ruling 15502: P1 puts a nontoken permanent onto BF (plays a Forest), then it leaves before EOT -> P1 CAN still be attacked!
  let g0 := addPermanent (addPermanent dmrMain arboria me me) grizzlyBears me me
  let gP1 := skipTo (skipTo g0 .end 20) .precombatMain 60
  let gP1 := addToHand gP1 forest opp
  let fCard := handCardNamed gP1 opp "Forest"
  let gPlayed := mustApply gP1 opp (.playLand fCard.id)
  let fPerm := namedPermanent gPlayed "Forest"
  let gDestroyed := Idle.settle ((gPlayed.destroyPermanent fPerm).receivePriority opp) 20
  let gNextP0 := skipToPending (skipTo gDestroyed .end 30) .declareAttackers 80
  let bear := namedPermanent gNextP0 "Grizzly Bears"
  !onBattlefield gNextP0 "Forest" && (gNextP0.apply me (.declareAttackers #[bear.id])).isOk

#guard
  -- Ruling 15503: During P1's turn, P0 puts a nontoken permanent onto BF under P1's control; P1 did nothing -> P1 CANNOT be attacked!
  let g0 := addPermanent (addPermanent dmrMain arboria me me) grizzlyBears me me
  let gP1 := skipTo (skipTo g0 .end 20) .precombatMain 60
  let gP1 := addToHand gP1 hillGiant me
  let hg := handCardNamed gP1 me "Hill Giant"
  -- P0 puts Hill Giant onto the battlefield under P1's control during P1's turn (actor := P0, not P1)
  let (gMoved, _) := gP1.putOntoBattlefield hg.id opp (actor := some me)
  let gNextP0 := skipToPending (skipTo gMoved .end 30) .declareAttackers 80
  let bear := namedPermanent gNextP0 "Grizzly Bears"
  onBattlefield gNextP0 "Hill Giant" &&
    !(gNextP0.apply me (.declareAttackers #[bear.id])).isOk

#guard
  -- Ruling 15564: World rule — entering a second World enchantment sends older Arboria to graveyard.
  let g0 := addPermanent dmrMain arboria me me
  let g1 := Idle.settle ((enterPermanent g0 testWorldDmr me).receivePriority me) 20
  !onBattlefield g1 "Arboria" && onBattlefield g1 "Second World DMR" &&
    ((g1.player me).graveyard.any fun id => (g1.object! id).name == "Arboria")

/-! ### 2. Damping Sphere (Rulings 15520, 15552) -/

#guard
  -- Ancient Tomb produces {C} under Damping Sphere, while Forest still produces {G}!
  let g0 := addPermanent (addPermanent (addPermanent dmrMain dampingSphere me me) ancientTomb me me) forest me me
  let tomb := namedPermanent g0 "Ancient Tomb"
  let f := namedPermanent g0 "Forest"
  let g1 := Idle.settle (mustApply g0 me (.tapForMana tomb.id .colorless)) 20
  let g2 := Idle.settle (mustApply g1 me (.tapForMana f.id (.colored .green))) 20
  (g2.player me).manaPool.get .colorless == 1 &&
    (g2.player me).manaPool.get (.colored .green) == 1

#guard
  -- Forest + Nyxbloom Ancient + Damping Sphere: Nyxbloom makes Forest produce 3{G}, then Damping Sphere replaces >=2 -> {C}!
  let g0 := addPermanent (addPermanent (addPermanent dmrMain dampingSphere me me) nyxbloomAncient me me) forest me me
  let f := namedPermanent g0 "Forest"
  let g1 := Idle.settle (mustApply g0 me (.tapForMana f.id (.colored .green))) 20
  (g1.player me).manaPool.get .colorless == 1 &&
    (g1.player me).manaPool.get (.colored .green) == 0

#guard
  -- Ruling 15552: Ancient Tomb + Nyxbloom Ancient + Damping Sphere -> CR 616.1 choice ({C}{C}{C} vs {C})!
  let g0 := addPermanent (addPermanent (addPermanent dmrMain dampingSphere me me) nyxbloomAncient me me) ancientTomb me me
  let tomb := namedPermanent g0 "Ancient Tomb"
  let gPrompt := mustApply g0 me (.tapForMana tomb.id .colorless)
  match gPrompt.pending with
  | .chooseReplacement _ choices =>
    let sphereId := choices.find? (fun (c : ReplacementId) => match c.kind with | .replaceTappedMana .. => true | _ => false)
    let nyxId := choices.find? (fun (c : ReplacementId) => match c.kind with | .multiplyTappedMana .. => true | _ => false)
    match sphereId, nyxId with
    | some sid, some nid =>
      let gSphereFirst := Idle.settle (mustApply gPrompt me (.chooseReplacement sid)) 20
      let gNyxFirst := Idle.settle (mustApply gPrompt me (.chooseReplacement nid)) 20
      (gSphereFirst.player me).manaPool.get .colorless == 3 &&
        (gNyxFirst.player me).manaPool.get .colorless == 1
    | _, _ => false
  | _ => false

#guard
  -- Forest + Contamination + Nyxbloom Ancient + Damping Sphere:
  -- Legal CR 616.1 orderings yield BOTH {C} (Contamination -> Nyxbloom -> Sphere)
  -- and {B} (Nyxbloom -> Sphere -> Contamination, or Nyxbloom -> Contamination).
  -- Both solver planning and interactive tapping preserve both {B} and {C}!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent dmrMain
    dampingSphere me me) nyxbloomAncient me me) contamination me me) forest me me
  let f := namedPermanent g0 "Forest"
  let outcomes := g0.effectiveTappedManaOutcomes me (some f) #[.colored .green]
  let solverHasB := outcomes.contains #[.colored .black]
  let solverHasC := outcomes.contains #[.colorless]
  let choicesB := g0.tapChoicesForSource f #[.colored .green] testBlackSpellDmr.manaCost
  let tapHasB := choicesB.any (fun ch => ch.baseAdded == #[.colored .black])
  let tapHasC := choicesB.any (fun ch => ch.baseAdded == #[.colorless])
  let planB := (g0.planStandaloneManaPayment me testBlackSpellDmr.manaCost).isSome
  let planC := (g0.planStandaloneManaPayment me testColorlessSpellDmr.manaCost).isSome
  let gHand := addToHand (addToHand g0 testBlackSpellDmr me) testColorlessSpellDmr me
  let bSpell := handCardNamed gHand me "Dark Spark DMR"
  let cSpell := handCardNamed gHand me "Spatial Spark DMR"
  let canCastB := (gHand.apply me (.cast bSpell.id)).isOk
  let canCastC := (gHand.apply me (.cast cSpell.id)).isOk
  let cont := namedPermanent g0 "Contamination"
  let nyx := namedPermanent g0 "Nyxbloom Ancient"
  let sphere := namedPermanent g0 "Damping Sphere"
  let gPrompt1 := mustApply g0 me (.tapForMana f.id (.colored .green))
  let liveOutcomesOk :=
    match gPrompt1.pending with
    | .chooseReplacement _ choices1 =>
      let contId? := choices1.find? (fun (c : ReplacementId) => c.object == some cont.id)
      let nyxId? := choices1.find? (fun (c : ReplacementId) => c.object == some nyx.id)
      match contId?, nyxId? with
      | some cid, some nid =>
        -- Contamination first -> Nyxbloom triples {B} -> Damping Sphere replaces with {C}
        let gC := Idle.settle (mustApply gPrompt1 me (.chooseReplacement cid)) 20
        -- Nyxbloom first -> Damping Sphere replaces 3{G} with {C} -> Contamination replaces with {B}
        let gAfterNyx := mustApply gPrompt1 me (.chooseReplacement nid)
        let gB :=
          match gAfterNyx.pending with
          | .chooseReplacement _ choices2 =>
            match choices2.find? (fun (c : ReplacementId) => c.object == some sphere.id) with
            | some sid => Idle.settle (mustApply gAfterNyx me (.chooseReplacement sid)) 20
            | none => gAfterNyx
          | _ => gAfterNyx
        (gC.player me).manaPool.get .colorless == 1 &&
          (gC.player me).manaPool.get (.colored .black) == 0 &&
          (gB.player me).manaPool.get (.colored .black) == 1 &&
          (gB.player me).manaPool.get .colorless == 0
      | _, _ => false
    | _ => false
  solverHasB && solverHasC && tapHasB && tapHasC && planB && planC &&
    canCastB && canCastC && liveOutcomesOk

#guard
  -- Ruling 15520: Damping Sphere counts spells cast BEFORE it entered!
  -- Cast Shock #1, Shock #2, then Damping Sphere (#3) -> next Shock costs {3}{R} (4 total, fails with 3)!
  let g0 := withRedMana (addToHand (addToHand (addToHand (addToHand dmrMain shock me) shock me) dampingSphere me) shock me) me 12
  let s1 := handCardNamed g0 me "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast s1.id)) me (.target (.player opp))) me .pay) 30
  let s2 := handCardNamed g1 me "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 me (.cast s2.id)) me (.target (.player opp))) me .pay) 30
  let ds := handCardNamed g2 me "Damping Sphere"
  let g3 := Idle.settle (mustApply (mustApply g2 me (.cast ds.id)) me .pay) 30
  let s3 := handCardNamed g3 me "Shock"
  let g3Cost := (g3.playManaCost s3 s3.printed).manaValue
  g3Cost == 4

/-! ### 3. Phantom Flock & Phantom Nishoba (Rulings 15551, 15562, 15563) -/

#guard
  -- Ruling 15562: Phantom Flock with 0 +1/+1 counters (kept alive by anthem) still prevents damage!
  let g0 := addPermanent (addPermanent dmrMain testAnthemDmr me me) phantomFlock me me
  let pf := namedPermanent g0 "Phantom Flock"
  let g0 := withRedMana (addToHand g0 lightningBolt me) me 1
  let lb := handCardNamed g0 me "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast lb.id)) me (.target (.permanent pf.id))) me .pay) 30
  onBattlefield g1 "Phantom Flock" &&
    (namedPermanent g1 "Phantom Flock").status.damage == 0 &&
    (namedPermanent g1 "Phantom Flock").status.counterCount .plusOnePlusOne == 0

#guard
  -- Ruling 15551: Unpreventable damage (Skullcrack) deals damage AND removes a +1/+1 counter!
  let g0 := enterPermanent dmrMain phantomNishoba me
  let g0 := withRedMana (addToHand (addToHand g0 skullcrack me) lightningBolt me) me 3
  let sc := handCardNamed g0 me "Skullcrack"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast sc.id)) me (.target (.player opp))) me .pay) 30
  let pn := namedPermanent g1 "Phantom Nishoba"
  let lb := handCardNamed g1 me "Lightning Bolt"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 me (.cast lb.id)) me (.target (.permanent pn.id))) me .pay) 30
  let pn2 := namedPermanent g2 "Phantom Nishoba"
  pn2.status.damage == 3 && pn2.status.counterCount .plusOnePlusOne == 6

#guard
  -- Ruling 15563: Blocked by two creatures -> simultaneous damage prevented & only ONE +1/+1 counter removed!
  let g0 := enterPermanent dmrMain phantomNishoba me
  let g0 := addPermanent (addPermanent g0 grizzlyBears opp opp) hillGiant opp opp
  let pn := namedPermanent g0 "Phantom Nishoba"
  let bear := namedPermanent g0 "Grizzly Bears"
  let hg := namedPermanent g0 "Hill Giant"
  let gAtk := skipToPending g0 .declareAttackers 30
  let gBlk := skipToPending (mustApply gAtk me (.declareAttackers #[pn.id])) .declareBlockers 20
  let gPost := Idle.settle (skipTo (mustApply gBlk opp (.declareBlockers #[(bear.id, pn.id), (hg.id, pn.id)])) .postcombatMain 60) 20
  let pn2 := namedPermanent gPost "Phantom Nishoba"
  pn2.status.damage == 0 && pn2.status.counterCount .plusOnePlusOne == 6

/-! ### 4. Cryptic Gateway (Rulings 15609, 15632) -/

#guard
  -- Tap summoning-sick Elf Wizard + Human Warrior -> ONLY Elf Warrior is a legal candidate (not plain Elf or plain Human)!
  let g0 := addPermanent dmrMain crypticGateway me me
  let g0 := insertObject (insertObject g0 testElfWizardDmr me .battlefield (some me) { summoningSick := true })
    testHumanWarriorDmr me .battlefield (some me) { summoningSick := true }
  let g0 := addToHand (addToHand (addToHand g0 testElfWarriorDmr me) testPlainElfDmr me) testPlainHumanDmr me
  let gw := namedPermanent g0 "Cryptic Gateway"
  let ew := namedPermanent g0 "Sage Elf DMR"
  let hw := namedPermanent g0 "Foot Soldier DMR"
  let gAct := mustApply g0 me (.activate gw.id 0)
  let gPaid := if gAct.pending == .none then gAct else mustApply gAct me (.choosePermanents #[ew.id, hw.id])
  let gPrompt := stepToChoiceDmr gPaid 30
  match gPrompt.pending with
  | .resolutionChoice _ (.chooseObjects spec) =>
    let names := spec.candidates.map (fun id => (gPrompt.object! id).name)
    names == #["Glade Guard DMR"]
  | _ => false

/-! ### 5. Dodecapod (Rulings 15543, 15567) -/

#guard
  -- Opponent-controlled discard puts Dodecapod onto BF with 2 +1/+1 counters AND triggers discard watcher!
  let g0 := addPermanent (addToHand (withBlackMana (addToHand dmrMain testOppDiscardDmr opp) opp 2) dodecapod me) testDiscardTriggerDmr me me
  let gP1 := skipTo (skipTo g0 .end 20) .precombatMain 60
  let gP1 := withBlackMana gP1 opp 2
  let mr := handCardNamed gP1 opp "Coerce Discard DMR"
  let gDone := Idle.settle (mustApply (mustApply (mustApply gP1 opp (.cast mr.id)) opp (.target (.player me))) opp .pay) 40
  onBattlefield gDone "Dodecapod" &&
    (namedPermanent gDone "Dodecapod").status.counterCount .plusOnePlusOne == 2 &&
    (gDone.player me).life == 23

#guard
  -- Self-discard puts Dodecapod into graveyard normally (does NOT replace)!
  let g0 := withBlackMana (addToHand (addToHand dmrMain testSelfDiscardDmr me) dodecapod me) me 1
  let sd := handCardNamed g0 me "Self Discard DMR"
  let gDone := Idle.settle (mustApply (mustApply g0 me (.cast sd.id)) me .pay) 30
  !onBattlefield gDone "Dodecapod" &&
    ((gDone.player me).graveyard.any fun id => (gDone.object! id).name == "Dodecapod")

/-! ### 6. Floodgate (Ruling 15527) -/

#guard
  -- Floodgate gains flying -> state trigger queues once, sacrifices Floodgate, LTB deals floor(3/2)=1 to nonblue non-flyers!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent dmrMain floodgate me me) island me me) island me me) island me me
  let g0 := addPermanent (addPermanent (addPermanent g0 llanowarElves opp opp) testBlueBearDmr opp opp) testFlyerBearDmr opp opp
  let g0 := withBlueMana (addToHand g0 testGrantFlyingDmr me) me 1
  let fg := namedPermanent g0 "Floodgate"
  let jmp := handCardNamed g0 me "Jump DMR"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast jmp.id)) me (.target (.permanent fg.id))) me .pay) 40
  !onBattlefield g1 "Floodgate" &&
    !onBattlefield g1 "Llanowar Elves" &&
    onBattlefield g1 "Blue Bear DMR" &&
    (namedPermanent g1 "Blue Bear DMR").status.damage == 0 &&
    onBattlefield g1 "Wind Drake DMR" &&
    (namedPermanent g1 "Wind Drake DMR").status.damage == 0

/-! ### 7. Gauntlet of Power (Rulings 15510, 15533) -/

#guard
  -- Ruling 15533: Gauntlet of Power with NO chosen color gives no +1/+1 and never triggers on basic land tap!
  let g0 := addPermanent (addPermanent (addPermanent dmrMain gauntletOfPower me me) forest me me) grizzlyBears me me
  let f := namedPermanent g0 "Forest"
  let g1 := Idle.settle (mustApply g0 me (.tapForMana f.id (.colored .green))) 20
  g1.power (namedPermanent g1 "Grizzly Bears") == 2 &&
    (g1.player me).manaPool.get (.colored .green) == 1

#guard
  -- Ruling 15510: Gauntlet of Power leaving makes 2 marked damage on Grizzly Bears (3/3 -> 2/2) lethal!
  let g0 := addPermanent dmrMain grizzlyBears me me
  let g0 := withGreenMana (addToHand (addToHand g0 gauntletOfPower me) shock me) me 5
  let g0 := withRedMana g0 me 1
  let gp := handCardNamed g0 me "Gauntlet of Power"
  let gChoice := stepToChoiceDmr (mustApply (mustApply g0 me (.cast gp.id)) me .pay) 30
  let gEntered := withRedMana (Idle.settle (mustApply gChoice me (.chooseMode 4)) 30) me 1
  let bear := namedPermanent gEntered "Grizzly Bears"
  let sh := handCardNamed gEntered me "Shock"
  let gDmg := Idle.settle (mustApply (mustApply (mustApply gEntered me (.cast sh.id)) me (.target (.permanent bear.id))) me .pay) 30
  let aliveWithGauntlet := onBattlefield gDmg "Grizzly Bears"
  let gGone := Idle.settle ((gDmg.destroyPermanent (namedPermanent gDmg "Gauntlet of Power")).receivePriority me) 20
  aliveWithGauntlet && !onBattlefield gGone "Grizzly Bears"

/-! ### 8. Maze of Ith (Rulings 15578, 15579, 15599, 15622) -/

#guard
  -- Ruling 15579: Maze of Ith has no mana ability.
  mazeOfIth.activatedAbilities.all (!·.isManaAbility)

#guard
  -- Rulings 15578 & 15599: Targets an untapped vigilance attacker, prevents combat damage to & by it, keeps it attacking!
  let g0 := addPermanent (addPermanent (addPermanent dmrMain mazeOfIth me me) testVigilanceAttackerDmr me me) hillGiant opp opp
  let vk := namedPermanent g0 "Vigilant Knight DMR"
  let hg := namedPermanent g0 "Hill Giant"
  let maze := namedPermanent g0 "Maze of Ith"
  let gAtk := skipToPending g0 .declareAttackers 30
  let gBlk := skipToPending (mustApply gAtk me (.declareAttackers #[vk.id])) .declareBlockers 20
  let gAfterBlk := mustApply gBlk opp (.declareBlockers #[(hg.id, vk.id)])
  let gMaze := Idle.settle (mustApply (mustApply gAfterBlk me (.activate maze.id 0)) me (.target (.permanent vk.id))) 30
  let stillAttacking := (namedPermanent gMaze "Vigilant Knight DMR").status.attacking
  let gPost := Idle.settle (skipTo gMaze .postcombatMain 40) 20
  stillAttacking &&
    onBattlefield gPost "Vigilant Knight DMR" &&
    (namedPermanent gPost "Vigilant Knight DMR").status.damage == 0 &&
    onBattlefield gPost "Hill Giant" &&
    (namedPermanent gPost "Hill Giant").status.damage == 0

#guard
  -- Ruling 15622: Activate Maze of Ith during combat damage step after damage is dealt -> untaps attacker, damage unaffected!
  let g0 := addPermanent (addPermanent dmrMain mazeOfIth me me) grizzlyBears me me
  let bear := namedPermanent g0 "Grizzly Bears"
  let maze := namedPermanent g0 "Maze of Ith"
  let gAtk := skipToPending g0 .declareAttackers 30
  let gBlk := skipToPending (mustApply gAtk me (.declareAttackers #[bear.id])) .declareBlockers 20
  let gDmgStep := skipTo (mustApply gBlk opp (.declareBlockers #[])) .combatDamage 30
  let gUntap := Idle.settle (mustApply (mustApply gDmgStep me (.activate maze.id 0)) me (.target (.permanent bear.id))) 30
  (gUntap.player opp).life == 18 && !(namedPermanent gUntap "Grizzly Bears").status.tapped

/-! ### 9. Battlefield Scrounger (Ruling 15515) -/

#guard
  -- Fails at 6 GY cards; succeeds at 7 GY cards, drops to 4 GY cards on cost payment and STILL resolves (+3/+3); once per turn!
  let g6 := addPermanent dmrMain battlefieldScrounger me me
  let g6 := [0, 1, 2, 3, 4, 5].foldl (fun g _ => addToGraveyard g forest me) g6
  let bs6 := namedPermanent g6 "Battlefield Scrounger"
  let blockedAt6 := !(g6.apply me (.activate bs6.id 0)).isOk
  let g7 := addToGraveyard g6 forest me
  let bs7 := namedPermanent g7 "Battlefield Scrounger"
  let gyIds := (g7.player me).graveyard.extract 0 3
  let gAct := mustApply g7 me (.activate bs7.id 0)
  let gRes := Idle.settle (mustApply gAct me (.choosePermanents gyIds)) 30
  let blockedTwice := !(gRes.apply me (.activate bs7.id 0)).isOk
  blockedAt6 && blockedTwice &&
    (gRes.player me).graveyard.size == 4 &&
    gRes.power (namedPermanent gRes "Battlefield Scrounger") == 6 &&
    gRes.toughness (namedPermanent gRes "Battlefield Scrounger") == 6

/-! ### 10. Wild Dogs (Ruling 15620) -/

#guard
  -- Tied life (20 vs 20) -> does NOT trigger at upkeep; strict leader (25 vs 20) -> transfers control to opp!
  let gTied := addPermanent dmrMain wildDogs me me
  let gUpkTied := skipTo (skipTo gTied .end 20) .upkeep 80
  let gUpkTied := if gUpkTied.activePlayer == me then gUpkTied else skipTo (skipTo gUpkTied .end 20) .upkeep 80
  let noTriggerWhenTied := gUpkTied.stack.isEmpty && !gUpkTied.hasWaitingTriggers
  -- Give opp 25 life (strict leader) and advance to P0's upkeep -> opp gains control of Wild Dogs!
  let gLead := gTied.gainLife opp 5
  let gUpkLead := skipTo (skipTo gLead .end 20) .upkeep 80
  let gUpkLead := if gUpkLead.activePlayer == me then gUpkLead else skipTo (skipTo gUpkLead .end 20) .upkeep 80
  let gRes := Idle.settle gUpkLead 30
  noTriggerWhenTied && gRes.controllerOf (namedPermanent gRes "Wild Dogs") == some opp

/-! ### 11. Sulfuric Vortex -/

#guard
  -- Upkeep deals 2 damage to active player; life gain is replaced with 0 (even with Alhammarret's Archive)!
  let g0 := addPermanent (addPermanent dmrMain sulfuricVortex me me) alhammarretsArchive me me
  let g0 := withWhiteMana (addToHand g0 testGainLifeDmr me) me 1
  let sv := handCardNamed g0 me "Salve DMR"
  let gCast := mustApply (mustApply g0 me (.cast sv.id)) me .pay
  let gChoice := stepToChoiceDmr gCast 30
  let gAfterGain :=
    match gChoice.pending with
    | .chooseReplacement _ choices =>
      match choices[0]? with
      | some rid => Idle.settle (mustApply gChoice me (.chooseReplacement rid)) 30
      | none => Idle.settle gChoice 30
    | _ => Idle.settle gChoice 30
  let lifeUnchanged := (gAfterGain.player me).life == 20
  let gNextUpk := Idle.settle (skipTo (skipTo gAfterGain .end 20) .precombatMain 60) 30
  lifeUnchanged && (gNextUpk.player opp).life == 18

/-! ### 12. Fa'adiyah Seer (Ruling 15555) -/

#guard
  -- Land drawn stays in hand; nonland drawn is discarded; replaced draw skips reveal & discard!
  let gLand := addToLibraryTop (addPermanent dmrMain faadiyahSeer me me) forest me
  let seerL := namedPermanent gLand "Fa'adiyah Seer"
  let gLandDone := Idle.settle (mustApply gLand me (.activate seerL.id 0)) 30
  let landKept := (gLandDone.handObjects me).any (·.name == "Forest")
  let gSpell := addToLibraryTop (addPermanent dmrMain faadiyahSeer me me) shock me
  let seerS := namedPermanent gSpell "Fa'adiyah Seer"
  let gSpellDone := Idle.settle (mustApply gSpell me (.activate seerS.id 0)) 30
  let nonlandDiscarded := (gSpellDone.player me).graveyard.any (fun id => (gSpellDone.object! id).name == "Shock") &&
    (gSpellDone.handObjects me).isEmpty
  let gRepl := addToLibraryTop (addToLibraryTop (addToLibraryTop (addPermanent (addPermanent dmrMain faadiyahSeer me me) underrealmLich me me) shock me) shock me) shock me
  let seerR := namedPermanent gRepl "Fa'adiyah Seer"
  let gReplPrompt := stepToChoiceDmr (mustApply gRepl me (.activate seerR.id 0)) 30
  let gReplDone :=
    match gReplPrompt.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      match spec.candidates[0]? with
      | some cid => Idle.settle (mustApply gReplPrompt me (.choosePermanents #[cid])) 30
      | none => Idle.settle gReplPrompt 30
    | _ => Idle.settle gReplPrompt 30
  -- Underrealm Lich replaces the draw with looking at top 3 and putting 1 into hand (2 into GY);
  -- Fa'adiyah Seer must NOT discard that nonland Shock from hand!
  let replSkipped := (gReplDone.handObjects me).any (·.name == "Shock") &&
    (gReplDone.player me).graveyard.size == 2
  landKept && nonlandDiscarded && replSkipped

/-! ### 13. Gamekeeper (Ruling 15532) -/

#guard
  -- Ruling 15532: If Gamekeeper is exiled from GY before its dies trigger resolves,
  -- no chooseBool exile prompt is offered and no cards are revealed!
  let g0 := addToLibraryTop (addToLibraryTop (addPermanent dmrMain gamekeeper me me) hillGiant me) shock me
  let g0 := withBlackMana (addToHand g0 testExileGyDmr me) me 1
  let gk := namedPermanent g0 "Gamekeeper"
  let gDead := (g0.destroyPermanent gk).receivePriority me
  let gkGy := graveyardCard gDead me "Gamekeeper"
  let purge := handCardNamed gDead me "Grave Purge DMR"
  let gPurgeCast := mustApply (mustApply (mustApply gDead me (.cast purge.id)) me (.target (.card gkGy.id))) me .pay
  let (gExiled, sawBoolPrompt) := settleTrackingBoolPrompt gPurgeCast 40
  -- Positive check: when Gamekeeper remains in the graveyard, the chooseBool prompt IS offered
  -- and accepting it exiles Gamekeeper and puts Hill Giant onto the battlefield.
  let gKeepPrompt := stepToChoiceDmr gDead 20
  let keptPrompted :=
    match gKeepPrompt.pending with
    | .resolutionChoice _ (.chooseBool ..) => true
    | _ => false
  let gKeptDone := Idle.settle (mustApply gKeepPrompt me .accept) 40
  !sawBoolPrompt &&
    gExiled.stack.isEmpty &&
    !onBattlefield gExiled "Hill Giant" &&
    (gExiled.player me).graveyard.all (fun id => (gExiled.object! id).name != "Shock") &&
    keptPrompted &&
    onBattlefield gKeptDone "Hill Giant" &&
    (gKeptDone.objects.any fun o => o.name == "Gamekeeper" && o.zone == .exile)

#guard
  -- Color-based token count preserves noun/qualifiers AND distinguishes step-chosen
  -- color ("of that color") from entry-chosen color ("of the chosen color"):
  -- board has a green artifact (Emerald Relic DMR) and a green nonartifact creature (Grizzly Bears).
  -- 1) Step-chosen color ("for each artifact of that color") creates 1 Saproling (artifact only).
  let gBase := addPermanent (addPermanent dmrMain testGreenArtifactDmr me me) grizzlyBears me me
  let gStep := withGreenMana (addToHand gBase testStepColorArtTokensDmr me) me 2
  let forge := handCardNamed gStep me "Color Forge DMR"
  let gStepCast := mustApply (mustApply gStep me (.cast forge.id)) me .pay
  let gStepChoice := stepToChoiceDmr gStepCast 20
  let gStepDone := Idle.settle (mustApply gStepChoice me (.chooseMode 4)) 30
  let stepSaps := (gStepDone.permanentsOf me).filter (·.name == "Saproling")
  -- 2) Entry-chosen color ("As this artifact enters, choose a color." +
  --    "{T}: Create a 1/1 green Saproling creature token for each artifact of the chosen color.")
  --    preserves .chosenOnSource (does not invent step 0) and creates 1 Saproling (artifact only).
  let gEntry0 := withGreenMana (addToHand gBase testEntryColorArtTokensDmr me) me 2
  let loomCard := handCardNamed gEntry0 me "Chromatic Loom DMR"
  let gEntryCast := mustApply (mustApply gEntry0 me (.cast loomCard.id)) me .pay
  let gEntryChoice := stepToChoiceDmr gEntryCast 20
  let gEntryOnBf := Idle.settle (mustApply gEntryChoice me (.chooseMode 4)) 30
  let loom := namedPermanent gEntryOnBf "Chromatic Loom DMR"
  let gEntryDone := Idle.settle (mustApply gEntryOnBf me (.activate loom.id 0)) 30
  let entrySaps := (gEntryDone.permanentsOf me).filter (·.name == "Saproling")
  stepSaps.size == 1 && entrySaps.size == 1

/-! ### 14. Nightscape Familiar & Helm of Awakening (Rulings 15492, 15512, 15601, 15610) -/

#guard
  -- Blue+red spell ({1}{U}{R}) costs {U}{R} (reduced by {1}, NOT {2}; colored pips unaffected; cumulative with Helm, min 0 generic)!
  let g1 := addToHand (addPermanent dmrMain nightscapeFamiliar me me) testBlueRedSpellDmr me
  let sp1 := handCardNamed g1 me "Izzet Bolt DMR"
  let cost1 := g1.playManaCost sp1 sp1.printed
  let g2 := addPermanent g1 helmOfAwakening me me
  let sp2 := handCardNamed g2 me "Izzet Bolt DMR"
  let cost2 := g2.playManaCost sp2 sp2.printed
  cost1.manaValue == 2 && cost2.manaValue == 2

/-! ### 15. Recoil (owner discards, not controller) -/

#guard
  -- Opponent controls P0's Grizzly Bears -> Recoil returns it to P0's hand and P0 discards (not opp)!
  let g0 := insertObject dmrMain grizzlyBears me .battlefield (some opp)
  let g0 := withBlueMana (withBlackMana (addToHand (addToHand g0 recoil me) forest opp) me 2) me 1
  let g0 := addToHand g0 mountain me
  let bear := namedPermanent g0 "Grizzly Bears"
  let recoilCard := handCardNamed g0 me "Recoil"
  let gCast := mustApply (mustApply (mustApply g0 me (.cast recoilCard.id)) me (.target (.permanent bear.id))) me .pay
  let gChoice := stepToChoiceDmr gCast 30
  let mtn := handCardNamed gChoice me "Mountain"
  let gDone := Idle.settle (mustApply gChoice me (.choosePermanents #[mtn.id])) 30
  (gDone.handObjects opp).size == 1 &&
    ((gDone.player me).graveyard.any fun id => (gDone.object! id).name == "Mountain") &&
    ((gDone.handObjects me).any (·.name == "Grizzly Bears"))

/-! ### 16. Wormfang Drake (Rulings 15540, 15568), Worldgorger Dragon (15539) & Faceless Butcher (15531) -/

#guard
  -- Ruling 15568: Wormfang Drake with no other creature sacrifices itself.
  let g0 := withBlueMana (addToHand dmrMain wormfangDrake me) me 3
  let wd := handCardNamed g0 me "Wormfang Drake"
  let g1 := Idle.settle (mustApply (mustApply g0 me (.cast wd.id)) me .pay) 40
  !onBattlefield g1 "Wormfang Drake" &&
    ((g1.player me).graveyard.any fun id => (g1.object! id).name == "Wormfang Drake")

#guard
  -- Ruling 15540: Wormfang Drake leaves before ETB resolves -> LTB resolves first, then ETB exiles Grizzly Bears indefinitely!
  let g0 := addPermanent dmrMain grizzlyBears me me
  let g0 := enterPermanent g0 wormfangDrake me
  let wd := namedPermanent g0 "Wormfang Drake"
  -- Destroy Wormfang Drake while its ETB trigger is still on the stack!
  let gDead := (g0.destroyPermanent wd).receivePriority me
  let gPrompt := stepToChoiceDmr gDead 30
  let gChoice :=
    match gPrompt.pending with
    | .resolutionChoice _ (.chooseBool ..) => stepToChoiceDmr (mustApply gPrompt me .accept) 20
    | _ => gPrompt
  let bear := namedPermanent gChoice "Grizzly Bears"
  let gDone := Idle.settle (mustApply gChoice me (.choosePermanents #[bear.id])) 40
  !onBattlefield gDone "Wormfang Drake" &&
    !onBattlefield gDone "Grizzly Bears" &&
    (gDone.objects.any fun o => o.name == "Grizzly Bears" && o.zone == .exile)

#guard
  -- Ruling 15539: Worldgorger Dragon leaves before ETB resolves -> all other permanents exiled indefinitely!
  let g0 := addPermanent (addPermanent dmrMain grizzlyBears me me) forest me me
  let g0 := enterPermanent g0 worldgorgerDragon me
  let wgd := namedPermanent g0 "Worldgorger Dragon"
  let gDone := Idle.settle ((g0.destroyPermanent wgd).receivePriority me) 40
  !onBattlefield gDone "Worldgorger Dragon" &&
    !onBattlefield gDone "Grizzly Bears" &&
    !onBattlefield gDone "Forest" &&
    (gDone.objects.any fun o => o.name == "Grizzly Bears" && o.zone == .exile)

#guard
  -- Ruling 15531: Faceless Butcher exiling a token does not return it when Butcher leaves.
  let g0 := addPermanent dmrMain bearToken opp opp
  let g0 := (enterPermanent g0 facelessButcher me).receivePriority me
  let tok := namedPermanent g0 "Bear"
  let g1 := Idle.settle (mustApply g0 me (.target (.permanent tok.id))) 30
  let fb := namedPermanent g1 "Faceless Butcher"
  let g2 := Idle.settle ((g1.destroyPermanent fb).receivePriority me) 30
  !onBattlefield g2 "Bear"

/-! ### 17. Arcades Sabboth (Ruling 15504) & Storm Entity (Ruling 15605) -/

#guard
  -- Ruling 15504: Untapped & not attacking -> 7/9; tapped -> 7/7; attacking (even with vigilance/untapped) -> 7/7!
  let g0 := addPermanent dmrMain arcadesSabboth me me
  let arc := namedPermanent g0 "Arcades Sabboth"
  let toughIdle := g0.toughness arc
  let gTapped := insertObject dmrMain arcadesSabboth me .battlefield (some me) { tapped := true }
  let toughTapped := gTapped.toughness (namedPermanent gTapped "Arcades Sabboth")
  let gVig := g0.createEffect (.keywordsUntilEot arc.id #[Keyword.vigilance])
  let gAtk := skipToPending gVig .declareAttackers 30
  let gDecl := mustApply gAtk me (.declareAttackers #[arc.id])
  let toughAttacking := gDecl.toughness (namedPermanent gDecl "Arcades Sabboth")
  toughIdle == 9 && toughTapped == 7 && toughAttacking == 7

#guard
  -- Ruling 15605: Storm Entity counts spells cast while it is on the stack AND excludes itself!
  let g0 := withRedMana (addToHand (addToHand dmrMain shock me) stormEntity me) me 4
  let g0 := withRedMana (addToHand g0 shock opp) opp 1
  let sh0 := handCardNamed g0 me "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast sh0.id)) me (.target (.player opp))) me .pay) 30
  let se := handCardNamed g1 me "Storm Entity"
  let gStack := mustApply (mustApply g1 me (.cast se.id)) me .pay
  let gOppPrio := mustApply gStack me .pass
  let shOpp := handCardNamed gOppPrio opp "Shock"
  let gDone := Idle.settle (mustApply (mustApply (mustApply gOppPrio opp (.cast shOpp.id)) opp (.target (.player me))) opp .pay) 40
  (namedPermanent gDone "Storm Entity").status.counterCount .plusOnePlusOne == 2 &&
    gDone.power (namedPermanent gDone "Storm Entity") == 3

/-! ### 18. Spiritmonger (Ruling 15593), Illusion // Reality, Stand // Deliver, Congregate & Flesh Reaver -/

#guard
  -- Ruling 15593: Spiritmonger {G} becomes ONLY the chosen color (White -> white only, no longer black/green)!
  let g0 := withGreenMana (addPermanent dmrMain spiritmonger me me) me 1
  let sm := namedPermanent g0 "Spiritmonger"
  let gAct := mustApply (mustApply g0 me (.activate sm.id 1)) me .pay
  let gChoice := stepToChoiceDmr gAct 20
  let gWhite := Idle.settle (mustApply gChoice me (.chooseMode 0)) 20
  let cols := gWhite.colors (namedPermanent gWhite "Spiritmonger")
  cols.white && !cols.black && !cols.green

#guard
  -- Illusion changes target permanent's color until end of turn.
  let g0 := withBlueMana (addToHand (addPermanent dmrMain grizzlyBears me me) illusionReality me) me 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let ill := handCardNamed g0 me "Illusion"
  let gCast := mustApply (mustApply (mustApply g0 me (.cast ill.id)) me (.target (.permanent bear.id))) me .pay
  let gChoice := stepToChoiceDmr gCast 20
  let gRed := Idle.settle (mustApply gChoice me (.chooseMode 3)) 20
  let cols := gRed.colors (namedPermanent gRed "Grizzly Bears")
  cols.red && !cols.green

#guard
  -- Stand prevents the next 2 damage dealt to target creature this turn.
  let g0 := withWhiteMana (withRedMana (addToHand (addToHand (addPermanent dmrMain grizzlyBears me me) standDeliver me) lightningBolt me) me 1) me 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let st := handCardNamed g0 me "Stand"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast st.id)) me (.target (.permanent bear.id))) me .pay) 30
  let lb := handCardNamed g1 me "Lightning Bolt"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 me (.cast lb.id)) me (.target (.permanent bear.id))) me .pay) 30
  onBattlefield g2 "Grizzly Bears" && (namedPermanent g2 "Grizzly Bears").status.damage == 1

#guard
  -- Ruling 15518: Congregate counts creatures on the battlefield at resolution (3 creatures -> +6 life).
  let g0 := addPermanent (addPermanent (addPermanent dmrMain grizzlyBears me me) hillGiant me me) llanowarElves opp opp
  let g0 := withWhiteMana (addToHand g0 congregate me) me 4
  let cg := handCardNamed g0 me "Congregate"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast cg.id)) me (.target (.player me))) me .pay) 30
  (g1.player me).life == 26

#guard
  -- Ruling 15526: Flesh Reaver triggers on noncombat damage too (combat damage to opp -> deals 4 to controller).
  let g0 := addPermanent dmrMain fleshReaver me me
  let fr := namedPermanent g0 "Flesh Reaver"
  let gAtk := skipToPending g0 .declareAttackers 30
  let gBlk := skipToPending (mustApply gAtk me (.declareAttackers #[fr.id])) .declareBlockers 20
  let gPost := Idle.settle (skipTo (mustApply gBlk opp (.declareBlockers #[])) .postcombatMain 40) 30
  (gPost.player opp).life == 16 && (gPost.player me).life == 16

/-! ### 19. Gemstone Mine (Ruling 15556), Lotus Blossom, Icatian Javelineers, Ichor Slick (15566), Coal Stoker (15516), Dralnu's Crusade (15615) -/

#guard
  -- Ruling 15556: Removing all mining counters via another spell does NOT sacrifice Gemstone Mine!
  let g0 := enterPermanent dmrMain gemstoneMine me
  let gm := namedPermanent g0 "Gemstone Mine"
  let g0 := withBlackMana (addToHand g0 testRemoveCounterDmr me) me 2
  let strip := handCardNamed g0 me "Hex Strip DMR"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast strip.id)) me (.target (.permanent gm.id))) me .pay) 30
  onBattlefield g1 "Gemstone Mine" &&
    (namedPermanent g1 "Gemstone Mine").status.counterCount .mining == 0

#guard
  -- Icatian Javelineers enters with 1 javelin counter and removes it to deal 1 damage.
  let g0 := enterPermanent dmrMain icatianJavelineers me
  let jav := namedPermanent g0 "Icatian Javelineers"
  let gT := mustApply (mustApply g0 me (.activate jav.id 0)) me (.target (.player opp))
  let g1 := Idle.settle (match gT.pending with | .activateManaAbilities _ => mustApply gT me .pay | _ => gT) 30
  (g1.player opp).life == 19 &&
    (namedPermanent g1 "Icatian Javelineers").status.counterCount .javelin == 0

#guard
  -- Ruling 15516: Coal Stoker's ETB mana trigger is NOT a mana ability (uses the stack); triggers when cast from hand.
  let g0 := withRedMana (addToHand dmrMain coalStoker me) me 4
  let cs := handCardNamed g0 me "Coal Stoker"
  let g1 := Idle.settle (mustApply (mustApply g0 me (.cast cs.id)) me .pay) 30
  onBattlefield g1 "Coal Stoker" && (g1.player me).manaPool.get (.colored .red) == 3

#guard
  -- Ruling 15615: Dralnu's Crusade makes Goblins black ONLY (not red), Zombie in addition, and +1/+1!
  let g0 := addPermanent (addPermanent dmrMain dralnusCrusade me me) testGoblinDmr me me
  let gob := namedPermanent g0 "Red Goblin DMR"
  let cols := g0.colors gob
  cols.black && !cols.red && g0.hasSubtype gob .goblin && g0.hasSubtype gob .zombie &&
    g0.power gob == 2 && g0.toughness gob == 2

/-! ### 20. Seton's Desire (Ruling 15541), Tiana (15548, 15549, 15613), Veiled Serpent (15571, 15573, 15618), Vexing Sphinx (15588), Crawlspace (15643), Wall of Junk (15572) -/

#guard
  -- Ruling 15541: Seton's Desire with threshold forces untapped blockers to block, skips tapped blockers!
  let g0 := addPermanent (addPermanent dmrMain grizzlyBears me me) hillGiant opp opp
  let g0 := insertObject g0 grayOgre opp .battlefield (some opp) { tapped := true }
  let g0 := [0, 1, 2, 3, 4, 5, 6].foldl (fun g _ => addToGraveyard g forest me) g0
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := addAttachedAura g0 setonsDesire bear me me
  let hg := namedPermanent g0 "Hill Giant"
  let gAtk := skipToPending g0 .declareAttackers 30
  let gBlk := skipToPending (mustApply gAtk me (.declareAttackers #[bear.id])) .declareBlockers 20
  let skipRejected := !(gBlk.apply opp (.declareBlockers #[])).isOk
  let blockWithUntappedOk := (gBlk.apply opp (.declareBlockers #[(hg.id, bear.id)])).isOk
  skipRejected && blockWithUntappedOk

#guard
  -- Rulings 15548 & 15613: Tiana & Equipment destroyed together -> Equipment returns to hand at next end step even though Tiana left!
  let g0 := addPermanent (addPermanent dmrMain tianaShipsCaretaker me me) testEquipDmr me me
  let g0 := withWhiteMana (addToHand g0 testDestroyAllNonlandDmr me) me 5
  let wr := handCardNamed g0 me "Planar Cleanse DMR"
  let g1 := stepToChoiceDmr (mustApply (mustApply g0 me (.cast wr.id)) me .pay) 40
  let g1 :=
    match g1.pending with
    | .resolutionChoice _ (.chooseBool ..) => Idle.settle (mustApply g1 me .accept) 30
    | _ => Idle.settle g1 30
  let gEnd := stepToChoiceDmr (skipTo g1 .end 40) 40
  let gEnd :=
    match gEnd.pending with
    | .resolutionChoice _ (.chooseBool ..) => Idle.settle (mustApply gEnd me .accept) 30
    | _ => Idle.settle gEnd 30
  !onBattlefield gEnd "Tiana, Ship's Caretaker" &&
    (gEnd.handObjects me).any (·.name == "Short Sword DMR")

#guard
  -- Rulings 15571, 15573, 15618: Opponent casts spell -> Veiled Serpent becomes 4/4 Serpent creature (no longer an enchantment)!
  let g0 := addPermanent dmrMain veiledSerpent me me
  let gOpp := skipTo (skipTo g0 .end 20) .precombatMain 60
  let gOpp := withRedMana (addToHand gOpp shock opp) opp 1
  let sh := handCardNamed gOpp opp "Shock"
  let gDone := Idle.settle (mustApply (mustApply (mustApply gOpp opp (.cast sh.id)) opp (.target (.player me))) opp .pay) 40
  let vs := namedPermanent gDone "Veiled Serpent"
  gDone.isCreature vs && !gDone.hasType vs .enchantment && gDone.power vs == 4 && gDone.toughness vs == 4

#guard
  -- Ruling 15643: Crawlspace caps player attackers at 2, while opponents can still attack planeswalkers freely!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent dmrMain crawlspace opp opp) grizzlyBears me me) hillGiant me me) grayOgre me me
  let g0 := enterPermanent g0 testWalkerDmr opp
  let b := namedPermanent g0 "Grizzly Bears"
  let h := namedPermanent g0 "Hill Giant"
  let o := namedPermanent g0 "Gray Ogre"
  let pw := namedPermanent g0 "Test Walker DMR"
  let gAtk := skipToPending g0 .declareAttackers 30
  let threeAtPlayerBlocked := !(gAtk.apply me (.declareAttackers #[b.id, h.id, o.id])).isOk
  let threeAtPwAllowed := (gAtk.apply me (.declareAttackers #[b.id, h.id, o.id] (planeswalkers := #[some pw.id, some pw.id, some pw.id]))).isOk
  threeAtPlayerBlocked && threeAtPwAllowed

#guard
  -- Ruling 15572: Wall of Junk returns to hand at end of combat when it blocks and survives.
  let g0 := addPermanent (addPermanent dmrMain grizzlyBears me me) wallOfJunk opp opp
  let bear := namedPermanent g0 "Grizzly Bears"
  let wj := namedPermanent g0 "Wall of Junk"
  let gAtk := skipToPending g0 .declareAttackers 30
  let gBlk := skipToPending (mustApply gAtk me (.declareAttackers #[bear.id])) .declareBlockers 20
  let gPost := Idle.settle (skipTo (mustApply gBlk opp (.declareBlockers #[(wj.id, bear.id)])) .postcombatMain 60) 20
  !onBattlefield gPost "Wall of Junk" && (gPost.handObjects opp).any (·.name == "Wall of Junk")

end Mtg.Engine.DmrRulingTests.Part2
