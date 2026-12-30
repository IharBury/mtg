import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Catalog.ShadowsOfThePast
import Mtg.Engine.Catalog.ShadowsOverInnistradRemastered
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Shadows over Innistrad Remastered (SIR) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Shadows over Innistrad Remastered* (SIR)
is recorded in `uniqueOracleRulings` (444 unique comments across 196 ruled cards /
792 card-ruling pairs: 138 new SIR rulings `15160–15297` plus 306 shared with
earlier sets). Full SIR catalog-to-ruling card-name coverage and `modellingError?`
checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official SIR rulings across:
- **Accursed Witch // Infectious Curse** (`15168`, `15200`, `15229`): opponent spell
  cost reduction, dies-return transformed attached to opponent, enchanted-player
  cost reduction & upkeep drain, and on-battlefield transform SBA without triggering
  creature-leaves-the-battlefield abilities.
- **Avacyn's Judgment** (`15188`, `15271`): normal 2-damage division vs Madness
  `{X}{R}` X-damage division (including `X = 0`) and partial illegal-target
  resolution preserving the original damage division.
- **Brain in a Jar** (`15189`, `15267`): counter-before-cast timing, last-known
  charge counters when Brain in a Jar leaves the battlefield before resolution,
  and face-aware Adventure spell casting (*Bofur, Reliable Guardian // Concerted Care*).
- **Briarbridge Patrol** (`15178`): turn-wide Clue-sacrifice count even when
  sacrificed to a non-Clue outlet and before Briarbridge Patrol entered.
- **Burn from Within** (`15190`, `15253`): positive damage removes indestructible
  and exiles on death for any reason; `X = 0` or prevented damage applies neither
  effect; damage redirection (*Carom*) binds both effects only to creatures actually
  dealt positive damage.
- **Declaration in Stone** (`15164`, `15180`, `15207`, `15231`): single-target exile
  exiling hexproof same-name creatures, skipping face-down and noncreature same-name
  permanents, investigating only once per distinct nontoken permanent exiled
  (including melded *Brisela, Voice of Nightmares*), and fizzling on illegal target.
- **Invasive Surgery** (`15230`): Delirium checked after countering (counting your own
  countered sorcery) before searching graveyard, hand, and library.
- **Pick the Brain** (`15211`): nonland exile + Delirium multi-zone search, including
  searching and shuffling when opponent has no nonland cards in hand.
- **Nahiri's Wrath** (`15213`, `15217`, `15219`, `15238`, `15251`, `15279`): discard X
  additional cost (including free cast, `{X}` = 0 MV, and excluding non-discard
  Escape exile payments via *Underworld Breach*), Madness-cast discarded card MV,
  undivided damage to each target without duplicate targeting, and stack copy
  inheriting damage/targets.
- **Sorin, Grim Nemesis** (`15227`): `-9` highest life total among all players
  (2HG team life).
- **Permeating Mass** (`15161`, `15163`, `15184`, `15252`): combat damage copy
  preserving prior pump, 3+ damage marked SBA death, lethal combat trade still
  triggering, and copying printed values.
- **Prized Amalgam** (`15160`, `15244`): graveyard-only trigger ignoring Madness casts
  from exile and returning tapped at next end step.
- **Relentless Dead** (`15246`, `15284`): dual dies trigger ordering, pay `{B}` return
  to hand, and pay `{X}` return Zombie with mana value X from graveyard.
- **Assembled Alphas** (`15260`, `15261`): pre-combat-damage trigger still dealing 3 to
  controller if blocking creature leaves before resolution.
- **Dark Salvation** (`15208`, `15281`, `15287`), **Epiphany at the Drownyard** (`15270`),
  **Ever After** (`15199`), **Flameblade Angel** (`15197`), **Galvanic Bombardment**
  (`15172`) & **Take Inventory** (`15174`), **Lone Rider** (`15233`, `15234`),
  **Mindwrack Demon** (`15237`), **Noosegraf Mob** (`15240`),
  **Olivia, Mobilized for War** (`15220`), **Shreds of Sanity** (`15288`),
  **Terrarion** (`15249`), **Ulrich** (`15265`), **Bygone Bishop** (`15179`), and
  **Curious Homunculus // Voracious Reader** (`15201`).
  (**Goldnight Castigator** (`15216`), **Sin Prodder** (`15183`), and
  **Startled Awake // Persistent Nightmare** (`15166`) are exercised with replay
  determinism and agent checks in `Mtg/Engine/Tests/ShadowsOverInnistradRemastered.lean`.)
-/

namespace Mtg.Engine.SirRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15643
#guard uniqueSirOracleRulingCount == 444
#guard uniqueSirOracleRulings.all (fun r => (sirRuling r.id).id == r.id)
#guard uniqueSirOracleRulings.all (fun r => r.sets.any (· == "sir"))
#guard (uniqueSirOracleRulings.filter (fun r => r.id ≥ 15160)).size == 138

/-! ### Complete verbatim check for all 138 new SIR rulings (15160–15297) -/

#guard (checkRulingCommentsExact #[
  (15160, "A card cast using its madness ability is cast from exile, not from your graveyard."),
  (15161, "A creature dealt lethal damage during combat won't survive long enough to become a copy of Permeating Mass. If Permeating Mass is dealt lethal damage during combat, the creature Permeating Mass dealt damage to still becomes a copy of it."),
  (15162, "A creature that is Human and has other types, such as a Human Werewolf, isn't a non-Human creature."),
  (15163, "A creature with 3 or more damage marked on it that becomes a copy of Permeating Mass will be destroyed immediately after becoming a copy."),
  (15164, "A face-down creature, such as one cast with a megamorph ability from the Dragons of Tarkir set, has no name and can't share a name with any other creatures."),
  (15165, "A later effect that changes the affected creature's colors will overwrite that part of Rise from the Grave's effect; the creature will be only the new color. The same is true about an effect that changes the affected creature's types or subtypes."),
  (15166, "A sorcery can't be put onto the battlefield and a permanent can't transform into a sorcery. If an effect exiles Persistent Nightmare and then instructs you to return it to the battlefield, it remains face up in exile (unless that effect instructs you to put it onto the battlefield transformed, in which case it returns as Persistent Nightmare). If an effect instructs you to transform Persistent Nightmare, the instruction is ignored."),
  (15167, "Abilities that reduce the cost of a spell apply after abilities that raise them. For example, Borrowed Malevolence with both modes chosen costs {1}{B} to cast if you control Voracious Reader."),
  (15168, "Accursed Witch's first ability affects all spells cast by your opponents that target it, including Aura spells and spells that have additional targets. It doesn't affect abilities."),
  (15169, "Activating Kindly Stranger's ability twice won't cause it to transform back into Kindly Stranger once it has already transformed into Demon-Possessed Witch."),
  (15170, "Advanced Stitchwing's last ability can only be activated while it's in your graveyard."),
  (15171, "An \"attacking creature\" is one that has been declared as an attacker this combat, or one that was put onto the battlefield attacking this combat. Unless that creature leaves combat, it continues to be an attacking creature through the end of combat step."),
  (15172, "Because Galvanic Bombardment is still on the stack as you determine the value of X, it is not in your graveyard and will not add to the value of X."),
  (15173, "Because Magmatic Chasm's effect doesn't change the characteristics of any permanents, the set of creatures affected by Magmatic Chasm is constantly updated. Creatures without flying that enter the battlefield later in the turn won't be able to block."),
  (15174, "Because Take Inventory is still on the stack as it's resolving, that spell card isn't in your graveyard and won't affect the number of cards you draw."),
  (15175, "Because the last ability's effect doesn't change the characteristics of any permanents, the set of creatures affected is constantly updated. Any creature with power 2 or less at the moment blockers are chosen will be unable to block."),
  (15176, "Bloodbriar's ability is a triggered ability, not an activated ability. It doesn't allow you to sacrifice a permanent whenever you want; rather, you need some other way of sacrificing permanents."),
  (15177, "Briarbridge Patrol's first ability will only trigger once per combat damage step, regardless of how many creatures it deals damage to."),
  (15178, "Briarbridge Patrol's second ability looks at the entire turn, even if Briarbridge Patrol wasn't on the battlefield for some of the turn. It will see Clues sacrificed for any reason, not just Clues sacrificed to their own ability."),
  (15179, "Casting a spell for an alternative cost, such as a madness cost, doesn't change its mana value. For example, casting Twins of Maurer Estate (a card with mana cost {4}{B} and madness cost {2}{B}) for its madness cost will not cause Bygone Bishop's ability to trigger."),
  (15180, "Declaration in Stone has only one target. The other creatures with that name aren't targeted. For example, a creature with hexproof will be exiled if it has the same name as the target creature."),
  (15181, "Discarding a card and sacrificing a creature are both part of Ruthless Disposal's cost. You can't discard or sacrifice more to target more creatures, and you can't cast Ruthless Disposal at all if you don't have any other cards in hand or if you control no creatures."),
  (15182, "Discarding a card is part of the ability's activation cost. You can't activate the ability if you have no cards in hand."),
  (15183, "Each opponent in turn order, starting with the one after you in turn order, may choose to have you put that card into your graveyard. Once a player does so, Sin Prodder deals damage equal to that card's mana value to that player immediately and Sin Prodder's trigger has no further action."),
  (15184, "Effects that have already applied to the damaged creature will continue to apply to it. For example, if Giant Growth had given it +3/+3 earlier in the turn, it will be 4/6."),
  (15185, "Eternal Scourge's triggered ability only triggers while it's on the battlefield. For example, Convolute cast targeting Eternal Scourge won't cause its ability to trigger."),
  (15186, "Geralf's Masterpiece's last ability can only be activated while it's in your graveyard."),
  (15187, "Hope Against Hope's second ability counts the enchanted creature, so that creature will normally get at least +1/+1."),
  (15188, "If Avacyn's Judgment has multiple targets, and some but not all of them are illegal targets when Avacyn's Judgment resolves, Avacyn's Judgment will still deal damage to the remaining legal targets according to the original damage division."),
  (15189, "If Brain in a Jar leaves the battlefield before its first ability resolves, use the number of counters on it at the moment it left to determine what spell you may cast. That number won't change because you can't put a new counter on Brain in a Jar."),
  (15190, "If Burn from Within doesn't deal damage to the target creature (perhaps because that damage was prevented or X is 0), neither additional effect will apply. It won't lose indestructible, and it won't be exiled instead of dying that turn."),
  (15191, "If Daring Sleuth's ability triggers multiple times before any of those abilities resolves, only the first one to resolve will cause it to transform."),
  (15192, "If Gavony Unhallowed and another creature you control die simultaneously (perhaps because they were both attacking or blocking), Gavony Unhallowed won't be on the battlefield as its triggered ability resolves. It can't be saved by the +1/+1 counter that would have been put on it."),
  (15193, "If Insatiable Gorgers hasn't been under your control since the turn began, is tapped, or is affected by a spell or ability that says it can't attack, then it doesn't attack. If there's a cost associated with having it attack, you aren't forced to pay that cost, so it doesn't have to attack in that case either."),
  (15194, "If Noosegraf Mob is no longer on the battlefield or no longer has +1/+1 counters on it as its triggered ability resolves, you can't remove a counter from it and won't get a Zombie token."),
  (15195, "If Permeating Mass becomes a copy of another creature before its triggered ability resolves, the damaged creature will become a copy of that creature."),
  (15196, "If Ulrich is no longer on the battlefield as Ulrich, Uncontested Alpha's first ability resolves, the targeted creature won't deal or be dealt damage."),
  (15197, "If a source deals damage to you and/or one or more permanents you control at the same time, Flameblade Angel's last ability will trigger that many times. For example, if a creature with trample deals damage to a blocking creature you control and you, Flameblade Angel's ability will trigger two times."),
  (15198, "If a spell or ability causes you to draw cards and then discard cards, Geralf's Masterpiece may have a toughness of 0 while you choose which cards to discard. As long as it has toughness 1 or greater again after the spell or ability resolves, it will survive."),
  (15199, "If a targeted creature card is normally colorless, it will simply become black. It won't be both black and colorless."),
  (15200, "If an effect causes Accursed Witch to transform on the battlefield, rather than leaving it and returning transformed, then Infectious Curse doesn't become attached to any player and is put into your graveyard. This won't cause abilities that trigger when a creature leaves the battlefield to trigger."),
  (15201, "If an instant or sorcery spell has {X} in its mana cost, choose the value for X first, and then reduce the cost by {1}. For example, Dark Salvation with X chosen as 2 costs {3}{B} to cast if you control Voracious Reader."),
  (15202, "If multiple replacement effects could apply to damage being dealt to you or Goldnight Castigator, you choose the order to apply those effects."),
  (15203, "If one targeted creature becomes an illegal target, the other will still get -13/-13 until end of turn."),
  (15204, "If the creature becomes an illegal target for Certain Death, no player gains or loses life. If it's a legal target but isn't destroyed, most likely due to having indestructible, its controller still loses 2 life and you gain 2 life."),
  (15205, "If the entering creature leaves the battlefield before the triggered ability of Olivia, Mobilized for War resolves, you may still discard a card. The rest of the ability has no effect."),
  (15206, "If the target creature is an illegal target by the time Wolfkin Bond tries to resolve, the spell doesn't resolve. It won't enter the battlefield, so its ability won't trigger."),
  (15207, "If the target creature is an illegal target when Declaration in Stone tries to resolve, it won't resolve and none of its effects will happen. No creatures will be exiled, including those with the same name as the target."),
  (15208, "If the targeted creature becomes an illegal target, the targeted player will still get Zombie tokens."),
  (15209, "If the targeted creature is an illegal target when Ulrich, Uncontested Alpha's first ability tries to resolve, the ability doesn't resolve."),
  (15210, "If the targeted opponent doesn't control three creatures as the triggered ability of Abolisher of Bloodlines resolves, that player sacrifices as many creatures as able."),
  (15211, "If there is no nonland card to choose, and you have four or more card types among cards in your graveyard, you'll search that player's library even though you won't be able to find any cards. That library will be shuffled."),
  (15212, "If you activate Curious Homunculus's mana ability in response to its triggered ability, you can spend that mana to cast an instant spell during your upkeep after it has transformed into Voracious Reader. If you don't spend the mana, it will be lost before your draw step begins; you can't use it to cast the card you draw or to cast a sorcery."),
  (15213, "If you cast Nahiri's Wrath without paying its mana cost, you'll still choose a value for X and discard X cards."),
  (15214, "If you cast a card \"without paying its mana cost,\" you can't choose to cast it for any alternative costs, such as awaken costs. You can, however, pay additional costs, such as kicker costs. If the card has any mandatory additional costs, such as that of Lightning Axe, you must pay those to cast the card."),
  (15215, "If you control a second Howlpack Wolf, they can both block."),
  (15216, "If you control two Goldnight Castigators and a source would deal damage to you, it deals four times that much damage instead. If you control a third Goldnight Castigator, the source deals eight times that much damage to you, and so on. Damage dealt to a Goldnight Castigator is only doubled, regardless of how many are on the battlefield."),
  (15217, "If you copy Nahiri's Wrath, it has the same number of targets and deals the same amount of damage as the original spell."),
  (15218, "If you discard a Vampire card with madness and cast it, it'll enter the battlefield before Stromkirk Condemned's ability resolves."),
  (15219, "If you discard a card with {X} in its mana cost, X is considered to be 0."),
  (15220, "If you discard a card, the creature only gains haste until end of turn, but the +1/+1 counter and Vampire subtype remain indefinitely."),
  (15221, "If you don't have enough instant and/or sorcery cards in your graveyard as your upkeep begins, Curious Homunculus's last ability doesn't trigger. If you don't have enough as the ability resolves, the ability has no effect."),
  (15222, "If you have no cards in hand after Sage of Ancient Lore enters the battlefield, it will be put into your graveyard before its first triggered ability resolves. You'll draw a card, but Sage of Ancient Lore will already be gone."),
  (15223, "If you sacrifice a Clue to pay the cost of a spell or ability, Fleeting Memories's second ability will resolve before that spell or ability."),
  (15224, "If you sacrifice a permanent as part of casting a spell or activating an ability, Bloodbriar's ability will resolve before that spell or ability."),
  (15225, "If you target two cards and one of the targeted cards becomes illegal, you'll still return the other one, discard a card, and exile Shreds of Sanity. If each targeted card becomes illegal, Shreds of Sanity doesn't resolve and you won't discard a card or exile Shreds of Sanity."),
  (15226, "In a Two-Headed Giant game, events that cause a player to gain life affect each player separately, even though the result affects the team's life total. For example, if your teammate's creatures with lifelink dealt 5 damage, your teammate gained life, not you, and Lone Rider's last ability won't trigger."),
  (15227, "In a Two-Headed Giant game, the highest life total among all players is the highest life total among all teams."),
  (15228, "In a multiplayer game, Fiend Binder's triggered ability can only target a creature controlled by the player it's attacking (or by the controller of the planeswalker it's attacking)."),
  (15229, "Infectious Curse's middle ability affects all spells you cast that target the enchanted player, including Aura spells and spells that have additional targets. It doesn't affect abilities."),
  (15230, "Invasive Surgery's delirium ability isn't checked until after the sorcery spell has been countered. If that spell is put into your graveyard, it will be counted."),
  (15231, "It's possible to have a creature and a noncreature permanent with the same name, such as two copies of the same land, one of which has become a land creature. Only creatures with that name are exiled by Declaration in Stone."),
  (15232, "Liliana's second ability doesn't target the card to return to your hand. After putting the top two cards of your library into your graveyard, you may choose from among any creature cards there."),
  (15233, "Lone Rider's ability checks how much life you've gained during the turn, not what your life total is compared to what it was when the turn began. For example, if you gained 4 life and then lost 7 life this turn, it still triggers."),
  (15234, "Lone Rider's last ability triggers even if it wasn't on the battlefield when you gained the life this turn."),
  (15235, "Mana from Curious Homunculus's first ability can be spent to cast a spell that has generic mana in its additional cost, such as Borrowed Malevolence with both modes chosen. It can't be spent to pay costs during a spell's resolution, such as the cost Convolute prompts a player to pay."),
  (15236, "Menace only matters as blockers are chosen. Causing Thraben Foulbloods to gain menace after blockers are chosen won't cause it to become unblocked."),
  (15237, "Mindwrack Demon's delirium triggered ability does not include an intervening \"if\" clause. This ability triggers at the beginning of your upkeep regardless of the number of types in your graveyard, and it checks that number as it resolves to determine whether you lose 4 life or not."),
  (15238, "Nahiri's Wrath adds the mana values of the discarded cards in whatever zone they were put into as a result of being discarded, even if they weren't put into a graveyard (due to madness, for example) or are no longer in that zone."),
  (15239, "No player may take any action in between the two steps of Confront the Unknown, so the target creature will get at least +1/+1."),
  (15240, "Noosegraf Mob's triggered ability resolves before the spell that caused it to trigger."),
  (15241, "Note that the last ability is optional. Say two players each control a Flameblade Angel, and a source controlled by the first player deals damage to the second player or a permanent they control. The resulting triggered ability may deal damage to the first player, causing the ability of that player's Flameblade Angel to trigger. That ability may deal damage to the second player, and so on. This cycle will repeat until the game ends or one player declines to use the ability, putting an end to the carnage."),
  (15242, "Once you begin to cast Ruthless Disposal, no player may take actions until you're done. Notably, opponents can't try to remove the creature you wish to sacrifice."),
  (15243, "Players can respond to this spell only after it's been cast and all its costs have been paid. No one can try to destroy the creature or land you sacrificed to stop you from casting this spell or to make you sacrifice a different one."),
  (15244, "Prized Amalgam's ability triggers only if it's in your graveyard immediately after an appropriate creature enters the battlefield. A Prized Amalgam that's already on the battlefield won't be returned at the beginning of the next end step if it's put into your graveyard later."),
  (15245, "Pyre Hound's triggered ability resolves before the spell that caused it to trigger. The ability will resolve even if that spell is countered."),
  (15246, "Relentless Dead's last two abilities trigger at the same time and can be put on the stack in either order. The ability put on the stack first will be the last to resolve."),
  (15247, "Rise from the Grave doesn't overwrite any previous colors or types. Rather, it adds another color and another subtype."),
  (15248, "Some delirium abilities are activated abilities of permanents. To activate such an ability, there must be four or more card types among cards in your graveyard. The number of card types is not rechecked as the ability resolves."),
  (15249, "Terrarion's last ability triggers no matter how it's put into a graveyard from the battlefield."),
  (15250, "The ability applies only while Liliana's Elite is on the battlefield."),
  (15251, "The damage is not divided. Nahiri's Wrath will deal that much damage to each target."),
  (15252, "The damaged creature copies the printed values of Permeating Mass. It won't copy counters on Permeating Mass or effects that have changed its power, toughness, types, color, or so on. Notably, this means that a creature that becomes a copy of Permeating Mass has the ability to permeate other creatures as well."),
  (15253, "The damaged creature will be exiled if it would die for any reason that turn, not just if it dies due to damage from Burn from Within."),
  (15254, "The damaged creature will be exiled if it would die for any reason that turn, not just if it dies due to damage from Incendiary Flow."),
  (15255, "The power of the targeted creature is checked both as you target it and as Puncturing Light resolves."),
  (15256, "The set of creatures affected by Biting Rain is determined as the spell resolves. Creatures that enter the battlefield later in the turn won't get -2/-2."),
  (15257, "The set of creatures affected by Stromkirk Condemned's ability is determined as the ability resolves. Vampires you begin to control later in the turn won't get +1/+1."),
  (15258, "The targeted creature will have already left the battlefield before its controller loses 2 life and you gain 2 life. If it has any abilities that care about gaining or losing life, they won't apply."),
  (15259, "The targeted opponent chooses which of their attacking creatures to sacrifice, not you."),
  (15260, "The triggered ability deals damage to the creature's controller even if the creature isn't dealt damage, perhaps because it has left the battlefield or because the damage was prevented."),
  (15261, "The triggered ability triggers once for each creature blocking or blocked by Assembled Alphas. The ability resolves and deals damage to that creature before combat damage is dealt. If that damage destroys all creatures blocking Assembled Alphas, Assembled Alphas doesn't become unblocked."),
  (15262, "The upkeep step is before the draw step, after the untap step. Manic Scribe's delirium ability mills an opponent's library before that player draws a card during their draw step."),
  (15263, "There is no moment during the turn Drownyard Behemoth enters the battlefield in which it doesn't have hexproof. The earliest opportunity for an opponent to target it is during the next turn's upkeep step."),
  (15264, "There's no way to discard a creature card with madness, cast it, and sacrifice it to pay for both of Ruthless Disposal's additional costs."),
  (15265, "Ulrich, Uncontested Alpha's last ability only triggers if a single player has cast two or more spells during the previous turn. If multiple players each cast just one spell during the previous turn, the ability won't trigger."),
  (15266, "Wharf Infiltrator's last ability triggers anytime you discard a creature card, not just when you discard a card because of Wharf Infiltrator's other triggered ability."),
  (15267, "When resolving the first ability of Brain in a Jar, the newly-placed charge counter will be counted when determining what spells you may cast. No player may take any action between you placing the counter and choosing which spell to cast."),
  (15268, "While resolving Wharf Infiltrator's last ability, you can't pay {2} multiple times to get multiple Eldrazi Horror tokens."),
  (15269, "While resolving the triggered ability of Liliana's emblem, if you control zero Zombies, you'll get two Zombie tokens."),
  (15270, "X can be 0, and piles can be empty. If X is 0, you'll reveal one card and one pile will be empty. Your opponent may choose the empty pile to put into your hand."),
  (15271, "You announce how the damage will be divided as part of casting Avacyn's Judgment. Each chosen target must receive at least 1 damage."),
  (15272, "You can activate Call the Bloodline's ability once on each player's turn, not just your own."),
  (15273, "You can activate Liliana's first ability without any targets just to add a loyalty counter to her."),
  (15274, "You can activate Ravenous Bloodseeker's ability any number of times to discard several cards. It will be put into its owner's graveyard once its toughness is 0 or less. Any other instances of the ability still on the stack will resolve with no effect."),
  (15275, "You can get either two mana of the same color or one mana each of different colors."),
  (15276, "You can target a creature that doesn't have indestructible with Burn from Within. It will still be exiled if it would die this turn."),
  (15277, "You can't remove more than one +1/+1 counter from Noosegraf Mob at once to get more Zombie tokens, and you can't choose not to remove a counter."),
  (15278, "You can't target one creature twice to give it -26/-26."),
  (15279, "You can't target the same creature or planeswalker multiple times to deal more damage to it."),
  (15280, "You choose the target of the Ulrich, Uncontested Alpha's first ability as it goes on the stack, but you choose whether or not to fight as that ability resolves."),
  (15281, "You choose up to one target creature total, not a separate target for each Zombie that player controls."),
  (15282, "You choose which lands to untap after you have drawn three cards. Lands controlled by any player may be untapped this way."),
  (15283, "You decide whether to discard a card as the triggered ability of Olivia, Mobilized for War resolves. If you do, the rest of the ability's effects happen before any player may take actions."),
  (15284, "You decide whether to pay for each triggered ability as it resolves. If you do, the rest of that ability's effect happens before any player may take actions."),
  (15285, "You draw a card no matter how Terrarion winds up in a graveyard from the battlefield."),
  (15286, "You get the mana before you draw the card."),
  (15287, "You may cast Dark Salvation with X as 0 just to have a creature get -1/-1 for each Zombie a player controls, and you may cast it without targeting any creature just to have a player get Zombie tokens. If you really just want to cast a spell, you can even cast it with X as 0 without a target creature and have neither effect do anything."),
  (15288, "You may cast Shreds of Sanity with just one target. You may also cast it without any targets if you just want to discard a card."),
  (15289, "You may discard one of the cards you return to your hand. If you have no other cards in hand, you must discard one of the cards you return to your hand."),
  (15290, "You must choose the colors of mana Terrarion produces before its last ability has you draw a card."),
  (15291, "You must discard exactly one card to cast Tormenting Voice; you can't cast it without discarding a card, and you can't discard additional cards."),
  (15292, "You must follow the normal timing permissions and restrictions and pay its cost to cast Eternal Scourge from exile."),
  (15293, "You must have gained life before your end step begins. Lone Rider's last ability won't trigger if you haven't, even if an ability triggering at the same time will cause you to gain life."),
  (15294, "You must sacrifice exactly one creature or land to cast Merciless Resolve. You can't cast it without sacrificing a permanent, and you can't sacrifice additional permanents."),
  (15295, "You must target exactly two creatures to cast Ruthless Disposal. However, one of the targets can be the creature you intend to sacrifice to pay Ruthless Disposal's cost."),
  (15296, "You need a creature for Wolfkin Bond to target as you cast it. It can't enter the battlefield attached to the Wolf token it will create."),
  (15297, "You'll exile Eternal Scourge even if the spell or ability that targets it is countered.")
]).isNone

end Mtg.Engine.SirRulingTests.Part1

namespace Mtg.Engine.SirRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests

private def me : PlayerId := ⟨0⟩
private def opp : PlayerId := ⟨1⟩

private def sirMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) me) opp

private def sir3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def sir2hg : Game :=
  emptyHand (emptyHand (emptyHand (emptyHand (skipTo miniTwoHeadedGiant .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩) ⟨3⟩

private def stepToChoiceSirT (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ => g
    | _ => stepToChoiceSirT (applyIdle g) n

private def testMurderSir : CardDef :=
  fromOracle [
    "Murder SIR",
    "{1}{B}{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testUnsummonSir : CardDef :=
  fromOracle [
    "Unsummon SIR",
    "{U}",
    "Instant",
    "Return target creature to its owner's hand."
  ]

private def testFogDamagePrevSir : CardDef :=
  fromOracle [
    "Prevent Next SIR",
    "{W}",
    "Instant",
    "Prevent all damage that would be dealt to creatures you control this turn."
  ]

private def testIndestructibleBearSir : CardDef :=
  fromOracle [
    "Iron Bear SIR",
    "{2}{W}",
    "Creature — Bear",
    "2/2",
    "Indestructible"
  ]

private def testHexproofBearSir : CardDef :=
  fromOracle [
    "Grizzly Bears",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof"
  ]

private def testNoncreatureBearSir : CardDef :=
  fromOracle [
    "Grizzly Bears",
    "{2}",
    "Artifact"
  ]

private def testDiscardOutletSir : CardDef :=
  fromOracle [
    "Discard Outlet SIR",
    "{1}",
    "Artifact",
    "Discard a card: You gain 1 life."
  ]

private def testSacOutletSir : CardDef :=
  fromOracle [
    "Sac Outlet SIR",
    "{1}",
    "Artifact",
    "Sacrifice an artifact: You gain 1 life."
  ]

private def testCreatureLeavesWatcherSir : CardDef :=
  fromOracle [
    "Leaves Watcher SIR",
    "{1}{W}",
    "Creature — Spirit",
    "1/1",
    "Whenever another creature leaves the battlefield, you gain 3 life."
  ]

private def testFreeCastSorcerySir : CardDef :=
  fromOracle [
    "Free Cast SIR",
    "{U}",
    "Sorcery",
    "You may cast a sorcery card from your hand without paying its mana cost."
  ]

private def testCopySpellSir : CardDef :=
  fromOracle [
    "Twincast SIR",
    "{U}{U}",
    "Instant",
    "Copy target instant or sorcery spell. You may choose new targets for the copy."
  ]

private def testXCardSir : CardDef :=
  fromOracle [
    "Fireball SIR",
    "{X}{R}",
    "Sorcery",
    "Fireball SIR deals X damage to any target."
  ]

private def testFlickerSir : CardDef :=
  fromOracle [
    "Flicker SIR",
    "{W}",
    "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def testTransformSpellSir : CardDef :=
  fromOracle [
    "Transform Target SIR",
    "{U}",
    "Instant",
    "Transform target permanent."
  ]

private def testZombie22Sir : CardDef :=
  fromOracle [
    "Walking Corpse SIR",
    "{1}{B}",
    "Creature — Zombie",
    "2/2"
  ]

private def testColorlessCreatureSir : CardDef :=
  fromOracle [
    "Iron Golem SIR",
    "{3}",
    "Artifact Creature — Golem",
    "3/3"
  ]

private def testTramplerSir : CardDef :=
  fromOracle [
    "Trampling Beast SIR",
    "{3}{G}",
    "Creature — Beast",
    "5/5",
    "Trample"
  ]

private def testGain4LifeSir : CardDef :=
  fromOracle [
    "Gain Four SIR",
    "{W}",
    "Instant",
    "You gain 4 life."
  ]

private def testLose7LifeSir : CardDef :=
  fromOracle [
    "Lose Seven SIR",
    "{B}",
    "Instant",
    "You lose 7 life."
  ]

private def testNaturalizeSir : CardDef :=
  fromOracle [
    "Naturalize SIR",
    "{1}{G}",
    "Instant",
    "Destroy target artifact or enchantment."
  ]

private def testEnchantmentSir : CardDef :=
  fromOracle [
    "Blank Enchantment SIR",
    "{W}",
    "Enchantment"
  ]

private def testArtifactSir : CardDef :=
  fromOracle [
    "Blank Artifact SIR",
    "{1}",
    "Artifact"
  ]

private def testSorcerySir : CardDef :=
  fromOracle [
    "Blank Sorcery SIR",
    "{U}",
    "Sorcery",
    "Draw a card."
  ]

/-! ### 1. Accursed Witch // Infectious Curse (15168, 15200, 15229) -/

#guard
  -- Opponent spell targeting Accursed Witch costs {1} less ({B}{B} instead of {1}{B}{B}).
  -- When Accursed Witch dies, it returns transformed attached to target opponent; spells you cast
  -- targeting enchanted player cost {1} less (e.g. a {1}{R} burn spell costs {R}), and at
  -- enchanted player's upkeep they lose 1 life and you gain 1 life.
  let g0 := addPermanent sirMain accursedWitch me me
  let g0 := withBlackMana (addToHand g0 testMurderSir opp) opp 2
  let witchId := (namedPermanent g0 "Accursed Witch").id
  let g1 := mustApply g0 me .pass
  let m := handCardNamed g1 opp "Murder SIR"
  let g2 := mustApply (mustApply (mustApply g1 opp (.cast m.id)) opp (.target (.permanent witchId))) opp .pay
  let g3 := applyIdle (applyIdle g2)
  -- Dies trigger targets opp; resolve -> Infectious Curse attached to opp.
  let g4 := Idle.settle (mustApply g3 me (.target (.player opp))) 40
  let curseAttached := g4.battlefield.any fun o =>
    o.name == "Infectious Curse" && o.attachedToPlayer == some opp && g4.controlledBy o me
  -- Spell costing {1}{R} targeting opp costs only {R} due to Infectious Curse (15229).
  let cheapBurn : CardDef := fromOracle [
    "Cheap Burn SIR",
    "{1}{R}",
    "Instant",
    "Cheap Burn SIR deals 2 damage to target player."
  ]
  let g5 := withRedMana (addToHand g4 cheapBurn me) me 1
  let cb := handCardNamed g5 me "Cheap Burn SIR"
  let g6 := Idle.settle (mustApply (mustApply (mustApply g5 me (.cast cb.id)) me (.target (.player opp))) me .pay) 40
  -- Advance to opp's upkeep -> opp loses 1 life (18 -> 17) and me gains 1 life (20 -> 21).
  let g7 := Idle.settle (skipTo g6 .upkeep 80) 40
  curseAttached && (g6.player opp).life == 18 &&
    (g7.player opp).life == 17 && (g7.player me).life == 21

#guard
  -- Ruling 15200: transforming Accursed Witch on the battlefield turns it into an unattached
  -- Aura (Infectious Curse), which SBA 704.5m puts into its owner's graveyard WITHOUT triggering
  -- "whenever another creature leaves the battlefield" (since it's an Enchantment when it leaves).
  let g0 := addPermanent (addPermanent sirMain accursedWitch me me) testCreatureLeavesWatcherSir me me
  let g0 := withBlueMana (addToHand g0 testTransformSpellSir me) me 1
  let witchId := (namedPermanent g0 "Accursed Witch").id
  let tr := handCardNamed g0 me "Transform Target SIR"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast tr.id)) me (.target (.permanent witchId))) me .pay) 40
  !onBattlefield g1 "Accursed Witch" && !onBattlefield g1 "Infectious Curse" &&
    (g1.objects.any fun o => o.name == "Accursed Witch" && o.zone == .graveyard me) &&
    (g1.player me).life == 20

/-! ### 2. Avacyn's Judgment (15188, 15271) -/

#guard
  -- Normal cast deals 2 damage divided (1 to bear, 1 to opp; 15271); partial illegal target
  -- (bouncing the bear in response) still deals only 1 damage to opp (original division, 15188).
  let g0 := addPermanent sirMain grizzlyBears opp opp
  let g0 := withRedMana (addToHand g0 avacynsJudgment me) me 2
  let g0 := withBlueMana (addToHand g0 testUnsummonSir opp) opp 1
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let aj := handCardNamed g0 me "Avacyn's Judgment"
  let g1 := mustApply (mustApply (mustApply g0 me (.cast aj.id)) me (.divideDamage #[(.permanent bearId, 1), (.player opp, 1)])) me .pay
  let g2 := mustApply g1 me .pass
  let uns := handCardNamed g2 opp "Unsummon SIR"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 opp (.cast uns.id)) opp (.target (.permanent bearId))) opp .pay) 40
  !onBattlefield g3 "Grizzly Bears" && (g3.player opp).life == 19

#guard
  -- Madness cast with X = 0 resolves legally with 0 targets and deals 0 damage.
  let g0 := addPermanent sirMain testDiscardOutletSir me me
  let g0 := withRedMana (addToHand g0 avacynsJudgment me) me 1
  let outletId := (namedPermanent g0 "Discard Outlet SIR").id
  let ajId := (handCardNamed g0 me "Avacyn's Judgment").id
  let g1 := stepToChoiceSirT (mustApply (mustApply g0 me (.activate outletId 0)) me (.discard ajId)) 30
  let g2 := mustApply g1 me .accept
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 me (.chooseX 0)) me (.divideDamage #[])) me .pay) 40
  (g3.player opp).life == 20 && (g3.objects.any fun o => o.name == "Avacyn's Judgment" && o.zone == .graveyard me)

/-! ### 3. Brain in a Jar (15189, 15267) -/

#guard
  -- Ruling 15267: newly placed charge counter is counted (0 -> 1 charge counter casts MV 1 Shock free).
  let g0 := addPermanent sirMain brainInAJar me me
  let g0 := withRedMana (addToHand g0 shock me) me 1
  let jarId := (namedPermanent g0 "Brain in a Jar").id
  let g1 := stepToChoiceSirT (mustApply (mustApply g0 me (.activate jarId 0)) me .pay) 30
  let shockId := (handCardNamed g1 me "Shock").id
  let g2 := Idle.settle (mustApply (mustApply g1 me (.cast shockId)) me (.target (.player opp))) 40
  (g2.player opp).life == 18 && (namedPermanent g2 "Brain in a Jar").status.counterCount .charge == 1

#guard
  -- Ruling 15189: Brain in a Jar has 1 charge counter; opponent destroys it in response to activation.
  -- It cannot get a new counter, so LKI count = 1 still allows casting MV 1 Shock from hand free!
  let g0 := insertObject sirMain brainInAJar me .battlefield (some me) { counters := #[(.charge, 1)] }
  let jarId := (namedPermanent g0 "Brain in a Jar").id
  let g0 := withRedMana (addToHand g0 shock me) me 1
  let g0 := withGreenMana (addToHand g0 testNaturalizeSir opp) opp 2
  let g1 := mustApply (mustApply g0 me (.activate jarId 0)) me .pay
  let g2 := mustApply g1 me .pass
  let nat := handCardNamed g2 opp "Naturalize SIR"
  let g3 := stepToChoiceSirT (mustApply (mustApply (mustApply g2 opp (.cast nat.id)) opp (.target (.permanent jarId))) opp .pay) 40
  let shockId := (handCardNamed g3 me "Shock").id
  let g4 := Idle.settle (mustApply (mustApply g3 me (.cast shockId)) me (.target (.player opp))) 40
  !onBattlefield g4 "Brain in a Jar" && (g4.player opp).life == 18

#guard
  -- Adventure face eligibility & face restriction: with 1 -> 2 charge counters on Brain in a Jar,
  -- Bofur, Reliable Guardian ({W} Creature) // Concerted Care ({1}{W} Instant — Adventure) in hand
  -- is eligible ONLY via Concerted Care (.castAdventure), NOT its creature front face (.cast)!
  let g0 := insertObject sirMain brainInAJar me .battlefield (some me) { counters := #[(.charge, 1)] }
  let g0 := addPermanent g0 grizzlyBears me me
  let g0 := withWhiteMana (addToHand g0 bofurReliableGuardian me) me 1
  let jarId := (namedPermanent g0 "Brain in a Jar").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g1 := stepToChoiceSirT (mustApply (mustApply g0 me (.activate jarId 0)) me .pay) 30
  let bofurId := (handCardNamed g1 me "Bofur, Reliable Guardian").id
  let frontRejected := !(g1.apply me (.cast bofurId)).isOk
  let g2 := Idle.settle (mustApply (mustApply g1 me (.castAdventure bofurId)) me (.target (.permanent bearId))) 40
  let bearNow := namedPermanent g2 "Grizzly Bears"
  -- With 0 -> 1 charge counter, neither Bofur (creature MV 1) nor Concerted Care (instant MV 2) matches.
  let gLow0 := addPermanent (addPermanent sirMain brainInAJar me me) grizzlyBears me me
  let gLow0 := withWhiteMana (addToHand gLow0 bofurReliableGuardian me) me 1
  let jarLowId := (namedPermanent gLow0 "Brain in a Jar").id
  let gLow1 := Idle.settle (mustApply (mustApply gLow0 me (.activate jarLowId 0)) me .pay) 30
  let lowSkipped := gLow1.pending == .none && (gLow1.handObjects me).any (fun o => o.name == "Bofur, Reliable Guardian")
  -- Conversely, when only the front face matches (MV 2 instant front // MV 3 instant Adventure),
  -- the Adventure face is rejected while the front face casts cleanly.
  let testFrontOnlyAdv : CardDef := fromOracle [
    "Front Pulse SIR",
    "{1}{R}",
    "Instant",
    "Front Pulse SIR deals 2 damage to any target.",
    "//ADV//",
    "Big Pulse SIR",
    "{2}{R}",
    "Instant — Adventure",
    "Big Pulse SIR deals 3 damage to any target."
  ]
  let gF0 := insertObject sirMain brainInAJar me .battlefield (some me) { counters := #[(.charge, 1)] }
  let gF0 := withRedMana (addToHand gF0 testFrontOnlyAdv me) me 1
  let jarFId := (namedPermanent gF0 "Brain in a Jar").id
  let gF1 := stepToChoiceSirT (mustApply (mustApply gF0 me (.activate jarFId 0)) me .pay) 30
  let fpId := (handCardNamed gF1 me "Front Pulse SIR").id
  let advRejected := !(gF1.apply me (.castAdventure fpId)).isOk
  let gF2 := Idle.settle (mustApply (mustApply gF1 me (.cast fpId)) me (.target (.player opp))) 40
  frontRejected &&
    g2.hasKeyword bearNow (fun | .hexproof _ => true | _ => false) &&
    g2.hasSimpleKeyword bearNow .indestructible &&
    (g2.objects.any fun o => o.name == "Bofur, Reliable Guardian" && o.zone == .exile) &&
    (namedPermanent g2 "Brain in a Jar").status.counterCount .charge == 2 &&
    lowSkipped && advRejected && (gF2.player opp).life == 18

/-! ### 4. Briarbridge Patrol (15178) -/

#guard
  -- Ruling 15178: sacrificing 3 Clues (even to a non-Clue sac outlet and BEFORE Briarbridge Patrol
  -- enters the battlefield) still satisfies Briarbridge Patrol's end-step trigger!
  let clueDef : CardDef := fromOracle [
    "Clue",
    "Artifact — Clue",
    "Token",
    "{2}, Sacrifice this token: Draw a card."
  ]
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent sirMain testSacOutletSir me me) clueDef me me) clueDef me me) clueDef me me
  let sacId := (namedPermanent g0 "Sac Outlet SIR").id
  let cIds := (g0.battlefield.filter fun o => g0.hasSubtype o .clue).map (·.id)
  let g1 := Idle.settle (mustApply (mustApply g0 me (.activate sacId 0)) me (.sacrifice cIds[0]!)) 30
  let g2 := Idle.settle (mustApply (mustApply g1 me (.activate sacId 0)) me (.sacrifice cIds[1]!)) 30
  let g3 := Idle.settle (mustApply (mustApply g2 me (.activate sacId 0)) me (.sacrifice cIds[2]!)) 30
  -- Now put Briarbridge Patrol onto the battlefield and Craw Wurm in hand, then advance to end step.
  let g4 := addToHand (addPermanent g3 briarbridgePatrol me me) crawWurm me
  let g5 := stepToChoiceSirT (skipTo g4 .end 60) 30
  let cwId := (handCardNamed g5 me "Craw Wurm").id
  let g6 := Idle.settle (mustApply g5 me (.choosePermanents #[cwId])) 30
  onBattlefield g6 "Craw Wurm"

/-! ### 5. Burn from Within (15190, 15253) -/

#guard
  -- Ruling 15190 (positive damage): Burn from Within for X=1 on an indestructible 2/2 removes
  -- indestructible AND exiles it when destroyed by Murder later in the turn (15253).
  let g0 := addPermanent sirMain testIndestructibleBearSir opp opp
  let g0 := withBlackMana (withRedMana (addToHand (addToHand g0 burnFromWithin me) testMurderSir me) me 2) me 3
  let bearId := (namedPermanent g0 "Iron Bear SIR").id
  let bfw := handCardNamed g0 me "Burn from Within"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 me (.cast bfw.id)) me (.chooseX 1)) me (.target (.permanent bearId))) me .pay) 40
  let lostInd := !(g1.hasSimpleKeyword (namedPermanent g1 "Iron Bear SIR") .indestructible)
  let m := handCardNamed g1 me "Murder SIR"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 me (.cast m.id)) me (.target (.permanent bearId))) me .pay) 40
  lostInd && !onBattlefield g2 "Iron Bear SIR" &&
    (g2.objects.any fun o => o.name == "Iron Bear SIR" && o.zone == .exile)

#guard
  -- Ruling 15190 (X = 0): neither loses indestructible NOR exiles on death!
  let g0 := addPermanent sirMain testIndestructibleBearSir opp opp
  let g0 := withRedMana (addToHand g0 burnFromWithin me) me 1
  let bearId := (namedPermanent g0 "Iron Bear SIR").id
  let bfw := handCardNamed g0 me "Burn from Within"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 me (.cast bfw.id)) me (.chooseX 0)) me (.target (.permanent bearId))) me .pay) 40
  g1.hasSimpleKeyword (namedPermanent g1 "Iron Bear SIR") .indestructible

#guard
  -- Ruling 15190 (damage prevented): Burn from Within for X=2 with damage prevented neither
  -- removes indestructible nor installs exile-on-death!
  let g0 := addPermanent sirMain testIndestructibleBearSir opp opp
  let g0 := withWhiteMana (addToHand g0 testFogDamagePrevSir opp) opp 1
  let g0 := withRedMana (addToHand g0 burnFromWithin me) me 3
  let bearId := (namedPermanent g0 "Iron Bear SIR").id
  let g1 := mustApply g0 me .pass
  let prev := handCardNamed g1 opp "Prevent Next SIR"
  let g2 := Idle.settle (mustApply (mustApply g1 opp (.cast prev.id)) opp .pay) 40
  let bfw := handCardNamed g2 me "Burn from Within"
  let g3 := Idle.settle (mustApply (mustApply (mustApply (mustApply g2 me (.cast bfw.id)) me (.chooseX 2)) me (.target (.permanent bearId))) me .pay) 40
  g3.hasSimpleKeyword (namedPermanent g3 "Iron Bear SIR") .indestructible

#guard
  -- Damage redirection (Carom): Burn from Within for X=1 targets indestructible creature A,
  -- Carom redirects that 1 damage to indestructible creature B. Only B loses indestructible
  -- and is exiled when it dies; A keeps indestructible and goes to graveyard when killed by -2/-2!
  let testIndestructibleBearBSir : CardDef := fromOracle [
    "Steel Bear SIR",
    "{2}{W}",
    "Creature — Bear",
    "2/2",
    "Indestructible"
  ]
  let testShrinkKillSir : CardDef := fromOracle [
    "Disfigure SIR",
    "{B}",
    "Instant",
    "Target creature gets -2/-2 until end of turn."
  ]
  let g0 := addPermanent (addPermanent sirMain testIndestructibleBearSir opp opp) testIndestructibleBearBSir opp opp
  let g0 := addToHand (addToHand (addToHand (addToHand g0 carom me) burnFromWithin me) testMurderSir me) testShrinkKillSir me
  let g0 := withBlackMana (withRedMana (withWhiteMana g0 me 2) me 2) me 4
  let bearAId := (namedPermanent g0 "Iron Bear SIR").id
  let bearBId := (namedPermanent g0 "Steel Bear SIR").id
  let cm := handCardNamed g0 me "Carom"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 me (.cast cm.id)) me (.target (.permanent bearAId))) me (.target (.permanent bearBId))) me .pay) 40
  let bfw := handCardNamed g1 me "Burn from Within"
  let g2 := Idle.settle (mustApply (mustApply (mustApply (mustApply g1 me (.cast bfw.id)) me (.chooseX 1)) me (.target (.permanent bearAId))) me .pay) 40
  let aStillInd := g2.hasSimpleKeyword (namedPermanent g2 "Iron Bear SIR") .indestructible &&
    (namedPermanent g2 "Iron Bear SIR").status.damage == 0
  let bLostInd := !(g2.hasSimpleKeyword (namedPermanent g2 "Steel Bear SIR") .indestructible) &&
    (namedPermanent g2 "Steel Bear SIR").status.damage == 1
  -- Murder kills B -> B is exiled instead of dying!
  let m := handCardNamed g2 me "Murder SIR"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 me (.cast m.id)) me (.target (.permanent bearBId))) me .pay) 40
  -- -2/-2 kills A (0 toughness bypasses indestructible) -> A goes to graveyard, NOT exile!
  let g3 := withBlackMana g3 me 1
  let disf := handCardNamed g3 me "Disfigure SIR"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 me (.cast disf.id)) me (.target (.permanent bearAId))) me .pay) 40
  aStillInd && bLostInd &&
    (g4.objects.any fun o => o.name == "Steel Bear SIR" && o.zone == .exile) &&
    (g4.objects.any fun o => o.name == "Iron Bear SIR" && o.zone == .graveyard opp)

/-! ### 6. Declaration in Stone (15164, 15180, 15207, 15231) -/

#guard
  -- Rulings 15164, 15180, 15231: Targeting a Grizzly Bears also exiles a hexproof Grizzly Bears
  -- AND a token Grizzly Bears (same controller), does NOT exile a noncreature artifact named
  -- Grizzly Bears or a face-down creature, and opponent investigates only for the 2 nontoken creatures!
  let g0 := addPermanent (addPermanent (addPermanent sirMain grizzlyBears opp opp) testHexproofBearSir opp opp) testNoncreatureBearSir opp opp
  let (g0, _) := g0.createToken opp { grizzlyBears with isToken := true }
  let (g0, fdObj) := g0.allocObject grizzlyBears opp .battlefield (some opp) { faceDown := true, summoningSick := false }
  let _ := fdObj
  let g0 := withWhiteMana (addToHand g0 declarationInStone me) me 2
  let nonHexBear := (g0.battlefield.find? fun o => o.name == "Grizzly Bears" && !o.printed.isToken && !o.status.faceDown && g0.isCreature o && !g0.hasKeyword o (fun | .hexproof _ => true | _ => false)).get!
  let dis := handCardNamed g0 me "Declaration in Stone"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast dis.id)) me (.target (.permanent nonHexBear.id))) me .pay) 40
  let clues := g1.battlefield.filter fun o => g1.controlledBy o opp && g1.hasSubtype o .clue
  let remArtifacts := g1.battlefield.filter fun o => o.name == "Grizzly Bears" && g1.isArtifact o && !g1.isCreature o
  let remFaceDown := g1.battlefield.filter fun o => o.status.faceDown
  clues.size == 2 && remArtifacts.size == 1 && remFaceDown.size == 1 &&
    (g1.creaturesControlledBy opp).size == 1

#guard
  -- Ruling 15207: if target creature becomes illegal before Declaration in Stone resolves,
  -- nothing is exiled (even other same-name creatures).
  let g0 := addPermanent (addPermanent sirMain grizzlyBears opp opp) grizzlyBears opp opp
  let g0 := withWhiteMana (addToHand g0 declarationInStone me) me 2
  let g0 := withBlueMana (addToHand g0 testUnsummonSir opp) opp 1
  let b0 := (g0.creaturesControlledBy opp)[0]!
  let dis := handCardNamed g0 me "Declaration in Stone"
  let g1 := mustApply (mustApply (mustApply g0 me (.cast dis.id)) me (.target (.permanent b0.id))) me .pay
  let g2 := mustApply g1 me .pass
  let uns := handCardNamed g2 opp "Unsummon SIR"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 opp (.cast uns.id)) opp (.target (.permanent b0.id))) opp .pay) 40
  (g3.creaturesControlledBy opp).size == 1 &&
    (g3.battlefield.filter fun o => g3.hasSubtype o .clue).isEmpty

#guard
  -- Melded permanent (CR 713.8): exiling Brisela, Voice of Nightmares with Declaration in Stone
  -- puts both Bruna and Gisela into exile but counts as 1 nontoken permanent -> exactly 1 Clue!
  let g0 := addPermanent (addPermanent sirMain brunaTheFadingLight me me) giselaTheBrokenBlade me me
  let gMeld := Idle.settle (skipTo g0 .end 60) 40
  let meldedOk := onBattlefield gMeld "Brisela, Voice of Nightmares"
  let gMain := skipTo (skipTo gMeld .upkeep 60) .precombatMain 80
  let gMain := if gMain.activePlayer == me then gMain else skipTo (skipTo gMain .upkeep 60) .precombatMain 80
  let g1 := withWhiteMana (addToHand gMain declarationInStone me) me 2
  let briselaId := (namedPermanent g1 "Brisela, Voice of Nightmares").id
  let dis := handCardNamed g1 me "Declaration in Stone"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 me (.cast dis.id)) me (.target (.permanent briselaId))) me .pay) 40
  let clues := g2.battlefield.filter fun o => g2.controlledBy o me && g2.hasSubtype o .clue
  meldedOk && !onBattlefield g2 "Brisela, Voice of Nightmares" &&
    (g2.objects.any fun o => o.name == "Bruna, the Fading Light" && o.zone == .exile) &&
    (g2.objects.any fun o => o.name == "Gisela, the Broken Blade" && o.zone == .exile) &&
    clues.size == 1

/-! ### 7. Invasive Surgery (15230) -/

#guard
  -- Ruling 15230: countering your own sorcery puts it in your graveyard BEFORE checking Delirium,
  -- reaching 4 card types (Creature, Artifact, Enchantment + Sorcery) and exiling same-name copies!
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard sirMain grizzlyBears me) testArtifactSir me) testEnchantmentSir me
  let g0 := addToLibraryTop (addToHand (addToHand (addToHand g0 testSorcerySir me) testSorcerySir me) invasiveSurgery me) testSorcerySir me
  let g0 := withBlueMana g0 me 3
  let s1 := handCardNamed g0 me "Blank Sorcery SIR"
  let g1 := mustApply (mustApply g0 me (.cast s1.id)) me .pay
  let inv := handCardNamed g1 me "Invasive Surgery"
  let stackSorceryId := g1.stack[0]!.objectId
  let g2 := stepToChoiceSirT (mustApply (mustApply (mustApply g1 me (.cast inv.id)) me (.target (.card stackSorceryId))) me .pay) 30
  -- Delirium triggered search of graveyard, hand, and library for "Blank Sorcery SIR"!
  let allCands := match g2.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates | _ => #[]
  let g3 := Idle.settle (mustApply g2 me (.choosePermanents allCands)) 40
  allCands.size == 3 && (g3.objects.filter fun o => o.name == "Blank Sorcery SIR" && o.zone == .exile).size == 3

/-! ### 8. Pick the Brain (15211) -/

#guard
  -- Pick the Brain with Delirium exiles chosen nonland card and searches GY/hand/library for copies
  -- (and does NOT exile unrelated revealed cards like Plains!).
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard sirMain grizzlyBears me) testArtifactSir me) testEnchantmentSir me) testSorcerySir me
  let g0 := addToLibraryTop (addToGraveyard (addToHand (addToHand (addToHand g0 testZombie22Sir opp) testZombie22Sir opp) plains opp) testZombie22Sir opp) testZombie22Sir opp
  let g0 := withBlackMana (addToHand g0 pickTheBrain me) me 3
  let ptb := handCardNamed g0 me "Pick the Brain"
  let g1 := stepToChoiceSirT (mustApply (mustApply (mustApply g0 me (.cast ptb.id)) me (.target (.player opp))) me .pay) 30
  let firstZom := (handCardNamed g1 opp "Walking Corpse SIR").id
  let g2 := stepToChoiceSirT (mustApply g1 me (.choosePermanents #[firstZom])) 30
  let srchCands := match g2.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates | _ => #[]
  let g3 := Idle.settle (mustApply g2 me (.choosePermanents srchCands)) 40
  srchCands.size == 3 &&
    (g3.objects.filter fun o => o.name == "Walking Corpse SIR" && o.zone == .exile).size == 4 &&
    (g3.handObjects opp).any (fun o => o.name == "Plains")

#guard
  -- Ruling 15211: opponent has only lands in hand (no nonland card), and you have Delirium ->
  -- you still search and shuffle opponent's library!
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard sirMain grizzlyBears me) testArtifactSir me) testEnchantmentSir me) testSorcerySir me
  let g0 := addToHand g0 plains opp
  let g0 := withBlackMana (addToHand g0 pickTheBrain me) me 3
  let evBefore := g0.events.size
  let ptb := handCardNamed g0 me "Pick the Brain"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast ptb.id)) me (.target (.player opp))) me .pay) 40
  let shufRecorded := (g1.events.extract evBefore g1.events.size).any fun e =>
    match e.change with
    | .rules (.player (.shuffled q _)) => q == opp
    | _ => false
  shufRecorded && (g1.handObjects opp).any (fun o => o.name == "Plains")

/-! ### 9. Nahiri's Wrath (15213, 15217, 15219, 15238, 15251, 15279) -/

#guard
  -- Rulings 15219, 15251: discard Fireball SIR ({X}{R}, MV 1 with X=0) and Hill Giant (MV 4)
  -- -> total MV = 5 dealt to EACH of 2 target creatures (undivided).
  let g0 := addPermanent (addPermanent sirMain crawWurm opp opp) rumblingBaloth opp opp
  let g0 := addToHand (addToHand (addToHand g0 nahirisWrath me) testXCardSir me) hillGiant me
  let g0 := withRedMana g0 me 3
  let nw := handCardNamed g0 me "Nahiri's Wrath"
  let cwId := (namedPermanent g0 "Craw Wurm").id
  let rbId := (namedPermanent g0 "Rumbling Baloth").id
  let fbId := (handCardNamed g0 me "Fireball SIR").id
  let hgId := (handCardNamed g0 me "Hill Giant").id
  let g1 := mustApply (mustApply (mustApply g0 me (.cast nw.id)) me (.chooseX 2)) me (.targets #[.permanent cwId, .permanent rbId])
  let g2 := mustApply g1 me .pay
  let g3 := Idle.settle (mustApply g2 me (.choosePermanents #[fbId, hgId])) 40
  !onBattlefield g3 "Craw Wurm" && !onBattlefield g3 "Rumbling Baloth"

#guard
  -- Ruling 15213: casting Nahiri's Wrath without paying its mana cost still lets you choose X
  -- and discard X cards!
  let g0 := addPermanent sirMain rumblingBaloth opp opp
  let g0 := addToHand (addToHand (addToHand g0 testFreeCastSorcerySir me) nahirisWrath me) hillGiant me
  let g0 := withBlueMana g0 me 1
  let fc := handCardNamed g0 me "Free Cast SIR"
  let g1 := stepToChoiceSirT (mustApply (mustApply g0 me (.cast fc.id)) me .pay) 30
  let nwId := (handCardNamed g1 me "Nahiri's Wrath").id
  let rbId := (namedPermanent g1 "Rumbling Baloth").id
  let hgId := (handCardNamed g1 me "Hill Giant").id
  let g2 := mustApply (mustApply (mustApply g1 me (.cast nwId)) me (.chooseX 1)) me (.targets #[.permanent rbId])
  let g3 := Idle.settle (mustApply g2 me (.choosePermanents #[hgId])) 40
  !onBattlefield g3 "Rumbling Baloth"

#guard
  -- Ruling 15238: discarding a Madness card (Voldaren Pariah, MV 5) and casting it from
  -- exile BEFORE Nahiri's Wrath resolves still adds its MV 5 to Nahiri's Wrath's damage!
  let g0 := addPermanent sirMain crawWurm opp opp
  let g0 := addToHand (addToHand g0 nahirisWrath me) voldarenPariah me
  let g0 := withRedMana g0 me 3
  let nw := handCardNamed g0 me "Nahiri's Wrath"
  let cwId := (namedPermanent g0 "Craw Wurm").id
  let vpId := (handCardNamed g0 me "Voldaren Pariah").id
  let g1 := mustApply (mustApply (mustApply g0 me (.cast nw.id)) me (.chooseX 1)) me (.targets #[.permanent cwId])
  let g2 := mustApply g1 me .pay
  let g3 := withBlackMana (stepToChoiceSirT (mustApply g2 me (.choosePermanents #[vpId])) 30) me 3
  -- Cast Voldaren Pariah for its madness cost {B}{B}{B} while Nahiri's Wrath is on the stack!
  let g4 := Idle.settle (mustApply (mustApply g3 me .accept) me .pay) 50
  onBattlefield g4 "Voldaren Pariah" && !onBattlefield g4 "Craw Wurm"

#guard
  -- Ruling 15217: copying Nahiri's Wrath on the stack deals the same discarded-total-MV damage!
  let g0 := addPermanent (addPermanent sirMain crawWurm opp opp) rumblingBaloth opp opp
  let g0 := addToHand (addToHand (addToHand g0 nahirisWrath me) hillGiant me) testCopySpellSir me
  let g0 := withRedMana g0 me 3
  let nw := handCardNamed g0 me "Nahiri's Wrath"
  let cwId := (namedPermanent g0 "Craw Wurm").id
  let rbId := (namedPermanent g0 "Rumbling Baloth").id
  let hgId := (handCardNamed g0 me "Hill Giant").id
  let g1 := mustApply (mustApply (mustApply g0 me (.cast nw.id)) me (.chooseX 1)) me (.targets #[.permanent cwId])
  let g2 := mustApply g1 me .pay
  let g3 := withBlueMana (mustApply g2 me (.choosePermanents #[hgId])) me 2
  let nwStackId := g3.stack[0]!.objectId
  let tc := handCardNamed g3 me "Twincast SIR"
  let g4 := stepToChoiceSirT (mustApply (mustApply (mustApply g3 me (.cast tc.id)) me (.target (.card nwStackId))) me .pay) 30
  -- Retarget copy to Rumbling Baloth (4 toughness -> killed by copy's 4 damage!)
  let g5 := Idle.settle (mustApply g4 me (.choosePermanents #[rbId])) 40
  !onBattlefield g5 "Craw Wurm" && !onBattlefield g5 "Rumbling Baloth"

#guard
  -- Escape via Underworld Breach + Ruling 15279:
  -- Escaping Nahiri's Wrath exiles three MV 2 cards from graveyard and discards one MV 1 card
  -- (Shock). Nahiri's Wrath must sum ONLY the discarded card (1 damage, NOT 7 damage!), so opp's
  -- 2/2 Grizzly Bears survives with 1 damage marked; also cannot target the same creature twice (15279).
  let g0 := addPermanent (addPermanent sirMain underworldBreach me me) grizzlyBears opp opp
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g0 nahirisWrath me) grizzlyBears me) grizzlyBears me) grizzlyBears me
  let g0 := withRedMana (addToHand (addToHand g0 shock me) plains me) me 3
  let nwGy := namedGraveyardCard g0 me "Nahiri's Wrath"
  let escExiles := (g0.player me).graveyard.filter (· != nwGy.id)
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let shId := (handCardNamed g0 me "Shock").id
  -- Ruling 15279: cannot target the same creature twice.
  let dupTargetRejected :=
    !((mustApply (mustApply g0 me (.cast nwGy.id)) me (.chooseX 2)).apply me (.targets #[.permanent bearId, .permanent bearId])).isOk
  -- Now escape Nahiri's Wrath with X = 1, paying Escape (exile 3 MV 2 cards) + additional discard (MV 1 Shock).
  let g1 := mustApply (mustApply (mustApply (mustApply g0 me (.cast nwGy.id)) me (.chooseX 1)) me (.targets #[.permanent bearId])) me .pay
  let payCostPicks (cur : Game) : Game :=
    let step1 :=
      match cur.pending with
      | .resolutionChoice p (.payProposalCost _ (.costPicks picks _)) =>
        match (picks[0]? : Option CostPick) with
        | some (.custom (.discard ..)) => mustApply cur p (.choosePermanents #[shId])
        | some (.custom (.exile ..)) => mustApply cur p (.choosePermanents escExiles)
        | _ => cur
      | _ => cur
    match step1.pending with
    | .resolutionChoice p (.payProposalCost _ (.costPicks picks _)) =>
      match (picks[0]? : Option CostPick) with
      | some (.custom (.discard ..)) => mustApply step1 p (.choosePermanents #[shId])
      | some (.custom (.exile ..)) => mustApply step1 p (.choosePermanents escExiles)
      | _ => step1
    | _ => step1
  let g2 := Idle.settle (payCostPicks g1) 40
  let oppBearSurvives := (g2.findObject? bearId).any fun o => o.isOnBattlefield && o.status.damage == 1
  let exiledThree := (g2.objects.filter fun o => o.owner == me && o.name == "Grizzly Bears" && o.zone == .exile).size == 3
  let discardedShock := g2.objects.any fun o => o.owner == me && o.name == "Shock" && o.zone == .graveyard me
  dupTargetRejected && oppBearSurvives && exiledThree && discardedShock

/-! ### 10. Sorin, Grim Nemesis — 2HG highest team life total (15227) -/

#guard
  let g0 := insertObject sir2hg sorinGrimNemesis ⟨0⟩ .battlefield (some ⟨0⟩) { counters := #[(.loyalty, 9)] }
  let sorinId := (namedPermanent g0 "Sorin, Grim Nemesis").id
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate sorinId 2)) 40
  -- Starting 2HG team life is 30 -> creates 30 Vampire Knight tokens (not 120!).
  let vamps := g1.battlefield.filter fun o => g1.controlledBy o ⟨0⟩ && g1.hasSubtype o .vampire && g1.hasSubtype o .knight
  vamps.size == 30

/-! ### 11. Permeating Mass (15161, 15163, 15184, 15252) -/

#guard
  -- Rulings 15161, 15184, 15252: Permeating Mass (1/3) blocked by Craw Wurm (6/4) that had Giant Growth (+3/+3 -> 9/7).
  -- Permeating Mass dies to lethal combat damage, yet its trigger still resolves turning Craw Wurm into
  -- a copy of Permeating Mass (base 1/3 + Giant Growth +3/+3 = 4/6, survives with 1 damage marked)!
  let g0 := addPermanent (addPermanent sirMain permeatingMass me me) crawWurm opp opp
  let g0 := withGreenMana (addToHand g0 giantGrowth opp) opp 1
  let cwId := (namedPermanent g0 "Craw Wurm").id
  let g1 := mustApply g0 me .pass
  let gg := handCardNamed g1 opp "Giant Growth"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 opp (.cast gg.id)) opp (.target (.permanent cwId))) opp .pay) 30
  let g3 := passBoth (skipTo g2 .beginningOfCombat 80)
  let pmId := (namedPermanent g3 "Permeating Mass").id
  let g4 := mustApply g3 me (.declareAttackers #[pmId])
  let g5 := mustApply (passBoth g4) opp (.declareBlockers #[(cwId, pmId)])
  let g6 := Idle.settle (skipTo g5 .postcombatMain 80) 40
  let copyPerm := (g6.findObject? cwId).get!
  !(g6.battlefield.any fun o => g6.name o == "Craw Wurm") && copyPerm.isOnBattlefield &&
    g6.name copyPerm == "Permeating Mass" &&
    g6.power copyPerm == 4 && g6.toughness copyPerm == 6

#guard
  -- Ruling 15163: a 3/5 creature that took 2 damage earlier (Shock) + 1 damage from Permeating Mass = 3 damage marked
  -- dies immediately to SBA after becoming a 1/3 copy of Permeating Mass!
  let toughWall : CardDef := fromOracle [
    "Stone Wall SIR",
    "{2}{W}",
    "Creature — Wall",
    "0/5"
  ]
  let g0 := addPermanent (addPermanent sirMain permeatingMass me me) toughWall opp opp
  let g0 := withRedMana (addToHand g0 shock me) me 1
  let wallId := (namedPermanent g0 "Stone Wall SIR").id
  let sh := handCardNamed g0 me "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast sh.id)) me (.target (.permanent wallId))) me .pay) 30
  let g2 := passBoth (skipTo g1 .beginningOfCombat 80)
  let pmId := (namedPermanent g2 "Permeating Mass").id
  let g3 := mustApply g2 me (.declareAttackers #[pmId])
  let g4 := mustApply (passBoth g3) opp (.declareBlockers #[(wallId, pmId)])
  let g5 := Idle.settle (skipTo g4 .postcombatMain 80) 40
  !((g5.findObject? wallId).any (·.isOnBattlefield))

/-! ### 12. Prized Amalgam (15160, 15244) -/

#guard
  -- Ruling 15160: casting Voldaren Pariah via Madness casts it from EXILE, not graveyard,
  -- so Prized Amalgam in your graveyard does NOT trigger!
  let g0 := addToGraveyard (addPermanent sirMain testDiscardOutletSir me me) prizedAmalgam me
  let g0 := withBlackMana (addToHand g0 voldarenPariah me) me 3
  let outletId := (namedPermanent g0 "Discard Outlet SIR").id
  let vpId := (handCardNamed g0 me "Voldaren Pariah").id
  let g1 := stepToChoiceSirT (mustApply (mustApply g0 me (.activate outletId 0)) me (.discard vpId)) 30
  let g2 := Idle.settle (mustApply (mustApply g1 me .accept) me .pay) 40
  let g3 := Idle.settle (skipTo g2 .end 60) 40
  onBattlefield g3 "Voldaren Pariah" && !onBattlefield g3 "Prized Amalgam"

#guard
  -- Returning a creature from your graveyard (via Ever After) triggers Prized Amalgam in your
  -- graveyard, returning it tapped at the beginning of the next end step!
  let g0 := addToGraveyard (addToGraveyard sirMain prizedAmalgam me) testColorlessCreatureSir me
  let g0 := withBlackMana (addToHand g0 everAfter me) me 6
  let golemGy := namedGraveyardCard g0 me "Iron Golem SIR"
  let ea := handCardNamed g0 me "Ever After"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast ea.id)) me (.targets #[.card golemGy.id])) me .pay) 40
  -- Ruling 15199: Iron Golem SIR becomes purely black (not colorless) + Zombie, and Ever After goes to bottom of library!
  let golemBf := namedPermanent g1 "Iron Golem SIR"
  let golemOk := g1.colors golemBf == ColorSet.singleton .black && g1.hasSubtype golemBf .zombie
  let eaBottom := (g1.player me).library[0]?.any fun id => (g1.object! id).name == "Ever After"
  let g2 := Idle.settle (skipTo g1 .end 60) 40
  let paBf := (g2.battlefield.find? fun o => o.name == "Prized Amalgam")
  golemOk && eaBottom && paBf.any (·.status.tapped)

/-! ### 13. Relentless Dead (15246, 15284) -/

#guard
  -- Relentless Dead dies -> pay {B} to return itself to hand AND pay {X} (=2) to return
  -- Walking Corpse SIR (MV 2 Zombie) from graveyard to battlefield!
  let g0 := addToGraveyard (addPermanent sirMain relentlessDead me me) testZombie22Sir me
  let g0 := withBlackMana (addToHand g0 testMurderSir me) me 6
  let rdId := (namedPermanent g0 "Relentless Dead").id
  let zomGyId := (namedGraveyardCard g0 me "Walking Corpse SIR").id
  let m := handCardNamed g0 me "Murder SIR"
  let g1 := mustApply (mustApply (mustApply g0 me (.cast m.id)) me (.target (.permanent rdId))) me .pay
  -- Step until trigger ordering / target / pay prompts; handle cleanly.
  let g2 := applyIdle (applyIdle g1)
  -- Order triggers or choose target for second dies trigger, then pay {B} and {2}.
  let rec stepRd (cur : Game) : Nat → Game
    | 0 => cur
    | n + 1 =>
      if cur.stack.isEmpty && cur.pending == .none && !cur.hasWaitingTriggers then cur
      else
        match cur.pending with
        | .chooseTargets p =>
          stepRd (mustApply cur p (.target (.card zomGyId))) n
        | .chooseTriggerToStack p =>
          stepRd (mustApply cur p (.stackTriggers #[0, 1])) n
        | .resolutionChoice p (.chooseOption (.payManaX ..)) =>
          stepRd (mustApply cur p (.chooseX 2)) n
        | .resolutionChoice p (.chooseBool ..) =>
          stepRd (mustApply cur p .accept) n
        | .activateManaAbilities p =>
          stepRd (mustApply cur p .pay) n
        | _ => stepRd (applyIdle cur) n
  let g3 := stepRd g2 60
  (g3.handObjects me).any (fun o => o.name == "Relentless Dead") &&
    onBattlefield g3 "Walking Corpse SIR"

/-! ### 14. Assembled Alphas (15260, 15261) -/

#guard
  -- Rulings 15260, 15261: Assembled Alphas attacks, blocked by Grizzly Bears; opponent bounces Grizzly Bears
  -- before Assembled Alphas's pre-combat-damage trigger resolves -> opponent STILL takes 3 damage!
  let g0 := addPermanent (addPermanent sirMain assembledAlphas me me) grizzlyBears opp opp
  let g0 := withBlueMana (addToHand g0 testUnsummonSir opp) opp 1
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let aaId := (namedPermanent g1 "Assembled Alphas").id
  let bearId := (namedPermanent g1 "Grizzly Bears").id
  let g2 := mustApply g1 me (.declareAttackers #[aaId])
  let g3 := mustApply (passBoth g2) opp (.declareBlockers #[(bearId, aaId)])
  let g4 := mustApply g3 me .pass
  let uns := handCardNamed g4 opp "Unsummon SIR"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 opp (.cast uns.id)) opp (.target (.permanent bearId))) opp .pay) 40
  !onBattlefield g5 "Grizzly Bears" && (g5.player opp).life == 17

/-! ### 15. Dark Salvation (15208, 15281, 15287) -/

#guard
  -- Ruling 15287: cast Dark Salvation with X = 0 targeting P0 and opp's Grizzly Bears while P0
  -- controls 2 Zombies -> kills Grizzly Bears (-2/-2) without creating any Zombies!
  let g0 := addPermanent (addPermanent (addPermanent sirMain testZombie22Sir me me) testZombie22Sir me me) grizzlyBears opp opp
  let g0 := withBlackMana (addToHand g0 darkSalvation me) me 1
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let ds := handCardNamed g0 me "Dark Salvation"
  let g1 := mustApply (mustApply (mustApply g0 me (.cast ds.id)) me (.chooseX 0)) me (.target (.player me))
  let g2 := Idle.settle (mustApply (mustApply g1 me (.targets #[.permanent bearId])) me .pay) 40
  !onBattlefield g2 "Grizzly Bears" && (g2.creaturesControlledBy me).size == 2

#guard
  -- Ruling 15208: if targeted creature becomes illegal, targeted player still gets X Zombie tokens!
  let g0 := addPermanent sirMain grizzlyBears opp opp
  let g0 := withBlackMana (addToHand g0 darkSalvation me) me 5
  let g0 := withBlueMana (addToHand g0 testUnsummonSir opp) opp 1
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let ds := handCardNamed g0 me "Dark Salvation"
  let g1 := mustApply (mustApply (mustApply g0 me (.cast ds.id)) me (.chooseX 2)) me (.target (.player me))
  let g2 := mustApply (mustApply g1 me (.targets #[.permanent bearId])) me .pay
  let g3 := mustApply g2 me .pass
  let uns := handCardNamed g3 opp "Unsummon SIR"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 opp (.cast uns.id)) opp (.target (.permanent bearId))) opp .pay) 40
  (g4.battlefield.filter fun o => g4.controlledBy o me && g4.hasSubtype o .zombie).size == 2

/-! ### 16. Epiphany at the Drownyard (15270) -/

#guard
  -- Ruling 15270: X = 0 reveals 1 card; P0 puts it in Pile 1 (Pile 2 empty); opp chooses Pile 2
  -- (decline -> empty pile to hand, 1-card pile to graveyard)!
  let g0 := addToLibraryTop sirMain crawWurm me
  let g0 := withBlueMana (addToHand g0 epiphanyAtTheDrownyard me) me 1
  let ep := handCardNamed g0 me "Epiphany at the Drownyard"
  let g1 := stepToChoiceSirT (mustApply (mustApply (mustApply g0 me (.cast ep.id)) me (.chooseX 0)) me .pay) 30
  let cwId := match g1.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates[0]! | _ => ⟨0⟩
  let g2 := stepToChoiceSirT (mustApply g1 me (.choosePermanents #[cwId])) 30
  -- Opp declines Pile 1 -> chooses empty Pile 2 for P0's hand; Craw Wurm goes to P0's graveyard.
  let g3 := Idle.settle (mustApply g2 opp .decline) 30
  (g3.handObjects me).isEmpty && (g3.objects.any fun o => o.name == "Craw Wurm" && o.zone == .graveyard me)

/-! ### 17. Flameblade Angel (15197) -/

#guard
  -- Ruling 15197: opponent's 5/5 Trample attacks, blocked by P0's 2/2 Bear -> deals 2 to Bear
  -- and 3 to P0 simultaneously -> Flameblade Angel triggers TWICE (2 damage to opp)!
  let g0 := addPermanent (addPermanent (addPermanent sirMain flamebladeAngel me me) grizzlyBears me me) testTramplerSir opp opp
  let g1 := passBoth (skipTo (skipTo g0 .end 40) .beginningOfCombat 80)
  let trId := (namedPermanent g1 "Trampling Beast SIR").id
  let bearId := (namedPermanent g1 "Grizzly Bears").id
  let g2 := mustApply g1 opp (.declareAttackers #[trId])
  let g3 := mustApply (passBoth g2) me (.declareBlockers #[(bearId, trId)])
  let rec acceptTriggers (cur : Game) : Nat → Game
    | 0 => cur
    | n + 1 =>
      if cur.step == .postcombatMain && cur.stack.isEmpty && cur.pending == .none then cur
      else
        match cur.pending with
        | .resolutionChoice p (.chooseBool ..) => acceptTriggers (mustApply cur p .accept) n
        | .assignCombatDamage p .. => acceptTriggers (mustApply cur p (.assignCombatDamage #[])) n
        | _ => acceptTriggers (applyIdle cur) n
  let g4 := acceptTriggers g3 80
  (g4.player me).life == 17 && (g4.player opp).life == 18

/-! ### 18. Galvanic Bombardment (15172) & Take Inventory (15174) -/

#guard
  -- Rulings 15172 & 15174: the resolving spell on the stack is NOT in your graveyard yet.
  let g0 := addPermanent sirMain hillGiant opp opp
  let g0 := withBlueMana (withRedMana (addToHand (addToHand g0 galvanicBombardment me) takeInventory me) me 1) me 2
  let hgId := (namedPermanent g0 "Hill Giant").id
  let gb := handCardNamed g0 me "Galvanic Bombardment"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast gb.id)) me (.target (.permanent hgId))) me .pay) 40
  -- 2 + 0 = 2 damage (Hill Giant 3/3 survives with 2 damage marked).
  let gbOk := (g1.findObject? hgId).any fun o => o.isOnBattlefield && o.status.damage == 2
  let ti := handCardNamed g1 me "Take Inventory"
  let handBefore := (g1.handObjects me).size - 1
  let g2 := Idle.settle (mustApply (mustApply g1 me (.cast ti.id)) me .pay) 40
  -- Draws 1 + 0 = 1 card (not 2!).
  gbOk && (g2.handObjects me).size == handBefore + 1

/-! ### 19. Lone Rider (15233, 15234) & Mindwrack Demon (15237) -/

#guard
  -- Rulings 15233 & 15234: gain 4 life, lose 7 life (net -3), THEN put Lone Rider onto battlefield
  -- -> still triggers at end step and transforms into It That Rides as One!
  let g0 := withBlackMana (withWhiteMana (addToHand (addToHand sirMain testGain4LifeSir me) testLose7LifeSir me) me 1) me 1
  let g4 := handCardNamed g0 me "Gain Four SIR"
  let g1 := Idle.settle (mustApply (mustApply g0 me (.cast g4.id)) me .pay) 30
  let l7 := handCardNamed g1 me "Lose Seven SIR"
  let g2 := Idle.settle (mustApply (mustApply g1 me (.cast l7.id)) me .pay) 30
  let g3 := addPermanent g2 loneRider me me
  let g4 := Idle.settle (skipTo g3 .end 60) 40
  (g4.player me).life == 17 && onBattlefield g4 "It That Rides as One"

#guard
  -- Ruling 15237: Mindwrack Demon triggers at upkeep regardless of delirium; with <4 card types
  -- you lose 4 life at resolution, and with 4 card types you lose 0 life.
  let g0 := addPermanent sirMain mindwrackDemon me me
  let g1 := Idle.settle (skipTo (skipTo (skipTo g0 .upkeep 60) .draw 40) .upkeep 80) 40
  (g1.player me).life == 16

/-! ### 20. Noosegraf Mob (15240) & Olivia, Mobilized for War (15220) -/

#guard
  -- Ruling 15240: casting Shock triggers Noosegraf Mob (resolves BEFORE Shock -> removes
  -- 1 counter from 5 to 4 and creates a 2/2 Zombie token).
  let g0 := enterPermanent sirMain noosegrafMob me
  let g0 := withRedMana (addToHand g0 shock me) me 1
  let sh := handCardNamed g0 me "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast sh.id)) me (.target (.player opp))) me .pay) 40
  (namedPermanent g1 "Noosegraf Mob").status.counterCount .plusOnePlusOne == 4 &&
    (g1.battlefield.filter fun o => o.printed.isToken && g1.hasSubtype o .zombie).size == 1

#guard
  -- Ruling 15220: Olivia, Mobilized for War puts +1/+1 counter and Vampire permanently, while haste
  -- wears off at end of turn.
  let g0 := addPermanent sirMain oliviaMobilizedForWar me me
  let g0 := withGreenMana (addToHand (addToHand g0 grizzlyBears me) plains me) me 2
  let bearCard := handCardNamed g0 me "Grizzly Bears"
  let plId := (handCardNamed g0 me "Plains").id
  let g1 := stepToChoiceSirT (mustApply (mustApply g0 me (.cast bearCard.id)) me .pay) 40
  let g2 := Idle.settle (mustApply g1 me (.choosePermanents #[plId])) 40
  let bearNow := namedPermanent g2 "Grizzly Bears"
  let hasHasteNow := g2.hasSimpleKeyword bearNow .haste && g2.hasSubtype bearNow .vampire &&
    bearNow.status.counterCount .plusOnePlusOne == 1
  let g3 := Idle.settle (skipTo g2 .upkeep 80) 40
  let bearNext := namedPermanent g3 "Grizzly Bears"
  hasHasteNow && !g3.hasSimpleKeyword bearNext .haste && g3.hasSubtype bearNext .vampire &&
    bearNext.status.counterCount .plusOnePlusOne == 1

/-! ### 21. Shreds of Sanity (15288), Terrarion (15249),
    Bygone Bishop (15179), Curious Homunculus (15201), & Ulrich (15265) -/

#guard
  -- Ruling 15288: Shreds of Sanity cast with 0 targets still makes you discard a card and exiles itself.
  let g0 := withRedMana (addToHand (addToHand sirMain shredsOfSanity me) plains me) me 3
  let sos := handCardNamed g0 me "Shreds of Sanity"
  let plId := (handCardNamed g0 me "Plains").id
  let g1 := mustApply (mustApply (mustApply g0 me (.cast sos.id)) me .decline) me .decline
  let g2 := stepToChoiceSirT (mustApply g1 me .pay) 30
  let g3 := Idle.settle (mustApply g2 me (.choosePermanents #[plId])) 40
  (g3.handObjects me).isEmpty &&
    (g3.objects.any fun o => o.name == "Shreds of Sanity" && o.zone == .exile)

#guard
  -- Ruling 15249: Terrarion's last ability triggers no matter how it's put into a graveyard
  -- from the battlefield (destroying Terrarion triggers its draw ability).
  let g0 := addPermanent sirMain terrarion me me
  let g0 := withGreenMana (addToHand g0 testNaturalizeSir me) me 2
  let tId := (namedPermanent g0 "Terrarion").id
  let nat := handCardNamed g0 me "Naturalize SIR"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast nat.id)) me (.target (.permanent tId))) me .pay) 40
  (g1.handObjects me).size == 1

#guard
  -- Ruling 15179: Casting Voldaren Pariah (MV 5, Madness {B}{B}{B}) for its madness cost
  -- does NOT change its mana value (still 5 > 3), so Bygone Bishop does NOT trigger!
  let g0 := addPermanent (addPermanent sirMain bygoneBishop me me) testDiscardOutletSir me me
  let g0 := withBlackMana (addToHand g0 voldarenPariah me) me 3
  let outletId := (namedPermanent g0 "Discard Outlet SIR").id
  let vpId := (handCardNamed g0 me "Voldaren Pariah").id
  let g1 := stepToChoiceSirT (mustApply (mustApply g0 me (.activate outletId 0)) me (.discard vpId)) 30
  let g2 := Idle.settle (mustApply (mustApply g1 me .accept) me .pay) 40
  onBattlefield g2 "Voldaren Pariah" &&
    (g2.battlefield.filter fun o => g2.hasSubtype o .clue).isEmpty

#guard
  -- Ruling 15201: Voracious Reader reduces Dark Salvation with X = 2 from {4}{B} to {3}{B}!
  let g0 := addPermanent sirMain curiousHomunculus me me
  let chId := (namedPermanent g0 "Curious Homunculus").id
  let g0 := g0.transformPermanent me (some chId)
  let g0 := withBlackMana (addToHand g0 darkSalvation me) me 4
  let ds := handCardNamed g0 me "Dark Salvation"
  let g1 := mustApply (mustApply (mustApply g0 me (.cast ds.id)) me (.chooseX 2)) me (.target (.player me))
  let g2 := Idle.settle (mustApply (mustApply g1 me .decline) me .pay) 40
  (g2.battlefield.filter fun o => g2.controlledBy o me && g2.hasSubtype o .zombie).size == 2

#guard
  -- Ruling 15265: Ulrich, Uncontested Alpha's upkeep ability does NOT transform if two different
  -- players each cast 1 spell last turn (requires a single player to cast 2+ spells).
  let g0 := addPermanent sirMain ulrichOfTheKrallenhorde me me
  let ulId := (namedPermanent g0 "Ulrich of the Krallenhorde").id
  let g0 := g0.transformPermanent me (some ulId)
  let g0 := withRedMana (withRedMana (addToHand (addToHand g0 shock me) shock opp) me 1) opp 1
  let s0 := handCardNamed g0 me "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast s0.id)) me (.target (.player opp))) me .pay) 30
  let g2 := mustApply g1 me .pass
  let s1 := handCardNamed g2 opp "Shock"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 opp (.cast s1.id)) opp (.target (.player me))) opp .pay) 30
  let g4 := Idle.settle (skipTo g3 .upkeep 60) 40
  g4.battlefield.any fun o => g4.name o == "Ulrich, Uncontested Alpha"

end Mtg.Engine.SirRulingTests.Part2
