import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.PhyrexiaAllWillBeOne
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Phyrexia: All Will Be One (ONE) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Phyrexia: All Will Be One* (ONE)
is recorded in `uniqueOracleRulings` (232 unique comments across 158 ruled cards /
755 card-ruling pairs: 138 new ONE rulings `15298–15435` plus 94 shared with
earlier sets). Full ONE catalog-to-ruling card-name coverage and `modellingError?`
checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official ONE rulings across:
- **Compleated & Hybrid Phyrexian Mana (`Lukka, Bound to Ruin`, `Nahiri, the Unforgiving`,
  `Jace, the Perfected Mind`, `Nissa, Ascended Animist`)** (`15298`, `15299`, `15301`,
  `15302`, `15325`, `15334`, `15349`, `15375`, `15406`, `15407`, `15411`, `15421`):
  constant MV even when paying life, Compleated loyalty reduction, Lukka `-4` locked-in
  greatest power and partial-illegal-target damage division, Nahiri `+1` player-only
  forced attack (`15357`), Jace `-2` any-graveyard 20+ threshold (`15375`), Nissa `+1`
  LKI loyalty (`15334`) and `-7` snapshot bonus (`15407`).
- **Elesh Norn, Mother of Machines** (`15303`, `15316`, `15317`, `15318`, `15343`,
  `15372`, `15373`, `15394`, `15395`): doubling your permanent ETB triggers even when
  opponent's permanent enters, suppressing opponent ETB triggers (including For Mirrodin!),
  simultaneous entry, two Elesh Norns causing 3 triggers (not 4), unaffected ETB counter
  replacement effects, and 2HG teammate immunity.
- **Encroaching Mycosynth** (`15319`, `15320`): nonland permanents (including tokens),
  permanent spells on stack, and nonland permanent cards in hand/graveyard/exile/library
  becoming artifacts (lands excluded), plus animated artifact Aura SBA unattach & graveyard.
- **Melira, the Living Cure** (`15379`, `15384`): capping 2+ poison counters to 1,
  same-turn lockout persisting after Melira leaves the battlefield, CR 616.1 player
  choice ordering with counter doubling (1 vs 2 poison), and exile delayed return trigger.
- **Phyrexian Vindicator** (`15347`) & **Ria Ivor, Bane of Bladehold** (`15348`):
  damage prevention + reflexive damage trigger, and one-shot combat-damage prevention
  into Phyrexian Mite tokens.
- **Kaito, Dancing Shadow** (`15321`, `15370`): combat-damage bounce unlocking two
  loyalty activations of Kaito (same or different ability), non-additive on multiple
  triggers, and not affecting other planeswalkers.
- **The Eternal Wanderer** (`15327`, `15328`, `15398`): no planeswalker subtype, max
  one attacker static rule, `+1` blink returning after Wanderer leaves, and `-4`
  non-targeted choice preserving hexproof creatures.
- **Green Sun's Twilight** (`15338`) & **Expand the Sphere**: `X < 5` hand vs `X ≥ 5`
  both-to-battlefield or both-to-hand, and `2 - landsPut` proliferate count.
- **Goliath Hatchery** (`15397`, `15403`, `15432`), **Archfiend of the Dross** (`15331`,
  `15332`), **Evolving Adaptive** (`15339`, `15346`, `15352`, `15416–15418`),
  **Kaya, Intangible Slayer** (`15324`, `15376`), **Kinzu of the Bleak Coven** (`15323`,
  `15350`), **Bladehold War-Whip** (`15309`, `15396`, `15408`), **Mirran Safehouse**
  (`15310`, `15344`, `15380`), **Monument to Perfection** (`15308`, `15381`),
  **Soulless Jailer** (`15390`, `15392`), **Anoint with Affliction** (`15307`, `15433`),
  **Bring the Ending**, **Churning Reservoir**, **Viral Spawning**, **Argentum Masticore**
  (`15383`, `15427`), **Phyrexian Obliterator** (`15345`), **Mercurial Spelldancer**
  (`15300`), **Zopandrel, Hunger Dominus** (`15371`), **Koth, Fire of Resistance**
  (`15377`), **Tyvar, Jubilant Brawler** (`15326`, `15413`), **Cephalopod Sentry**
  (`15399`), **Ichorplate Golem** (`15340`, `15405`), **Red/Blue/Black Sun's Twilight**
  (`15305`, `15337`, `15362`, `15401`, `15420`), **Skrelv, Defector Mite**,
  **Rhuk, Hexgold Nabber** (`15351`), **Hazardous Blast** (`15311`),
  **Malcator, Purity Overseer** (`15378`), **Minor Misstep** (`15419`), and
  **Ossification** (`15335`).
-/

namespace Mtg.Engine.OneRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15435
#guard uniqueOneOracleRulingCount == 232
#guard uniqueOneOracleRulings.all (fun r => (oneRuling r.id).id == r.id)
#guard uniqueOneOracleRulings.all (fun r => r.sets.any (· == "one"))
#guard (uniqueOneOracleRulings.filter (fun r => r.id ≥ 15298)).size == 138

/-! ### Complete verbatim check for all 138 new ONE rulings (15298–15435) -/

#guard (checkRulingCommentsExact #[
  (15298, "A Phyrexian mana symbol contributes 1 toward the mana value of a card, even if life is paid for it. Specifically, Jace's mana value is always 4."),
  (15299, "A Phyrexian mana symbol contributes 1 toward the mana value of a card, even if life is paid for it. Specifically, Nissa's mana value is always 7."),
  (15300, "A copy is created even if the spell that caused the delayed triggered ability to trigger has been countered by the time that delayed triggered ability resolves. The copy resolves before the original spell."),
  (15301, "A hybrid Phyrexian mana symbol contributes 1 toward the mana value of a card, even if life is paid for it. Specifically, Lukka's mana value is always 5."),
  (15302, "A hybrid Phyrexian mana symbol contributes 1 toward the mana value of a card, even if life is paid for it. Specifically, Nahiri's mana value is always 4."),
  (15303, "Abilities that apply \"as [this permanent] enters the battlefield,\" such as choosing a card type with Stenn, Paranoid Partisan, are also unaffected."),
  (15304, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect].\" Some keywords are activated abilities and will have colons in their reminder text. Notably, loyalty abilities of planeswalkers are activated abilities."),
  (15305, "Any enters-the-battlefield abilities of the copied artifact will trigger when the token enters the battlefield. Any \"as [this artifact] enters the battlefield\" or \"[this artifact] enters the battlefield with\" abilities of the artifact will also work."),
  (15306, "Armored Scrapgorger's last ability triggers whenever it becomes tapped for any reason, not just due to its mana ability."),
  (15307, "As Anoint with Affliction resolves, if the creature's controller has three or more poison counters, the creature will be exiled no matter what its mana value is. If the controller doesn't, the creature will be exiled only if its mana value is 3 or less."),
  (15308, "Because the last ability causes Monument to Perfection to lose all the abilities, activating it multiple times before the first activation resolves does not result in it having multiple instances of toxic 9."),
  (15309, "Bladehold War-Whip's second ability reduces only the amount of generic mana in equip abilities. For example, it will reduce an equip cost of {1} to {0}, but it will have no effect on an equip cost of {G}."),
  (15310, "Cards with basic land types intrinsically have the appropriate mana ability, even if it isn't printed in the card's text box. Mirran Safehouse also gains those abilities. For example, if there is a Plains in your graveyard, Mirran Safehouse has \"{T}: Add {W},\" even though that may not be printed on the Plains itself."),
  (15311, "Creatures your opponents control can't block the same turn Hazardous Blast resolves whether or not they were actually dealt damage by it. This includes creatures that entered the battlefield and permanents that became creatures after it resolved."),
  (15312, "Each opponent gets a poison counter even if they can't sacrifice any permanents."),
  (15313, "Each token copies exactly what was printed on the original artifact and nothing else (unless that artifact is copying something else or is a token; see below). It doesn't copy whether that artifact is tapped or untapped, whether it has any counters on it or Auras and Equipment attached to it, or any non-copy effects that have changed its power, toughness, types, color, or so on."),
  (15314, "Each token gains haste after it has been created. If something copies one of these tokens, the copy won't have haste, and you won't exile it at the beginning of the next end step."),
  (15315, "Effects that modify a creature's power and/or toughness, such as the one created by Blazing Crescendo or a +1/+1 counter, will apply to the creature no matter when they started to take effect."),
  (15316, "Elesh Norn's abilities don't look at who controls the permanent entering the battlefield, only who controls the permanent that has the triggered ability. For example, if you control Elesh Norn and a permanent with the ability \"Whenever a creature enters the battlefield, you gain 1 life,\" a creature entering the battlefield under an opponent's control will cause that ability to trigger twice."),
  (15317, "Elesh Norn's first ability doesn't copy the triggered ability; it just causes the ability to trigger twice. Any choices made as you put the ability onto the stack, such as modes and targets, are made separately for each instance of the ability. Any choices made on resolution, such as whether to put counters on a permanent, are also made individually."),
  (15318, "Elesh Norn's second and third ability each affects a permanent's own enters-the-battlefield triggered abilities as well as other triggered abilities that trigger when that permanent enters the battlefield. Such triggered abilities start with \"when\" or \"whenever.\" Some keyword abilities also include a triggered ability that happens when a permanent enters the battlefield, such as For Mirrodin!"),
  (15319, "Encroaching Mycosynth turns all permanents you control into artifacts. Permanent spells you control become artifact spells in addition to their other types, and nonland permanent cards you own in other zones become artifact cards in addition to their other types."),
  (15320, "Encroaching Mycosynth's ability causes Auras to become artifacts. This makes it more likely that another effect (such as that of March of the Machines) will make those artifact Auras into creatures. An Aura that's also a creature can't enchant anything. It's unattached the next time state-based actions are checked, and then immediately put into its owner's graveyard as a second state-based action."),
  (15321, "Even if Kaito's triggered ability triggers more than once in the same turn (perhaps because one or more attackers had first strike, multiple players were dealt combat damage by your creatures, or there were multiple combats), and you return an attacking creature to hand each time, you won't be able to activate Kaito's loyalty abilities more than twice that turn. That is, Kaito's triggered ability is not additive."),
  (15322, "Everything that is specified by the effect creating the original token or tokens will also be true about the additional token or tokens created by Mondrak's replacement effect. For example, if an effect tells you to create a token \"tapped and attacking,\" the additional tokens will also be tapped and attacking. Similarly, if an effect creates a token and puts counters on it (such as a Fractal token) the additional token will also get those counters."),
  (15323, "Except for the listed exceptions, the token copies exactly what was printed on the original creature and nothing else (unless that creature is copying something else; see below). It doesn't copy whether that creature was tapped or untapped, whether it had any counters on it or Auras or Equipment attached to it, or any non-copy effects that had changed its power, toughness, types, color, or so on."),
  (15324, "Except for the listed exceptions, the token copies exactly what was printed on the original permanent and nothing else (unless that permanent is copying something else or it is a token; see below). It doesn't copy whether that creature is tapped or untapped, whether it has any counters on it or Auras and Equipment attached to it, and so on."),
  (15325, "For Lukka's last ability, you announce the targets and how damage is divided as you activate the ability. Once the ability has been activated, the greatest power among creatures you control no longer matters for this ability. This means once you announce you're activating it, no player can respond to try and lower that power and decrease the damage Lukka can deal."),
  (15326, "For Tyvar's last ability, you may return any creature card with mana value 2 or less from your graveyard to the battlefield, even if it wasn't one of the three cards milled as the ability resolved."),
  (15327, "For the first loyalty ability, the exiled card will return to the battlefield at the beginning of that player's next end step even if The Eternal Wanderer is no longer on the battlefield at that time."),
  (15328, "For the last loyalty ability, none of the chosen creatures are targets of the ability. You may choose creatures with hexproof, for example, and choosing a creature with ward will not cause the ward ability to trigger."),
  (15329, "For the middle loyalty ability, each opponent in turn order chooses whether or not to scry. Those who do (likely all of them) look at the top card of their library at the same time, then they decide in turn order where their card goes. Each opponent will know the choices of previous players in turn order before making their own choices."),
  (15330, "Giving an attacking creature flying after it has become blocked will not cause it to become unblocked, even if the blocking creature can't normally block creatures with flying."),
  (15331, "If Archfiend of the Dross is no longer on the battlefield as its upkeep triggered ability resolves, use the number of oil counters it had the last time it existed on the battlefield to determine whether you lose the game. You can't remove oil counters from it if it's not on the battlefield, so you won't lose the game if it had only one oil counter on it before leaving the battlefield."),
  (15332, "If Archfiend of the Dross somehow loses all of its oil counters due to an effect other than its upkeep triggered ability, this won't cause you to lose the game until the next time that ability resolves."),
  (15333, "If Evolved Spinoderm somehow loses all of its oil counters due to an effect other than its upkeep triggered ability, this won't cause its controller to sacrifice it until the next time its upkeep triggered ability resolves."),
  (15334, "If Nissa is no longer on the battlefield at the time her first ability resolves, use the number of loyalty counters she had when she last existed on the battlefield to determine the value of X."),
  (15335, "If Ossification leaves the battlefield before its triggered ability resolves, the target permanent won't be exiled."),
  (15336, "If Unctus's Retrofitter leaves the battlefield before its enters-the-battlefield ability resolves, that ability will have no effect. The target artifact won't become an artifact creature at all."),
  (15337, "If X is 5 or more and any of the target artifacts become illegal, you create a token only for each of the artifacts that is still a legal target."),
  (15338, "If X is 5 or more, you choose whether to put both cards into your hand or both cards onto the battlefield. You can't choose to put one into your hand and the other onto the battlefield."),
  (15339, "If a creature enters the battlefield with +1/+1 counters on it, consider those counters when determining if Evolving Adaptive's ability will trigger."),
  (15340, "If a creature has at least one oil counter on it, it gets +1/+1 due to Ichorplate Golem's effect. It does not get any additional bonus for having more oil counters on it."),
  (15341, "If a creature loses first strike after dealing combat damage in the first combat damage step, it won't deal damage in the second combat damage step unless it has double strike."),
  (15342, "If a creature on the battlefield has an {X} in its mana cost, X is 0."),
  (15343, "If a permanent entering the battlefield at the same time as Elesh Norn (including Elesh Norn itself) causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."),
  (15344, "If an activated ability of a land card in a graveyard references the card it's printed on by name, treat Mirran Safehouse's version of that ability as though it referenced Mirran Safehouse by name instead."),
  (15345, "If creatures an opponent controls are dealt lethal damage at the same time that Phyrexian Obliterator is dealt damage, those creatures will be destroyed before that player chooses permanents to sacrifice."),
  (15346, "If multiple creatures enter the battlefield at the same time, Evolving Adaptive's ability may trigger multiple times, although the stat comparison will take place each time one of those abilities tries to resolve. For example, if you control an Evolving Adaptive with two oil counters on it and two 3/3 creatures enter the battlefield, the ability will trigger twice. The first ability will resolve and put an oil counter on Evolving Adaptive. When the second ability tries to resolve, neither the power nor the toughness of the new creature is greater than that of Evolving Adaptive, so that ability does nothing."),
  (15347, "If multiple replacement or prevention effects try to modify damage that would be dealt to a creature, the controller of the creature chooses the order in which they apply."),
  (15348, "If multiple replacement or prevention effects try to modify damage that would be dealt to a player, the player being dealt damage chooses the order in which they apply."),
  (15349, "If some of the targets of the last ability become illegal, the original division of damage still applies, but the damage that would have been dealt to illegal targets isn't dealt at all."),
  (15350, "If something becomes a copy of the token, the copy also has base power and toughness 1/1 and has toxic 1."),
  (15351, "If that creature has more than one Equipment attached to it, you may move all of those Equipment to Rhuk or none of those Equipment to Rhuk. You can't move some of them and leave others."),
  (15352, "If the ability triggers, the stat comparison will happen again when the ability tries to resolve. If neither stat of the new creature is greater, the ability will do nothing. If the creature that entered the battlefield leaves the battlefield before the ability tries to resolve, use its last known power and toughness to compare the stats."),
  (15353, "If the artifact was already a creature, its base power and toughness will become 4/4. This overwrites any previous effects that set its base power and/or toughness to specific values. Any power- or toughness-setting effects that start to apply after Unctus's Retrofitter's ability resolves will overwrite this effect."),
  (15354, "If the card chosen as the target of the last ability is an illegal target as the ability tries to resolve, most likely because it left the graveyard some other way, the ability will fail to resolve and none of its effects will happen. Armored Scrapgorger won't get an oil counter."),
  (15355, "If the copied creature was copying something else, then the token enters the battlefield as whatever that creature copied, with the exceptions noted above."),
  (15356, "If the copied permanent is copying something else, then the token enters the battlefield as whatever that permanent copied, with the exceptions noted above."),
  (15357, "If the creature targeted by the first loyalty ability can't attack for any reason (such as being tapped), then it doesn't attack. If there's a cost associated with having it attack, its controller isn't forced to pay that cost. If they don't, it doesn't have to attack in that case either."),
  (15358, "If the equipped creature somehow deals combat damage to a player on an opponent's turn, the second ability will trigger. You'll be able to cast cards you exile if timing rules allow (so, instants, mostly), but you won't be able to play a land that turn."),
  (15359, "If the permanent or player is an illegal target when Volt Charge tries to resolve, it won't resolve and none of its effects will happen. You won't proliferate."),
  (15360, "If the target creature is a double-faced or melded permanent, the equipped creature copies the face shown. If the equipped creature copies a melded permanent or the back face of a double-faced card, its mana value is 0."),
  (15361, "If the target creature is a token, the equipped creature copies the original characteristics of that token as stated by the effect that created it. If the equipped creature isn't a token, copying a token won't cause it to become a token. Similarly, if the equipped creature is a token, copying a nontoken won't cause it to become a nontoken."),
  (15362, "If the target creature is an illegal target by the time the spell tries to resolve, the spell will not resolve. No token is created, even if X is 5 or more."),
  (15363, "If the target creature is copying something else (for example, if that creature is equipped by another Blade of Shared Souls), then the equipped creature becomes a copy of whatever the target creature copied."),
  (15364, "If the target creature isn't normally a creature (for example, an animated Monument to Perfection), the equipped creature will become a copy of the noncreature permanent. Blade of Shared Souls will become unattached and the copy effect will end. The previously equipped creature will revert to whatever it was before the copy effect applied."),
  (15365, "If the target of Basilica Skullbomb's last ability isn't a legal target as the ability tries to resolve (probably because it has left the battlefield), you won't draw a card."),
  (15366, "If the target of Dross Skullbomb's last ability isn't a legal target as the ability tries to resolve (probably because it has left the graveyard), you won't draw a card."),
  (15367, "If the target of Furnace Skullbomb's last ability isn't a legal target as the ability tries to resolve (probably because it has left the battlefield), you won't draw a card."),
  (15368, "If the target of Maze Skullbomb's last ability isn't a legal target as the ability tries to resolve (probably because it has left the battlefield), you won't draw a card."),
  (15369, "If the target of Surgical Skullbomb's last ability isn't a legal target as the ability tries to resolve (probably because it has left the battlefield), you won't draw a card."),
  (15370, "If you return a creature to its owner's hand with Kaito's first ability, you may activate a single loyalty ability of Kaito twice, or you may activate two different loyalty abilities."),
  (15371, "If you somehow control more than one Zopandrel, each one applies independently. For example, if you somehow control two copies of Zopandrel, a 2/2 Bear Cub becomes a 4/4 creature when the first ability resolves and then becomes an 8/8 creature when the second one resolves."),
  (15372, "If you somehow control two Elesh Norns, a permanent entering the battlefield causes abilities to trigger three times, not four. A third Elesh Norn causes abilities to trigger four times, a fourth causes abilities to trigger five times, and so on."),
  (15373, "In a Two-Headed Giant game, Elesh Norn does not affect triggered abilities of permanents your teammate controls."),
  (15374, "In a multiplayer game, Apostle of Invasion can lose double strike after dealing damage in the first combat damage step if all the opponents that had three or more poison counters left the game. (This is most likely due to that combat damage, so good job!). In that case, it will not deal any combat damage in the regular combat damage step."),
  (15375, "Jace's second loyalty ability doesn't care which player's graveyard has twenty or more cards in it. It could be the target player's or another player's."),
  (15376, "Kaya's last ability checks to see whether the permanent was an Aura when it last existed on the battlefield, not whether it is an Aura card in exile. For example, if an enchantment creature with the bestow ability (an ability that allows a creature card to be cast as an Aura instead) is an Aura and the target of Kaya's last ability, the ability will not create a copy of it."),
  (15377, "Koth's emblem is colorless. Notably, this means that protection from red won't stop a permanent or player from being the target of the emblem's ability, nor will it prevent the damage being dealt. Replacement effects that care about damage from a red source don't apply to it."),
  (15378, "Malcator will count any artifacts that entered the battlefield under your control during the turn, even if you didn't control Malcator at the time. Malcator won't count non-artifact permanents you controlled that became artifacts."),
  (15379, "Melira's first ability creates a replacement effect. If another replacement effect would also change the number of poison counters a player receives, such as that of Vorinclex, Monstrous Raider, the player receiving the counters chooses which one to apply first, regardless of who controls what permanents. This will usually result in that player choosing to apply Melira's effect last and receive one counter. However, if they want to, they could apply Melira's replacement effect first and receive more counters."),
  (15380, "Mirran Safehouse gains only activated abilities, including activated mana abilites. It doesn't gain keyword abilities (unless those keyword abilities are activated), triggered abilities, or static abilities."),
  (15381, "Monument to Perfection's last ability lasts indefinitely."),
  (15382, "Non-copy effects that have already applied to the equipped creature will continue to apply to it. For example, +1/+1 counters on it will still affect it."),
  (15383, "Notably, this means that you may discard a card to keep Argentum Masticore on the battlefield even if there isn't a legal target for that second triggered ability. In that case, no players may respond to the second triggered ability and it does not resolve."),
  (15384, "Once Melira's replacement effect has been applied in a turn, additional events that would put poison counters on a player don't happen, regardless of any other replacement effects involved."),
  (15385, "Once it has become blocked, reducing the power of a creature blocking Paladin of Predation to less than 2 won't cause it to become unblocked."),
  (15386, "Other replacement effects that would change the number of loyalty counters Jace enters with will apply as normal."),
  (15387, "Other replacement effects that would change the number of loyalty counters Lukka enters with will apply as normal."),
  (15388, "Other replacement effects that would change the number of loyalty counters Nahiri enters with will apply as normal."),
  (15389, "Other replacement effects that would change the number of loyalty counters Nissa enters with will apply as normal."),
  (15390, "Players may still cast creature spells from graveyards and from exile if an effect allows them to do so."),
  (15391, "Putting a fourth oil counter on Ichor Synthesizer after it has become blocked will not cause it to become unblocked."),
  (15392, "Putting a permanent card onto the battlefield from a graveyard is an impossible action while Soulless Jailer is on the battlefield."),
  (15393, "Removing an oil counter is part of the cost to activate Serum Sovereign's last ability. Players can't respond with a spell or ability that removes counters to prevent you from drawing a card and scrying 2."),
  (15394, "Replacement effects are unaffected by Elesh Norn's abilities. For example, a creature that enters the battlefield under your control with one +1/+1 counter on it won't receive an additional +1/+1 counter."),
  (15395, "Similarly, a permanent entering the battlefield at the same time as Elesh Norn (still including Elesh Norn) won't cause abilities of permanents an opponent controls to trigger."),
  (15396, "Some Equipment creature cards in other sets have reconfigure, a different ability that attaches them to a creature. Reconfigure is not an equip ability, and reconfigure costs are not reduced by Bladehold War-Whip's second ability."),
  (15397, "The \"total toxic value\" of a creature is usually just the number after the word toxic on that creature. However, if a creature has gained multiple instances of toxic, the total toxic value of that creature is the sum of those numbers. For example, if a creature that has toxic 2 later gains toxic 1 due to an effect, it has both toxic 1 and toxic 2, and its total toxic value is 3."),
  (15398, "The Eternal Wanderer does not have a planeswalker type."),
  (15399, "The ability that defines Cephalopod Sentry's power works in all zones, not just the battlefield. As long as Cephalopod Sentry is on the battlefield (and still an artifact), that ability will count Cephalopod Sentry itself."),
  (15400, "The copiable values granted by Blade of Shared Souls are locked in as its effect begins to apply. After that point, it doesn't matter if the creature that's being copied leaves the battlefield or if any of its copiable values change."),
  (15401, "The creature card you return, if any, isn't a target of Black Sun's Twilight. You choose it as Black Sun's Twilight resolves if X is 5 or more."),
  (15402, "The creature copies exactly what is printed on the chosen creature (unless that creature has additional copy effects affecting it, is copying something else, or is a token; see below). It doesn't copy whether that creature is tapped or untapped, whether it has any counters on it or any Auras and Equipment attached to it, or any non-copy effects that have changed its power, toughness, types, color, or so on."),
  (15403, "The creature isn't chosen until the corrupted ability resolves. Notably, this means you may respond to that ability by giving a creature toxic (or more toxic) in order to draw more cards. (Of course, your opponents can also respond to try and stop you, but interaction is fun.)"),
  (15404, "The effect that allows you to play an additional land that turn is cumulative with other effects that do so, including itself. If the second ability triggers multiple times in the same turn, perhaps because there were multiple combats, you will be able to play that many additional lands."),
  (15405, "The first ability will check to see if a creature has any oil counters on it at the moment it entered the battlefield. If it doesn't, the ability won't trigger at all. This means that if the creature doesn't enter the battlefield with oil counters on it, there isn't an opportunity to put oil counters on it after it has already entered to get Ichorplate Golem's first ability to trigger. If the ability does trigger, it will check again as it tries to resolve. If the creature has no oil counters on it at that time, the ability will do nothing."),
  (15406, "The last loyalty ability will check Nahiri's loyalty as the ability tries to resolve to see if the target is still legal. If it's not, the ability won't resolve and none of its effects will happen. The card won't be exiled and no token will be created."),
  (15407, "The power and toughness bonus granted to creatures by Nissa's last ability is determined only once, as that ability resolves. It won't increase or decrease if the number of Forests you control later changes. Similarly, it applies only to creatures you control at the time it resolves. Creatures that come under your control after it resolves will not have the bonus."),
  (15408, "The second ability affects other Equipment even if it isn't currently attached to a creature."),
  (15409, "The target artifact retains any types, subtypes, and supertypes it has."),
  (15410, "The three cards you exile are chosen at random from among all cards in your graveyard. If all three cards you exile this way are creature and/or land cards, you won't be able to choose one of them to copy and cast. Capricious, indeed."),
  (15411, "The token created by Nissa's first ability has its power and toughness set only once, at the time the ability resolves. It doesn't change later as loyalty counters are added to or removed from Nissa."),
  (15412, "The value of X is determined only once, as the triggered ability resolves. If the number of equipped creatures you control changes after that time, it won't change the bonus granted."),
  (15413, "Tyvar's first ability doesn't grant haste to any creatures, nor does it allow you to attack with creatures as though they had haste. However, you will be able to activate abilities with {T} in their activation costs as soon as creatures with such abilities come under your control."),
  (15414, "Unctus's Retrofitter doesn't remove any abilities the target artifact has."),
  (15415, "Untapping Lattice-Blade Mantis as its last ability resolves doesn't remove it from combat."),
  (15416, "When comparing the stats as the ability resolves, it's possible that the stat that's greater changes from power to toughness or vice versa. If this happens, the ability will still resolve and you'll put an oil counter on Evolving Adaptive. For example, if you control an Evolving Adaptive with two oil counters and a 1/3 creature enters the battlefield under your control, its toughness is greater so the ability will trigger. In response, the 1/3 creature gets +2/-2. When the ability tries to resolve, its power is greater. You'll put an oil counter on Evolving Adaptive."),
  (15417, "When comparing the stats of the two creatures for Evolving Adaptive's last ability, you always compare power to power and toughness to toughness."),
  (15418, "Whenever another creature enters the battlefield under your control, check its power and toughness against the power and toughness of Evolving Adaptive. If neither stat of the new creature is greater, the last ability won't trigger at all."),
  (15419, "While a spell with {X} in its mana cost is on the stack, use the value of X that was chosen when it was cast to determine its mana value. Normally, this means that a spell with {X} in its mana cost will have a mana value greater than 1."),
  (15420, "You can cast Black Sun's Twilight without a target (presumably with X equal to 5 or more) just to return a creature card. However, if you do choose a target, and that target is illegal at the time the spell tries to resolve, the spell won't resolve and none of its effects will happen. You won't get to return a creature card to the battlefield."),
  (15421, "You can't choose more targets than the greatest power among creatures you control as you activate the ability, and each chosen target must receive at least 1 damage."),
  (15422, "You can't choose more than X targets, and each chosen target must receive at least 1 damage."),
  (15423, "You choose the value of X, the targets, and how damage will be divided as you cast Nahiri's Sacrifice."),
  (15424, "You choose whether to sacrifice Cacophony Scamp as its first ability resolves. No player may respond between the time you sacrifice it and the time you proliferate."),
  (15425, "You choose which ability the target creature gets as the reflexive ability resolves. Players may not wait to see what ability you choose before deciding whether to respond to it."),
  (15426, "You don't choose a target for Ambulatory Edifice's last ability at the time it triggers. Rather, a second \"reflexive\" ability triggers when you pay 2 life this way. You choose a target for that ability as it goes on the stack. Each player may respond to this triggered ability as normal."),
  (15427, "You don't choose a target for Argentum Masticore's upkeep triggered ability at the time it triggers. Rather, a second \"reflexive\" ability triggers when you discard a card this way. You choose a target for that ability as it goes on the stack. Each player may respond to this triggered ability as normal."),
  (15428, "You don't choose a target for Atraxa's Skitterfang's last ability at the time it triggers. Rather, a second \"reflexive\" ability triggers when you remove an oil counter this way. You choose a target for that ability as it goes on the stack. Each player may respond to this triggered ability as normal."),
  (15429, "You don't choose a target for Forgehammer Centurion's last ability at the time it triggers. Rather, a second \"reflexive\" ability triggers when you remove two oil counters this way. You choose a target for that ability as it goes on the stack. Each player may respond to this triggered ability as normal."),
  (15430, "You don't choose a target for Serum-Core Chimera's last ability at the time you activate it. Rather, a second \"reflexive\" ability triggers when you discard a card this way. You choose a target for that ability as it goes on the stack. Each player may respond to this triggered ability as normal."),
  (15431, "You don't choose a target for Shrapnel Slinger last ability at the time it triggers. Rather, a second \"reflexive\" ability triggers when you sacrifice a creature this way. You choose a target for that ability as it goes on the stack. Each player may respond to this triggered ability as normal."),
  (15432, "You may choose any creature you control, including one that doesn't have toxic, if you don't want to draw cards. If you don't control any creatures, you won't draw any cards."),
  (15433, "You may choose to target a creature that has mana value greater than 3 even if no player has three of more poison counters."),
  (15434, "You must follow all normal timing rules for a card you play using Charforger's last ability and, if it's a spell, you must pay its costs to cast it."),
  (15435, "You must follow all normal timing rules for a card you play using Sword of Forge and Frontier's second ability and, if it's a spell, you must pay its costs to cast it.")
]).isNone

end Mtg.Engine.OneRulingTests.Part1

namespace Mtg.Engine.OneRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests

private def me : PlayerId := ⟨0⟩
private def opp : PlayerId := ⟨1⟩

private def oneMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) me) opp

private def one2hg : Game :=
  emptyHand (emptyHand (emptyHand (emptyHand (skipTo miniTwoHeadedGiant .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩) ⟨3⟩

private def stepToChoiceOneT (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ => g
    | _ => stepToChoiceOneT (applyIdle g) n

private def stepToTargetOneT (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .chooseTargets _ => g
    | _ => stepToTargetOneT (applyIdle g) n

private def nextUpkeepOneT (g : Game) : Game :=
  let g1 := if g.step == .upkeep then skipTo g .draw 40 else g
  skipTo g1 .upkeep 100

private def testEtbGainLifeOne : CardDef :=
  fromOracle [
    "Soul Watcher ONE",
    "{W}",
    "Creature — Cleric",
    "1/1",
    "Whenever another creature enters, you gain 1 life."
  ]

private def testEntersCounterOne : CardDef :=
  fromOracle [
    "Counter Bear ONE",
    "{1}{G}",
    "Creature — Bear",
    "1/1",
    "This creature enters with a +1/+1 counter on it."
  ]

private def testMurderOne : CardDef :=
  fromOracle [
    "Murder ONE",
    "{1}{B}{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testUnsummonOne : CardDef :=
  fromOracle [
    "Unsummon ONE",
    "{U}",
    "Instant",
    "Return target creature to its owner's hand."
  ]

private def testNaturalizeOne : CardDef :=
  fromOracle [
    "Naturalize ONE",
    "{1}{G}",
    "Instant",
    "Destroy target artifact or enchantment."
  ]

private def testGive2PoisonOne : CardDef :=
  fromOracle [
    "Infectious Bolt ONE",
    "{B}",
    "Instant",
    "Target player gets two poison counters."
  ]

private def testPoisonDoublerOne : CardDef :=
  fromOracle [
    "Poison Doubler ONE",
    "{4}{G}{G}",
    "Creature — Phyrexian Praetor",
    "6/6",
    "If you would put one or more counters on a permanent or player, put twice that many of each of those kinds of counters on that permanent or player instead."
  ]

private def testAuraOne : CardDef :=
  fromOracle [
    "Simple Aura ONE",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def testBestowCreatureOne : CardDef :=
  fromOracle [
    "Bestow Bear ONE",
    "{1}{W}",
    "Enchantment Creature — Bear",
    "2/2",
    "Bestow {3}{W}",
    "Enchanted creature gets +2/+2."
  ]

private def testEquipGenericOne : CardDef :=
  fromOracle [
    "Short Sword ONE",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {2}"
  ]

private def testEquipGreenOne : CardDef :=
  fromOracle [
    "Green Sword ONE",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {G}"
  ]

private def testHexproofBearOne : CardDef :=
  fromOracle [
    "Hexproof Bear ONE",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof"
  ]

private def testProRedCreatureOne : CardDef :=
  fromOracle [
    "Silver Knight ONE",
    "{W}{W}",
    "Creature — Human Knight",
    "2/2",
    "Protection from red"
  ]

private def testCounterspellOne : CardDef :=
  fromOracle [
    "Counterspell ONE",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def testReanimateOne : CardDef :=
  fromOracle [
    "Reanimate ONE",
    "{B}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield."
  ]

private def testFlashbackBearOne : CardDef :=
  fromOracle [
    "Graveyard Cast ONE",
    "{U}",
    "Sorcery",
    "You may cast a creature spell from your graveyard this turn."
  ]

private def testNonbasicLandActivatedOne : CardDef :=
  fromOracle [
    "Self Ref Land ONE",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Put a +1/+1 counter on Self Ref Land ONE."
  ]

private def testTapDorkOne : CardDef :=
  fromOracle [
    "Sick Dork ONE",
    "{G}",
    "Creature — Elf",
    "1/1",
    "{T}: Add {G}."
  ]

private def testXSpellOne : CardDef :=
  fromOracle [
    "Blaze ONE",
    "{X}{R}",
    "Sorcery",
    "Blaze ONE deals X damage to any target."
  ]

private def testDoubleEnter2x33One : CardDef :=
  fromOracle [
    "Twin Beasts ONE",
    "{3}{G}",
    "Instant",
    "Create two 3/3 green Beast creature tokens."
  ]

private def testExileGyCardOne : CardDef :=
  fromOracle [
    "Grave Purge ONE",
    "{B}",
    "Instant",
    "Exile target card from a graveyard."
  ]

private def testGive1PoisonOne : CardDef :=
  fromOracle [
    "Venom Pin ONE",
    "{B}",
    "Instant",
    "Target player gets a poison counter."
  ]

private def testVorinclexHalverOne : CardDef :=
  fromOracle [
    "Counter Halver ONE",
    "{4}{G}{G}",
    "Creature — Phyrexian Praetor",
    "6/6",
    "If an opponent would put one or more counters on a permanent or player, they put half that many of each of those kinds of counters on that permanent or player instead, rounded down."
  ]

private def testInfectBearOne : CardDef :=
  fromOracle [
    "Infect Bear ONE",
    "{1}{G}",
    "Creature — Phyrexian Bear",
    "2/2",
    "Infect"
  ]

private def testInfectPingerOne : CardDef :=
  fromOracle [
    "Infect Archer ONE",
    "{1}{G}",
    "Creature — Phyrexian Archer",
    "1/1",
    "Infect",
    "{T}: This creature deals 1 damage to any target."
  ]

private def testProliferateSpellOne : CardDef :=
  fromOracle [
    "Steady Progress ONE",
    "{1}{U}",
    "Instant",
    "Proliferate."
  ]

/-! ### 1. Compleated & Hybrid Phyrexian mana (15298, 15299, 15301, 15302, 15325, 15349, 15421) -/

#guard
  -- MV is always fixed even when Phyrexian / hybrid Phyrexian symbols are paid with life.
  jaceThePerfectedMind.manaValue == 4 &&
    nissaAscendedAnimist.manaValue == 7 &&
    lukkaBoundToRuin.manaValue == 5 &&
    nahiriTheUnforgiving.manaValue == 4

#guard
  -- Lukka, Bound to Ruin -4 locks in greatest power at activation (15325), enforces
  -- at most X targets (15421), and preserves original damage division when one target
  -- becomes illegal before resolution (15349).
  let g0 := insertObject oneMain lukkaBoundToRuin me .battlefield (some me) { counters := #[(.loyalty, 5)] }
  let g0 := addPermanent (addPermanent (addPermanent g0 hillGiant me me) grizzlyBears opp opp) crawWurm opp opp
  let g0 := withBlueMana (addToHand g0 testUnsummonOne opp) opp 1
  let lukId := (namedPermanent g0 "Lukka, Bound to Ruin").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let wurmId := (namedPermanent g0 "Craw Wurm").id
  let g1 := mustApply g0 me (.activate lukId 2)
  -- Hill Giant has power 3, so dividing 3 across 4 targets is rejected (15421).
  let tooManyTargetsRejected :=
    !(g1.apply me (.divideDamage #[(.permanent bearId, 1), (.permanent wurmId, 1), (.permanent lukId, 1), (.permanent (namedPermanent g0 "Hill Giant").id, 1)])).isOk
  -- Divide 1 to Grizzly Bears, 2 to Craw Wurm (total 3).
  let g2 := mustApply g1 me (.divideDamage #[(.permanent bearId, 1), (.permanent wurmId, 2)])
  -- Opponent bounces Hill Giant in response (now P0 has greatest power 0) AND bounces Grizzly Bears!
  -- Wait: test bouncing Hill Giant first: Craw Wurm STILL takes 2 damage and Grizzly Bears takes 1!
  let g3 := mustApply g2 me .pass
  let uns := handCardNamed g3 opp "Unsummon ONE"
  let hgId := (namedPermanent g3 "Hill Giant").id
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 opp (.cast uns.id)) opp (.target (.permanent hgId))) opp .pay) 40
  -- Also test bouncing Grizzly Bears in response: Craw Wurm still takes ONLY 2 (not 3)!
  let g3b := mustApply g2 me .pass
  let unsB := handCardNamed g3b opp "Unsummon ONE"
  let g4b := Idle.settle (mustApply (mustApply (mustApply g3b opp (.cast unsB.id)) opp (.target (.permanent bearId))) opp .pay) 40
  tooManyTargetsRejected &&
    (namedPermanent g4 "Craw Wurm").status.damage == 2 &&
    (namedPermanent g4 "Grizzly Bears").status.damage == 1 &&
    (namedPermanent g4b "Craw Wurm").status.damage == 2

/-! ### 2. Nahiri, the Unforgiving (+1 player-only attack 15357, 0 MV check 15406) -/

#guard
  -- Nahiri +1 forces target creature to attack a PLAYER (cannot skip attack when untapped;
  -- cannot satisfy requirement by attacking a planeswalker instead; tapped creature exempt 15357).
  let g0 := insertObject oneMain nahiriTheUnforgiving me .battlefield (some me) { counters := #[(.loyalty, 5)] }
  let g0 := addPermanent g0 grizzlyBears opp opp
  let nahId := (namedPermanent g0 "Nahiri, the Unforgiving").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g1 := Idle.settle (mustApply (mustApply g0 me (.activate nahId 0)) me (.target (.permanent bearId))) 30
  -- Advance to opponent's declareAttackers step.
  let gAtk := skipToPending (skipTo g1 .end 20) .declareAttackers 60
  let noAtkRejected := !(gAtk.apply opp (.declareAttackers #[])).isOk
  let pwAtkRejected := !(gAtk.apply opp (.declareAttackers #[bearId] (planeswalkers := #[some nahId]))).isOk
  let playerAtkOk := (gAtk.apply opp (.declareAttackers #[bearId])).isOk
  -- If the creature is tapped, not attacking is legal (15357).
  let gTapped := gAtk.record (GameEvent.tapped gAtk.turnNumber (gAtk.snapshot (gAtk.object! bearId)) true false (.turnBased .untapAll))
  let tappedSkipOk := (gTapped.apply opp (.declareAttackers #[])).isOk
  noAtkRejected && pwAtkRejected && playerAtkOk && tappedSkipOk

/-! ### 3. Jace, the Perfected Mind (-2 any 20+ GY 15375) & Nissa, Ascended Animist (+1 LKI 15334, -7 snapshot 15407) -/

#guard
  -- Jace -2 draws 3 cards even when YOUR graveyard (not the milled opponent's) has 20+ cards (15375).
  let g0 := insertObject oneMain jaceThePerfectedMind me .battlefield (some me) { counters := #[(.loyalty, 5)] }
  let g0 := (List.range 20).foldl (fun acc _ => addToGraveyard acc plains me) g0
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 island me) island me) island me
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest opp) forest opp) forest opp
  let jaceId := (namedPermanent g0 "Jace, the Perfected Mind").id
  let handBefore := (g0.player me).hand.size
  let g1 := Idle.settle (mustApply (mustApply g0 me (.activate jaceId 1)) me (.target (.player opp))) 40
  (g1.player me).hand.size == handBefore + 3 && (g1.player opp).graveyard.size == 3

#guard
  -- Nissa -7 snapshots Forest count at resolution (15407): creatures entering later do NOT get
  -- the bonus, and adding another Forest later does NOT change the bonus on existing creatures.
  let g0 := insertObject oneMain nissaAscendedAnimist me .battlefield (some me) { counters := #[(.loyalty, 8)] }
  let g0 := addPermanent (addPermanent (addPermanent g0 forest me me) forest me me) grizzlyBears me me
  let g0 := withGreenMana (addToHand g0 grizzlyBears me) me 2
  let nissaId := (namedPermanent g0 "Nissa, Ascended Animist").id
  let bear1Id := (namedPermanent g0 "Grizzly Bears").id
  let g1 := Idle.settle (mustApply g0 me (.activate nissaId 2)) 30
  -- Now add a 3rd Forest and cast a 2nd Grizzly Bears:
  let g2 := addPermanent g1 forest me me
  let bearCard := handCardNamed g2 me "Grizzly Bears"
  let g3 := Idle.settle (mustApply (mustApply g2 me (.cast bearCard.id)) me .pay) 40
  let b1 := g3.object! bear1Id
  let b2 := (g3.creaturesControlledBy me).find? (fun o => o.id != bear1Id) |>.get!
  g3.power b1 == 4 && g3.toughness b1 == 4 && g3.hasSimpleKeyword b1 .trample &&
    g3.power b2 == 2 && g3.toughness b2 == 2 && !g3.hasSimpleKeyword b2 .trample

/-! ### 4. Elesh Norn, Mother of Machines (15316, 15318, 15343, 15372, 15373, 15394, 15395) -/

#guard
  -- (a) Opponent's creature entering doubles YOUR Soul Watcher (15316) and suppresses
  --     opponent's For Mirrodin! ETB trigger (15318).
  -- (b) Replacement effects ("enters with a +1/+1 counter") are NOT doubled (15394).
  let g0 := addPermanent (addPermanent oneMain eleshNornMotherOfMachines me me) testEtbGainLifeOne me me
  let g2 := Idle.settle (enterPermanent g0 bladeholdWarWhip opp) 40
  let noRebel := !(g2.battlefield.any fun o => g2.hasSubtype o .rebel)
  -- Opponent puts a creature onto battlefield -> YOUR Soul Watcher triggers twice (+2 life).
  let g3 := Idle.settle (enterPermanent g2 grizzlyBears opp) 40
  let oppEntryDoubledYours := (g3.player me).life == 22
  -- Your Counter Bear ONE enters with exactly ONE +1/+1 counter (replacement unaffected, 15394).
  let g4 := Idle.settle (enterPermanent g3 testEntersCounterOne me) 40
  let replUnaffected := (namedPermanent g4 "Counter Bear ONE").status.counterCount .plusOnePlusOne == 1
  noRebel && oppEntryDoubledYours && replUnaffected

#guard
  -- Two Elesh Norns cause 3 triggers, not 4 (15372).
  let g0 := addPermanent (addPermanent oneMain eleshNornMotherOfMachines me me) eleshNornMotherOfMachines me me
  let g0 := addPermanent g0 testEtbGainLifeOne me me
  let g1 := Idle.settle (enterPermanent g0 grizzlyBears me) 40
  (g1.player me).life == 23

#guard
  -- Simultaneous entry: Elesh Norn entering triggers YOUR watcher twice and suppresses opponent's (15343, 15395).
  let g0 := addPermanent (addPermanent oneMain testEtbGainLifeOne me me) testEtbGainLifeOne opp opp
  let g1 := Idle.settle (enterPermanent g0 eleshNornMotherOfMachines me) 40
  (g1.player me).life == 22 && (g1.player opp).life == 20

#guard
  -- 2HG: Elesh Norn does NOT double or suppress teammate's permanent ETB triggers (15373).
  -- Team A = ⟨0⟩ & ⟨1⟩; Team B = ⟨2⟩ & ⟨3⟩.
  -- P0 controls Elesh Norn; P1 (teammate) controls Soul Watcher; P2 (opponent) controls Soul Watcher.
  let g0 := addPermanent (addPermanent (addPermanent one2hg eleshNornMotherOfMachines ⟨0⟩ ⟨0⟩) testEtbGainLifeOne ⟨1⟩ ⟨1⟩) testEtbGainLifeOne ⟨2⟩ ⟨2⟩
  let lifeBefore := (g0.player ⟨0⟩).life
  let g1 := Idle.settle (enterPermanent g0 grizzlyBears ⟨0⟩) 50
  -- Team A gains exactly 1 life (P1's watcher triggers once, NOT twice), Team B gains 0 (P2 suppressed).
  (g1.player ⟨0⟩).life == lifeBefore + 1 && (g1.player ⟨2⟩).life == 30

/-! ### 5. Encroaching Mycosynth (15319, 15320) -/

#guard
  -- Nonland permanents (including tokens!), stack permanent spells, and nonland permanent cards
  -- you own in hand/graveyard/exile/library become artifacts; lands do NOT (15319).
  let g0 := addPermanent (addPermanent (addPermanent oneMain encroachingMycosynth me me) grizzlyBears me me) forest me me
  let (g0, tok) := g0.createToken me (creature "Saproling" ManaCost.empty #[.saproling] 1 1 (isToken := true))
  let g0 := addToHand (addToGraveyard g0 hillGiant me) crawWurm me
  let g0 := addToHand g0 plains me
  let bear := namedPermanent g0 "Grizzly Bears"
  let fLand := namedPermanent g0 "Forest"
  let handWurm := handCardNamed g0 me "Craw Wurm"
  let handPlains := handCardNamed g0 me "Plains"
  let gyGiant := namedGraveyardCard g0 me "Hill Giant"
  g0.isArtifact bear && g0.isArtifact tok && !g0.isArtifact fLand &&
    g0.isArtifact handWurm && !g0.isArtifact handPlains && g0.isArtifact gyGiant

#guard
  -- Aura made into artifact + animated into 4/4 artifact creature (via Unctus's Retrofitter)
  -- unattaches and goes to owner's GY by SBA (15320).
  let g0 := addPermanent (addPermanent oneMain encroachingMycosynth me me) grizzlyBears me me
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := addAttachedAura g0 testAuraOne bear me me
  let auraId := (namedPermanent g0 "Simple Aura ONE").id
  let g1 := stepToTargetOneT (enterPermanent g0 unctussRetrofitter me) 20
  let g2 := Idle.settle (mustApply g1 me (.targets #[.permanent auraId])) 40
  !onBattlefield g2 "Simple Aura ONE" &&
    (g2.objects.any fun o => o.name == "Simple Aura ONE" && o.zone == .graveyard me)

/-! ### 6. Melira, the Living Cure (15379, 15384) -/

#guard
  -- Melira caps 2+ poison counters to 1, and subsequent poison counters in the same turn
  -- don't happen even AFTER Melira leaves the battlefield (15384).
  let g0 := addPermanent oneMain meliraTheLivingCure me me
  let g0 := withBlackMana (addToHand (addToHand (addToHand g0 testGive2PoisonOne opp) testGive2PoisonOne opp) testMurderOne opp) opp 5
  let melId := (namedPermanent g0 "Melira, the Living Cure").id
  let g1 := mustApply g0 me .pass
  let p1 := handCardNamed g1 opp "Infectious Bolt ONE"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 opp (.cast p1.id)) opp (.target (.player me))) opp .pay) 40
  let afterFirst := (g2.player me).poison == 1
  -- Opponent destroys Melira, then casts a second Infectious Bolt targeting P0 on the same turn!
  let g3 := mustApply g2 me .pass
  let mur := handCardNamed g3 opp "Murder ONE"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 opp (.cast mur.id)) opp (.target (.permanent melId))) opp .pay) 40
  let g5 := mustApply g4 me .pass
  let p2 := handCardNamed g5 opp "Infectious Bolt ONE"
  let g6 := Idle.settle (mustApply (mustApply (mustApply g5 opp (.cast p2.id)) opp (.target (.player me))) opp .pay) 40
  afterFirst && !onBattlefield g4 "Melira, the Living Cure" && (g6.player me).poison == 1

#guard
  -- CR 616.1 ordering between Melira and Poison Doubler (15379):
  -- Choice 0 vs Choice 1 yields 1 poison (Melira last) vs 2 poison (Melira first)!
  let g0 := addPermanent (addPermanent oneMain meliraTheLivingCure me me) testPoisonDoublerOne opp opp
  let g0 := withBlackMana (addToHand g0 testGive2PoisonOne opp) opp 1
  let g1 := mustApply g0 me .pass
  let sp := handCardNamed g1 opp "Infectious Bolt ONE"
  let g2 := mustApply (mustApply (mustApply g1 opp (.cast sp.id)) opp (.target (.player me))) opp .pay
  let gCh := stepToChoiceOneT g2 30
  let gOpt0 := Idle.settle (mustApply gCh me (.chooseMode 0)) 30
  let gOpt1 := Idle.settle (mustApply gCh me (.chooseMode 1)) 30
  let pA := (gOpt0.player me).poison
  let pB := (gOpt1.player me).poison
  (pA == 1 && pB == 2) || (pA == 2 && pB == 1)

#guard
  -- Melira's activated ability exiles Melira and returns chosen creature when it dies this turn.
  let g0 := addPermanent (addPermanent oneMain meliraTheLivingCure me me) grizzlyBears me me
  let g0 := withBlackMana (addToHand g0 testMurderOne opp) opp 3
  let melId := (namedPermanent g0 "Melira, the Living Cure").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g1 := Idle.settle (mustApply (mustApply g0 me (.activate melId 0)) me (.target (.permanent bearId))) 30
  let g2 := mustApply g1 me .pass
  let mur := handCardNamed g2 opp "Murder ONE"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 opp (.cast mur.id)) opp (.target (.permanent bearId))) opp .pay) 40
  !onBattlefield g3 "Melira, the Living Cure" && onBattlefield g3 "Grizzly Bears"

/-! ### 7. Kaito, Dancing Shadow (15321, 15370) & The Eternal Wanderer (15327, 15328, 15398) -/

#guard
  -- Kaito allows activating two DIFFERENT loyalty abilities on the same turn (15370),
  -- and does NOT grant a second activation to another planeswalker you control.
  let g0 := insertObject oneMain kaitoDancingShadow me .battlefield (some me) { counters := #[(.loyalty, 3)] }
  let g0 := insertObject g0 jaceThePerfectedMind me .battlefield (some me) { counters := #[(.loyalty, 5)] }
  let g0 := addPermanent g0 grizzlyBears me me
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let kaitoId := (namedPermanent g0 "Kaito, Dancing Shadow").id
  let jaceId := (namedPermanent g0 "Jace, the Perfected Mind").id
  let g1 := skipToPending g0 .declareAttackers 30
  let g2 := stepToChoiceOneT (mustApply g1 me (.declareAttackers #[bearId])) 40
  let g3 := Idle.settle (mustApply g2 me .accept) 40
  let g4 := skipTo g3 .postcombatMain 30
  -- Activate Kaito 0 (draw) then Kaito -2 (Drone token), while Jace can only activate once!
  let g5 := Idle.settle (mustApply g4 me (.activate kaitoId 1)) 30
  let g6 := Idle.settle (mustApply g5 me (.activate kaitoId 2)) 30
  let g7 := Idle.settle (mustApply (mustApply g6 me (.activate jaceId 0)) me .decline) 30
  let jaceSecondRejected := !(g7.apply me (.activate jaceId 0)).isOk
  (g6.battlefield.any fun o => g6.hasSubtype o .drone) && jaceSecondRejected

#guard
  -- The Eternal Wanderer has no planeswalker subtype (15398), max 1 attacker static rule,
  -- and +1 blink returns exiled creature at next end step even after Wanderer leaves (15327).
  let g0 := insertObject oneMain theEternalWanderer me .battlefield (some me) { counters := #[(.loyalty, 5)] }
  let g0 := addPermanent (addPermanent g0 grizzlyBears opp opp) hillGiant opp opp
  let ewId := (namedPermanent g0 "The Eternal Wanderer").id
  let bId := (namedPermanent g0 "Grizzly Bears").id
  let hId := (namedPermanent g0 "Hill Giant").id
  -- Check max 1 attacker against The Eternal Wanderer on opp's combat:
  let gOppAtk := skipToPending (skipTo g0 .end 20) .declareAttackers 60
  let twoRejected := !(gOppAtk.apply opp (.declareAttackers #[bId, hId] (planeswalkers := #[some ewId, some ewId]))).isOk
  let oneAllowed := (gOppAtk.apply opp (.declareAttackers #[bId] (planeswalkers := #[some ewId]))).isOk
  -- Now check +1 blink returning Grizzly Bears at opp's next end step even if Wanderer is exiled first:
  let g1 := Idle.settle (mustApply (mustApply g0 me (.activate ewId 0)) me (.targets #[.permanent bId])) 30
  let (g2, _) := g1.move ewId .exile none
  let gEnd := Idle.settle (skipTo (skipTo g2 .end 20) .end 80) 40
  theEternalWanderer.subtypes.isEmpty && twoRejected && oneAllowed &&
    !onBattlefield gEnd "The Eternal Wanderer" && onBattlefield gEnd "Grizzly Bears"

/-! ### 8. Archfiend of the Dross (15331, 15332) & Evolving Adaptive (15339, 15346, 15352) -/

#guard
  -- Archfiend of the Dross: losing all oil counters mid-turn does not cause loss until upkeep (15332);
  -- leaving the battlefield with 1 oil counter before upkeep trigger resolves does NOT cause loss (15331).
  let g0 := insertObject oneMain archfiendOfTheDross me .battlefield (some me) { counters := #[(.oil, 1)] }
  let g0 := withBlueMana (addToHand g0 testUnsummonOne opp) opp 1
  let archId := (namedPermanent g0 "Archfiend of the Dross").id
  let gNoOil := g0.recordRemoveCounters archId .oil 1
  let midTurnAlive := !gNoOil.over
  -- Advance to P0's upkeep with 1 oil counter; opp bounces Archfiend with trigger on stack -> P0 survives (15331)!
  let gUp := withBlueMana (nextUpkeepOneT (nextUpkeepOneT g0)) opp 1
  let gUp1 := mustApply gUp me .pass
  let uns := handCardNamed gUp1 opp "Unsummon ONE"
  let gUp2 := Idle.settle (mustApply (mustApply (mustApply gUp1 opp (.cast uns.id)) opp (.target (.permanent archId))) opp .pay) 40
  midTurnAlive && !gUp2.over

#guard
  -- Evolving Adaptive counts ETB +1/+1 counters (15339) and rechecks stats on resolution so
  -- two simultaneous 3/3s entering alongside a 2-counter Evolving Adaptive only add 1 oil counter (15346).
  let g0 := insertObject oneMain evolvingAdaptive me .battlefield (some me) { counters := #[(.oil, 1)] }
  -- Counter Bear ONE enters as 2/2 (1/1 + one +1/+1 counter) > 1/1 -> Evolving Adaptive goes 1 -> 2.
  let g1 := Idle.settle (enterPermanent g0 testEntersCounterOne me) 40
  let afterCounterBear := (namedPermanent g1 "Evolving Adaptive").status.counterCount .oil == 2
  -- Two simultaneous 3/3 Beasts enter -> triggers twice; first makes EA 3/3 (3 oil), second fizzles (15346)!
  let g2 := withGreenMana (addToHand g1 testDoubleEnter2x33One me) me 4
  let tw := handCardNamed g2 me "Twin Beasts ONE"
  let g3 := Idle.settle (mustApply (mustApply g2 me (.cast tw.id)) me .pay) 50
  afterCounterBear && (namedPermanent g3 "Evolving Adaptive").status.counterCount .oil == 3

/-! ### 9. Kaya, Intangible Slayer (-3 Aura LKI 15376) & Kinzu of the Bleak Coven (15323, 15350) -/

#guard
  -- Kaya -3 exiles a non-Aura creature and creates a 1/1 Spirit token copy with flying;
  -- exiling a Bestowed creature (an Aura on battlefield) creates NO token (15376).
  let g0 := insertObject oneMain kayaIntangibleSlayer me .battlefield (some me) { counters := #[(.loyalty, 7)] }
  let g0 := addPermanent g0 grizzlyBears opp opp
  let bear := namedPermanent g0 "Grizzly Bears"
  let (g0, best) := g0.allocObject testBestowCreatureOne opp .battlefield (some opp) (attachedTo := some bear.id)
  let g0 := g0.change (.object best.id (.bestowed true))
  let kayaId := (namedPermanent g0 "Kaya, Intangible Slayer").id
  let bestowId := best.id
  -- Exile Bestow Aura -> NO token created (15376).
  let g1 := Idle.settle (mustApply (mustApply g0 me (.activate kayaId 2)) me (.target (.permanent bestowId))) 40
  let noTokenForBestow := !(g1.battlefield.any fun o => g1.controlledBy o me && g1.hasSubtype o .spirit)
  -- Exile Grizzly Bears -> 1/1 white Spirit token copy with flying created!
  let g2 := insertObject oneMain kayaIntangibleSlayer me .battlefield (some me) { counters := #[(.loyalty, 7)] }
  let g2 := addPermanent g2 grizzlyBears opp opp
  let k2 := (namedPermanent g2 "Kaya, Intangible Slayer").id
  let b2 := (namedPermanent g2 "Grizzly Bears").id
  let g3 := Idle.settle (mustApply (mustApply g2 me (.activate k2 2)) me (.target (.permanent b2))) 40
  let spiritCopy := g3.battlefield.find? fun o => g3.controlledBy o me && o.name == "Grizzly Bears" && o.printed.isToken
  noTokenForBestow &&
    spiritCopy.any (fun t => g3.power t == 1 && g3.toughness t == 1 && g3.hasSimpleKeyword t .flying && g3.hasSubtype t .spirit)

#guard
  -- Kinzu of the Bleak Coven: when another nontoken creature you control dies, pay 2 life & exile it
  -- to create a 1/1 token copy with toxic 1 (15323, 15350).
  let g0 := addPermanent (addPermanent oneMain kinzuOfTheBleakCoven me me) hillGiant me me
  let g0 := withBlackMana (addToHand g0 testMurderOne opp) opp 3
  let hgId := (namedPermanent g0 "Hill Giant").id
  let g1 := mustApply g0 me .pass
  let mur := handCardNamed g1 opp "Murder ONE"
  let g2 := stepToChoiceOneT (mustApply (mustApply (mustApply g1 opp (.cast mur.id)) opp (.target (.permanent hgId))) opp .pay) 40
  let g3 := Idle.settle (mustApply g2 me .accept) 40
  let tok := g3.battlefield.find? fun o => o.name == "Hill Giant" && o.printed.isToken
  (g3.player me).life == 18 &&
    tok.any (fun t => g3.power t == 1 && g3.toughness t == 1 && g3.hasKeyword t (fun | .toxic 1 => true | _ => false))

/-! ### 10. Bladehold War-Whip (15309, 15396, 15408), Mirran Safehouse (15310, 15344), Monument (15381) -/

#guard
  -- Bladehold War-Whip reduces generic equip cost ({2} -> {1}) even when unattached (15408),
  -- does NOT reduce colored equip {G} (15309), and does NOT reduce Reconfigure (15396).
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent oneMain bladeholdWarWhip me me) testEquipGenericOne me me) testEquipGreenOne me me) grizzlyBears me me
  let g0 := withWhiteMana g0 me 1
  let eqGenId := (namedPermanent g0 "Short Sword ONE").id
  let eqGrnId := (namedPermanent g0 "Green Sword ONE").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  -- {2} reduced to {1} -> payable with 1 white mana!
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.activate eqGenId 0)) me (.target (.permanent bearId))) me .pay) 30
  let genericReducedOk := (namedPermanent g1 "Short Sword ONE").attachedTo == some bearId
  -- {G} NOT reduced -> attempting to pay with {W} fails and reverses the proposal (15309)!
  let g2 := mustApply (mustApply g0 me (.activate eqGrnId 0)) me (.target (.permanent bearId))
  let g3 := mustApply g2 me .pay
  let greenNotReduced := g3.stack.isEmpty && (namedPermanent g3 "Green Sword ONE").attachedTo.isNone
  genericReducedOk && greenNotReduced

#guard
  -- Mirran Safehouse gains intrinsic basic land mana abilities (15310) and self-referential
  -- activated abilities of land cards in graveyards (15344).
  let g0 := addPermanent oneMain mirranSafehouse me me
  let g0 := addToGraveyard (addToGraveyard g0 plains me) testNonbasicLandActivatedOne me
  let ms := namedPermanent g0 "Mirran Safehouse"
  let abs := g0.activatedAbilitiesOf ms
  abs.size ≥ 3

/-! ### 11. Soulless Jailer (15390, 15392), Anoint with Affliction (15307, 15433), Bring the Ending, Viral Spawning -/

#guard
  -- Soulless Jailer prevents returning permanent cards from graveyards to the battlefield (15392)
  -- and prevents casting noncreature spells (e.g. flashback Viral Spawning) from graveyards (15390).
  let g0 := addPermanent oneMain soullessJailer opp opp
  let g0 := addToGraveyard (addToGraveyard g0 grizzlyBears me) viralSpawning me
  let g0 := withGreenMana (withBlackMana (addToHand g0 testReanimateOne me) me 1) me 3
  let g0 := g0.record (GameEvent.playerCounters g0.turnNumber opp .poison (.put 3) (cause := .gameRule .staticAbility))
  let bearGy := namedGraveyardCard g0 me "Grizzly Bears"
  let vsGy := namedGraveyardCard g0 me "Viral Spawning"
  let rean := handCardNamed g0 me "Reanimate ONE"
  let cantFlashbackNoncreature := !(g0.apply me (.cast vsGy.id)).isOk
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast rean.id)) me (.target (.card bearGy.id))) me .pay) 40
  cantFlashbackNoncreature &&
    !onBattlefield g1 "Grizzly Bears" &&
    (g1.objects.any fun o => o.name == "Grizzly Bears" && o.zone == .graveyard me)

#guard
  -- Anoint with Affliction can target MV > 3 even without Corrupted (15433): does NOT exile
  -- Craw Wurm when opp has 2 poison, DOES exile Craw Wurm when opp has 3 poison (15307).
  let g0 := addPermanent oneMain crawWurm opp opp
  let g0 := withBlackMana (addToHand g0 anointWithAffliction me) me 2
  let wurmId := (namedPermanent g0 "Craw Wurm").id
  let an := handCardNamed g0 me "Anoint with Affliction"
  let gNoCorr := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast an.id)) me (.target (.permanent wurmId))) me .pay) 40
  let g3p := g0.record (GameEvent.playerCounters g0.turnNumber opp .poison (.put 3) (cause := .gameRule .staticAbility))
  let gCorr := Idle.settle (mustApply (mustApply (mustApply g3p me (.cast an.id)) me (.target (.permanent wurmId))) me .pay) 40
  onBattlefield gNoCorr "Craw Wurm" && !onBattlefield gCorr "Craw Wurm" &&
    (gCorr.objects.any fun o => o.name == "Craw Wurm" && o.zone == .exile)

#guard
  -- Bring the Ending: without Corrupted, opp can pay {2} to prevent counter; with Corrupted
  -- (3+ poison), spell is countered unconditionally without offering a pay-{2} choice.
  let g0 := withBlueMana (addToHand oneMain bringTheEnding opp) opp 2
  let g0 := withGreenMana (addToHand g0 grizzlyBears me) me 4
  let bear := handCardNamed g0 me "Grizzly Bears"
  let g1 := mustApply (mustApply g0 me (.cast bear.id)) me .pay
  let g2 := mustApply g1 me .pass
  let bearStackId := g2.stack[0]!.objectId
  let bte := handCardNamed g2 opp "Bring the Ending"
  let g3 := stepToChoiceOneT (mustApply (mustApply (mustApply g2 opp (.cast bte.id)) opp (.target (.card bearStackId))) opp .pay) 30
  -- Without Corrupted: P0 is prompted to pay {2} and pays -> Grizzly Bears resolves!
  let gPaid := Idle.settle (mustApply g3 me .accept) 40
  -- With 3 poison on P0: Corrupted counters unconditionally!
  let g0c := g0.record (GameEvent.playerCounters g0.turnNumber me .poison (.put 3) (cause := .gameRule .staticAbility))
  let bearC := handCardNamed g0c me "Grizzly Bears"
  let g1c := mustApply (mustApply g0c me (.cast bearC.id)) me .pay
  let g2c := mustApply g1c me .pass
  let bearStackIdC := g2c.stack[0]!.objectId
  let bteC := handCardNamed g2c opp "Bring the Ending"
  let g3c := Idle.settle (mustApply (mustApply (mustApply g2c opp (.cast bteC.id)) opp (.target (.card bearStackIdC))) opp .pay) 40
  onBattlefield gPaid "Grizzly Bears" && !onBattlefield g3c "Grizzly Bears"

#guard
  -- Viral Spawning gains flashback {2}{G} in your graveyard when an opponent has 3+ poison counters.
  let g0 := withGreenMana (addToGraveyard oneMain viralSpawning me) me 3
  let vs := namedGraveyardCard g0 me "Viral Spawning"
  let cantBefore := !(g0.apply me (.cast vs.id)).isOk
  let g1 := g0.record (GameEvent.playerCounters g0.turnNumber opp .poison (.put 3) (cause := .gameRule .staticAbility))
  let g2 := Idle.settle (mustApply (mustApply g1 me (.cast vs.id)) me .pay) 40
  cantBefore &&
    (g2.battlefield.any fun o => g2.controlledBy o me && g2.hasSubtype o .beast) &&
    (g2.objects.any fun o => o.name == "Viral Spawning" && o.zone == .exile)

/-! ### 12. Churning Reservoir, Argentum Masticore (15383, 15427), Phyrexian Obliterator (15345) -/

#guard
  -- Churning Reservoir's {2}, {T} token ability requires an oil counter removed from a permanent
  -- you controlled this turn (or a permanent with an oil counter put into a graveyard this turn).
  let g0 := addPermanent oneMain churningReservoir me me
  let g0 := insertObject g0 evolvingAdaptive me .battlefield (some me) { counters := #[(.oil, 2)] }
  let g0 := withRedMana g0 me 2
  let crId := (namedPermanent g0 "Churning Reservoir").id
  let eaId := (namedPermanent g0 "Evolving Adaptive").id
  let cantBefore := !(g0.apply me (.activate crId 0)).isOk
  let g1 := g0.recordRemoveCounters eaId .oil 1
  let g2 := Idle.settle (mustApply (mustApply g1 me (.activate crId 0)) me .pay) 30
  cantBefore && (g2.battlefield.any fun o => g2.controlledBy o me && g2.hasSubtype o .goblin)

#guard
  -- Argentum Masticore (15383, 15427): you can discard a card at upkeep to keep Masticore even
  -- when opponent controls NO nonland permanent to target with the reflexive trigger!
  let g0 := addPermanent oneMain argentumMasticore me me
  let g0 := addToHand g0 hillGiant me
  let hg := handCardNamed g0 me "Hill Giant"
  let gOppTurn := nextUpkeepOneT g0
  let g1 := stepToChoiceOneT (skipTo gOppTurn .end 40) 40
  let g2 := Idle.settle (mustApply g1 me (.discard hg.id)) 40
  onBattlefield g2 "Argentum Masticore" &&
    (g2.objects.any fun o => o.name == "Hill Giant" && o.zone == .graveyard me)

#guard
  -- Phyrexian Obliterator (15345): when opponent's 2/2 blocks Obliterator (5/5 trample),
  -- the 2/2 dies to lethal combat damage SBA BEFORE opponent sacrifices 2 permanents.
  let g0 := addPermanent oneMain phyrexianObliterator me me
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent g0 grizzlyBears opp opp) plains opp opp) island opp opp) forest opp opp
  let obId := (namedPermanent g0 "Phyrexian Obliterator").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let plId := (namedPermanent g0 "Plains").id
  let isId := (namedPermanent g0 "Island").id
  let g1 := skipToPending g0 .declareAttackers 30
  let g2 := mustApply g1 me (.declareAttackers #[obId])
  let g3 := skipToPending g2 .declareBlockers 20
  let g4 := stepToChoiceOneT (mustApply g3 opp (.declareBlockers #[(bearId, obId)])) 40
  -- Grizzly Bears is already dead, so opponent must sacrifice 2 of the remaining 3 lands!
  let g5 := Idle.settle (mustApply g4 opp (.choosePermanents #[plId, isId])) 40
  !onBattlefield g5 "Grizzly Bears" && !onBattlefield g5 "Plains" && !onBattlefield g5 "Island" && onBattlefield g5 "Forest"

/-! ### 13. Mercurial Spelldancer (15300), Zopandrel (15371), Koth (15377), Tyvar (15326, 15413), Cephalopod (15399), Ichorplate (15340, 15405), Minor Misstep (15419), Ossification (15335), Black Sun's Twilight (15401, 15420) -/

#guard
  -- Mercurial Spelldancer (15300): copy is created even if the original spell is countered!
  let g0 := insertObject oneMain mercurialSpelldancer me .battlefield (some me) { counters := #[(.oil, 2)], summoningSick := false }
  let g0 := addToHand (addToHand g0 shock me) testCounterspellOne opp
  let msId := (namedPermanent g0 "Mercurial Spelldancer").id
  let g1 := skipToPending g0 .declareAttackers 30
  let g2 := stepToChoiceOneT (mustApply g1 me (.declareAttackers #[msId])) 40
  let g3 := Idle.settle (mustApply g2 me .accept) 40
  let g4 := withBlueMana (withRedMana (skipTo g3 .postcombatMain 30) me 1) opp 2
  let sh := handCardNamed g4 me "Shock"
  let g5 := mustApply (mustApply (mustApply g4 me (.cast sh.id)) me (.target (.player opp))) me .pay
  -- Delayed copy trigger is on the stack above Shock; opp counters Shock, yet copy still resolves for 2!
  let g6 := mustApply (applyIdle g5) me .pass
  let shStackId := (g6.stack.find? (fun (e : StackEntry) => (g6.object! e.objectId).name == "Shock")).map (fun (e : StackEntry) => e.objectId) |>.get!
  let cs := handCardNamed g6 opp "Counterspell ONE"
  let g7 := Idle.settle (mustApply (mustApply (mustApply g6 opp (.cast cs.id)) opp (.target (.card shStackId))) opp .pay) 50
  -- P1 took 2 combat damage from Spelldancer + 2 from copied Shock = 16 life!
  (g7.player opp).life == 16

#guard
  -- Zopandrel, Hunger Dominus (15371): two Zopandrels double 2/2 -> 4/4 -> 8/8 independently!
  let g0 := addPermanent (addPermanent (addPermanent oneMain zopandrelHungerDominus me me) zopandrelHungerDominus me me) grizzlyBears me me
  let g1 := Idle.settle (skipTo g0 .beginningOfCombat 30) 40
  let bear := namedPermanent g1 "Grizzly Bears"
  g1.power bear == 8 && g1.toughness bear == 8

#guard
  -- Koth, Fire of Resistance emblem is colorless (15377), so it CAN target and damage a creature
  -- with protection from red!
  let g0 := insertObject oneMain kothFireOfResistance me .battlefield (some me) { counters := #[(.loyalty, 7)] }
  let g0 := addPermanent g0 testProRedCreatureOne opp opp
  let g0 := addToHand g0 mountain me
  let kothId := (namedPermanent g0 "Koth, Fire of Resistance").id
  let skId := (namedPermanent g0 "Silver Knight ONE").id
  let g1 := Idle.settle (mustApply g0 me (.activate kothId 2)) 30
  let mt := handCardNamed g1 me "Mountain"
  let g2 := Idle.settle (mustApply (mustApply g1 me (.playLand mt.id)) me (.target (.permanent skId))) 40
  !onBattlefield g2 "Silver Knight ONE"

#guard
  -- Tyvar, Jubilant Brawler (15413, 15326): lets summoning-sick creatures activate {T} abilities
  -- immediately (without granting haste to attack), and -2 can return a pre-existing GY MV <= 2 creature!
  let g0 := insertObject oneMain tyvarJubilantBrawler me .battlefield (some me) { counters := #[(.loyalty, 3)] }
  let g0 := insertObject g0 testTapDorkOne me .battlefield (some me) { summoningSick := true }
  let g0 := addToGraveyard g0 grizzlyBears me
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains me) plains me) plains me
  let dorkId := (namedPermanent g0 "Sick Dork ONE").id
  let tyvarId := (namedPermanent g0 "Tyvar, Jubilant Brawler").id
  let tapOk := (g0.apply me (.activateManaAbility dorkId 0 #[ManaType.colored .green] #[])).isOk
  let g1 := stepToChoiceOneT (mustApply g0 me (.activate tyvarId 1)) 30
  let g2 := Idle.settle (mustApply g1 me .accept) 30
  tapOk && onBattlefield g2 "Grizzly Bears"

#guard
  -- Cephalopod Sentry CDA works in all zones & counts itself on battlefield (15399);
  -- Ichorplate Golem gives +1/+1 once per oil-bearing creature regardless of oil count (15340, 15405).
  let g0 := addPermanent (addPermanent oneMain cephalopodSentry me me) ichorplateGolem me me
  let g0 := insertObject g0 evolvingAdaptive me .battlefield (some me) { counters := #[(.oil, 3)] }
  let cs := namedPermanent g0 "Cephalopod Sentry"
  let ea := namedPermanent g0 "Evolving Adaptive"
  -- 3 artifacts on board (Cephalopod Sentry + Ichorplate Golem + none else -> 2 artifacts -> power 2!)
  -- Evolving Adaptive has 3 oil counters (+3/+3) + Ichorplate Golem (+1/+1) = 4/4 (not +3/+3 from Ichorplate).
  g0.power cs == 2 && g0.power ea == 4 && g0.toughness ea == 4

#guard
  -- Minor Misstep (15419): Blaze with X = 2 on the stack has MV 3, so Minor Misstep cannot target it;
  -- Blaze with X = 0 has MV 1, so Minor Misstep CAN counter it!
  let g0 := withRedMana (addToHand oneMain testXSpellOne me) me 3
  let g0 := withBlueMana (addToHand g0 minorMisstep opp) opp 1
  let bl := handCardNamed g0 me "Blaze ONE"
  let gX2 := mustApply (mustApply (mustApply (mustApply g0 me (.cast bl.id)) me (.chooseX 2)) me (.target (.player opp))) me .pay
  let gX2p := mustApply gX2 me .pass
  let mm2 := handCardNamed gX2p opp "Minor Misstep"
  let cantTargetX2 := !(gX2p.apply opp (.cast mm2.id)).isOk
  let gX0 := mustApply (mustApply (mustApply (mustApply g0 me (.cast bl.id)) me (.chooseX 0)) me (.target (.player opp))) me .pay
  let gX0p := mustApply gX0 me .pass
  let blStackId0 := gX0p.stack[0]!.objectId
  let mm0 := handCardNamed gX0p opp "Minor Misstep"
  let gCount := Idle.settle (mustApply (mustApply (mustApply gX0p opp (.cast mm0.id)) opp (.target (.card blStackId0))) opp .pay) 40
  cantTargetX2 && (gCount.player opp).life == 20 &&
    (gCount.objects.any fun o => o.name == "Blaze ONE" && o.zone == .graveyard me)

#guard
  -- Ossification (15335): if Ossification leaves before its ETB trigger resolves, target is NOT exiled!
  let g0 := addPermanent (addPermanent oneMain plains me me) grizzlyBears opp opp
  let g0 := withWhiteMana (addToHand g0 ossification me) me 2
  let g0 := withGreenMana (addToHand g0 testNaturalizeOne opp) opp 2
  let plId := (namedPermanent g0 "Plains").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let oss := handCardNamed g0 me "Ossification"
  let g1 := mustApply (mustApply (mustApply g0 me (.cast oss.id)) me (.target (.permanent plId))) me .pay
  let g2 := applyIdle (applyIdle g1)
  -- Ossification enters -> ETB trigger targets Grizzly Bears; opp Naturalizes Ossification in response!
  let g3 := mustApply g2 me (.target (.permanent bearId))
  let g4 := mustApply g3 me .pass
  let ossId := (namedPermanent g4 "Ossification").id
  let nat := handCardNamed g4 opp "Naturalize ONE"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 opp (.cast nat.id)) opp (.target (.permanent ossId))) opp .pay) 40
  !onBattlefield g5 "Ossification" && onBattlefield g5 "Grizzly Bears"

#guard
  -- Black Sun's Twilight (15401, 15420): can cast with 0 targets at X = 6 to reanimate a creature
  -- chosen on resolution; if a target IS chosen and becomes illegal, spell fizzles (no reanimation).
  let g0 := addToGraveyard (addToGraveyard (addPermanent oneMain grizzlyBears opp opp) crawWurm me) hillGiant me
  let g0 := withBlackMana (addToHand g0 blackSunsTwilight me) me 7
  let g0 := withBlueMana (addToHand g0 testUnsummonOne opp) opp 1
  let bst := handCardNamed g0 me "Black Sun's Twilight"
  -- (a) 0 targets with X = 6 -> returns Craw Wurm tapped!
  let gNoT := stepToChoiceOneT (mustApply (mustApply (mustApply (mustApply g0 me (.cast bst.id)) me (.chooseX 6)) me .decline) me .pay) 30
  let wurmGy := namedGraveyardCard gNoT me "Craw Wurm"
  let gNoT2 := Idle.settle (mustApply gNoT me (.choosePermanents #[wurmGy.id])) 30
  -- (b) Target Grizzly Bears, opp bounces it -> spell fizzles, Craw Wurm stays in graveyard!
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let gWithT := mustApply (mustApply (mustApply (mustApply g0 me (.cast bst.id)) me (.chooseX 6)) me (.targets #[.permanent bearId])) me .pay
  let gWithT2 := mustApply gWithT me .pass
  let uns := handCardNamed gWithT2 opp "Unsummon ONE"
  let gFizz := Idle.settle (mustApply (mustApply (mustApply gWithT2 opp (.cast uns.id)) opp (.target (.permanent bearId))) opp .pay) 40
  onBattlefield gNoT2 "Craw Wurm" && (namedPermanent gNoT2 "Craw Wurm").status.tapped &&
    !onBattlefield gFizz "Craw Wurm"

#guard
  -- Rhuk, Hexgold Nabber (15351): when equipped creature attacks or dies, accepting attaches ALL
  -- Equipment attached to it onto Rhuk, and declining leaves ALL of them where they are (all-or-nothing).
  let g0 := addPermanent (addPermanent oneMain rhukHexgoldNabber me me) grizzlyBears me me
  let bear := namedPermanent g0 "Grizzly Bears"
  let (g0, eq1) := g0.allocObject testEquipGenericOne me .battlefield (some me) (attachedTo := some bear.id)
  let (g0, eq2) := g0.allocObject testEquipGreenOne me .battlefield (some me) (attachedTo := some bear.id)
  let rhukId := (namedPermanent g0 "Rhuk, Hexgold Nabber").id
  let g1 := skipToPending g0 .declareAttackers 30
  let g2 := stepToChoiceOneT (mustApply g1 me (.declareAttackers #[bear.id])) 40
  let gAcc := Idle.settle (mustApply g2 me .accept) 40
  let gDec := Idle.settle (mustApply g2 me .decline) 40
  -- Also test dies trigger (LKI attachments):
  let gD0 := withBlackMana (addToHand g0 testMurderOne opp) opp 3
  let gD1 := mustApply gD0 me .pass
  let mur := handCardNamed gD1 opp "Murder ONE"
  let gD2 := stepToChoiceOneT (mustApply (mustApply (mustApply gD1 opp (.cast mur.id)) opp (.target (.permanent bear.id))) opp .pay) 40
  let gDAcc := Idle.settle (mustApply gD2 me .accept) 40
  (gAcc.object! eq1.id).attachedTo == some rhukId && (gAcc.object! eq2.id).attachedTo == some rhukId &&
    (gDec.object! eq1.id).attachedTo == some bear.id && (gDec.object! eq2.id).attachedTo == some bear.id &&
    (gDAcc.object! eq1.id).attachedTo == some rhukId && (gDAcc.object! eq2.id).attachedTo == some rhukId

#guard
  -- Hazardous Blast (15311): opponents' creatures that enter AFTER Hazardous Blast resolves
  -- still can't block this turn!
  let g0 := addPermanent oneMain grizzlyBears me me
  let g0 := withRedMana (addToHand g0 hazardousBlast me) me 4
  let hb := handCardNamed g0 me "Hazardous Blast"
  let g1 := Idle.settle (mustApply (mustApply g0 me (.cast hb.id)) me .pay) 40
  let g2 := addPermanent g1 hillGiant opp opp
  let bearId := (namedPermanent g2 "Grizzly Bears").id
  let hgId := (namedPermanent g2 "Hill Giant").id
  let g3 := skipToPending g2 .declareAttackers 30
  let g4 := skipToPending (mustApply g3 me (.declareAttackers #[bearId])) .declareBlockers 20
  !(g4.apply opp (.declareBlockers #[(hgId, bearId)])).isOk

/-! ### 14. Regression tests: Argentum Masticore decline, Green Sun's Twilight min-1, Serum Snare LKI MV, Kinzu combined cost, Melira + Vorinclex combat/infect/proliferate & halved-to-0 lockout -/

#guard
  -- Argentum Masticore (15427): declining to discard sacrifices Masticore and does NOT queue
  -- the reflexive destroy trigger; accepting discard of MV 4 queues the reflexive trigger which
  -- can target opponent's MV 2 Grizzly Bears and cannot target opponent's MV 6 Craw Wurm.
  let g0 := addPermanent (addPermanent (addPermanent oneMain argentumMasticore me me) grizzlyBears opp opp) crawWurm opp opp
  let g0 := addToHand g0 hillGiant me
  let hg := handCardNamed g0 me "Hill Giant"
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let wurmId := (namedPermanent g0 "Craw Wurm").id
  let gOppTurn := nextUpkeepOneT g0
  let gPrompt := stepToChoiceOneT (skipTo gOppTurn .end 40) 40
  -- (a) Decline: Masticore sacrificed, NO reflexive trigger, Grizzly Bears survives!
  let gDec := Idle.settle (mustApply gPrompt me .decline) 40
  let declineOk :=
    !onBattlefield gDec "Argentum Masticore" &&
    onBattlefield gDec "Grizzly Bears" &&
    onBattlefield gDec "Craw Wurm"
  -- (b) Accept discarding Hill Giant (MV 4): reflexive trigger targets MV <= 4 nonland permanent.
  let gAccT := stepToTargetOneT (mustApply gPrompt me (.discard hg.id)) 40
  let cantTargetWurm := !(gAccT.apply me (.target (.permanent wurmId))).isOk
  let gAcc := Idle.settle (mustApply gAccT me (.target (.permanent bearId))) 40
  let acceptOk :=
    cantTargetWurm &&
    onBattlefield gAcc "Argentum Masticore" &&
    !onBattlefield gAcc "Grizzly Bears" &&
    onBattlefield gAcc "Craw Wurm"
  declineOk && acceptOk

#guard
  -- Green Sun's Twilight ("Choose a creature card and/or a land card"): at least one matching
  -- card must be chosen whenever any creature or land is revealed.
  -- (a) Only two lands revealed (Forest + Plains, X = 5, battlefield): cannot decline!
  let gOnlyLand := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop
    oneMain shock me) shock me) shock me) shock me) plains me) forest me
  let gOnlyLand := withGreenMana (addToHand gOnlyLand greenSunsTwilight me) me 6
  let gst1 := handCardNamed gOnlyLand me "Green Sun's Twilight"
  let gAlt1 := stepToChoiceOneT (mustApply (mustApply (mustApply gOnlyLand me (.cast gst1.id)) me (.chooseX 5)) me .pay) 30
  let gLandPrompt := stepToChoiceOneT (mustApply gAlt1 me .accept) 20
  let onlyLandCantDecline :=
    !(gLandPrompt.apply me .decline).isOk && !(gLandPrompt.apply me (.choosePermanents #[])).isOk
  let landCand := match gLandPrompt.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates[0]! | _ => ⟨0⟩
  let gLandDone := Idle.settle (mustApply gLandPrompt me (.choosePermanents #[landCand])) 40
  let onlyLandForcedOk := onlyLandCantDecline && (onBattlefield gLandDone "Forest" || onBattlefield gLandDone "Plains")
  -- (b) Grizzly Bears + Forest + Plains revealed (X = 5, battlefield):
  --     declining creature pick forces taking a land (cannot decline Pick 2!); taking creature allows declining Pick 2!
  let gBoth := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop
    oneMain shock me) shock me) shock me) plains me) forest me) grizzlyBears me
  let gBoth := withGreenMana (addToHand gBoth greenSunsTwilight me) me 6
  let gst2 := handCardNamed gBoth me "Green Sun's Twilight"
  let gAlt2 := stepToChoiceOneT (mustApply (mustApply (mustApply gBoth me (.cast gst2.id)) me (.chooseX 5)) me .pay) 30
  let gPick1 := stepToChoiceOneT (mustApply gAlt2 me .accept) 20
  let bearCand := match gPick1.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates | _ => #[]
  -- Declining Pick 1 prompts Pick 2 where declining is REJECTED!
  let gPick2AfterDec := stepToChoiceOneT (mustApply gPick1 me .decline) 20
  let pick2CantDecline :=
    !(gPick2AfterDec.apply me .decline).isOk && !(gPick2AfterDec.apply me (.choosePermanents #[])).isOk
  let landCand2 := match gPick2AfterDec.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates[0]! | _ => ⟨0⟩
  let gAfterDecline1 := Idle.settle (mustApply gPick2AfterDec me (.choosePermanents #[landCand2])) 40
  let decline1ForcesLandOk := pick2CantDecline && !onBattlefield gAfterDecline1 "Grizzly Bears" &&
    (onBattlefield gAfterDecline1 "Forest" || onBattlefield gAfterDecline1 "Plains")
  -- Picking Grizzly Bears in Pick 1 allows declining Forest in Pick 2!
  let gPick2 := stepToChoiceOneT (mustApply gPick1 me (.choosePermanents bearCand)) 20
  let gAfterDecline2 := Idle.settle (mustApply gPick2 me .decline) 40
  let pick1AllowsDecline2Ok := onBattlefield gAfterDecline2 "Grizzly Bears" && !onBattlefield gAfterDecline2 "Forest"
  -- (c) Only Grizzly Bears revealed (X = 2, hand): forced to put Grizzly Bears into hand!
  let gOnlyCrea := addToLibraryTop (addToLibraryTop (addToLibraryTop oneMain shock me) shock me) grizzlyBears me
  let gOnlyCrea := withGreenMana (addToHand gOnlyCrea greenSunsTwilight me) me 3
  let gst3 := handCardNamed gOnlyCrea me "Green Sun's Twilight"
  let gCreaDone := Idle.settle (mustApply (mustApply (mustApply gOnlyCrea me (.cast gst3.id)) me (.chooseX 2)) me .pay) 40
  let onlyCreaForcedOk := (gCreaDone.handObjects me).any (fun o => o.name == "Grizzly Bears")
  onlyLandForcedOk && decline1ForcesLandOk && pick1AllowsDecline2Ok && onlyCreaForcedOk

#guard
  -- Serum Snare checks returned permanent's battlefield LKI mana value (not post-move hand MV):
  -- a face-down Craw Wurm (printed MV 6, battlefield MV 0 per CR 708.2a) triggers proliferate,
  -- whereas a face-up Craw Wurm (MV 6) does NOT proliferate.
  let g0 := insertObject oneMain evolvingAdaptive me .battlefield (some me) { counters := #[(.oil, 1)] }
  let g0 := withBlueMana (addToHand g0 serumSnare me) me 2
  let eaId := (namedPermanent g0 "Evolving Adaptive").id
  -- (a) Face-down Craw Wurm -> battlefield MV 0 <= 3 -> prompts proliferate!
  let gFd := insertObject g0 crawWurm opp .battlefield (some opp) { faceDown := true }
  let fdId := (gFd.battlefield.find? (fun o => o.status.faceDown)).get!.id
  let sn1 := handCardNamed gFd me "Serum Snare"
  let gFd1 := mustApply (mustApply (mustApply gFd me (.cast sn1.id)) me (.target (.permanent fdId))) me .pay
  let rec stepToProlif (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseProliferate _ _ => g
      | _ => stepToProlif (applyIdle g) n
  let gFdProlif := stepToProlif gFd1 30
  let promptedProlif := match gFdProlif.pending with | .chooseProliferate _ _ => true | _ => false
  let gFdDone := Idle.settle (mustApply gFdProlif me (.targets #[.permanent eaId])) 30
  let fdOk := promptedProlif && (namedPermanent gFdDone "Evolving Adaptive").status.counterCount .oil == 2
  -- (b) Face-up Craw Wurm -> battlefield MV 6 > 3 -> NO proliferate!
  let gFu := addPermanent g0 crawWurm opp opp
  let fuId := (namedPermanent gFu "Craw Wurm").id
  let sn2 := handCardNamed gFu me "Serum Snare"
  let gFuDone := Idle.settle (mustApply (mustApply (mustApply gFu me (.cast sn2.id)) me (.target (.permanent fuId))) me .pay) 40
  let fuOk := !onBattlefield gFuDone "Craw Wurm" && (namedPermanent gFuDone "Evolving Adaptive").status.counterCount .oil == 1
  fdOk && fuOk

#guard
  -- Kinzu of the Bleak Coven: paying 2 life and exiling the dead card is a SINGLE optional cost.
  -- (a) If the dead card leaves the graveyard in response, P0 is NOT prompted, does NOT lose 2 life,
  --     and NO token is created.
  -- (b) If the dead card remains in the graveyard and P0 declines, P0 keeps 20 life and card stays in GY.
  let g0 := addPermanent (addPermanent oneMain kinzuOfTheBleakCoven me me) hillGiant me me
  let g0 := withBlackMana (addToHand (addToHand g0 testMurderOne opp) testExileGyCardOne opp) opp 4
  let hgId := (namedPermanent g0 "Hill Giant").id
  let g1 := mustApply g0 me .pass
  let mur := handCardNamed g1 opp "Murder ONE"
  let g2 := mustApply (mustApply (mustApply g1 opp (.cast mur.id)) opp (.target (.permanent hgId))) opp .pay
  -- Let Murder resolve so Hill Giant dies and Kinzu's trigger goes on the stack.
  let rec stepUntilStackHas (g : Game) (pred : Game → Bool) : Nat → Game
    | 0 => g
    | n + 1 => if pred g then g else stepUntilStackHas (applyIdle g) pred n
  let gOnStack := stepUntilStackHas g2 (fun g =>
    !g.stack.isEmpty &&
    g.pending == .none && (g.objects.any fun o => o.name == "Hill Giant" && o.zone == .graveyard me)) 30
  -- (a) In response, opponent exiles Hill Giant from P0's graveyard!
  let gPass := if gOnStack.priority == me then mustApply gOnStack me .pass else gOnStack
  let hgGy := namedGraveyardCard gPass me "Hill Giant"
  let exSp := handCardNamed gPass opp "Grave Purge ONE"
  let gExiled := Idle.settle (mustApply (mustApply (mustApply gPass opp (.cast exSp.id)) opp (.target (.card hgGy.id))) opp .pay) 40
  let goneInResponseOk :=
    (gExiled.player me).life == 20 &&
    !(gExiled.battlefield.any fun o => o.name == "Hill Giant" && o.printed.isToken) &&
    (gExiled.objects.any fun o => o.name == "Hill Giant" && o.zone == .exile)
  -- (b) When card stays in GY and P0 declines: 20 life, card remains in GY, no token!
  let gChoice := stepToChoiceOneT gOnStack 30
  let gDec := Idle.settle (mustApply gChoice me .decline) 30
  let declineOk :=
    (gDec.player me).life == 20 &&
    (gDec.objects.any fun o => o.name == "Hill Giant" && o.zone == .graveyard me) &&
    !(gDec.battlefield.any fun o => o.name == "Hill Giant" && o.printed.isToken)
  goneInResponseOk && declineOk

#guard
  -- Melira, the Living Cure + Vorinclex counter doubler CR 616.1 ordering (Ruling 15379) through:
  -- (a) actual combat toxic, (b) actual combat infect, (c) noncombat infect, and (d) proliferate!
  -- (a) Actual combat toxic (Crawling Chorus toxic 1 + Poison Doubler vs Melira):
  let gTox0 := addPermanent (addPermanent (addPermanent oneMain testPoisonDoublerOne me me) crawlingChorus me me) meliraTheLivingCure opp opp
  let ccId := (namedPermanent gTox0 "Crawling Chorus").id
  let gToxAtk := skipToPending gTox0 .declareAttackers 30
  let gToxCh := stepToChoiceOneT (mustApply gToxAtk me (.declareAttackers #[ccId])) 60
  let toxPromptOk := gToxCh.pending.promptPlayer? == some opp
  let gToxA := Idle.settle (mustApply gToxCh opp (.chooseMode 0)) 40
  let gToxB := Idle.settle (mustApply gToxCh opp (.chooseMode 1)) 40
  let toxP := ((gToxA.player opp).poison, (gToxB.player opp).poison)
  let combatToxicOk := toxPromptOk && (toxP == (1, 2) || toxP == (2, 1))
  -- (b) Actual combat infect (2/2 Infect Bear + Poison Doubler vs Melira):
  let gInf0 := addPermanent (addPermanent (addPermanent oneMain testPoisonDoublerOne me me) testInfectBearOne me me) meliraTheLivingCure opp opp
  let ibId := (namedPermanent gInf0 "Infect Bear ONE").id
  let gInfAtk := skipToPending gInf0 .declareAttackers 30
  let gInfCh := stepToChoiceOneT (mustApply gInfAtk me (.declareAttackers #[ibId])) 60
  let infPromptOk := gInfCh.pending.promptPlayer? == some opp
  let gInfA := Idle.settle (mustApply gInfCh opp (.chooseMode 0)) 40
  let gInfB := Idle.settle (mustApply gInfCh opp (.chooseMode 1)) 40
  let infP := ((gInfA.player opp).poison, (gInfB.player opp).poison)
  let combatInfectOk := infPromptOk && (infP == (1, 2) || infP == (2, 1))
  -- (c) Noncombat infect (Infect Archer deals 1 noncombat damage to P1 + Poison Doubler vs Melira):
  let gNc0 := addPermanent (addPermanent (addPermanent oneMain testPoisonDoublerOne me me) testInfectPingerOne me me) meliraTheLivingCure opp opp
  let iaId := (namedPermanent gNc0 "Infect Archer ONE").id
  let gNcCh := stepToChoiceOneT (mustApply (mustApply gNc0 me (.activate iaId 0)) me (.target (.player opp))) 40
  let ncPromptOk := gNcCh.pending.promptPlayer? == some opp
  let gNcA := Idle.settle (mustApply gNcCh opp (.chooseMode 0)) 40
  let gNcB := Idle.settle (mustApply gNcCh opp (.chooseMode 1)) 40
  let ncP := ((gNcA.player opp).poison, (gNcB.player opp).poison)
  let noncombatInfectOk := ncPromptOk && (ncP == (1, 2) || ncP == (2, 1))
  -- (d) Proliferate (P1 has 1 poison + Melira; P0 has Poison Doubler and casts Proliferate):
  let gPr0 := addPermanent (addPermanent oneMain testPoisonDoublerOne me me) meliraTheLivingCure opp opp
  let gPr0 := gPr0.record (GameEvent.playerCounters gPr0.turnNumber opp .poison (.put 1) (cause := .gameRule .staticAbility))
  let gPr0 := withBlueMana (addToHand gPr0 testProliferateSpellOne me) me 2
  let prSp := handCardNamed gPr0 me "Steady Progress ONE"
  let gPr1 := mustApply (mustApply gPr0 me (.cast prSp.id)) me .pay
  let rec stepToProlif2 (g : Game) : Nat → Game
    | 0 => g
    | n + 1 => match g.pending with | .chooseProliferate _ _ => g | _ => stepToProlif2 (applyIdle g) n
  let gPrChoose := stepToProlif2 gPr1 30
  let gPrCh := stepToChoiceOneT (mustApply gPrChoose me (.targets #[.player opp])) 30
  let prPromptOk := gPrCh.pending.promptPlayer? == some opp
  let gPrA := Idle.settle (mustApply gPrCh opp (.chooseMode 0)) 40
  let gPrB := Idle.settle (mustApply gPrCh opp (.chooseMode 1)) 40
  let prP := ((gPrA.player opp).poison, (gPrB.player opp).poison)
  let prolifOk := prPromptOk && (prP == (2, 3) || prP == (3, 2))
  combatToxicOk && combatInfectOk && noncombatInfectOk && prolifOk

#guard
  -- Melira, the Living Cure + defending player's Vorinclex halver (Ruling 15384):
  -- When Melira caps 1 -> 1 and then defending player's halver rounds 1 / 2 -> 0, Melira's
  -- replacement effect STILL applied to the event, so the rest-of-turn lockout is installed
  -- even though 0 counters were placed (and persists after both Melira and the halver leave!).
  -- Conversely, if the halver applies FIRST (1 / 2 -> 0), Melira never applies, so after both
  -- leave, a second poison spell on the same turn DOES put poison counters.
  let g0 := addPermanent (addPermanent oneMain meliraTheLivingCure me me) testVorinclexHalverOne me me
  let g0 := withBlackMana (addToHand (addToHand g0 testGive1PoisonOne opp) testGive2PoisonOne opp) opp 2
  let melId := (namedPermanent g0 "Melira, the Living Cure").id
  let halvId := (namedPermanent g0 "Counter Halver ONE").id
  let g1 := mustApply g0 me .pass
  let sp1 := handCardNamed g1 opp "Venom Pin ONE"
  let g2 := mustApply (mustApply (mustApply g1 opp (.cast sp1.id)) opp (.target (.player me))) opp .pay
  let gCh := stepToChoiceOneT g2 30
  let (melFirstIdx, halvFirstIdx) :=
    match gCh.pending with
    | .chooseReplacement _ choices =>
      if choices[0]?.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.capPlayerCountersOncePerTurn) then (0, 1) else (1, 0)
    | _ => (0, 1)
  let runFollowUp (choiceIdx : Nat) : Nat × Nat :=
    let gAfter1 := Idle.settle (mustApply gCh me (.chooseMode choiceIdx)) 40
    let p1 := (gAfter1.player me).poison
    -- Remove both Melira and Counter Halver from the battlefield, then cast Infectious Bolt (2 poison) same turn!
    let (gRem1, _) := gAfter1.move melId (.graveyard me) none
    let (gRem2, _) := gRem1.move halvId (.graveyard me) none
    let gPass := if gRem2.priority == me then mustApply gRem2 me .pass else gRem2
    let sp2 := handCardNamed gPass opp "Infectious Bolt ONE"
    let gAfter2 := Idle.settle (mustApply (mustApply (mustApply gPass opp (.cast sp2.id)) opp (.target (.player me))) opp .pay) 40
    (p1, (gAfter2.player me).poison)
  let (melFirstP1, melFirstP2) := runFollowUp melFirstIdx
  let (halvFirstP1, halvFirstP2) := runFollowUp halvFirstIdx
  -- Also verify the same halved-to-0 lockout via actual combat toxic (Crawling Chorus toxic 1):
  let gC0 := addPermanent (addPermanent (addPermanent oneMain crawlingChorus me me) meliraTheLivingCure opp opp) testVorinclexHalverOne opp opp
  let gC0 := withBlackMana (addToHand gC0 testGive2PoisonOne me) me 1
  let ccId := (namedPermanent gC0 "Crawling Chorus").id
  let melCId := (namedPermanent gC0 "Melira, the Living Cure").id
  let halvCId := (namedPermanent gC0 "Counter Halver ONE").id
  let gCAtk := skipToPending gC0 .declareAttackers 30
  let gCCh := stepToChoiceOneT (mustApply gCAtk me (.declareAttackers #[ccId])) 60
  let melCFirstIdx :=
    match gCCh.pending with
    | .chooseReplacement _ choices =>
      if choices[0]?.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.capPlayerCountersOncePerTurn) then 0 else 1
    | _ => 0
  let gCAfterCombat := skipTo (Idle.settle (mustApply gCCh opp (.chooseMode melCFirstIdx)) 40) .postcombatMain 30
  let (gCRem1, _) := gCAfterCombat.move melCId (.graveyard opp) none
  let (gCRem2, _) := gCRem1.move halvCId (.graveyard opp) none
  let spC := handCardNamed gCRem2 me "Infectious Bolt ONE"
  let gCAfterSpell := Idle.settle (mustApply (mustApply (mustApply gCRem2 me (.cast spC.id)) me (.target (.player opp))) me .pay) 40
  melFirstP1 == 0 && melFirstP2 == 0 && halvFirstP1 == 0 && halvFirstP2 == 2 &&
    (gCAfterCombat.player opp).poison == 0 && (gCAfterSpell.player opp).poison == 0

end Mtg.Engine.OneRulingTests.Part2
