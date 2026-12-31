import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TheBrothersWar
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# The Brothers' War (BRO) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *The Brothers' War* (BRO) is recorded
in `uniqueOracleRulings` (225 unique comments across 151 ruled playable cards /
598 card-ruling pairs: 144 new BRO rulings `16109–16252` plus 81 shared with
earlier sets). Full BRO catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

- **`Part1` (table invariants & verbatim ruling text checks)**: verifies
  `uniqueOracleRulingCount`, `uniqueBroOracleRulingCount`, set tagging, and
  verbatim text via `checkRulingCommentsExact` for all 144 new BRO rulings
  (`16109–16252`).
- **`Part2` (live `Game` & parser `#guard`s)**: executes live gameplay scenarios
  and targeted parser checks covering:
  - **Prototype** (`16110`, `16119`, `16124`, `16131`, `16154`, `16202`,
    `16204`, `16224`, `16225`, `16226`, `16227`, `16232`): `Blitz Automaton`
    graveyard MV 7 vs prototype MV 3 and blink reset, `Hulking Metamorph` 3/3
    prototype vs 7/7 full copy and decline, `Arcane Proxy` resolution-time
    power check, `Boulderbranch Golem` and `Woodcaller Automaton` LKI,
    `Phyrexian Fleshgorger` ward life payment equal to current power,
    `Rootwire Amalgam` prototype LKI power, `Spotter Thopter` prototype and
    shrunk resolution-time scry count, and `Skitterbeam Battalion` prototyped
    token copies.
  - **All three Meld pairs** (`16122`, `16177`, `16180`, `16212`, `16219`,
    `16228`, `16237`): `Mishra, Claimed by Gix` + `Phyrexian Dragon Engine` →
    `Mishra, Lost to Phyrexia` (tapped & attacking, MV 7, BR color indicator,
    no attack-declaration triggers, dying returns both cards, and owner
    relative-order choice + replay when put on top or bottom of library),
    `Titania, Voice of Gaea` + `Argoth, Sanctum of Nature` → `Titania, Gaea
    Incarnate` (green color indicator, indefinite land animation), and `Urza,
    Lord Protector` + `The Mightstone and Weakstone` → `Urza, Planeswalker`
    (7 loyalty, WU color indicator, twice-per-turn loyalty activations).
  - **Mana-spent triggers, ETB replacements & forced-source choice**:
    `Bladecoil Serpent` (`{U}{U}`, `{B}{B}` 3-player simultaneous discard, and
    `{R}{R}` haste/trample guard), `Clay Champion` (`{G}{G}` ETB counters,
    `{W}{W}` trigger, and forced-source Forest/Plains/dual per-color choice at
    X=0), and `Steel Exemplar` (1-color vs 2-color cast check).
  - **Additional live BRO card & ruling checks**: `Draconic Destiny` (`16118`),
    `Mechanized Warfare` (`16200`), `Hostile Negotiations` (`16172` plus
    unequal-pile parser rejection), `Hurkyl, Master Wizard` (`16130`, `16203`),
    `Queen Kayla bin-Kroog` (`16127`, `16146` with *Rest in Peace*), `Soul
    Partition` (`16185`), `The Stone Brain` (`16222`, `16239`, `16250`), `The
    Temporal Anchor` (`16243`), `Visions of Phyrexia` (`16160`, `16174`),
    `Dreams of Steel and Oil` (`16166`, `16241`), `Meticulous Excavation`
    (`16167`), `Recommission` (`16144` with *March of the Machines*), `Urza's
    Sylex` (`16218`), `Mine` / `Power Plant` / `Tower Worker` (`16186`,
    `16251`, `16252`), `Tawnos, the Toymaker` (`16112`), `In the Trenches`
    (`16133`, `16198`), `Surge Engine` (`16142`, `16143`, `16195`), `Symmetry
    Matrix` (`16157`), `Fallaji Archaeologist`, `Liberator, Urza's
    Battlethopter` (`16208`), `Slagstone Refinery` (`16140`), `Fateful Handoff`
    (`16150`, `16213`), `Mishra's Domination`, `Kayla's Command` (`16179`),
    `Feldon, Ronom Excavator`, `Defabricate` (`16210`), `Teferi, Temporal
    Pilgrim` (−12 single shuffle per affected library), and `Mishra's Command`.
-/

namespace Mtg.Engine.BroRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 16395
#guard uniqueBroOracleRulingCount == 225
#guard uniqueBroOracleRulings.all (fun r => (broRuling r.id).id == r.id)
#guard uniqueBroOracleRulings.all (fun r => r.sets.any (· == "bro"))
#guard (uniqueBroOracleRulings.filter (fun r => r.id ≥ 16109)).size == 144

/-! ### Complete verbatim check for all 144 new BRO rulings (16109–16252) -/

#guard (checkRulingCommentsExact #[
  (16109, "\"This spell can't be countered\" means it can't be countered even by the ward keyword ability. The spell's controller may still pay the ward cost if it targets an artifact with ward, but Raze to the Ground won't be countered if they don't."),
  (16110, "A prototype card is a colorless card in every zone except the stack or the battlefield, as well as while on the stack or the battlefield if not cast as a prototyped spell. Ignore its alternative characteristics in those cases. For example, while it's in your graveyard, Blitz Automaton is a colorless creature card with mana value 7. It can't be the target of Recommission, a spell that targets an artifact or creature card with mana value 3 or less in your graveyard."),
  (16111, "A resolving copy of a permanent spell becomes a token, so the token isn't \"created.\" Effects that care about a token being created won't interact with a token that enters the battlefield because the triggered ability copied a permanent spell."),
  (16112, "A resolving copy of a permanent spell becomes a token, so the token isn't \"created.\" Effects that care about a token being created won't interact with a token that enters the battlefield from Tawnos, the Toymaker's ability."),
  (16113, "Abilities that trigger when a permanent \"becomes untapped\" won't trigger if a stun counter is removed instead."),
  (16114, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect].\" Some keyword abilities (such as equip and unearth) are activated abilities and will have colons in their reminder text."),
  (16115, "An activation cost of {X}{X} means that you pay twice X. If you want X to be 3, you pay {6} to activate Blast Zone’s ability."),
  (16116, "Any enters-the-battlefield abilities of the copied permanent will trigger when Hulking Metamorph enters the battlefield. Any \"as [this] enters the battlefield\" or \"[this] enters the battlefield with\" abilities of the chosen permanent will also work."),
  (16117, "As Alloy Animist's ability resolves, the target permanent keeps any other types and subtypes it had before it became an artifact creature."),
  (16118, "Being a Dragon isn't part of the activated ability the enchanted creature has. It's a Dragon in addition to its other types whether or not that ability has been activated."),
  (16119, "Casting a prototyped spell isn't the same as casting it for an alternative cost, and an alternative cost may be applied to a spell cast this way. For example, if an effect allows you to cast an artifact card without paying its mana cost, you could either cast Blitz Automaton normally, or as a prototyped spell."),
  (16120, "Corrupt counts any land you control with the subtype Swamp, not just ones named Swamp."),
  (16121, "Despite the appearance of the reminder text, the unearth abilities that Mishra, Tamer of Mak Fawa grants are activated abilities of each individual artifact card in your graveyard. They're not activated abilities of Mishra."),
  (16122, "During each of your turns, you may activate Urza, Planeswalker's loyalty abilities twice, whether that's activating the same ability two times, or activating two different abilities once each."),
  (16123, "Each of the cards needs to have mana value 3 or less. It's not the total mana value of the cards."),
  (16124, "Except for also being an artifact creature and having a different power and toughness, Hulking Metamorph copies exactly what was printed on the original permanent and nothing more (unless that permanent is itself copying something or is a token; see below). It doesn't copy whether that permanent is tapped or untapped, whether it has any counters on it or Auras attached to it, or any noncopy effects that have changed its power, toughness, types, color, and so on."),
  (16125, "For Urza, Prince of Kroog's activated ability, the token copies exactly what was printed on the original permanent, with the listed exceptions, and nothing else (unless that permanent is copying something else or is a token; see below). It doesn't copy whether that permanent is tapped or untapped, whether it has any counters on it or Auras and Equipment attached to it, or any non-copy effects that have changed its power, toughness, types, color, or so on."),
  (16126, "For the first ability, you don't choose which artifact to tap until the ability resolves."),
  (16127, "From among the discarded cards, you may choose an artifact or creature card with mana value 1, you may choose an artifact or creature card with mana value 2, and you may choose an artifact or creature card with mana value 3. Then put all the chosen cards onto the battlefield simultaneously."),
  (16128, "Gixian Skullflayer's triggered ability checks the number of cards in your graveyard both when it triggers and when it resolves. If there aren't three or more creature cards in your graveyard each time, you won't put a +1/+1 counter it."),
  (16129, "Goblin Blast-Runner doesn't need to have been on the battlefield at the time the permanent was sacrificed in order to get the bonus."),
  (16130, "Hurkyl need not have been on the battlefield at the time the noncreature spells were cast for the ability to trigger or for the spells to be counted."),
  (16131, "If Boulderbranch Golem leaves the battlefield before its enters-the-battlefield triggered ability resolves, use its power as it last existed on the battlefield to determine how much life is gained, not its power in the zone it moved to."),
  (16132, "If Hulking Metamorph somehow enters the battlefield at the same time as another permanent, Hulking Metamorph can't become a copy of that permanent. You may choose only a permanent that's already on the battlefield."),
  (16133, "If In the Trenches leaves the battlefield and later returns to the battlefield, it is a new object on the battlefield with no memory of the last time it was there. Its ability may be activated, even if it was activated a previous time it was on the battlefield."),
  (16134, "If In the Trenches leaves the battlefield before its activated ability resolves, the target permanent won't be exiled."),
  (16135, "If Mishra's Foundry becomes a creature and you haven't controlled it continuously since the beginning of your most recent turn, you won't be able to activate its first or last abilities, and it won't be able to attack (unless it somehow gains haste)."),
  (16136, "If Mishra's Foundry is already a creature, activating the second ability will override any previous effects that set its power and/or toughness to specific values. Other effects that are affecting its power and/or toughness, including +1/+1 counters and the effects of spells like Giant Growth, will continue to apply."),
  (16137, "If Mishra's Juggernaut can't attack for any reason (such as being tapped), then it doesn't attack. If there's a cost associated with having it attack, its controller isn't forced to pay that cost, so it doesn't have to attack in that case either."),
  (16138, "If Rescue Retriever leaves the battlefield before combat damage is dealt to your other attacking Soldiers, they will take damage as normal. Notably, this means it is usually a bad idea to attack with Rescue Retriever if your opponent could block it with a creature that has first strike and enough power to kill it."),
  (16139, "If Siege Veteran dies at the same time as one or more other nontoken Soldier creatures, its second ability will trigger for each of them."),
  (16140, "If Slagstone Refinery is put into a graveyard from the battlefield or exiled from the battlefield at the same time that one or more other nontoken artifacts controlled by the same player are put into a graveyard from the battlefield and/or exiled from the battlefield, its triggered ability will trigger once for each of them plus once for itself."),
  (16141, "If Static Net leaves the battlefield before its first ability resolves, the target permanent won't be exiled."),
  (16142, "If Surge Engine loses defender in some way other than its first ability, its second ability may still be activated. Likewise, if it becomes blue in some way other than its second ability, its last ability may still be activated. Note that an effect that allows a creature to \"attack as though it didn't have defender\" doesn't actually cause it to lose defender."),
  (16143, "If a Surge Engine whose last ability has been activated leaves the battlefield and comes back, it's a new object on the battlefield and its last ability can be activated again (once it's blue, of course)."),
  (16144, "If a noncreature artifact is returned to the battlefield this way and another effect would cause that artifact to be a creature while it is on the battlefield (such as the ability of March of the Machines), that artifact will enter the battlefield with an additional +1/+1 counter."),
  (16145, "If a permanent has more than one stun counter on it, only one will be removed each time it would become untapped."),
  (16146, "If a replacement effect causes cards you discard this way to be exiled rather than go to the graveyard, Queen Kayla bin-Kroog's ability can still find those cards in exile. You can still put cards discarded this way onto the battlefield with Queen Kayla's ability."),
  (16147, "If a replacement effect causes the milled cards to be exiled instead of going to the graveyard, this effect can still apply to the cards \"milled this way\" in exile."),
  (16148, "If a replacement effect causes the milled cards to be exiled rather than go to the graveyard, this effect can still apply to the cards \"milled this way\" in exile."),
  (16149, "If a tapped permanent with a stun counter on it would become untapped, a stun counter will be removed from it instead. This is a replacement effect."),
  (16150, "If an artifact or creature on the battlefield has {X} in its mana cost, X is 0."),
  (16151, "If an artifact or land that becomes a creature this way has been on the battlefield since the beginning of your upkeep (even if it wasn't a creature at the time), it can attack during your turn and its abilities may be activated."),
  (16152, "If an effect copies a prototyped spell, that copy (as well as the token it becomes on the battlefield) will have the same characteristics as the prototyped spell."),
  (16153, "If an effect says that damage can't be prevented, you can still take damage from untargeted sources, such as attacking creatures or spells that deal damage to each player."),
  (16154, "If another effect causes Arcane Proxy's power to be less than the mana value of the target card as the ability tries to resolve, the target is illegal. The card won't be exiled, and you won't get to cast a copy."),
  (16155, "If another effect modifies how much damage a source would deal to an opponent or a permanent they control, including preventing some of it, the player being dealt damage or the controller of the permanent being dealt damage chooses an order in which to apply those effects. If all of the damage is prevented, Mechanized Warfare's effect no longer applies."),
  (16156, "If damage dealt by a red or artifact source you control is being divided or assigned among multiple opponents and/or permanents opponents' control, divide the original amount before adding 1. For example, if you cast a red spell that deals 4 damage divided among any number of targets and you choose to have it deal 2 damage to a creature and 2 damage to that creature's controller, that spell will deal 3 damage to each of them instead."),
  (16157, "If one or more static abilities that apply to a creature entering the battlefield change its power or toughness, those abilities are considered when determining whether or not Symmetry Matrix's ability triggers. The same is true for replacement effects that apply to it, such as entering the battlefield with one or more +1/+1 counters or entering the battlefield as a copy of another creature."),
  (16158, "If the artifact was already a creature, its base power and toughness will each become 4. This overwrites any previous effects that set the creature's base power and toughness to specific values. Any power- or toughness-setting effects that start to apply after Mightstone's Animation becomes attached to the artifact will overwrite this effect."),
  (16159, "If the card in your graveyard is an illegal target as Emergency Weld tries to resolve, Emergency Weld is removed from the stack and you won't create a token."),
  (16160, "If the card you exiled with the first ability is an instant, you may play it during your end step after Visions of Phyrexia's last ability has already resolved and created a Powerstone token. We call this having your cake and compleating it too."),
  (16161, "If the chosen permanent is a token, Hulking Metamorph copies the original characteristics of that token as stated by the effect that put the token onto the battlefield, with the listed exceptions. Hulking Metamorph does not become a token."),
  (16162, "If the chosen permanent is copying something else (for example, if the chosen permanent is a Clone), then your Hulking Metamorph enters the battlefield as whatever the chosen permanent copied, with the stated exceptions."),
  (16163, "If the copied permanent is a token, the token created with Urza copies the original characteristics of that token as stated by the effect that created that token, with the listed exceptions."),
  (16164, "If the copied permanent is copying something else, then the token enters the battlefield as whatever that permanent copied, with the listed exceptions."),
  (16165, "If the creature you control is an illegal target as Epic Confrontation tries to resolve, the creature you control won't get +1/+2. If that creature is a legal target but the creature you don't control isn't, your creature will still get +1/+2. In both cases, neither creature will deal or be dealt damage."),
  (16166, "If the opponent has no artifact or creature cards in their hand, you must still choose an artifact or creature card from their graveyard to exile."),
  (16167, "If the target permanent has unearth and was put onto the battlefield using its unearth ability, this effect can still exile it and return it to its owner's hand."),
  (16168, "If the targeted creature card has an {X} in its mana cost, X is 0."),
  (16169, "If untapping a permanent is part of a cost (such as that of Halo Fountain's first ability), you may pay that cost by \"untapping\" a tapped permanent with a stun counter on it. The stun counter will be removed and the creature will remain tapped. However, the cost will still be paid."),
  (16170, "If you attack the same player with two Terisian Mindbreakers, that player will mill half their library as the first Mindbreaker's ability resolves. Then they will mill half of what remains in their library as the second Mindbreaker's ability resolves. They do not mill their entire library unless their library only had three or fewer cards to begin with."),
  (16171, "If you choose the first mode and that player is an illegal target by the time Titania's Command would resolve, the spell is removed from the stack and none of its effects happen."),
  (16172, "If you have fewer than six cards in your library, the second pile will be smaller than the first. If you have fewer than four cards in your library, only the first pile will have cards in it at all, and the second pile will be empty. You may choose to turn the empty pile face up, but your opponent will probably choose to give you the empty pile regardless, unless they're feeling especially generous."),
  (16173, "If you manage to activate Saheeli's last ability multiple times, each emblem you get is applied independently. For example, if you have two of those emblems, artifact creatures you control get +2/+2 and artifact spells you cast cost {2} less."),
  (16174, "If you played a card from exile for any reason, the ability won't trigger, even if it wasn't the card you exiled with the first ability."),
  (16175, "In a multiplayer game, if Static Net's owner leaves the game, the exiled card will return to the battlefield. Because the one-shot effect that returns the card isn't an ability that goes on the stack, it won't cease to exist along with the leaving player's spells and abilities on the stack."),
  (16176, "In a multiplayer game, if the owner of In the Trenches leaves the game, the exiled card will return to the battlefield. Because the one-shot effect that returns the card isn't an ability that goes on the stack, it won't cease to exist along with the leaving player's spells and abilities on the stack."),
  (16177, "Mishra, Lost to Phyrexia enters the battlefield tapped and attacking, but since it wasn't declared as an attacker, no abilities that trigger when a creature attacks will trigger."),
  (16178, "Myrel, Shield of Argive's first ability prevents opponents from activating abilities of permanents on the battlefield that are artifacts, creatures, and/or enchantments. It doesn't prevent activated abilities from cards in any zone other than the battlefield. Notably, this means that your opponents may still activate abilities of cards in their graveyard (such as unearth)."),
  (16179, "None of the modes have any targets. Notably, this means that you don't have to choose a creature for the second mode until the spell resolves."),
  (16180, "Note that the permanent represented by the combined back faces has a color indicator."),
  (16181, "On the other hand, if untapping multiple permanents is part of a cost (such as that of Halo Fountain's last two abilities), you can't \"untap\" the same permanent more than once to pay that cost."),
  (16182, "One card in each pair of meld cards has an ability that instructs you to exile the two cards and meld them. If you control more than one object with one of those names, you select one object with that name to exile."),
  (16183, "Overwhelming Remorse's first ability can't reduce its cost to less than {B}."),
  (16184, "Overwhelming Remorse's first ability doesn't change its mana cost or mana value. It just reduces the cost to cast the spell."),
  (16185, "Playing the exiled card follows all normal timing rules for a card of that type, and its owner must pay all costs (including the additional {2} if applicable) to cast it this way."),
  (16186, "Power Plant Worker will get two +1/+1 counters instead of getting +2/+2 if, at the time the ability resolves, you control at least one creature named Mine Worker and at least one creature named Tower Worker."),
  (16187, "Rescue Retriever prevents damage to other attacking Soldiers even if it isn't also attacking."),
  (16188, "Sarinth Greatwurm's second ability triggers whenever a land enters the battlefield under any player's control, not just under your control."),
  (16189, "Since Skystrike Officer's activated ability doesn't have a tap symbol in its cost, you can tap creatures that haven't been under your control since your most recent turn began (including Skystrike Officer itself if you'd like) to pay the cost."),
  (16190, "Since none of the modes have targets, you don't have to choose which creature is getting the counters or which cards you're returning until Gix's Command resolves."),
  (16191, "Static Net's first ability creates two one-shot effects: one that exiles the permanent when the ability resolves, and another that returns the exiled card to the battlefield immediately after Static Net leaves the battlefield."),
  (16192, "Stun counters are not keyword counters, and they don't cause the permanents they're on to gain any abilities. They won't be affected by effects that cause permanents to lose all abilities."),
  (16193, "Stun counters exist independently of the effects that created them. If a permanent has no stun counters on it, it will untap as normal."),
  (16194, "Stun counters replace untapping for any reason, including players untapping tapped permanents during their untap steps."),
  (16195, "Surge Engine's last ability can be activated only once per game, not once per turn."),
  (16196, "Tawnos's Tinkering doesn't grant haste, so if a noncreature permanent that entered the battlefield since the beginning of your upkeep becomes a creature this way, it can't attack until your next turn. Any activated abilities that it has with a {T} symbol in their cost also can't be activated until your next upkeep step. Notably, this means a land that entered the battlefield after your last upkeep can't be tapped for mana if it becomes a creature this way."),
  (16197, "The ability of that Construct token does count the Construct itself, so it'll be at least 1/1."),
  (16198, "The activated ability can only be activated once per game. If the ability is countered or otherwise fails to resolve after being activated, it can't be activated again."),
  (16199, "The activated ability is a single ability that creates two one-shot effects: one that exiles the permanent when the ability resolves, and another that returns the exiled card to the battlefield immediately after In the Trenches leaves the battlefield."),
  (16200, "The additional 1 damage is dealt by the original source of damage. The additional damage isn't dealt by Mechanized Warfare."),
  (16201, "The amount of damage dealt to a creature is not bounded by its toughness, and the amount of damage dealt to a player is not bounded by that player's life total. For example, if Corrupt deals 6 damage to a 2/2 creature, you'll gain 6 life."),
  (16202, "The amount of life an opponent needs to pay for that spell or ability to resolve is equal to Phyrexian Fleshgorger's power at the time the ward ability resolves, which may be different from its power when the ward ability triggered. If Phyrexian Fleshgorger is no longer on the battlefield at the time the ward ability resolves, use the power it had the last time it was on the battlefield to determine how much life that player must pay (though if Phyrexian Fleshgorger was the only target, the spell has no legal targets anymore and hence it would not resolve even if they pay the life)."),
  (16203, "The card types that a noncreature spell can have are artifact, battle, enchantment, instant, kindred, planeswalker, and sorcery. Subtypes, like Human and Equipment, and supertypes, like snow and legendary, aren't card types."),
  (16204, "The copies will have the same mana cost, mana value, color, power, and toughness as Skitterbeam Battalion, which vary depending on whether it was cast as a prototyped spell."),
  (16205, "The cost reduction provided by Saheeli's emblem can never reduce the colored mana costs of an artifact spell."),
  (16206, "The enchanted permanent doesn't untap during its controller's untap step even if you didn't pay {3}."),
  (16207, "The first activated ability affects only artifact creatures you control at the time it resolves. Any artifact creatures that come under your control later in the turn won't be affected."),
  (16208, "The last ability cares only about the amount of mana that was actually spent to cast the spell, regardless of its mana cost."),
  (16209, "The last ability will trigger if you discard artifact cards for any reason, not just due to its activated ability."),
  (16210, "The last mode can target delayed triggered abilities. Notably, it can target the delayed triggered ability that exiles an unearthed permanent at the beginning of the next end step. If that delayed triggered ability is countered, the unearthed permanent remains on the battlefield indefinitely. It will still be exiled, however, if it would die or otherwise leave the battlefield for any other reason."),
  (16211, "The life you gain is equal to the damage dealt by Corrupt, not necessarily to the number of Swamps you control (if some or all of the damage is prevented, for example)."),
  (16212, "The mana value of a melded permanent is the sum of the mana values of its front faces. A creature that becomes a copy of a melded permanent has only the characteristics of that combined back face, and its mana value is 0."),
  (16213, "The mana value of an artifact creature that was cast as a prototype is based on the prototype mana cost rather than the card's usual mana cost."),
  (16214, "The prototype ability functions in any zone that the spell could be cast from. For example, if an effect allows you to cast artifact spells from your graveyard, you could cast a prototyped Blitz Automaton from your graveyard."),
  (16215, "The swamps are counted on resolution."),
  (16216, "The third ability applies only to casting spells. It does not, for example, change when you may activate abilities that can be activated \"only as a sorcery.\""),
  (16217, "The token is a Soldier creature in addition to its other types. Its base power and toughness is 1/1. These are the copiable values of the token's characteristics that other effects may copy."),
  (16218, "The triggered ability of Urza's Sylex will resolve before the activated ability. This means that you choose whether to pay {2} and search your library before any player chooses lands. Notably, this means that the other players will get to know which planeswalker card you searched for before choosing any lands."),
  (16219, "Titania, Gaea Incarnate's last ability doesn't have a duration, which means that the land remains a creature indefinitely."),
  (16220, "Trench Stalker doesn't need to have been on the battlefield when you drew the cards. If you draw two cards, then play Trench Stalker, it has deathtouch and lifelink this turn."),
  (16221, "Turn-based actions and special actions like the normal card draw, combat damage, or turning a face-down creature face up can't be targeted. Mana abilities also can't be targeted."),
  (16222, "Unlike most effects of this kind, The Stone Brain's ability allows its controller to choose the name of a basic land. Note that you may only search for up to four copies of that card, even if you find more of them."),
  (16223, "Urza, Lord Protector's first ability can't reduce the colored mana costs of spells you cast."),
  (16224, "Use Rootwire Amalgam's power as it existed the last time it was on the battlefield (not the power of the creature card in the graveyard) to determine the value of X."),
  (16225, "Use Spotter Thopter's power at the time its triggered ability resolves (not the time it triggered) to determine the value of X. If Spotter Thopter is no longer on the battlefield at the time the ability resolves, use its power as it existed the last time it was on the battlefield."),
  (16226, "Use Woodcaller Automaton's power and toughness at the time its triggered ability resolves to determine the base power and toughness of the Treefolk creature land. If Woodcaller Automaton is no longer on the battlefield, use the power and toughness it had the last time it was on the battlefield."),
  (16227, "Use the appropriate printed power and toughness (either 7/7 or 3/3) to determine the result of Hulking Metamorph's copy effect."),
  (16228, "When a pair of cards are melded, the result is a single creature that's represented by two cards. If the melded creature dies, both cards are put into your graveyard. As it leaves the battlefield, both of those cards are turned face up again. If the cards are put on the top or bottom of your library, you choose their relative order."),
  (16229, "When casting a prototyped spell, use only its prototype characteristics to determine whether it's legal to cast it. For example, if Blitz Automaton is exiled with the last ability of Chandra, Dressed to Kill, you would be able to cast it for {2}{R} (because it's a red spell), even though you wouldn't be able to cast it as a colorless spell for its normal cost."),
  (16230, "When two cards are exiled and melded, they each leave the battlefield, then return together as one new object with no relation to either of the objects that left the battlefield. Counters, Auras, Equipment, and other effects that affected those two cards don't affect the melded permanent."),
  (16231, "You can activate the ability multiple times targeting the same land to add more counters."),
  (16232, "You can choose not to copy anything. In that case, Hulking Metamorph simply enters the battlefield as a 7/7 (or 3/3) artifact creature."),
  (16233, "You can tap any untapped artifact or creature you control, including a creature you haven't controlled continuously since the beginning of your most recent turn, to pay the cost of Citanul Stalwart's activated ability. However, you must have controlled Citanul Stalwart continuously since the beginning of your most recent turn."),
  (16234, "You can't cast Emergency Weld without an artifact or creature card in your graveyard to target."),
  (16235, "You can't cast Epic Confrontation unless you choose both a creature you control and a creature you don't control as targets."),
  (16236, "You choose the target creature as you put Steel Seraph's triggered ability on the stack. You choose which ability that creature gains as the ability resolves."),
  (16237, "You choose which player or planeswalker Mishra, Lost to Phyrexia is attacking as it enters the battlefield."),
  (16238, "You don't choose a target for Terror Ballista's triggered ability when it attacks. If you choose to sacrifice a creature, a second triggered ability triggers and you choose a target for that second ability. Players may respond as normal to this second ability."),
  (16239, "You don't have to choose the name of a card that you've already seen this game; you may guess at a card you think your opponent might have in their deck, if you'd like."),
  (16240, "You don't have to reveal the card if it's a land card. You may choose not to reveal it and instead put it into your graveyard."),
  (16241, "You must choose an artifact or creature card from their hand if they reveal one. Similarly, you must choose an artifact or creature card from their graveyard if one exists there."),
  (16242, "You must control two or more other creatures both when the first ability triggers and when it resolves. If you control fewer than two other creatures at either time, you won't draw a card."),
  (16243, "You must follow all normal timing rules for a card you play using The Temporal Anchor's last ability and, if it's a spell, you must pay its costs to cast it."),
  (16244, "You must follow all normal timing rules for a card you play using Visions of Phyrexia's first ability and, if it's a spell, you must pay its costs to cast it."),
  (16245, "You must pay all costs and follow all normal timing rules for spells cast using the first ability of Mishra's Research Desk."),
  (16246, "You must pay all costs and follow all normal timing rules when casting a spell this way."),
  (16247, "You put a +1/+1 counter on Ravenous Gigamole if you don't put a creature card into your hand with its ability, even if there wasn't a creature card among the milled cards."),
  (16248, "You put a +1/+1 counter on Tomakul Scrapsmith if you don't put an artifact card into your hand with its ability, even if there wasn't an artifact card among the milled cards."),
  (16249, "You sacrifice the artifact only if you still control it at the beginning of the next end step. If that artifact has left the battlefield, even if it later came back, you don't sacrifice it."),
  (16250, "You target a player as The Stone Brain's activated ability is put on the stack, but you don't name a card until it resolves. Notably, this means that players don't get to respond to the ability knowing what card you will name."),
  (16251, "You will add {C}{C}{C} instead of {C} if you control at least one creature named Mine Worker and at least one creature named Power Plant Worker."),
  (16252, "You will gain 3 life instead of 1 if, at the time the ability resolves, you control at least one creature named Power Plant Worker and at least one creature named Tower Worker.")
]) == none

end Mtg.Engine.BroRulingTests.Part1

namespace Mtg.Engine.BroRulingTests.Part2

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def broMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def stepToChoiceBro (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ | .scry .. | .resolveRandom _ | .payWard .. => g
    | _ => stepToChoiceBro (applyIdle g) n

private def testMarchOfMachinesBro : CardDef :=
  fromOracle [
    "Clockwork March Bro",
    "{3}{U}",
    "Enchantment",
    "Each noncreature artifact is an artifact creature with power and toughness each equal to its mana value."
  ]

private def testSimpleArtifactBro : CardDef :=
  fromOracle [
    "Brass Relic Bro",
    "{2}",
    "Artifact"
  ]

private def testArtifact1Bro : CardDef :=
  fromOracle [
    "Tiny Gear Bro",
    "{1}",
    "Artifact"
  ]

private def testArtifact3Bro : CardDef :=
  fromOracle [
    "Heavy Gear Bro",
    "{3}",
    "Artifact"
  ]

private def testColorlessInstantBro : CardDef :=
  fromOracle [
    "Ghostfire Pulse Bro",
    "{2}",
    "Instant",
    "Draw a card."
  ]

private def testBounceCreatureBro : CardDef :=
  fromOracle [
    "Quick Unsummon Bro",
    "{U}",
    "Instant",
    "Return target creature to its owner's hand."
  ]

private def testDestroyCreatureBro : CardDef :=
  fromOracle [
    "Quick Doom Bro",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testBlinkBro : CardDef :=
  fromOracle [
    "Quick Blink Bro",
    "{W}",
    "Instant",
    "Exile target permanent you control, then return that card to the battlefield under its owner's control."
  ]

private def testAttackWitnessBro : CardDef :=
  fromOracle [
    "Attack Watcher Bro",
    "{1}{W}",
    "Creature — Human Soldier",
    "1/2",
    "Whenever a creature you control attacks, you gain 3 life."
  ]

private def testDebuffBro : CardDef :=
  fromOracle [
    "Shrink Ray Bro",
    "{U}",
    "Instant",
    "Target creature gets -1/-0 until end of turn."
  ]

private def testRedArtifactPingerBro : CardDef :=
  fromOracle [
    "Ember Automaton Bro",
    "{2}{R}",
    "Artifact Creature — Construct",
    "2/2",
    "Lifelink",
    "{T}: This creature deals 2 damage to target player."
  ]

private def testUnearthCreatureBro : CardDef :=
  fromOracle [
    "Scrap Automaton Bro",
    "{3}",
    "Artifact Creature — Construct",
    "2/2",
    "Unearth {1}{R}"
  ]

private def testBeastSpellBro : CardDef :=
  fromOracle [
    "Wild Fang Bro",
    "{1}{G}",
    "Creature — Beast",
    "3/2"
  ]

private def testPumpTwoBro : CardDef :=
  fromOracle [
    "Valor Chant Bro",
    "{1}{W}",
    "Enchantment",
    "Creatures you control get +1/+0."
  ]

private def testScrySpellBro : CardDef :=
  fromOracle [
    "Deep Peer Bro",
    "{U}",
    "Instant",
    "Scry 2."
  ]

private def testXArtifactBro : CardDef :=
  fromOracle [
    "X-Coil Bro",
    "{X}{2}",
    "Artifact"
  ]

/-! ### 1. Prototype: graveyard MV 7 vs cast prototype MV 3 (16110, 16119) -/

#guard
  -- Blitz Automaton in graveyard has MV 7 (colorless), NOT targetable by Recommission (MV <= 3)
  let g0 := withWhiteMana (addToHand (addToGraveyard broMain blitzAutomaton me) recommission me) me 4
  let recomm := handCardNamed g0 me "Recommission"
  let blitzGy := namedGraveyardCard g0 me "Blitz Automaton"
  let gyRejected := !(g0.castSpell me recomm.id).isOk
  -- Cast Blitz Automaton as a prototyped spell ({2}{R}, red 3/2, MV 3)
  let g1 := withRedMana (addToHand broMain blitzAutomaton me) me 4
  let bHand := handCardNamed g1 me "Blitz Automaton"
  let gProto := Idle.settle (mustApply (mustApply g1 me (.castPrototyped bHand.id)) me .pay) 40
  let bProto := namedPermanent gProto "Blitz Automaton"
  let protoOk :=
    gProto.power bProto == 3 &&
    gProto.toughness bProto == 2 &&
    gProto.objectManaValue bProto == 3 &&
    (gProto.colors bProto).red
  -- Blinking a prototyped permanent returns it as full 6/4 MV 7 colorless
  let g2 := withWhiteMana (addToHand gProto testBlinkBro me) me 2
  let bl := handCardNamed g2 me "Quick Blink Bro"
  let gBlinked := Idle.settle (mustApply (proposeTargeted g2 me bl.id (.permanent bProto.id)) me .pay) 40
  let bFull := namedPermanent gBlinked "Blitz Automaton"
  gyRejected && g0.objectManaValue blitzGy == 7 && protoOk &&
    gBlinked.power bFull == 6 && gBlinked.toughness bFull == 4 &&
    gBlinked.objectManaValue bFull == 7 && (gBlinked.colors bFull).isColorless

/-! ### 2. Hulking Metamorph: 3/3 prototype copy vs 7/7 full copy & decline (16124, 16227, 16232) -/

#guard
  -- Prototype cast copying Grizzly Bears -> 3/3 artifact creature Bear
  let g0 := withBlueMana (addToHand (addPermanent broMain grizzlyBears me me) hulkingMetamorph me) me 6
  let hm := handCardNamed g0 me "Hulking Metamorph"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gAsk := stepToChoiceBro (mustApply (mustApply g0 me (.castPrototyped hm.id)) me .pay) 30
  let gDone : Game :=
    match gAsk.pending with
    | .chooseReplacement p choices => Idle.settle (mustApply gAsk p (.chooseReplacement choices[0]!)) 30
    | _ => Idle.settle gAsk 30
  let copies := gDone.battlefield.filter (fun o => o.id != bear.id)
  let protoCopyOk :=
    match copies[0]? with
    | some c =>
      gDone.name c == "Grizzly Bears" &&
      gDone.power c == 3 && gDone.toughness c == 3 &&
      gDone.isArtifact c && gDone.isCreature c
    | none => false
  -- Full cast copying Grizzly Bears -> 7/7 artifact creature Bear
  let gF0 := withBlueMana (addToHand (addPermanent broMain grizzlyBears me me) hulkingMetamorph me) me 10
  let hmF := handCardNamed gF0 me "Hulking Metamorph"
  let bearF := namedPermanent gF0 "Grizzly Bears"
  let gFAsk := stepToChoiceBro (mustApply (mustApply gF0 me (.cast hmF.id)) me .pay) 30
  let gFDone : Game :=
    match gFAsk.pending with
    | .chooseReplacement p choices => Idle.settle (mustApply gFAsk p (.chooseReplacement choices[0]!)) 30
    | _ => Idle.settle gFAsk 30
  let copiesF := gFDone.battlefield.filter (fun o => o.id != bearF.id)
  let fullCopyOk :=
    match copiesF[0]? with
    | some c =>
      gFDone.name c == "Grizzly Bears" &&
      gFDone.power c == 7 && gFDone.toughness c == 7 &&
      gFDone.isArtifact c && gFDone.isCreature c
    | none => false
  -- Declining copy enters as 3/3 Hulking Metamorph when prototyped
  let gDecl : Game :=
    match gAsk.pending with
    | .chooseReplacement p choices => Idle.settle (mustApply gAsk p (.chooseReplacement choices[1]!)) 30
    | _ => Idle.settle gAsk 30
  let hmDecl := namedPermanent gDecl "Hulking Metamorph"
  protoCopyOk && fullCopyOk && gDecl.power hmDecl == 3 && gDecl.toughness hmDecl == 3

/-! ### 3. Arcane Proxy: resolution-time power check (16154) -/

#guard
  -- Cast prototyped (2/1) targeting MV 2 instant in GY; shrink to 1/1 in response -> target becomes illegal
  let g0 := withBlueMana (addToHand (addToHand (addToGraveyard broMain testColorlessInstantBro me) arcaneProxy me) testDebuffBro me) me 6
  let ap := handCardNamed g0 me "Arcane Proxy"
  let instGy := namedGraveyardCard g0 me "Ghostfire Pulse Bro"
  let gCast := mustApply (mustApply g0 me (.castPrototyped ap.id)) me .pay
  let gEtb := passBoth gCast
  let apBf := namedPermanent gEtb "Arcane Proxy"
  -- Put Arcane Proxy trigger targeting MV 2 instant on stack
  let gTrig := withBlueMana (mustApply gEtb me (.target (.card instGy.id))) me 2
  -- Respond with Shrink Ray (-1/-0 -> power 1 < MV 2)
  let shrink := handCardNamed gTrig me "Shrink Ray Bro"
  let gResp := mustApply (proposeTargeted gTrig me shrink.id (.permanent apBf.id)) me .pay
  let gDone := Idle.settle gResp 40
  -- Target was illegal at resolution: card stays in graveyard (not exiled)
  gDone.objects.any (fun o => o.name == "Ghostfire Pulse Bro" && o.zone == .graveyard me)

/-! ### 4. Boulderbranch Golem & Woodcaller Automaton LKI (16131, 16226) -/

#guard
  -- Boulderbranch Golem cast prototyped (3/3); destroyed before ETB trigger resolves -> still gains 3 life (LKI)
  let g0 := withGreenMana (addToHand (addToHand broMain boulderbranchGolem me) testDestroyCreatureBro me) me 6
  let bg := handCardNamed g0 me "Boulderbranch Golem"
  let gRes := mustApply (mustApply g0 me (.castPrototyped bg.id)) me .pay
  let gTrig := withBlackMana (passBoth gRes) me 2
  let bgBf := namedPermanent gTrig "Boulderbranch Golem"
  let doom := handCardNamed gTrig me "Quick Doom Bro"
  let gKill := mustApply (proposeTargeted gTrig me doom.id (.permanent bgBf.id)) me .pay
  let gDone := Idle.settle gKill 40
  -- Woodcaller Automaton cast prototyped (3/3), bounced before trigger resolves -> land still becomes 3/3 Treefolk
  let gW0 := withGreenMana (addToHand (addToHand (addPermanent broMain forest me me) woodcallerAutomaton me) testBounceCreatureBro me) me 6
  let wa := handCardNamed gW0 me "Woodcaller Automaton"
  let fLand := namedPermanent gW0 "Forest"
  let gWRes := mustApply (mustApply gW0 me (.castPrototyped wa.id)) me .pay
  let gWTrig := passBoth gWRes
  let waBf := namedPermanent gWTrig "Woodcaller Automaton"
  let gWSt := withBlueMana (mustApply gWTrig me (.target (.permanent fLand.id))) me 2
  let uns := handCardNamed gWSt me "Quick Unsummon Bro"
  let gWBounce := mustApply (proposeTargeted gWSt me uns.id (.permanent waBf.id)) me .pay
  let gWDone := Idle.settle gWBounce 40
  let fAfter := namedPermanent gWDone "Forest"
  !onBattlefield gDone "Boulderbranch Golem" &&
    (gDone.player me).life == 23 &&
    !onBattlefield gWDone "Woodcaller Automaton" &&
    gWDone.isCreature fAfter &&
    gWDone.power fAfter == 3 && gWDone.toughness fAfter == 3 &&
    gWDone.hasSimpleKeyword fAfter .haste

/-! ### 5. Meld Pair 1: Mishra, Claimed by Gix + Phyrexian Dragon Engine (16177, 16180, 16212, 16228) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent broMain mishraClaimedByGix me me) phyrexianDragonEngine me me) testAttackWitnessBro me me
  let mishra := namedPermanent g0 "Mishra, Claimed by Gix"
  let engine := namedPermanent g0 "Phyrexian Dragon Engine"
  let gComb := passBoth (skipTo g0 .beginningOfCombat 60)
  let gAtk := mustApply gComb me (.declareAttackers #[mishra.id, engine.id])
  -- Attack Watcher triggered twice (for Mishra & Engine declared), NOT a third time for melded Mishra!
  let gMid := stepToChoiceBro gAtk 60
  -- Choose 3 modes for Mishra, Lost to Phyrexia ETB trigger (modes 1, 3, 5)
  let gM1 := mustApply gMid me (.chooseMode 1)
  let gM2 := mustApply gM1 me (.chooseMode 3)
  let gM3 := mustApply gM2 me (.chooseMode 5)
  let gTgt := mustApply gM3 me (.target (.player opp))
  let gMelded := Idle.settle gTgt 60
  let mlp := namedPermanent gMelded "Mishra, Lost to Phyrexia"
  let meldOk :=
    mlp.status.tapped &&
    mlp.status.attackingTarget.isSome &&
    gMelded.objectManaValue mlp == 7 &&
    (gMelded.colors mlp).black && (gMelded.colors mlp).red &&
    !(gMelded.colors mlp).white &&
    -- Attack Watcher gained 2 * 3 = 6 life + Mishra's own attack trigger gained 2 = 28 (NOT 31!)
    (gMelded.player me).life == 28
  -- Destroying melded permanent puts BOTH cards face up into graveyard
  let gK0 := withBlackMana (addToHand gMelded testDestroyCreatureBro me) me 2
  let doom := handCardNamed gK0 me "Quick Doom Bro"
  let gKDone := Idle.settle (mustApply (proposeTargeted gK0 me doom.id (.permanent mlp.id)) me .pay) 40
  meldOk &&
    !onBattlefield gKDone "Mishra, Lost to Phyrexia" &&
    gKDone.objects.any (fun o => o.name == "Mishra, Claimed by Gix" && o.zone == .graveyard me) &&
    gKDone.objects.any (fun o => o.name == "Phyrexian Dragon Engine" && o.zone == .graveyard me)

/-! ### 6. Meld Pair 2: Titania, Voice of Gaea + Argoth, Sanctum of Nature (16180, 16219) -/

#guard
  -- Put a Forest on battlefield so Titania, Gaea Incarnate survives as 1/1 before ETB trigger returns 4 Forests (5/5)
  let g0 := addPermanent (addPermanent (addPermanent broMain titaniaVoiceOfGaea me me) argothSanctumOfNature me me) forest me me
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g0 forest me) forest me) forest me) forest me
  -- Advance to our next upkeep for Titania's meld trigger
  let gUp := skipTo (skipTo g0 .end 40) .upkeep 80
  let gUp := skipTo (skipTo gUp .end 40) .upkeep 80
  let gMelded := Idle.settle gUp 60
  let tgi := namedPermanent gMelded "Titania, Gaea Incarnate"
  -- Advance to main phase, activate {3}{G} to animate a Forest indefinitely
  let gM := withGreenMana (skipTo gMelded .precombatMain 30) me 6
  let fLand := namedPermanent gM "Forest"
  let tgi2 := namedPermanent gM "Titania, Gaea Incarnate"
  let gAnim := Idle.settle (mustApply (mustApply (mustApply gM me (.activate tgi2.id 0)) me (.target (.permanent fLand.id))) me .pay) 40
  -- Advance to next turn: animated Forest is STILL a creature (indefinite duration, ruling 16219)
  let gNext := skipTo (skipTo gAnim .end 40) .precombatMain 80
  let fNext := namedPermanent gNext "Forest"
  (gMelded.colors tgi).green &&
    gMelded.power tgi == 5 && gMelded.toughness tgi == 5 &&
    gNext.isCreature fNext && fNext.status.counters.count .plusOnePlusOne == 4

/-! ### 7. Meld Pair 3: Urza, Lord Protector + The Mightstone and Weakstone (16122, 16180) -/

#guard
  let g0 := withWhiteMana (withBlueMana (addPermanent (addPermanent broMain urzaLordProtector me me) theMightstoneAndWeakstone me me) me 6) me 6
  let urza := namedPermanent g0 "Urza, Lord Protector"
  let gMelded := Idle.settle (mustApply (mustApply g0 me (.activate urza.id 0)) me .pay) 40
  let upw := namedPermanent gMelded "Urza, Planeswalker"
  -- Activate +2 loyalty ability TWICE in the same turn (ruling 16122)!
  let gAct1 := Idle.settle (mustApply gMelded me (.activate upw.id 0)) 30
  let upw1 := namedPermanent gAct1 "Urza, Planeswalker"
  let gAct2 := Idle.settle (mustApply gAct1 me (.activate upw1.id 0)) 30
  let upw2 := namedPermanent gAct2 "Urza, Planeswalker"
  -- Third activation in the same turn must be rejected
  let thirdRejected := !(gAct2.activateAbility me upw2.id 0).isOk
  upw.status.counters.count .loyalty == 7 &&
    (gMelded.colors upw).white && (gMelded.colors upw).blue &&
    upw2.status.counters.count .loyalty == 11 &&
    (gAct2.player me).life == 24 &&
    thirdRejected

/-! ### 8. Bladecoil Serpent: {U}{U}, {B}{B}, and {R}{R} haste/trample guard -/

#guard
  -- Cast with {U}{U}{B}{B}{R}{1} (X=0): draws 1, opp discards 1, ONLY 1 red spent -> NO haste/trample!
  let g0 := addToHand (addToHand (addToHand broMain bladecoilSerpent me) mountain opp) forest opp
  let g0 := g0.addMana me (.colored .blue) 2 |>.addMana me (.colored .black) 2 |>.addMana me (.colored .red) 1 |>.addMana me .colorless 1
  let bs := handCardNamed g0 me "Bladecoil Serpent"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast bs.id)) me (.chooseX 0)) me .pay) 60
  let bs1 := namedPermanent g1 "Bladecoil Serpent"
  let oneRedOk :=
    (g1.player me).hand.size == 1 &&
    (g1.player opp).hand.size == 1 &&
    g1.power bs1 == 5 &&
    !g1.hasSimpleKeyword bs1 .haste && !g1.hasSimpleKeyword bs1 .trample
  -- Cast with {R}{R}{R}{R}{2} (X=0): 4 red spent -> +2/+0, trample, and haste!
  let g2 := addToHand broMain bladecoilSerpent me
  let g2 := g2.addMana me (.colored .red) 4 |>.addMana me .colorless 2
  let bs2h := handCardNamed g2 me "Bladecoil Serpent"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 me (.cast bs2h.id)) me (.chooseX 0)) me .pay) 60
  let bs3 := namedPermanent g3 "Bladecoil Serpent"
  oneRedOk && g3.power bs3 == 7 && g3.hasSimpleKeyword bs3 .trample && g3.hasSimpleKeyword bs3 .haste

/-! ### 9. Clay Champion ({G}{G} ETB counters + {W}{W} trigger) & Steel Exemplar (1 vs 2 colors) -/

#guard
  -- Clay Champion cast with {G}{G}{G}{G}{W}{W} (X=2): enters with 6 +1/+1 counters (8/8) and puts 1 +1/+1 on bear!
  let g0 := addPermanent (addToHand broMain clayChampion me) grizzlyBears me me
  let g0 := g0.addMana me (.colored .green) 4 |>.addMana me (.colored .white) 2
  let cc := handCardNamed g0 me "Clay Champion"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gCast := mustApply (mustApply (mustApply g0 me (.cast cc.id)) me (.chooseX 2)) me .pay
  let gEtb := passBoth gCast
  let gDone := Idle.settle (mustApply gEtb me (.targets #[.permanent bear.id])) 40
  let ccBf := namedPermanent gDone "Clay Champion"
  let bearAfter := namedPermanent gDone "Grizzly Bears"
  -- Steel Exemplar: 1 color ({W}x5) -> enters with two +1/+1 counters; 2 colors ({W}{U}{3}) -> 0 counters
  let gS1 := (addToHand broMain steelExemplar me).addMana me (.colored .white) 5
  let se1 := handCardNamed gS1 me "Steel Exemplar"
  let gS1Done := Idle.settle (mustApply (mustApply gS1 me (.cast se1.id)) me .pay) 40
  let se1Bf := namedPermanent gS1Done "Steel Exemplar"
  let gS2 := (addToHand broMain steelExemplar me).addMana me (.colored .white) 1 |>.addMana me (.colored .blue) 1 |>.addMana me .colorless 3
  let se2 := handCardNamed gS2 me "Steel Exemplar"
  let gS2Done := Idle.settle (mustApply (mustApply gS2 me (.cast se2.id)) me .pay) 40
  let se2Bf := namedPermanent gS2Done "Steel Exemplar"
  ccBf.status.counters.count .plusOnePlusOne == 6 &&
    bearAfter.status.counters.count .plusOnePlusOne == 1 &&
    se1Bf.status.counters.count .plusOnePlusOne == 2 &&
    se2Bf.status.counters.count .plusOnePlusOne == 0

/-! ### 10. Draconic Destiny (16118) & Mechanized Warfare (16200) -/

#guard
  -- Draconic Destiny makes enchanted creature a Dragon immediately without activating {1}
  let g0 := addPermanent broMain grizzlyBears me me
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := addAttachedAura g0 draconicDestiny bear me me
  let bear1 := namedPermanent g1 "Grizzly Bears"
  let dragOk := g1.hasSubtype bear1 .dragon && g1.power bear1 == 3 && g1.hasSimpleKeyword bear1 .flying && g1.hasSimpleKeyword bear1 .haste
  -- Mechanized Warfare: red artifact lifelink source deals 2 + 1 = 3 (not +2!) and controller gains 3 life
  let gM0 := addPermanent (addPermanent broMain mechanizedWarfare me me) testRedArtifactPingerBro me me
  let ping := namedPermanent gM0 "Ember Automaton Bro"
  let gMDone := Idle.settle (mustApply (mustApply gM0 me (.activate ping.id 0)) me (.target (.player opp))) 30
  dragOk && (gMDone.player opp).life == 17 && (gMDone.player me).life == 23

/-! ### 11. Hostile Negotiations: 6 cards & <4 cards empty pile (16172) -/

#guard
  -- Full library: exile 3 + 3 face down, turn Pile 1 face up, opp chooses Pile 1 -> 3 to hand, 3 to GY, lose 3 life
  let g0 := withBlackMana (addToHand broMain hostileNegotiations me) me 4
  let hn := handCardNamed g0 me "Hostile Negotiations"
  let gTurn := stepToChoiceBro (mustApply (mustApply g0 me (.cast hn.id)) me .pay) 20
  let gOpp := stepToChoiceBro (mustApply gTurn me .accept) 20
  let gDone := Idle.settle (mustApply gOpp opp .accept) 40
  -- Fewer than 4 cards in library (only 2 cards): Pile 1 has 2, Pile 2 is empty; turning Pile 2 face up works!
  let gSmall :=
    let g := withBlackMana (addToHand broMain hostileNegotiations me) me 4
    let lib := (g.player me).library
    let trimmed := lib.extract 0 (min 2 lib.size)
    { g with players := g.players.set! 0 { g.players[0]! with library := trimmed } }
  let hnS := handCardNamed gSmall me "Hostile Negotiations"
  let gSTurn := stepToChoiceBro (mustApply (mustApply gSmall me (.cast hnS.id)) me .pay) 20
  -- Decline -> turns empty Pile 2 face up; opponent accepts face-up empty Pile 2 -> 0 to hand, Pile 1 (2 cards) to GY
  let gSOpp := stepToChoiceBro (mustApply gSTurn me .decline) 20
  let gSDone := Idle.settle (mustApply gSOpp opp .accept) 40
  (gDone.player me).hand.size == 3 &&
    (gDone.player me).life == 17 &&
    (gSDone.player me).hand.size == 0 &&
    (gSDone.player me).graveyard.size >= 2 &&
    (gSDone.player me).life == 17

/-! ### 12. Hurkyl, Master Wizard: noncreature cast-type filter & late entry (16130, 16203) -/

#guard
  -- Cast an instant FIRST, then put Hurkyl onto battlefield (ruling 16130): at end step reveals 5,
  -- can pick instant (NOT artifact since no artifact spell was cast this turn)
  let g0 := withRedMana (addToHand broMain shock me) me 2
  let sh := handCardNamed g0 me "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 me sh.id (.player opp)) me .pay) 30
  let g2 := addPermanent g1 hurkylMasterWizard me me
  let g2 := addToLibraryTop (addToLibraryTop g2 testSimpleArtifactBro me) testColorlessInstantBro me
  let gEnd := stepToChoiceBro (skipTo g2 .end 40) 20
  let instCand? :=
    match gEnd.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      spec.candidates.find? fun id => (gEnd.object! id).name == "Ghostfire Pulse Bro"
    | _ => none
  let artInCands :=
    match gEnd.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      spec.candidates.any fun id => (gEnd.object! id).name == "Brass Relic Bro"
    | _ => false
  let gDone :=
    match instCand? with
    | some cid => Idle.settle (mustApply gEnd me (.choosePermanents #[cid])) 30
    | none => gEnd
  instCand?.isSome && !artInCands &&
    (gDone.handObjects me).any (·.name == "Ghostfire Pulse Bro")

/-! ### 13. Queen Kayla bin-Kroog: simultaneous 1/2/3 MV & Rest in Peace exile tracking (16127, 16146) -/

#guard
  -- Discard MV 1 artifact, MV 2 creature, MV 3 artifact while Rest in Peace exiles them -> still returns all 3!
  let g0 := addPermanent (addPermanent broMain queenKaylaBinKroog me me) restInPeace opp opp
  let g0 := withWhiteMana (addToHand (addToHand (addToHand g0 testArtifact1Bro me) grizzlyBears me) testArtifact3Bro me) me 5
  let qk := namedPermanent g0 "Queen Kayla bin-Kroog"
  let gP1 := stepToChoiceBro (mustApply (mustApply g0 me (.activate qk.id 0)) me .pay) 30
  let c1 := match gP1.pending with | .resolutionChoice _ (.chooseObjects s) => s.candidates | _ => #[]
  let gP2 := stepToChoiceBro (mustApply gP1 me (.choosePermanents c1)) 20
  let c2 := match gP2.pending with | .resolutionChoice _ (.chooseObjects s) => s.candidates | _ => #[]
  let gP3 := stepToChoiceBro (mustApply gP2 me (.choosePermanents c2)) 20
  let c3 := match gP3.pending with | .resolutionChoice _ (.chooseObjects s) => s.candidates | _ => #[]
  let gDone := Idle.settle (mustApply gP3 me (.choosePermanents c3)) 40
  onBattlefield gDone "Tiny Gear Bro" &&
    onBattlefield gDone "Grizzly Bears" &&
    onBattlefield gDone "Heavy Gear Bro"

/-! ### 14. Soul Partition: +0 cost for controller's own permanent vs +{2} for opponent's (16185) -/

#guard
  -- Exile own Grizzly Bears ({1}{G}) -> controller can cast for just {1}{G} (no extra {2})
  let gOwn0 := withWhiteMana (addToHand (addPermanent broMain grizzlyBears me me) soulPartition me) me 3
  let spOwn := handCardNamed gOwn0 me "Soul Partition"
  let bearOwn := namedPermanent gOwn0 "Grizzly Bears"
  let gOwn1 := Idle.settle (mustApply (proposeTargeted gOwn0 me spOwn.id (.permanent bearOwn.id)) me .pay) 40
  let exOwn := (exiledCopies gOwn1 "Grizzly Bears")[0]!
  let gOwnPay := gOwn1.addMana me (.colored .green) 1 |>.addMana me .colorless 1
  let ownCastOk := (Idle.settle (mustApply (mustApply gOwnPay me (.cast exOwn.id)) me .pay) 30) |> fun g => onBattlefield g "Grizzly Bears"
  -- Exile opponent's Grizzly Bears ({1}{G}) -> opponent must pay {3}{G} ({1}{G} fails, {3}{G} succeeds)
  let gOpp0 := withWhiteMana (addToHand (addPermanent broMain grizzlyBears opp opp) soulPartition me) me 3
  let spOpp := handCardNamed gOpp0 me "Soul Partition"
  let bearOpp := namedPermanent gOpp0 "Grizzly Bears"
  let gOpp1 := Idle.settle (mustApply (proposeTargeted gOpp0 me spOpp.id (.permanent bearOpp.id)) me .pay) 40
  let gOppTurn := skipTo (skipTo gOpp1 .end 40) .precombatMain 60
  let exOpp := (exiledCopies gOppTurn "Grizzly Bears")[0]!
  let gOppShort := gOppTurn.addMana opp (.colored .green) 1 |>.addMana opp .colorless 1
  let gOppShortAfter := mustApply (mustApply gOppShort opp (.cast exOpp.id)) opp .pay
  let oppShortFails := gOppShortAfter.stack.isEmpty && !(exiledCopies gOppShortAfter "Grizzly Bears").isEmpty
  let gOppFull := gOppTurn.addMana opp (.colored .green) 1 |>.addMana opp .colorless 3
  let oppFullOk := (Idle.settle (mustApply (mustApply gOppFull opp (.cast exOpp.id)) opp .pay) 30) |> fun g => onBattlefield g "Grizzly Bears"
  ownCastOk && oppShortFails && oppFullOk

/-! ### 15. The Stone Brain: naming a basic land (<= 4 copies) & hand draw replacement (16222, 16239, 16250) -/

#guard
  let g0 := withWhiteMana (addPermanent broMain theStoneBrain me me) me 4
  let g0 := addToHand (addToHand (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 mountain opp) mountain opp) mountain opp) mountain opp) mountain opp
  let sb := namedPermanent g0 "The Stone Brain"
  let gName := stepToChoiceBro (mustApply (mustApply (mustApply g0 me (.activate sb.id 0)) me (.target (.player opp))) me .pay) 20
  -- Name basic land "Mountain" (ruling 16222)
  let gPick := stepToChoiceBro (mustApply gName me (.chooseName "Mountain")) 20
  let pick4 :=
    match gPick.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      -- Pick the 2 Mountains from hand plus up to 2 from library (4 total)
      let inHand := spec.candidates.filter fun id => (gPick.object! id).zone == .hand opp
      let inLib := spec.candidates.filter fun id => (gPick.object! id).zone == .library opp
      inHand ++ inLib.extract 0 (4 - inHand.size)
    | _ => #[]
  let gDone := Idle.settle (mustApply gPick me (.choosePermanents pick4)) 40
  (exiledCopies gDone "Mountain").size == 4 &&
    (gDone.player opp).hand.size == 2

/-! ### 16. The Temporal Anchor (16243) & Visions of Phyrexia (16160, 16174) -/

#guard
  -- The Temporal Anchor: scrying a card to bottom exiles it instead and lets you play it this turn
  let g0 := withBlueMana (addToHand (addPermanent broMain theTemporalAnchor me me) testScrySpellBro me) me 3
  let g0 := addToLibraryTop (addToLibraryTop g0 shock me) forest me
  let peer := handCardNamed g0 me "Deep Peer Bro"
  let gScry := stepToChoiceBro (mustApply (mustApply g0 me (.cast peer.id)) me .pay) 20
  let looked := match gScry.pending with | .scry p n _ => gScry.scryLookedIds p n | _ => #[]
  -- Put both cards on the bottom -> Temporal Anchor triggers and exiles them
  let gEx := Idle.settle (mustApply gScry me (.scry #[] looked)) 40
  let exShock? := (exiledCopies gEx "Shock")[0]?
  let anchorOk :=
    match exShock? with
    | some sh =>
      let gCast := withRedMana gEx me 2
      let gDone := Idle.settle (mustApply (proposeTargeted gCast me sh.id (.player opp)) me .pay) 30
      (gDone.player opp).life == 18
    | none => false
  -- Visions of Phyrexia: playing exiled card before end step suppresses Powerstone; NOT playing creates Powerstone;
  -- casting exiled instant during end step AFTER end-step trigger resolves still gives Powerstone (16160, 16174)!
  let gV0 := addPermanent broMain visionsOfPhyrexia me me
  let gV0 := addToLibraryTop gV0 shock me
  let gVUp := skipTo (skipTo gV0 .end 40) .upkeep 80
  let gVUp := skipTo (skipTo gVUp .end 40) .upkeep 80
  let gVMain := skipTo gVUp .precombatMain 30
  let exV := (exiledCopies gVMain "Shock")[0]!
  let powsBefore := (gVMain.battlefield.filter (·.name == "Powerstone")).size
  -- Branch A: cast Shock from exile during main phase -> NO new Powerstone at end step
  let gVA := Idle.settle (mustApply (proposeTargeted (withRedMana gVMain me 2) me exV.id (.player opp)) me .pay) 30
  let gVAEnd := Idle.settle (skipTo gVA .end 40) 40
  let noPow := (gVAEnd.battlefield.filter (·.name == "Powerstone")).size == powsBefore
  -- Branch B: wait until end step -> a new Powerstone is created, THEN cast Shock from exile during end step!
  let gVBEnd := Idle.settle (skipTo gVMain .end 40) 40
  let hasPow := (gVBEnd.battlefield.filter (·.name == "Powerstone")).size == powsBefore + 1
  let exVB := (exiledCopies gVBEnd "Shock")[0]!
  let gVBCast := Idle.settle (mustApply (proposeTargeted (withRedMana gVBEnd me 2) me exVB.id (.player opp)) me .pay) 30
  anchorOk && noPow && hasPow && (gVBCast.player opp).life == 18

/-! ### 17. Dreams of Steel and Oil (16166, 16241) & Meticulous Excavation (16167) -/

#guard
  -- Dreams of Steel and Oil: hand has 0 artifact/creature (only Mountain), GY has Grizzly Bears -> exiles GY card!
  let gD0 := withBlackMana (addToHand (addToHand (addToGraveyard broMain grizzlyBears opp) mountain opp) dreamsOfSteelAndOil me) me 2
  let dso := handCardNamed gD0 me "Dreams of Steel and Oil"
  let bearGy := namedGraveyardCard gD0 opp "Grizzly Bears"
  let gDPick := stepToChoiceBro (mustApply (proposeTargeted gD0 me dso.id (.player opp)) me .pay) 20
  let gDDone := Idle.settle (mustApply gDPick me (.choosePermanents #[bearGy.id])) 30
  let dreamsOk := (exiledCopies gDDone "Grizzly Bears").size == 1 && (gDDone.player opp).hand.size == 1
  -- Meticulous Excavation: unearth Scrap Automaton, then Meticulous Excavation exiles and returns it to hand!
  let gM0 := withWhiteMana (withRedMana (addPermanent (addToGraveyard broMain testUnearthCreatureBro me) meticulousExcavation me me) me 4) me 4
  let scrapGy := namedGraveyardCard gM0 me "Scrap Automaton Bro"
  let gUn := Idle.settle (mustApply (mustApply gM0 me (.activate scrapGy.id 0)) me .pay) 30
  let scrapBf := namedPermanent gUn "Scrap Automaton Bro"
  let met := namedPermanent gUn "Meticulous Excavation"
  let gMDone := Idle.settle (mustApply (mustApply (mustApply gUn me (.activate met.id 0)) me (.target (.permanent scrapBf.id))) me .pay) 40
  dreamsOk && !onBattlefield gMDone "Scrap Automaton Bro" &&
    (gMDone.handObjects me).any (·.name == "Scrap Automaton Bro")

/-! ### 18. Recommission + March of the Machines CR 614.12 (16144) -/

#guard
  -- Noncreature artifact (Brass Relic Bro, MV 2) returned with March of the Machines on battlefield
  -- enters as a creature -> MUST enter with an additional +1/+1 counter (ruling 16144)!
  let g0 := withWhiteMana (addToHand (addPermanent (addToGraveyard broMain testSimpleArtifactBro me) testMarchOfMachinesBro me me) recommission me) me 3
  let recomm := handCardNamed g0 me "Recommission"
  let relicGy := namedGraveyardCard g0 me "Brass Relic Bro"
  let gDone := Idle.settle (mustApply (proposeTargeted g0 me recomm.id (.card relicGy.id)) me .pay) 40
  let relicBf := namedPermanent gDone "Brass Relic Bro"
  gDone.isCreature relicBf && relicBf.status.counters.count .plusOnePlusOne == 1

/-! ### 19. Urza's Sylex: exile trigger resolves BEFORE wipe & destroys nonlands (16218) -/

#guard
  let g0 := withWhiteMana (addPermanent (addPermanent (addPermanent broMain urzasSylex me me) grizzlyBears opp opp) mountain me me) me 8
  let sylex := namedPermanent g0 "Urza's Sylex"
  let gAct := mustApply (mustApply g0 me (.activate sylex.id 0)) me .pay
  -- Exile trigger is on top of stack ABOVE the activated ability!
  let triggerOnTop := gAct.stack.size == 2
  let gPayOpt := stepToChoiceBro gAct 10
  -- Decline paying {2} on the exile trigger, then activated ability resolves and destroys Grizzly Bears while keeping Mountain
  let gDone := Idle.settle (mustApply gPayOpt me .decline) 40
  triggerOnTop && !onBattlefield gDone "Grizzly Bears" && onBattlefield gDone "Mountain"

/-! ### 20. Mine / Power Plant / Tower Worker trio check (16186, 16251, 16252) -/

#guard
  -- With only Mine Worker + Power Plant Worker (missing Tower Worker): Mine Worker gains only 1 life
  let g2 := addPermanent (addPermanent broMain mineWorker me me) powerPlantWorker me me
  let mw2 := namedPermanent g2 "Mine Worker"
  let g2Done := Idle.settle (mustApply g2 me (.activate mw2.id 0)) 20
  -- With all three Workers: Mine Worker gains 3 life, Power Plant Worker gets 2 +1/+1 counters, Tower Worker adds {C}{C}{C}!
  let g3 := addPermanent g2 towerWorker me me
  let mw3 := namedPermanent g3 "Mine Worker"
  let g3a := Idle.settle (mustApply g3 me (.activate mw3.id 0)) 20
  let ppw := namedPermanent g3a "Power Plant Worker"
  let g3b := withWhiteMana g3a me 4
  let g3c := Idle.settle (mustApply (mustApply g3b me (.activate ppw.id 0)) me .pay) 20
  let ppwAfter := namedPermanent g3c "Power Plant Worker"
  let tw := namedPermanent g3c "Tower Worker"
  let g3d := mustApply g3c me (.tapForMana tw.id .colorless)
  (g2Done.player me).life == 21 &&
    (g3a.player me).life == 23 &&
    ppwAfter.status.counters.count .plusOnePlusOne == 2 &&
    (g3d.player me).manaPool.colorless == 3

/-! ### 21. Tawnos, the Toymaker (16112), In the Trenches (16133, 16198) & Surge Engine (16142, 16143, 16195) -/

#guard
  -- Tawnos copies Beast spell; copy is an artifact on the stack and enters as an artifact Beast token
  let gT0 := withGreenMana (addToHand (addPermanent broMain tawnosTheToymaker me me) testBeastSpellBro me) me 4
  let beastH := handCardNamed gT0 me "Wild Fang Bro"
  let gTAsk := stepToChoiceBro (mustApply (mustApply gT0 me (.cast beastH.id)) me .pay) 10
  let gTDone := Idle.settle (mustApply gTAsk me .accept) 40
  let beasts := gTDone.battlefield.filter (·.name == "Wild Fang Bro")
  let tawnosOk := beasts.size == 2 && beasts.any (fun b => b.printed.isToken && gTDone.isArtifact b)
  -- In the Trenches: activate once, second activation rejected; after blink can activate again!
  let gI0 := withWhiteMana (addPermanent (addPermanent (addPermanent broMain inTheTrenches me me) grizzlyBears opp opp) grayOgre opp opp) me 14
  let itt := namedPermanent gI0 "In the Trenches"
  let b1 := namedPermanent gI0 "Grizzly Bears"
  let b2 := namedPermanent gI0 "Gray Ogre"
  let gI1 := Idle.settle (mustApply (mustApply (mustApply gI0 me (.activate itt.id 0)) me (.target (.permanent b1.id))) me .pay) 40
  let itt1 := namedPermanent gI1 "In the Trenches"
  let secondRejected := !(gI1.activateAbility me itt1.id 0).isOk
  let gIBlink := withWhiteMana (addToHand gI1 testBlinkBro me) me 2
  let bl := handCardNamed gIBlink me "Quick Blink Bro"
  let gI2 := Idle.settle (mustApply (proposeTargeted gIBlink me bl.id (.permanent itt1.id)) me .pay) 40
  let itt2 := namedPermanent gI2 "In the Trenches"
  let gI3 := Idle.settle (mustApply (mustApply (mustApply (withWhiteMana gI2 me 8) me (.activate itt2.id 0)) me (.target (.permanent b2.id))) me .pay) 40
  -- Surge Engine: ability 1 requires no defender, ability 2 requires blue & once-per-game!
  let gS0 := withBlueMana (addPermanent broMain surgeEngine me me) me 14
  let se := namedPermanent gS0 "Surge Engine"
  let ab1Blocked := !(gS0.activateAbility me se.id 1).isOk
  let gS1 := Idle.settle (mustApply (mustApply gS0 me (.activate se.id 0)) me .pay) 20
  let se1 := namedPermanent gS1 "Surge Engine"
  let ab2Blocked := !(gS1.activateAbility me se1.id 2).isOk
  let gS2 := Idle.settle (mustApply (mustApply gS1 me (.activate se1.id 1)) me .pay) 20
  let se2 := namedPermanent gS2 "Surge Engine"
  let gS3 := Idle.settle (mustApply (mustApply gS2 me (.activate se2.id 2)) me .pay) 30
  let se3 := namedPermanent gS3 "Surge Engine"
  let ab2RepeatBlocked := !(gS3.activateAbility me se3.id 2).isOk
  tawnosOk && secondRejected && !onBattlefield gI3 "Gray Ogre" &&
    ab1Blocked && ab2Blocked && ab2RepeatBlocked && (gS3.player me).hand.size == 3

/-! ### 22. Symmetry Matrix (16157), Fallaji Archaeologist, Liberator (16208) & Slagstone Refinery (16140) -/

#guard
  -- Symmetry Matrix: 1/2 creature entering with +1/+0 static buff enters as 2/2 -> triggers!
  let gSym0 := withBlueMana (addPermanent (addPermanent broMain symmetryMatrix me me) testPumpTwoBro me me) me 2
  let gSym1 := enterPermanent gSym0 testAttackWitnessBro me
  let gSymAsk := stepToChoiceBro gSym1 10
  let symTriggered := match gSymAsk.pending with | .resolutionChoice _ _ => true | _ => false
  -- Fallaji Archaeologist picks instant from top 3 milled cards (NOT restricted to permanents!)
  let gF0 := addToLibraryTop (addToLibraryTop (addToLibraryTop broMain forest me) mountain me) testColorlessInstantBro me
  let gFAsk := stepToChoiceBro (enterPermanent gF0 fallajiArchaeologist me) 20
  let gF1 := Idle.settle (mustApply gFAsk me .accept) 20
  let instPicked := (gF1.handObjects me).any (·.name == "Ghostfire Pulse Bro")
  -- Liberator, Urza's Battlethopter flashes colorless instant during opponent's turn
  let gL0 := addPermanent broMain liberatorUrzasBattlethopter me me
  let gLOpp := withBlueMana (addToHand (skipTo (skipTo gL0 .end 40) .precombatMain 60) testColorlessInstantBro me) me 3
  let gLOppPrio := mustApply gLOpp opp .pass
  let clInst := handCardNamed gLOppPrio me "Ghostfire Pulse Bro"
  let libFlashOk := (gLOppPrio.castSpell me clInst.id).isOk
  -- Slagstone Refinery: exiling itself + another nontoken artifact triggers twice (16140)!
  let gSl0 := withWhiteMana (addPermanent (addPermanent broMain slagstoneRefinery me me) testSimpleArtifactBro me me) me 6
  let gSl1 := addToHand gSl0 (fromOracle ["Mass Exile Art Bro", "{1}{W}", "Sorcery", "Exile all artifacts."]) me
  let massEx := handCardNamed gSl1 me "Mass Exile Art Bro"
  let gSlDone := Idle.settle (mustApply (mustApply gSl1 me (.cast massEx.id)) me .pay) 40
  let powCount := (gSlDone.battlefield.filter (·.name == "Powerstone")).size
  symTriggered && instPicked && libFlashOk && powCount == 2

/-! ### 23. Fateful Handoff (16150, 16213), Mishra's Domination, Gix's & Kayla's Commands (16179, 16190) -/

#guard
  -- Fateful Handoff on X-Coil Bro ({X}{2}): X is 0 on battlefield -> draws 2 cards, opponent gains control
  let gFH0 := withBlackMana (addToHand (addPermanent broMain testXArtifactBro me me) fatefulHandoff me) me 5
  let fh := handCardNamed gFH0 me "Fateful Handoff"
  let xArt := namedPermanent gFH0 "X-Coil Bro"
  let gFHDone := Idle.settle (mustApply (proposeTargeted gFH0 me fh.id (.permanent xArt.id)) me .pay) 40
  let xArtAfter := namedPermanent gFHDone "X-Coil Bro"
  -- Mishra's Domination on opponent's creature: 2/2 and can't declare as blocker against Gray Ogre
  let gMD0 := addPermanent (addPermanent broMain grizzlyBears opp opp) grayOgre me me
  let oppBear := namedPermanent gMD0 "Grizzly Bears"
  let gMD1 := addAttachedAura gMD0 mishrasDomination oppBear me me
  let myOgre1 := namedPermanent gMD1 "Gray Ogre"
  let oppBear1 := namedPermanent gMD1 "Grizzly Bears"
  let gMD1Blk := passBoth (mustApply (passBoth (skipTo gMD1 .beginningOfCombat 60)) me (.declareAttackers #[myOgre1.id]))
  let mdOppOk := gMD1.power oppBear1 == 2 && !(gMD1Blk.apply opp (.declareBlockers #[(oppBear1.id, myOgre1.id)])).isOk
  -- Mishra's Domination on own creature: gets +2/+2 (4/4) and CAN block opponent's attacking Gray Ogre!
  let gMD2 := addPermanent (addPermanent broMain grizzlyBears me me) grayOgre opp opp
  let ownBear := namedPermanent gMD2 "Grizzly Bears"
  let gMD3 := addAttachedAura gMD2 mishrasDomination ownBear me me
  let ownBear1 := namedPermanent gMD3 "Grizzly Bears"
  let oppOgre3 := namedPermanent gMD3 "Gray Ogre"
  let gMD3Opp := passBoth (skipTo (skipTo gMD3 .end 40) .beginningOfCombat 60)
  let gMD3Blk := passBoth (mustApply gMD3Opp opp (.declareAttackers #[oppOgre3.id]))
  let mdOwnOk := gMD3.power ownBear1 == 4 && (gMD3Blk.apply me (.declareBlockers #[(ownBear1.id, oppOgre3.id)])).isOk
  -- Kayla's Command: 0 targets, chooses creature at resolution (16179) — mode 0 (Construct) + mode 1 (+1/+1 counter)
  let gKC0 := withWhiteMana (addToHand (addPermanent broMain grizzlyBears me me) kaylasCommand me) me 4
  let kc := handCardNamed gKC0 me "Kayla's Command"
  let gKCM1 := mustApply (mustApply gKC0 me (.cast kc.id)) me (.chooseMode 0)
  let gKCM2 := mustApply (mustApply gKCM1 me (.chooseMode 1)) me .pay
  let gKCDone := Idle.settle gKCM2 40
  (gFHDone.player me).hand.size == 2 &&
    gFHDone.controlledBy xArtAfter opp &&
    mdOppOk && mdOwnOk &&
    (namedPermanent gKCDone "Grizzly Bears").status.counters.count .plusOnePlusOne == 1 &&
    onBattlefield gKCDone "Construct"

/-! ### 24. Feldon, Ronom Excavator & Defabricate countering delayed unearth trigger (16210) -/

#guard
  -- Feldon dealt 2 damage by Shock -> exiles top 2 cards, chooses 1 to play until end of next turn
  let gF0 := withRedMana (addToHand (addPermanent broMain feldonRonomExcavator me me) shock me) me 3
  let gF0 := addToLibraryTop (addToLibraryTop gF0 mountain me) grizzlyBears me
  let fel := namedPermanent gF0 "Feldon, Ronom Excavator"
  let sh := handCardNamed gF0 me "Shock"
  let gFRes := stepToChoiceBro (mustApply (proposeTargeted gF0 me sh.id (.permanent fel.id)) me .pay) 30
  let pickBear? :=
    match gFRes.pending with
    | .resolutionChoice _ (.chooseObjects s) => s.candidates.find? fun id => (gFRes.object! id).name == "Grizzly Bears"
    | _ => none
  let gFDone :=
    match pickBear? with
    | some bid => Idle.settle (mustApply gFRes me (.choosePermanents #[bid])) 30
    | none => gFRes
  let exBear? := (exiledCopies gFDone "Grizzly Bears")[0]?
  let feldonOk :=
    match exBear? with
    | some b =>
      let gCast := withGreenMana gFDone me 3
      (gCast.castSpell me b.id).isOk
    | none => false
  -- Defabricate mode 1 counters unearth's delayed end-step exile trigger so creature stays on battlefield (16210)!
  let gU0 := withBlueMana (withRedMana (addToHand (addToGraveyard broMain testUnearthCreatureBro me) defabricate me) me 3) me 3
  let scrapGy := namedGraveyardCard gU0 me "Scrap Automaton Bro"
  let gU1 := Idle.settle (mustApply (mustApply gU0 me (.activate scrapGy.id 0)) me .pay) 30
  -- Advance to end step: delayed unearth exile trigger goes on stack
  let gUEnd := skipTo gU1 .end 30
  let gUTrig := if gUEnd.stack.isEmpty then applyIdle gUEnd else gUEnd
  let trigTop? := gUTrig.stack.back?.map (·.objectId)
  let defabOk :=
    match trigTop? with
    | some tid =>
      let gUPay := withBlueMana gUTrig me 2
      let df := handCardNamed gUPay me "Defabricate"
      let gCtr := mustApply (mustApply (mustApply (mustApply gUPay me (.cast df.id)) me (.chooseMode 1)) me (.target (.card tid))) me .pay
      let gAfterEnd := Idle.settle gCtr 40
      onBattlefield gAfterEnd "Scrap Automaton Bro"
    | none => false
  feldonOk && defabOk

/-! ### 25. Phyrexian Fleshgorger ward (16202), Rootwire Amalgam (16224), Spotter Thopter (16225) & Skitterbeam Battalion (16204) -/

#guard
  -- Phyrexian Fleshgorger prototyped (3/3): opponent's Doom triggers Ward—Pay 3 life (not 7)
  let gFG0 := withBlackMana (addToHand broMain phyrexianFleshgorger me) me 4
  let fgH := handCardNamed gFG0 me "Phyrexian Fleshgorger"
  let gFG1 := Idle.settle (mustApply (mustApply gFG0 me (.castPrototyped fgH.id)) me .pay) 40
  let fgBf := namedPermanent gFG1 "Phyrexian Fleshgorger"
  let gFG2 := withBlackMana (addToHand (mustApply gFG1 me .pass) testDestroyCreatureBro opp) opp 2
  let doomOpp := handCardNamed gFG2 opp "Quick Doom Bro"
  let gFGWard := stepToChoiceBro (mustApply (proposeTargeted gFG2 opp doomOpp.id (.permanent fgBf.id)) opp .pay) 20
  let wardOpened := match gFGWard.pending with | .payWard p .. => p == opp | _ => false
  let gFGPaid := Idle.settle (mustApply gFGWard opp .pay) 40
  let fleshgorgerOk :=
    wardOpened &&
    gFG1.power fgBf == 3 &&
    !onBattlefield gFGPaid "Phyrexian Fleshgorger" &&
    (gFGPaid.player opp).life == 17
  -- Rootwire Amalgam prototyped (2/3): sacrificing creates a 6/6 Golem (3 × LKI power 2, not 3 × 5 = 15!)
  let gRA0 := withGreenMana (addToHand broMain rootwireAmalgam me) me 10
  let raH := handCardNamed gRA0 me "Rootwire Amalgam"
  let gRA1 := Idle.settle (mustApply (mustApply gRA0 me (.castPrototyped raH.id)) me .pay) 40
  let raBf := namedPermanent gRA1 "Rootwire Amalgam"
  let gRA2 := Idle.settle (mustApply (mustApply gRA1 me (.activate raBf.id 0)) me .pay) 40
  let golemTok := namedPermanent gRA2 "Golem"
  let rootwireOk := gRA2.power golemTok == 6 && gRA2.toughness golemTok == 6 && gRA2.hasSimpleKeyword golemTok .haste
  -- Spotter Thopter prototyped (2/3), shrunk by -1/-0 before ETB resolves -> scries 1 (resolution-time power!)
  let gST0 := withBlueMana (addToHand (addToHand broMain spotterThopter me) testDebuffBro me) me 8
  let stH := handCardNamed gST0 me "Spotter Thopter"
  let gST1 := passBoth (mustApply (mustApply gST0 me (.castPrototyped stH.id)) me .pay)
  let stBf := namedPermanent gST1 "Spotter Thopter"
  let shr := handCardNamed gST1 me "Shrink Ray Bro"
  let gST2 := stepToChoiceBro (mustApply (proposeTargeted gST1 me shr.id (.permanent stBf.id)) me .pay) 30
  let spotterOk :=
    match gST2.pending with
    | .scry p n _ => p == me && n == 1
    | _ => false
  -- Skitterbeam Battalion prototyped (2/2 red MV 5) -> creates two 2/2 red MV 5 token copies!
  let gSB0 := withRedMana (addToHand broMain skitterbeamBattalion me) me 6
  let sbH := handCardNamed gSB0 me "Skitterbeam Battalion"
  let gSB1 := Idle.settle (mustApply (mustApply gSB0 me (.castPrototyped sbH.id)) me .pay) 50
  let sbAll := gSB1.battlefield.filter (·.name == "Skitterbeam Battalion")
  let sbToks := sbAll.filter (·.printed.isToken)
  let skitterbeamOk :=
    sbAll.size == 3 && sbToks.size == 2 &&
    sbToks.all (fun t =>
      gSB1.power t == 2 && gSB1.toughness t == 2 &&
      gSB1.objectManaValue t == 5 && (gSB1.colors t).red)
  fleshgorgerOk && rootwireOk && spotterOk && skitterbeamOk

/-! ### 26. Clay Champion forced-source per-color choice & 3-player Bladecoil Serpent simultaneous discard -/

#guard
  -- Clay Champion at X=0 with Forest, 2 Plains, and Temple Garden (G/W dual): all 4 sources are forced,
  -- but GGWW vs GWWW differ in per-color counts -> MUST offer mana choice (NOT auto-pay)!
  let gC0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addToHand broMain clayChampion me) grizzlyBears me me) forest me me) plains me me) plains me me) templeGarden me me
  let ccH := handCardNamed gC0 me "Clay Champion"
  let bear := namedPermanent gC0 "Grizzly Bears"
  let gCProp := mustApply (mustApply gC0 me (.cast ccH.id)) me (.chooseX 0)
  let gotManaChoice := gCProp.pending == .activateManaAbilities me
  let forestObj := (gCProp.battlefield.filter (·.name == "Forest"))[0]!
  let plainsObjs := gCProp.battlefield.filter (·.name == "Plains")
  let dualObj := namedPermanent gCProp "Temple Garden"
  -- Branch A: tap dual for {G} (GGWW) -> Clay Champion enters with 3 +1/+1 counters (5/5)
  let gGGWW := mustApply (mustApply (mustApply (mustApply gCProp me (.tapForMana forestObj.id (.colored .green))) me (.tapForMana plainsObjs[0]!.id (.colored .white))) me (.tapForMana plainsObjs[1]!.id (.colored .white))) me (.tapForMana dualObj.id (.colored .green))
  let gGGWWRes := passBoth (mustApply gGGWW me .pay)
  let gGGWWDone := Idle.settle (mustApply gGGWWRes me (.targets #[.permanent bear.id])) 40
  let ccGGWW := namedPermanent gGGWWDone "Clay Champion"
  -- Branch B: tap dual for {W} (GWWW) -> Clay Champion enters with 0 +1/+1 counters (2/2)
  let gGWWW := mustApply (mustApply (mustApply (mustApply gCProp me (.tapForMana forestObj.id (.colored .green))) me (.tapForMana plainsObjs[0]!.id (.colored .white))) me (.tapForMana plainsObjs[1]!.id (.colored .white))) me (.tapForMana dualObj.id (.colored .white))
  let gGWWWRes := passBoth (mustApply gGWWW me .pay)
  let gGWWWDone := Idle.settle (mustApply gGWWWRes me (.targets #[.permanent bear.id])) 40
  let ccGWWW := namedPermanent gGWWWDone "Clay Champion"
  -- 3-player Bladecoil Serpent with {B}{B}{4} spent (CR 101.4 / 608.2f):
  -- collect BOTH opponents' discard choices before moving any cards!
  let g3 := emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩
  let g3 := addToHand (addToHand (addToHand (addToHand (addToHand g3 bladecoilSerpent ⟨0⟩) mountain ⟨1⟩) forest ⟨1⟩) plains ⟨2⟩) island ⟨2⟩
  let g3 := g3.addMana ⟨0⟩ (.colored .black) 2 |>.addMana ⟨0⟩ .colorless 4
  let bsH := handCardNamed g3 ⟨0⟩ "Bladecoil Serpent"
  let p1Mtn := handCardNamed g3 ⟨1⟩ "Mountain"
  let p2Pln := handCardNamed g3 ⟨2⟩ "Plains"
  let g3P1 := stepToChoiceBro (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast bsH.id)) ⟨0⟩ (.chooseX 0)) ⟨0⟩ .pay) 40
  let p1Prompted := match g3P1.pending with | .resolutionChoice p (.chooseObjects _) => p == ⟨1⟩ | _ => false
  let g3P2 := stepToChoiceBro (mustApply g3P1 ⟨1⟩ (.choosePermanents #[p1Mtn.id])) 20
  let p2Prompted := match g3P2.pending with | .resolutionChoice p (.chooseObjects _) => p == ⟨2⟩ | _ => false
  -- While P2 is choosing, P1's card MUST still be in P1's hand (NOT yet discarded into graveyard)!
  let p1HiddenFromP2 := (g3P2.player ⟨1⟩).hand.size == 2 && (g3P2.player ⟨1⟩).graveyard.isEmpty
  let g3Done := Idle.settle (mustApply g3P2 ⟨2⟩ (.choosePermanents #[p2Pln.id])) 40
  let bothDiscarded :=
    (g3Done.player ⟨1⟩).hand.size == 1 && (g3Done.player ⟨2⟩).hand.size == 1 &&
    g3Done.objects.any (fun o => o.name == "Mountain" && o.zone == .graveyard ⟨1⟩) &&
    g3Done.objects.any (fun o => o.name == "Plains" && o.zone == .graveyard ⟨2⟩)
  gotManaChoice &&
    ccGGWW.status.counters.count .plusOnePlusOne == 3 &&
    ccGWWW.status.counters.count .plusOnePlusOne == 0 &&
    p1Prompted && p2Prompted && p1HiddenFromP2 && bothDiscarded

/-! ### 27. Teferi, Temporal Pilgrim (−12 single shuffle), Mishra's Command & Hostile Negotiations pile validation -/

#guard
  -- Teferi, Temporal Pilgrim (−12): opponent returns 1 permanent and shuffles 2 remaining owned nonlands
  -- (plus 1 nonland owned by `me`) -> each affected library is shuffled EXACTLY ONCE!
  let gT0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent broMain teferiTemporalPilgrim me me) grizzlyBears opp opp) grayOgre opp opp) hillGiant opp opp) mountain opp opp) testSimpleArtifactBro me opp
  let tef0 := namedPermanent gT0 "Teferi, Temporal Pilgrim"
  let gT0 := gT0.recordPutCounters tef0.id .loyalty 12
  let evStart := gT0.events.size
  let bearOpp := namedPermanent gT0 "Grizzly Bears"
  let gTPick := stepToChoiceBro (mustApply (mustApply gT0 me (.activate tef0.id 2)) me (.target (.player opp))) 30
  let gTDone := Idle.settle (mustApply gTPick opp (.choosePermanents #[bearOpp.id])) 50
  let newEvs := gTDone.events.extract evStart gTDone.events.size
  let oppShuffles := (newEvs.filter fun e => match e.change with | .rules (.player (.shuffled p _)) => p == opp | _ => false).size
  let meShuffles := (newEvs.filter fun e => match e.change with | .rules (.player (.shuffled p _)) => p == me | _ => false).size
  let teferiOk :=
    (gTDone.handObjects opp).any (·.name == "Grizzly Bears") &&
    onBattlefield gTDone "Mountain" &&
    !onBattlefield gTDone "Gray Ogre" &&
    !onBattlefield gTDone "Hill Giant" &&
    !onBattlefield gTDone "Brass Relic Bro" &&
    oppShuffles == 1 && meShuffles == 1
  -- Mishra's Command (X=2): mode 0 (discard up to 2, draw that many) + mode 1 (deal 2 damage to creature)
  let gMC0 := withRedMana (addToHand (addToHand (addToHand (addPermanent broMain grizzlyBears opp opp) mountain me) forest me) mishrasCommand me) me 4
  let mcH := handCardNamed gMC0 me "Mishra's Command"
  let mtnH := handCardNamed gMC0 me "Mountain"
  let bearMC := namedPermanent gMC0 "Grizzly Bears"
  let gMC1 := mustApply (mustApply (mustApply (mustApply gMC0 me (.cast mcH.id)) me (.chooseX 2)) me (.chooseMode 0)) me (.chooseMode 1)
  let gMC2 := mustApply (mustApply (mustApply gMC1 me (.target (.player me))) me (.target (.permanent bearMC.id))) me .pay
  let gMCPick := stepToChoiceBro gMC2 30
  let gMCDone := Idle.settle (mustApply gMCPick me (.choosePermanents #[mtnH.id])) 40
  let mishrasCmdOk :=
    !onBattlefield gMCDone "Grizzly Bears" &&
    (gMCDone.player me).hand.size == 2 &&
    gMCDone.objects.any (fun o => o.name == "Mountain" && o.zone == .graveyard me)
  -- Hostile Negotiations parser idiom MUST reject unequal pile counts (3 vs 2)!
  let unequalRejected :=
    match parseOracleCard (String.intercalate "\n" [
      "Unequal Negotiations Bro",
      "{3}{B}",
      "Instant",
      "Exile the top three cards of your library in a face-down pile, then exile the top two cards of your library in another face-down pile. Look at the cards in each pile, then turn a pile of your choice face up. An opponent chooses one of those piles. Put that pile into your hand and the other into your graveyard. You lose 3 life."
    ]) with
    | .error _ => true
    | .ok c => c.modellingError?.isSome
  teferiOk && mishrasCmdOk && unequalRejected

/-! ### 28. Melded Mishra on top or bottom of library: owner chooses relative order + replay (16228) -/

#guard
  let putOnTopSpell : CardDef :=
    fromOracle ["Quick Top Tuck Bro", "{U}", "Instant", "Put target creature on top of its owner's library."]
  let putOnBotSpell : CardDef :=
    fromOracle ["Quick Bottom Tuck Bro", "{U}", "Instant", "Put target creature on the bottom of its owner's library."]
  let g0 := addPermanent (addPermanent broMain mishraClaimedByGix me me) phyrexianDragonEngine me me
  let mishra := namedPermanent g0 "Mishra, Claimed by Gix"
  let engine := namedPermanent g0 "Phyrexian Dragon Engine"
  let gComb := passBoth (skipTo g0 .beginningOfCombat 60)
  let gMid := stepToChoiceBro (mustApply gComb me (.declareAttackers #[mishra.id, engine.id])) 60
  let gMelded := Idle.settle (mustApply (mustApply (mustApply (mustApply gMid me (.chooseMode 1)) me (.chooseMode 3)) me (.chooseMode 5)) me (.target (.player opp))) 60
  let mlp := namedPermanent gMelded "Mishra, Lost to Phyrexia"
  -- Put melded Mishra on TOP of library: owner is prompted to choose relative order
  let gTop0 := withBlueMana (addToHand gMelded putOnTopSpell me) me 2
  let topSp := handCardNamed gTop0 me "Quick Top Tuck Bro"
  let gTopAsk := stepToChoiceBro (mustApply (proposeTargeted gTop0 me topSp.id (.permanent mlp.id)) me .pay) 30
  let topPromptOk :=
    match gTopAsk.pending with
    | .resolutionChoice p (.chooseOption (.mode (.meldLibraryOrder ..) _ _)) => p == me
    | _ => false
  -- Order 0: Mishra, Claimed by Gix on top (drawn first)
  let gTopA := Idle.settle (mustApply gTopAsk me (.chooseMode 0)) 40
  let libNames (g : Game) : Array String := (g.player me).library.map (fun id => (g.object! id).name)
  let topANames := libNames gTopA
  let gDrawA := gTopA.draw me 1
  let replayTopA :=
    let r := gTop0.replayEvents (gTopA.events.extract gTop0.events.size gTopA.events.size)
    libNames r == topANames
  -- Order 1: Phyrexian Dragon Engine on top (drawn first)
  let gTopB := Idle.settle (mustApply gTopAsk me (.chooseMode 1)) 40
  let topBNames := libNames gTopB
  let gDrawB := gTopB.draw me 1
  let replayTopB :=
    let r := gTop0.replayEvents (gTopB.events.extract gTop0.events.size gTopB.events.size)
    libNames r == topBNames
  -- Put melded Mishra on BOTTOM of library: owner chooses which card is on very bottom
  let gBot0 := withBlueMana (addToHand gMelded putOnBotSpell me) me 2
  let botSp := handCardNamed gBot0 me "Quick Bottom Tuck Bro"
  let gBotAsk := stepToChoiceBro (mustApply (proposeTargeted gBot0 me botSp.id (.permanent mlp.id)) me .pay) 30
  let gBotA := Idle.settle (mustApply gBotAsk me (.chooseMode 0)) 40
  let botANames := libNames gBotA
  let replayBotA :=
    let r := gBot0.replayEvents (gBotA.events.extract gBot0.events.size gBotA.events.size)
    libNames r == botANames
  let gBotB := Idle.settle (mustApply gBotAsk me (.chooseMode 1)) 40
  let botBNames := libNames gBotB
  let replayBotB :=
    let r := gBot0.replayEvents (gBotB.events.extract gBot0.events.size gBotB.events.size)
    libNames r == botBNames
  -- Put melded Mishra THIRD FROM TOP (`.fromTop 2`) on a SHORT 1-card library (`[Island]`):
  -- offset 2 >= library size 1 normalizes to bottom placement, preserving both orders!
  let setLib (g : Game) (cards : Array CardDef) : Game :=
    let gEmpty := { g with players := g.players.set! 0 { g.players[0]! with library := #[] } }
    cards.foldl (fun acc c => addToLibraryTop acc c me) gEmpty
  let gShort0 := setLib gMelded #[island]
  let (gShortAsk, _) := gShort0.move mlp.id (.library me) none (verb := some .put) (libraryPosition := some (.fromTop 2))
  let shortPromptOk :=
    match gShortAsk.pending with
    | .resolutionChoice p (.chooseOption (.mode (.meldLibraryOrder ..) _ pr)) =>
      p == me && mentions pr "on the bottom of your library"
    | _ => false
  let gShortA := Idle.settle (mustApply gShortAsk me (.chooseMode 0)) 40
  let shortANames := libNames gShortA
  let replayShortA :=
    let r := gShort0.replayEvents (gShortA.events.extract gShort0.events.size gShortA.events.size)
    libNames r == shortANames
  let gShortB := Idle.settle (mustApply gShortAsk me (.chooseMode 1)) 40
  let shortBNames := libNames gShortB
  let replayShortB :=
    let r := gShort0.replayEvents (gShortB.events.extract gShort0.events.size gShortB.events.size)
    libNames r == shortBNames
  -- Put melded Mishra THIRD FROM TOP (`.fromTop 2`) on a 4-card library (`[Plains, Forest, Swamp, Island]`, Island on top):
  -- prompt accurately describes "third from the top" and both orders place the two halves 3rd & 4th!
  let gOff0 := setLib gMelded #[plains, forest, swamp, island]
  let (gOffAsk, _) := gOff0.move mlp.id (.library me) none (verb := some .put) (libraryPosition := some (.fromTop 2))
  let offPromptOk :=
    match gOffAsk.pending with
    | .resolutionChoice p (.chooseOption (.mode (.meldLibraryOrder ..) _ pr)) =>
      p == me && mentions pr "third from the top of your library" && !mentions pr "on top (drawn first)"
    | _ => false
  let gOffA := Idle.settle (mustApply gOffAsk me (.chooseMode 0)) 40
  let offANames := libNames gOffA
  let replayOffA :=
    let r := gOff0.replayEvents (gOffA.events.extract gOff0.events.size gOffA.events.size)
    libNames r == offANames
  let gOffB := Idle.settle (mustApply gOffAsk me (.chooseMode 1)) 40
  let offBNames := libNames gOffB
  let replayOffB :=
    let r := gOff0.replayEvents (gOffB.events.extract gOff0.events.size gOffB.events.size)
    libNames r == offBNames
  topPromptOk &&
    topANames.back? == some "Mishra, Claimed by Gix" &&
    topANames[topANames.size - 2]? == some "Phyrexian Dragon Engine" &&
    (gDrawA.handObjects me).any (·.name == "Mishra, Claimed by Gix") &&
    replayTopA &&
    topBNames.back? == some "Phyrexian Dragon Engine" &&
    topBNames[topBNames.size - 2]? == some "Mishra, Claimed by Gix" &&
    (gDrawB.handObjects me).any (·.name == "Phyrexian Dragon Engine") &&
    replayTopB &&
    botANames[0]? == some "Phyrexian Dragon Engine" &&
    botANames[1]? == some "Mishra, Claimed by Gix" &&
    replayBotA &&
    botBNames[0]? == some "Mishra, Claimed by Gix" &&
    botBNames[1]? == some "Phyrexian Dragon Engine" &&
    replayBotB &&
    shortPromptOk &&
    shortANames == #["Phyrexian Dragon Engine", "Mishra, Claimed by Gix", "Island"] &&
    replayShortA &&
    shortBNames == #["Mishra, Claimed by Gix", "Phyrexian Dragon Engine", "Island"] &&
    replayShortB &&
    offPromptOk &&
    offANames == #["Plains", "Forest", "Phyrexian Dragon Engine", "Mishra, Claimed by Gix", "Swamp", "Island"] &&
    replayOffA &&
    offBNames == #["Plains", "Forest", "Mishra, Claimed by Gix", "Phyrexian Dragon Engine", "Swamp", "Island"] &&
    replayOffB

end Mtg.Engine.BroRulingTests.Part2
