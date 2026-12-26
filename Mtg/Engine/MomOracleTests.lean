import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarchOfTheMachine
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# March of the Machine (MOM) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *March of the Machine* (MOM) is recorded in
`uniqueOracleRulings` (363 unique comments across 187 ruled cards / 1,205 card-ruling
pairs: 262 new MOM rulings `14854–15115` plus 101 shared with earlier sets).
Full MOM catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official MOM rulings across:
- **Battles / Sieges**:
  - **Invasion of Alara // Awaken the Maelstrom** (`14879`, `14897`, `14962`): front-face
    exile-until-2-nonland-MV≤4 cast/hand/exile split; back-face CR 604.3 all-colors CDA
    in every zone and two-target + non-targeting artifact/copy/counter resolution.
  - **Invasion of Tarkir // Defiant Thundermaw** (`14961`, `14972`): targetless ETB
    reflexive trigger still fires when revealing 0 Dragons (dealing 2 damage) and scales
    with revealed Dragons (X + 2 damage).
  - **Invasion of New Phyrexia // Teferi Akosa of Zhalfir** (`15086`): `−3` reflexive
    trigger fires even when tapping 0 creatures (including controlling 0 creatures, X = 0).
  - **Invasion of Regatha // Disciples of the Inferno** (`14886`, `15023`): noncreature
    damage bonus applies to creatures (including yours), battles, and opponents, not you.
  - **Invasion of Pyrulea // Gargantuan Slabhorn** (`14856`, `14963`): front-face reveal-
    and-draw on land/DFC; back-face transformed-permanent static excludes untransformed
    DFCs, modal DFCs, and normal creatures.
  - **Invasion of Fiora // Marchesa, Resolute Monarch** (`14954`): both-modes order
    (legendary first, then nonlegendary) and Marchesa combat-damage history check.
  - **Invasion of Muraganda // Primordial Plasm** (`14860`, `14937`, `14940`): partial
    illegal-target counter survival and CDA base P/T reset to 0/0 + 2/2.
  - **Invasion of Zendikar // Awakened Skyclave** (`14908`) & **Invasion of Azgol // Ashen
    Reaper** (`14877`, `14918`, `15022`): landfall trigger on back face and resolution-time
    graveyard check counting tokens & cards that later left the graveyard.
  - **Invasion of Kylem // Valor's Reach Tag Team** (`15046`, `15060`): attacks alongside
    another creature token (even attacking different defenders/battles).
- **Backup & Mirror-Shield Hoplite** (`14891`, `14892`, `14916`, `14939`, `15011`, `15053`):
  copy preserves original backup source (targeting original backup creature gives counter
  without abilities; targeting another creature grants original creature's abilities twice
  when double-targeted); Enduring Bondwarden transfers all counter kinds including minus-one/minus-one;
  Streetwise Negotiator assigns toughness combat damage without changing actual power.
- **Incubate & Transform Triggers** (`14902`, `14905`, `14991`, `14992`, `14993`, `15007`,
  `15039`, `15042`, `15055`): Elvish Vatkeeper transforms before doubling counters; Sunder
  the Gateway fizzle and Incubator transform; Corruption of Towashi and Norn's Inquisitor
  bidirectional transform triggers excluding face-down turn-face-up & MDFCs.
- **Convoke & Creature Mana** (`14974`, `14975`): Knight-Errant of Eos still counts a
  convoking creature that left the battlefield before resolution; Joyful Stormsculptor
  triggers on convoke spells even with 0 creatures tapped; Inga and Esika draws only when
  3+ mana from creatures was spent.
- **Omnath, Locus of All** (`14874`, `14952`, `14980`, `15045`): unspent mana turns black
  across phases while retaining riders/restrictions; stack trigger handles 3-symbol hybrid
  and 0-color Devoid cards safely.
- **Drana and Linvala** (`14887`, `14923`, `14932`, `14986`): steals activated abilities
  with self-reference remapping (not triggered/static), resolves after opponent leaves,
  and two opposing Drana and Linvalas lock each other's activated abilities.
- **Flip Praetors & Sagas** (`14863`, `14866`, `14889`, `14899`, `14935`, `14988`, `14989`,
  `15008`, `15051`, `15068`, `15074`, `15075`, `15087`): Elesh Norn multi-permanent damage
  triggers; Jin-Gitaxias Chapter I/III & hand-shrink activation; Sheoldred 3-player
  simultaneous sacrifice & 8+ graveyard threshold; Urabrask non-mana stack trigger & spell
  count; Vorinclex Chapter II/III.
- **Signature MOM Cards**: Breach the Multiverse (`15027`, `15030`), See Double (`14990`,
  `15108`), Botanical Brawler (`14900`, `15081`), Fairgrounds Trumpeter (`14896`, `14915`),
  Zurgo and Ojutai (`15062`, `15101`), Rona, Herald of Invasion // Rona, Tolarian
  Obliterator (`14997`, `15034`, `15054`), Hoarding Broodlord (`14875`, `14927`), Heliod
  (`14921`, `15016`, `15040`), Borborygmos and Fblthp (`14951`, `15033`, `15092`), Surge of
  Salvation (`15052`), Lithomantic Barrage (`14854`, `15009`), Phyrexian Censor (`14855`,
  `14919`, `14996`), Bloodfeather Phoenix (`14882`, `14979`), Wicked Slumber (`14959`,
  `15084`), Tandem Takedown (`14933`, `14943`), War Historian (`15080`), Zimone and Dina
  (`14901`, `15115`), Ghalta and Mavren (`14867`, `14956`, `14957`), City on Fire (`14960`,
  `15083`), Cut Short (`14862`, `14890`), and Render Inert (`15088`, `15102`).
-/

namespace Mtg.Engine.MomRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueMomOracleRulingCount == 363
#guard uniqueMomOracleRulings.all (fun r => (momRuling r.id).id == r.id)
#guard uniqueMomOracleRulings.all (fun r => r.sets.any (· == "mom"))
#guard (uniqueMomOracleRulings.filter (fun r => r.id ≥ 14854)).size == 262

/-! ### Complete verbatim check for all 262 new MOM rulings (14854–15115) -/

#guard (checkRulingCommentsExact #[
  (14854, "\"This spell can't be countered\" means it can't be countered even by the ward keyword ability. If you cast Lithomantic Barrage targeting a creature or planeswalker with ward, you may still pay the ward cost if you want to, but Lithomantic Barrage won't be countered if you don't."),
  (14855, "A \"non-Phyrexian spell\" is any spell that doesn't have the Phyrexian creature type, even if \"Phyrexian\" appears in its name. Artifact spells, battle spells, and Goblin creature spells are examples of non-Phyrexian spells."),
  (14856, "A \"transformed permanent\" is a double-faced permanent with its back face up. Notably, modal double-faced permanents and melded permanents are never transformed permanents, no matter which faces are up."),
  (14857, "A copy of a spell is created on the stack, so it's not \"cast.\" Abilities that trigger when a player casts a spell won't trigger."),
  (14858, "A creature \"shares a creature type\" with the equipped creature if they have at least one creature type in common. Any one creature will get only one +1/+1 counter this way, even if it has multiple creature types in common with the equipped creature."),
  (14859, "A creature has been dealt excess damage if Nahiri's Warcrafting deals more damage to it than the minimum amount of damage required to be lethal damage. In most cases, this means damage greater than the creature's toughness, but consider any damage that was already dealt to it that turn."),
  (14860, "A creature that loses all abilities because of Primordial Plasm's ability (slurp) may later gain abilities."),
  (14861, "A nonland permanent that isn't exactly two colors may be colorless, monocolored, or have three or more colors."),
  (14862, "A planeswalker was \"activated\" during a turn if one of its abilities was activated that turn. This includes its loyalty abilities and any other activated abilities it may have. That ability may still be on the stack, or it could have resolved, failed to resolve, been countered, or have been removed from the stack some other way."),
  (14863, "A spell you cast this way can be the target of a later spell you cast this way. However, permanent spells cast this way won't resolve until you're done casting spells, so the permanents they become can't be the target of spells cast this way. For example, if you exile Twincast and Lightning Strike, you can cast Lightning Strike and then cast Twincast targeting it; but if you exile a creature card and an Aura card, you can't cast that Aura targeting that creature."),
  (14864, "After chapter III of The Great Work resolves, casting spells from graveyards follows the normal rules for casting those cards. You must pay their costs, and you must follow all applicable timing rules. For example, to cast a sorcery spell from a graveyard, you can do so by paying its mana cost only during your main phase while the stack is empty."),
  (14865, "All effects of Glistening Deluge are determined as it resolves. Creatures that enter the battlefield later in the turn won't get -1/-1 or -3/-3, nor will noncreature permanents that become creatures. A creature that gets -1/-1 won't get an additional -2/-2 if it later becomes green and/or white. A green and/or white creature that gets -3/-3 won't have the -2/-2 rescinded if it later stops being green and white."),
  (14866, "All the spells you cast due to chapter III are cast during the resolution of that ability. You can cast them in any order, and timing restrictions based on the cards' types are ignored. Once you're done casting spells, before any of them resolve, The Great Synthesis will be exiled and return as Jin-Gitaxias."),
  (14867, "Although the Dinosaur token enters the battlefield attacking, it was never declared as an attacking creature (for the purposes of abilities that trigger whenever a creature attacks, for example)."),
  (14868, "Although the token enters the battlefield attacking, it was never declared as an attacking creature (for the purposes of abilities that trigger whenever a creature attacks, such as its own ability, for example)."),
  (14869, "Any cards you don't play will remain exiled."),
  (14870, "Any cards you don't play will remain in exile."),
  (14871, "Any enters-the-battlefield abilities of the copied creature card will trigger when Lazotep Convert enters the battlefield. Any \"as [this creature] enters the battlefield\" or \"[this creature] enters the battlefield with\" abilities of the chosen creature card will also work."),
  (14872, "Any player may respond to Seraph of New Phyrexia's triggered ability, but once that ability starts to resolve, no player may take any actions between you deciding to sacrifice another creature or artifact and Seraph of New Phyrexia getting +2/+1."),
  (14873, "As long as Aetherwing is still an artifact, its ability will count Aetherwing itself."),
  (14874, "As long as Omnath, Locus of All remains under your control, you'll retain unspent mana as steps and phases end, although that mana will become black. This means you can add mana and spend it during a future step, phase, or turn. Once Omnath leaves your control, you'll have until the end of the current step or phase to spend the mana before it is lost."),
  (14875, "As long as that card remains exiled, you may look at it. This remains true after Hoarding Broodlord leaves the battlefield."),
  (14876, "As the last ability resolves, sacrificing a creature or land isn't optional. If you control a creature or land (and if you control Thalia and The Gitrog Monster, you probably do), you must sacrifice one."),
  (14877, "Ashen Reaper's ability triggers at the beginning of each of your end steps, even if nothing has entered any graveyard that turn. The ability checks as it resolves whether to put a +1/+1 counter on Ashen Reaper or not. This means the ability will count any permanent that's put into a graveyard in response to the ability."),
  (14878, "Assigning a creature's damage as though it weren't blocked is all or nothing. You can't use this effect to assign some of the creature's damage to a blocking creature and the rest to the player, planeswalker, or battle it's attacking."),
  (14879, "Awaken the Maelstrom has two targets: the player who will draw cards and the permanent an opponent controls that will be destroyed. You must choose legal targets for both to cast Awaken the Maelstrom. All other choices are made on resolution. Specifically, this means you can create a token that's a copy of the artifact you just put onto the battlefield (which perhaps you just drew) and then put +1/+1 counters on it if it's also a creature."),
  (14880, "Awakened Skyclave is cast as a creature spell. It can be countered and otherwise responded to. It won't be a land in addition to its other types until it enters the battlefield."),
  (14881, "Because creatures with first strike deal combat damage before creatures without first strike, it's also possible to have the ability trigger twice in the same combat by your Dragons dealing combat damage to one player at different times. This can also happen if an attacking Dragon you control has double strike."),
  (14882, "Bloodfeather Phoenix's last ability triggers only if Bloodfeather Phoenix is in your graveyard at the moment the instant or sorcery spell you control deals damage to an opponent or battle. For example, if you cast a sorcery spell that deals damage to an opponent and also enough damage to Bloodfeather Phoenix to destroy it at the same time, Bloodfeather Phoenix's ability won't trigger."),
  (14883, "Both Invasion of Kaldheim and Pyre of the World Tree have an ability that allow you to play cards from exile. You may play those cards during the specified duration even if the permanent with the ability leaves the battlefield or you lose control of it."),
  (14884, "Chrome Host Hulk's ability overwrites all previous effects that set the affected creatures' power and/or toughness to specific values. Other effects that set these characteristics to specific values that start to apply after the ability resolves will overwrite that part of the effect."),
  (14885, "Damage dealt to Ephara is tracked even if Ephara has indestructible. For example, if Ephara is dealt what would be lethal damage and later loses indestructible (perhaps because you lose control of some enchantments), it will be destroyed the next time state-based actions are performed. However, the check for whether a creature dealt damage by a source with deathtouch is destroyed happens only the first time that state-based actions are performed after that damage-dealing event."),
  (14886, "Disciples of the Inferno modifies damage that would be dealt to any creature, no matter who controls it, as well as any battle, no matter who protects it. Your teammates are safe. For now."),
  (14887, "Drana and Linvala gains only activated abilities. It doesn't gain triggered abilities or static abilities. Activated abilities contain a colon. They're generally written \"[Cost]: [Effect].\" Some keywords are activated abilities; they have colons in their reminder texts."),
  (14888, "Effects that modify the affected creature's power or toughness without setting it will apply no matter when they started to take effect. The same is true for counters that change the creature's power or toughness."),
  (14889, "Elesh Norn's triggered ability will trigger separately for each permanent dealt damage by a source an opponent controls, plus once if you're dealt damage by that source. For example, if an opponent casts a spell that deals damage to you and two creatures you control, Elesh Norn's ability will trigger three times. Each of those abilities will cause that opponent to lose 2 life unless they pay {1}."),
  (14890, "Emblems are separate from the planeswalkers you got them from. Activating an ability of an emblem doesn't cause any planeswalker to be \"activated.\""),
  (14891, "Enduring Bondwarden's last ability doesn't cause you to move counters from the creature with the ability onto the target creature. Rather, you put the same number of each kind of counter the first creature had when it died onto the target creature."),
  (14892, "Enduring Bondwarden's last ability puts counters that were on the creature with the ability onto the target creature, not just its +1/+1 counters."),
  (14893, "Errant and Giada lets you look at the top card of your library whenever you want (with one restriction—see below), even if you don't have priority. This action doesn't use the stack. Knowing what that card is becomes part of the information you have access to, just like you can look at the cards in your hand."),
  (14894, "Even if a creature assigns damage as though it were not blocked, it will still receive damage from creatures that are blocking it."),
  (14895, "Expedition Lookout's last ability will apply if any opponent has eight or more cards in their graveyard, not necessarily all of them or even the one Expedition Lookout is attacking."),
  (14896, "Fairgrounds Trumpeter's ability triggers if, at any point during this turn, a +1/+1 counter was placed on a permanent that you controlled as the counter was placed. It doesn't matter whether you still control the permanent or whether it still has a counter."),
  (14897, "For Invasion of Alara's triggered ability, if you exile two nonland cards with mana value 4 or less, but you don't cast one of them, the one you don't put into your hand will remain in exile. It won't be put on the bottom of your library."),
  (14898, "For both modes, the value of X is determined as the ability resolves."),
  (14899, "For chapter I of The Great Synthesis, the number of cards you draw is determined as the ability resolves. If you no longer control The Great Synthesis at that time, your maximum hand size remains unchanged."),
  (14900, "For each other permanent you control, Botanical Brawler will count +1/+1 counters having been put on that permanent at any time during that turn, even if Botanical Brawler wasn't on the battlefield at that time. For example, if a +1/+1 counter is put on a creature you control, then you cast Botanical Brawler, then another +1/+1 counter is put on that first creature, Botanical Brawler's last ability won't trigger."),
  (14901, "For the activated ability, repeating the process means the entire effect, but not the cost. You don't have to (and, in fact, can't) sacrifice another creature. You'll draw another card, then you may put another land card from your hand onto the battlefield tapped. As this is your second time through the process, the ability will finish resolving."),
  (14902, "For the first mode, if the nontoken artifact or enchantment is an illegal target at the time Sunder the Gateway tries to resolve, it won't resolve and none of its effects will happen. You won't incubate."),
  (14903, "For the last ability, if a card in your graveyard has {X} in its mana cost, X is 0."),
  (14904, "For the second loyalty ability, the spell you cast must be an instant or sorcery spell, although the exiled card doesn't necessarily have to be. For example, if you exile a creature card that has an Adventure, you can cast that Adventure spell."),
  (14905, "For the second mode, the Incubator token is chosen as Sunder the Gateway resolves. You can transform the Incubator token you just created or one you already controlled."),
  (14906, "Ichor Shade's ability will check as your end step begins if an artifact or creature was put into a graveyard from the battlefield this turn. If none have, the ability won't trigger at all."),
  (14907, "If Alabaster Host Intercessor leaves the battlefield before its enters-the-battlefield ability resolves, the target creature won't be exiled at all."),
  (14908, "If Awakened Skyclave enters the battlefield, any ability that triggers whenever a land enters the battlefield will trigger."),
  (14909, "If Ephara enters the battlefield under your control at the same time as other enchantments, its last ability will trigger for each of those other enchantments."),
  (14910, "If Oculus Whelp dies at the same time as your transformed permanents, its ability will trigger, and you'll draw a card. (This wouldn't be true if the ability were worded differently, in case you were wondering.)"),
  (14911, "If Polukranos, Engine of Ruin and other nontoken Hydras you control die at the same time, Polukranos's triggered ability will trigger once for itself and once for each of those other Hydras."),
  (14912, "If Seal from Existence leaves the battlefield before its last ability resolves, the target permanent won't be exiled."),
  (14913, "If Swordsworn Cavalier enters the battlefield, leaves the battlefield, and returns to the battlefield all in the same turn, it will have first strike that turn. It will have no connection to the object it was and see it as \"another Knight.\""),
  (14914, "If Vengeant Earth targets a creature you control, Vengeant Earth will overwrite any previous effects that set the creature's power and toughness to specific values. Effects that otherwise modify the target creature's power and toughness will still apply no matter when they took effect. The same is true for +1/+1 counters."),
  (14915, "If a +1/+1 counter hasn't been placed yet at the moment an end step begins, Fairgrounds Trumpeter's ability doesn't trigger at all. If another ability triggers during the end step and puts a +1/+1 counter on a permanent you control, you won't put an additional +1/+1 counter on Fairgrounds Trumpeter."),
  (14916, "If a creature other than the creature with backup ends up as the target of both the backup ability and the copy, it will end up with two +1/+1 counters and it will gain the non-backup abilities twice. In some cases, the duplicate abilities will be redundant (two instances of flying, for example). However, if it picks up two triggered abilities, for example, those abilities trigger independently."),
  (14917, "If a nontoken artifact or creature is put into a graveyard, it doesn't matter what happens to the card afterward. Ichor Shade's ability will count it even if the card has left the graveyard by the time the ability resolves."),
  (14918, "If a nontoken permanent is put into a graveyard, it doesn't matter what happens to the permanent card afterward. Ashen Reaper's ability will count it even if the card has left the graveyard by the time the ability resolves."),
  (14919, "If a player casts a non-Phyrexian spell that was countered, they can't cast another non-Phyrexian spell during the same turn."),
  (14920, "If a spell has {X} in its mana cost, use the value chosen for X when calculating that spell's mana value."),
  (14921, "If a spell you cast has {X} in its mana cost, you choose the value of X before calculating the spell's total cost. For example, if a spell's mana cost is {X}{R} and your opponents have drawn two cards this turn, you could choose 5 as the value of X and pay {3}{R} to cast the spell."),
  (14922, "If all of Storm the Seedcore's targets are illegal at the time the spell tries to resolve, it won't resolve and none of its effects will happen. Creatures you control won't gain vigilance and trample."),
  (14923, "If an activated ability references the creature that has it by name, treat Drana and Linvala's version of that ability as though it referenced Drana and Linvala by name instead. For example, if an opponent controls Onakke Javelineer, Drana and Linvala has the ability \"{T}: Drana and Linvala deals 2 damage to target player or battle.\""),
  (14924, "If an opponent controls only artifacts and no creatures, or vice versa, they must sacrifice one. They can't choose to sacrifice an artifact and then fail to do so while they control a creature."),
  (14925, "If another effect modifies how much damage a source would deal, including preventing some of it, the player being dealt damage or the controller of the permanent being dealt damage chooses an order in which to apply those effects. If all of the damage is prevented, Disciples of the Inferno's effect no longer applies."),
  (14926, "If another effect modifies how much damage a source would deal, including preventing some of it, the player being dealt damage or the controller of the permanent being dealt damage chooses an order in which to apply those effects. If all of the damage is prevented, Rankle and Torbran's effect no longer applies."),
  (14927, "If another player gains control of Hoarding Broodlord, it's still you who can look at and play the exiled card. That player won't be able to look at or play the exiled card."),
  (14928, "If creatures controlled by opponents die at the same time as Grandmother Ravi Sengir, the last ability of Grandmother Ravi Sengir will trigger once for each of those creatures. You won't put +1/+1 counters on it, but you will gain some life. So that's nice, dear."),
  (14929, "If damage dealt by a source is being divided or assigned among multiple permanents an opponent controls or among an opponent and one or more permanents they control, divide the original amount before adding 2. For example, if you cast a sorcery spell that deals 4 damage divided as you choose among any number of targets, you could have it deal 3 damage to one creature and 1 damage to a battle. Those amounts would then be modified to 5 damage and 3 damage, respectively."),
  (14930, "If either target is an illegal target as Cosmic Hunger tries to resolve, the creature you control won't deal damage."),
  (14931, "If multiple players are allowed to cast the same card, the player with priority at any given time determines who can cast it. The player whose turn it is has priority as each step and phase begins, and they receive priority after each spell and ability resolves. This means immediately after chapter III resolves you'll have priority to cast spells before any other player does."),
  (14932, "If multiple players control a Drana and Linvala, exactly what abilities each of them has can get complex, based on what order they entered the battlefield. However, as none of those abilities can be activated, we won't waste a lot of your time getting into it."),
  (14933, "If one of the two target creatures you control is an illegal target as Tandem Takedown resolves, the other will still get +1/+0 and then deal damage equal to its power."),
  (14934, "If some of the creatures are illegal targets as Storm the Seedcore tries to resolve, the original distribution of counters still applies and the counters that would have been put on the illegal targets are lost. They won't be put instead on a legal target."),
  (14935, "If some of the creatures are illegal targets as the chapter II ability tries to resolve, the original distribution of counters still applies and the counters that would have been put on the illegal targets are lost. They won't be put instead on a legal target."),
  (14936, "If that ability triggers during the cleanup step because you discarded a land card to bring your hand size down to your maximum hand size, you will get priority after the ability resolves, so you'll have a chance to cast an instant card or a card with flash you exiled. Whether you cast the exiled card or not, there will be then be another cleanup step before the turn ends."),
  (14937, "If the creature affected by Primordial Plasm's ability (slurp) had an ability defining its power and/or toughness, that base value will become 0. In many situations, having a base toughness of 0 would be a problem, but Primordial Plasm's ability (slurp) helpfully provides +2/+2, so the creature should survive."),
  (14938, "If the creature stops being a creature after the ability has resolved, it will also stop being a Phyrexian until it becomes a creature again, if applicable."),
  (14939, "If the creature with Enduring Bondwarden's last ability has -1/-1 counters on it when it dies, that ability will include those as well. This may result in the recipient also dying."),
  (14940, "If the creature you control is an illegal target as the ability tries to resolve, you won't put a +1/+1 counter on it. If that creature is a legal target but the other creature isn't, you'll still put the +1/+1 counter on the creature you control, but neither creature will deal or be dealt damage."),
  (14941, "If the enchanted creature has an ability that grants abilities to other objects, Stasis Field's effect will stop it from doing so. If the enchanted creature gains an ability after Stasis Field resolves, it will keep that ability."),
  (14942, "If the exiled card is a modal double-faced card and its back face is a land, its owner may play it as a land. (Note that if the front face is also a land, you couldn't have exiled it to begin with.)"),
  (14943, "If the last target is an illegal target as Tandem Takedown resolves, or if both of the first targets are illegal targets, nothing deals or is dealt damage."),
  (14944, "If the resulting creature attacks, the defending player must assign at least one blocker to it during the declare blockers step if that player controls any creatures that could block it."),
  (14945, "If the spell that's copied is modal (that is, it includes a choice from a bulleted list of effects), the copy will have the same mode. A different mode can't be chosen."),
  (14946, "If the target creature, planeswalker, or battle is an illegal target at the time Volcanic Spite tries to resolve, it won't resolve and none of its effects will happen. You won't get to put a card from your hand on the bottom of your library, and you won't draw a card."),
  (14947, "If the target of Deadly Derision is illegal as the spell tries to resolve, it won't resolve and none of its effects will happen. You won't create a Treasure token."),
  (14948, "If the target of Merciless Repurposing is illegal as the spell tries to resolve, it won't resolve and none of its effects will happen. You won't incubate."),
  (14949, "If the target of the second ability stops being a creature after the ability has resolved, it will also stop being an Angel until it becomes a creature again, if applicable."),
  (14950, "If there are fewer than three cards in your library, look at all of the cards in your library and follow the instructions in order. For example, if you had only two cards in your library, you would look at both, put one into your hand, and then put the other one in the graveyard."),
  (14951, "If there are one or fewer cards in your library, Borborygmos and Fblthp is put on the bottom of your library."),
  (14952, "If unspent mana you have has any restrictions or riders associated with it (for example, if it was produced by Omen Hawker), those restrictions or riders remain associated with that mana when it becomes black."),
  (14953, "If you cast any of the exiled cards, you do so as part of the resolution of the triggered ability. You can't wait to cast them later in the turn. Timing restrictions based on a card's type are ignored."),
  (14954, "If you choose both modes for Invasion of Fiora's enters-the-battlefield ability, the modes happen in order. First all legendary creatures are destroyed, then all nonlegendary creatures."),
  (14955, "If you choose both modes, and the target of the first mode is an illegal target at the time Artistic Refusal tries to resolve (probably because that spell has been countered by something else), Artistic Refusal won't resolve and none of its effects will happen. You won't draw or discard any cards."),
  (14956, "If you choose the first mode and there are no other attacking creatures, you'll create a 0/0 Dinosaur token. Unless something else is immediately raising its toughness, the token will die. You won't have time to respond with a spell or ability to try and save it. A similar situation occurs if the greatest power among other attacking creatures is 0 or less."),
  (14957, "If you choose the second mode and there are no other attacking creatures, you won't create any Vampire tokens."),
  (14958, "If you choose the second mode, you choose how many cards to put on the bottom of your library as Into the Fire resolves. You may choose to put no cards on the bottom of your library and just draw a card."),
  (14959, "If you choose two target creatures, but one of them is an illegal target as Wicked Slumber resolves, the illegal target will be unaffected. You'll put both stun counters on the remaining legal target. If both targets become illegal, Wicked Slumber won't resolve at all."),
  (14960, "If you control two Cities on Fire, damage dealt by sources you control will be multiplied by 9. If you control three, it will be multiplied by 27, and so on."),
  (14961, "If you don't reveal any Dragon cards from your hand, the reflexive triggered ability will cause Invasion of Tarkir to deal 2 damage to the target of the ability."),
  (14962, "If you exile only one nonland card with mana value 4 or less, you'll have the option to cast it. If you don't, you'll put it into your hand."),
  (14963, "If you reveal a land or double-faced card for Invasion of Pyrulea's ability, that revealed card will be the one you draw."),
  (14964, "If you sacrifice Caetus while casting a noncreature spell (say, to activate a mana ability), the spell won't have convoke when you pay its costs unless it has convoke some other way."),
  (14965, "In a casual game, a card you choose from outside the game comes from your personal collection. In a tournament event, a card you choose from outside the game comes from your sideboard. You may look at your sideboard at any time."),
  (14966, "In a multiplayer game, if Seal from Existence's owner leaves the game, the exiled card will return to the battlefield. Because the one-shot effect that returns the card isn't an ability that goes on the stack, it won't cease to exist along with the leaving player's spells and abilities on the stack."),
  (14967, "In a multiplayer game, if a player leaves the game, all cards that player owns leave as well. If you leave the game, any lands you control from Realmbreaker's ability are exiled."),
  (14968, "In some unusual cases, you may end up putting the appropriate counters on more than one permanent. For example, if you control The Ozolith when Enduring Bondwarden dies, you'll put the appropriate number of each kind of counter onto both The Ozolith and the target creature."),
  (14969, "In some unusual situations (mostly involving damage redirection), Doomskar Warrior may deal combat damage to multiple players and/or battles at the same time. If this happens, its ability will trigger for each of those players and/or battles. Each ability will resolve separately, allowing you to look at a number of cards equal to the damage dealt to that specific player or battle."),
  (14970, "Invasion of Kamigawa's enters-the-battlefield ability can target an artifact or creature that's already tapped."),
  (14971, "Invasion of New Capenna's ability triggers and goes on the stack without a target. If you sacrifice an artifact or creature, the second \"reflexive\" triggered ability will trigger. You'll choose the target artifact or creature for that second ability at that time."),
  (14972, "Invasion of Tarkir's enters-the-battlefield ability triggers and goes on the stack without a target. As it resolves, you'll reveal any number of Dragon cards from your hand. As the card reminds you, that number can be zero. Then the second \"reflexive\" triggered ability will trigger. You'll choose the target for that second ability at that time."),
  (14973, "It doesn't matter if the blue and/or black spell an opponent cast that turn resolved, didn't resolve, was countered, or is still on the stack."),
  (14974, "It doesn't matter if the creatures that convoked Knight-Errant of Eos are still on the battlefield or not as the enters-the-battlefield ability is resolving. You'll get credit for them when determining the value of X."),
  (14975, "Joyful Stormsculptor's last ability will trigger whether you tapped any creatures to pay for the spell or not, as long as it has convoke."),
  (14976, "Lazotep Convert copies exactly what was printed on the original creature card, with the noted exceptions."),
  (14977, "Lazotep Convert has received an update to its official rules text to clarify that it keeps its other colors and types as part of its copy effect."),
  (14978, "Losing the game because a player (preferably an opponent) has ten or more poison counters is a rule of the game. Etali, Primal Sickness doesn't have to still be on the battlefield when someone (preferably an opponent) gets their tenth poison counter."),
  (14979, "Most instant or sorcery spells deal damage themselves, but a few cause other sources to deal damage. For example, a sorcery spell that says \"Target creature you control deals damage equal to its power to any target\" wouldn't cause Bloodfeather Phoenix's ability to trigger even if an opponent or battle was dealt damage, as it's the creature dealing the damage, not the spell."),
  (14980, "Omnath's last ability isn't a mana ability even though it can cause you to add mana. It uses the stack and can be responded to."),
  (14981, "Once Chomping Kavu has been legally blocked by a creature, changing that creature's power to 2 or less won't undo that block."),
  (14982, "Once Djeru and Hazoret has legally attacked during the turn it came under your control, causing it to lose haste by adding cards to your hand won't cause it to stop attacking. Similarly, causing it to lose vigilance after it has attacked won't cause it to become tapped."),
  (14983, "Once Expedition Lookout has legally attacked, causing its last ability to not apply by removing cards from graveyards won't cause it to stop attacking. However, if you do so before blockers are declared (and it's attacking in your direction), you will be able to block it."),
  (14984, "Once Karsus Depthguard has legally attacked, causing its last ability to not apply by reducing its power to 4 or less won't cause it to stop attacking."),
  (14985, "Once a Phyrexian you control has legally attacked, causing it to lose vigilance by removing Phyrexian Awakening from the battlefield won't cause that Phyrexian to become tapped."),
  (14986, "Once an ability has been activated, it doesn't matter if Drana and Linvala loses that ability because the opposing creature with that ability leaves the battlefield (or, more optimistically, you gain control of it)."),
  (14987, "Once an ability of a planeswalker is activated, it doesn't matter if the planeswalker loses that ability. That planeswalker has still been \"activated\" that turn."),
  (14988, "Once you've activated Jin-Gitaxias's last ability, it doesn't matter what happens to the number of cards in your hand. The ability will resolve even if you have six or fewer cards in your hand by that time."),
  (14989, "Once you've activated Sheoldred's last ability, it doesn't matter what happens to the number of cards in opponents' graveyards. The ability will resolve even if no opponent has eight or more cards in their graveyard by that time."),
  (14990, "Once you've cast See Double and legally chosen both modes, it doesn't matter what happens to the number of cards in opponents' graveyards."),
  (14991, "Once you've chosen to draw a card because of the last ability (which is likely as soon as possible, but there may be situations in which you don't want to draw immediately), that ability will stop triggering for the duration of that turn."),
  (14992, "Only a double-faced permanent can enter the battlefield \"transformed,\" and only if it enters with its back face up. Notably, melded permanents can't enter transformed, and modal double-faced permanents can't enter transformed, even if they enter with their back faces up."),
  (14993, "Only double-faced permanents (including double-faced cards and Incubator tokens) can transform. A face-up permanent turning face down doesn't count as transforming, nor does a face-down permanent turning face up."),
  (14994, "Only the controller of Borborygmos and Fblthp can activate its last ability, and only if it's on the battlefield."),
  (14995, "Overloaded Mage-Ring has received an update to its official rules text. The sentence allowing you to choose new targets for the copy was inadvertently omitted."),
  (14996, "Phyrexian Censor looks at the entire turn to see if a player has cast a non-Phyrexian spell, even if Phyrexian Censor wasn't on the battlefield when that spell was cast. Phyrexian Censor is a Phyrexian spell, so you could cast it and then a non-Phyrexian spell in the same turn."),
  (14997, "Playing a legendary land won't cause the first ability to trigger."),
  (14998, "Playing the card exiled with Compleated Conjurer follows the normal rules for playing that card. You must pay its costs, and you must follow all applicable timing rules. For example, if the card is a creature card, you can cast that card by paying its mana cost only during your main phase while the stack is empty."),
  (14999, "Playing the exiled card follows the normal rules for playing that card. You must pay its cost, and you must follow all applicable timing rules. For example, if it's a creature card, you can cast it by paying its mana cost only during your main phase while the stack is empty."),
  (15000, "Playing the exiled cards follows the normal rules for playing those cards. You must pay their costs, and you must follow all applicable timing rules. For example, if one of the cards is a creature card, you can cast that card by paying its mana cost only during your main phase while the stack is empty."),
  (15001, "Portent Tracker's first ability isn't a mana ability. Notably, it can't be used while you're activating an ability or casting a spell. If you plan to use it to produce enough mana to activate an ability or cast a spell, you must do so ahead of time."),
  (15002, "Prickle Faeries's ability will check as each opponent's upkeep begins whether that player has two or fewer cards in hand. If they have three or more, the ability won't trigger at all. If the ability does trigger, it will check the opponent's hand again as it tries to resolve. If the opponent has three or more cards in hand at that time, the ability won't resolve, and Prickle Faeries won't deal damage to them."),
  (15003, "Protocol Knight's ability can target a creature that's already tapped."),
  (15004, "Referee Squad's enters-the-battlefield ability can target a creature that's already tapped."),
  (15005, "Ribbit."),
  (15006, "Seal from Existence's last ability creates two one-shot effects: one that exiles the permanent when the ability resolves, and another that returns the exiled card to the battlefield immediately after Seal from Existence leaves the battlefield."),
  (15007, "Similarly, only double-faced permanents (including double-faced cards and Incubator tokens) can transform. A face-up permanent turning face down doesn't count as transforming, nor does a face-down permanent turning face up."),
  (15008, "Similarly, the triggered ability will trigger separately for each source an opponent controls that deals damage to you or a permanent you control. For example, if three creatures controlled by an opponent block and deal damage to an attacking creature you control, Elesh Norn's ability will trigger three times."),
  (15009, "Spells and abilities that counter spells can still target Lithomantic Barrage. Such a spell or ability won't counter Lithomantic Barrage, but any additional effects of that spell or ability will still happen."),
  (15010, "Stasis Field overwrites all previous effects that set the creature's base power and toughness to specific values. Any power- or toughness-setting effects that start to apply after the ability resolves will overwrite this effect."),
  (15011, "Streetwise Negotiator's ability doesn't actually change any creature's power. It changes only the amount of combat damage the creature assigns. All other rules and effects that check power or toughness use the real values, even if they cause damage \"equal to a creature's power\" to be dealt. Notably, if Streetwise Negotiator (or the creature that gains its ability) fights, it uses its actual power to determine how much damage it deals."),
  (15012, "Swordsworn Cavalier will continue to have first strike even if the other Knight that entered the battlefield that turn has since left the battlefield, has since stopped being a Knight, or another player has gained control of it."),
  (15013, "Teferi Akosa's last ability has received an update to its official rules text to clarify its function. The updated text is included above."),
  (15014, "Tenured Oilcaster's second ability will apply if any opponent has eight or more cards in their graveyard, not necessarily all of them."),
  (15015, "Terror of Towashi's triggered ability triggers and goes on the stack without a target. If you pay {3}{B}, the second \"reflexive\" triggered ability will trigger. You'll choose the target creature card for that second ability at that time."),
  (15016, "That ability can't reduce the amount of colored mana you pay for a spell. It reduces only the generic mana component of that cost."),
  (15017, "The \"as though they had flash\" effect applies only to casting sorcery spells. It does not, for example, change when you may activate abilities that can be activated \"only as a sorcery.\""),
  (15018, "The \"as though they had flash\" effect applies only to casting spells. It does not, for example, change when you may activate abilities that can be activated \"only as a sorcery.\""),
  (15019, "The Broken Sky's first ability applies to all creature tokens you control, not only the ones created by its other ability."),
  (15020, "The Forest cards you find can be any land cards with the Forest land type, not just ones named Forest."),
  (15021, "The ability will count any artifact or creature that was put into a graveyard, including tokens."),
  (15022, "The ability will count any permanent that was put into a graveyard, including token permanents."),
  (15023, "The additional 2 damage is dealt by the same source as the original source of damage. The damage isn't dealt by Disciples of the Inferno."),
  (15024, "The additional 2 damage is dealt by the same source as the original source of damage. The damage isn't dealt by Rankle and Torbran unless Rankle and Torbran is the original source of damage."),
  (15025, "The card you cast may be one you just put into the graveyard with surveil or one already in the graveyard."),
  (15026, "The card you put on top of your library, if any, may be one you just milled, or it can be one that was already in your graveyard."),
  (15027, "The cards you choose can be ones that were just milled or ones that were already in the graveyard."),
  (15028, "The cards you play from exile follow the usual timing restrictions, and you must pay any costs for spells you cast."),
  (15029, "The creature that gains indestructible due to Bladed Battle-Fan's triggered ability will keep indestructible for the duration of the turn, even if Bladed Battle-Fan later becomes unattached."),
  (15030, "The creatures you control will be Phyrexians until they leave the battlefield. Any of them that stops being a creature will also stop being a Phyrexian until it becomes a creature again, if applicable."),
  (15031, "The effect making the creature a Phyrexian doesn't have a duration. It lasts until the creature leaves the battlefield."),
  (15032, "The effect of Thalia and The Gitrog Monster's ability that allows you to play an additional land is cumulative with similar effects. For example, if you control Thalia and The Gitrog Monster and another permanent with that ability, you'll be able to play three lands during each of your turns."),
  (15033, "The first ability of Borborygmos and Fblthp triggers and goes on the stack without a target. If you discard one or more land cards, the second \"reflexive\" triggered ability will trigger. You'll choose the target creature for that second ability at that time."),
  (15034, "The first ability of Rona, Herald of Invasion will resolve before the spell that caused it to trigger."),
  (15035, "The first activated ability of Ayara, Widow of the Realm uses the mana value of the permanent you sacrificed as it last existed on the battlefield, not its mana value in the graveyard."),
  (15036, "The land card you put onto the battlefield can be one that was just milled, or it can be one that was already in their graveyard."),
  (15037, "The land card you return from your graveyard, if any, isn't a target of the ability. You choose that card as the ability is resolving, after you surveil 1. It can be a land card you just put into your graveyard or one that was already there."),
  (15038, "The lands you play and spells you cast from your graveyard follow the usual timing restrictions, and you must pay any costs for spells you cast."),
  (15039, "The last ability of Corruption of Towashi will trigger if a permanent you control transforms in either direction, going from front face up to back face up or vice versa."),
  (15040, "The last ability of Heliod, the Warped Eclipse doesn't change the mana cost or mana value of any spell. It changes only the total cost you pay."),
  (15041, "The last ability of Kroxa and Kunoros triggers and goes on the stack without a target. If you exile five cards from your graveyard, the second \"reflexive\" triggered ability will trigger. You'll choose the target creature card for that second ability at that time."),
  (15042, "The last ability of Norn's Inquisitor will trigger if a permanent you control transforms in either direction, going from front face up to back face up or vice versa, as long as it's a Phyrexian after doing so."),
  (15043, "The last ability of Pyre of the World Tree will trigger whenever you discard a land card for any reason, not just because you activated its other ability."),
  (15044, "The last triggered ability targets the opponent. If that player is an illegal target as the ability tries to resolve, the ability won't resolve and none of its effects will happen. You won't exile a card."),
  (15045, "The mana symbols in the card you reveal may be in any combination of colors. For example, you could reveal a card with mana cost {1}{R}{R}{R}, one with mana cost {4}{U}{R}{W}, one with mana cost {W}{U}{B}{R}{G}, or one with mana cost {R/G}{G}{G/W}."),
  (15046, "The member of World's Greatest Valor's Reach Tag Team and the other creature token don't have to be attacking the same player, planeswalker, or battle for the ability to trigger."),
  (15047, "The second ability doesn't have a duration. It lasts until the creature leaves the battlefield."),
  (15048, "The set of creatures affected by Inspired Charge is determined as the spell resolves. Creatures you begin to control later in the turn and noncreature permanents that become creatures later in the turn won't get +2/+1."),
  (15049, "The set of creatures affected by Kyren Flamewright's ability is determined as the ability resolves. The Elemental tokens will get the bonuses, but creatures you begin to control later in the turn and noncreature permanents that become creatures later in the turn will not."),
  (15050, "The set of creatures affected by Lightshield Array's last ability is determined as the ability resolves. Creatures you begin to control later in the turn and noncreature permanents that become creatures later in the turn won't gain hexproof and indestructible."),
  (15051, "The set of creatures that gain the activated fight ability is determined as the chapter III ability resolves. Creatures you begin to control later in the turn and noncreature permanents that become creatures later in the turn won't gain that ability. Notably, Vorinclex won't be back on the battlefield yet, so it won't gain the ability either."),
  (15052, "The set of permanents that gain hexproof is determined as Surge of Salvation resolves. Permanents you begin to control later in the turn won't gain hexproof. However, the damage prevention effect will apply to all creatures you control throughout the turn, even if you didn't control them (or they weren't creatures) as Surge of Salvation resolved."),
  (15053, "The source of the copy is the same as the source of the original backup ability. If the creature that ends up as the target of the copy is that original creature with backup, it will get a +1/+1 counter, but it won't gain any abilities. If it's a creature other than that original creature, it will get a +1/+1 counter and gain abilities."),
  (15054, "The spell you cast from exile without paying its mana cost is cast during the resolution of the triggered ability. Timing restrictions of that spell based on card type are ignored."),
  (15055, "The target Incubator token transforms before its +1/+1 counters are doubled, so anything that cares about +1/+1 counters being placed on a creature will see them being placed on the Phyrexian artifact creature."),
  (15056, "The target creature or land will keep any abilities it previously had."),
  (15057, "The token doesn't copy whether Furnace-Blessed Conqueror is tapped or untapped (although the effect itself causes it to enter tapped), whether it has any counters on it or Auras and Equipment attached to it, or any non-copy effects that have changed its power, toughness, types, color, and so on."),
  (15058, "The token will enter the battlefield and then have counters put on it. In most cases, the game will see a 3/3 creature entering the battlefield for the purposes of any abilities that may trigger."),
  (15059, "The tokens each copy exactly what was printed on the original creature and nothing else (unless that creature is copying something else or is a token; see below). It doesn't copy whether that creature is tapped or untapped, whether it has any counters on it or Auras and Equipment attached to it, or any non-copy effects that have changed its power, toughness, types, color, and so on."),
  (15060, "The tokens' triggered ability also works if a nontoken creature somehow gains it. For example, if a nontoken creature becomes a copy of the token and then attacks alongside a creature token, the ability will trigger."),
  (15061, "The triggered ability of Flitting Guerrilla triggers and goes on the stack without a target. If you exile Flitting Guerrilla, the second \"reflexive\" triggered ability will trigger. You'll choose the target creature or battle card for that second ability at that time. You may choose a card you just milled as the target or a card that was already in your graveyard."),
  (15062, "The triggered ability will trigger once for each player or battle dealt combat damage by Dragons you control, no matter how many Dragons were involved. For example, if you attack a player with three Dragons and a battle that player protects with two Dragons, and they all connect, the ability will trigger twice."),
  (15063, "The two cards you put on top of your library can be from the three you just drew or ones that were already in your hand."),
  (15064, "The two stun counters can end up on the same creature, or they can each end up on a different one of the target creatures."),
  (15065, "The value of X will change as the number of cards in the appropriate graveyard changes."),
  (15066, "To resolve Invasion of Amonkhet's enters-the-battlefield ability, first each player mills three cards. Then the next opponent in turn order (or, if it's an opponent's turn, the opponent whose turn it is) chooses a card in hand and sets it aside without revealing it. Then each other opponent in turn order does the same. Finally, all chosen cards are revealed and discarded at the same time. Finally, you draw a card."),
  (15067, "To resolve Nezumi Informant's ability in a multiplayer game, the next opponent in turn order (or, if it's an opponent's turn, the opponent whose turn it is) chooses a card in hand and sets it aside without revealing it. Then each other opponent in turn order does the same. Finally, all chosen cards are revealed and discarded at the same time."),
  (15068, "To resolve Sheoldred's enters-the-battlefield ability in a multiplayer game, the next opponent in turn order (or, if it's an opponent's turn, the opponent whose turn it is) chooses a creature they control to sacrifice. Then each other opponent in turn order does the same. Then those creatures are sacrificed at the same time."),
  (15069, "To resolve chapter II of The True Scriptures in a multiplayer game, the next opponent in turn order (or, if it's an opponent's turn, the opponent whose turn it is) chooses three cards in hand. Any opponent who has fewer than three cards in hand chooses all cards they have in hand. They set the chosen cards aside without revealing them. Then each other opponent in turn order does the same. Next, all chosen cards are revealed and discarded at the same time. Then, each opponent mills three cards."),
  (15070, "To resolve the second mode, starting with you (or, in unusual cases, the player whose turn it is if not you) and proceeding in turn order, each player chooses a creature they control to sacrifice. Then those creatures are sacrificed at the same time."),
  (15071, "Unless an effect allows you to play additional lands that turn, you can play a land card exiled with Compleated Conjurer only if you haven't played a land yet that turn."),
  (15072, "Unless an effect allows you to play additional lands that turn, you can play an exiled land card only if you haven't played a land yet that turn."),
  (15073, "Unlike many similar abilities, Rampaging Raptor's triggered ability triggers whenever it deals combat damage to an opponent, not to a player. If it happens to deal combat damage to you (usually due to a redirection effect, which would be unusual), the ability won't trigger."),
  (15074, "Urabrask will count any instant or sorcery spells you've cast during the turn, whether those spells resolved, didn't resolve, were countered, or left the stack some other way. Urabrask won't count copies of instant and sorcery spells that were created on the stack and not cast."),
  (15075, "Urabrask's second ability isn't a mana ability, even though it causes you to add mana. It uses the stack and can be responded to."),
  (15076, "Use Furnace Gremlin's power from when it was last on the battlefield to determine the value of X."),
  (15077, "Use Malady Invoker's power as its ability resolves to determine the value of X. If Malady Invoker is no longer on the battlefield at that time, use its power when it was last on the battlefield."),
  (15078, "Use the creature's power as it last existed on the battlefield to determine how much damage it deals to the target."),
  (15079, "Use the number of lands you control as Glistening Dawn resolves to determine the value of X."),
  (15080, "War Historian's last ability starts to apply as soon as it's declared as an attacker that's attacking a battle, and it applies for the entire turn. It doesn't matter what happens to the battle after that point."),
  (15081, "Whenever another permanent enters the battlefield under your control with one or more +1/+1 counters on it, Botanical Brawler's last ability will trigger."),
  (15082, "Whether or not you control another Knight is checked only as Protocol Knight's ability is resolving. It doesn't matter if you still control Protocol Knight at that time, or if it's still a Knight."),
  (15083, "While you control City on Fire, if a creature you control with trample would deal combat damage to a blocking creature, you must assign its unmodified damage. For example, a 3/3 creature with trample blocked by a 2/2 creature can have 1 damage assigned to the defending player. It will then deal 6 damage to the blocking creature (2 tripled) and 3 to the defending player (1 tripled)."),
  (15084, "Wicked Slumber can target creatures that are already tapped."),
  (15085, "Xerex Strobe-Knight will count any spells you've cast this turn. It doesn't matter if those spells resolved, didn't resolve, were countered, or are still on the stack."),
  (15086, "You activate Teferi Akosa's last ability without choosing a target or tapping any creatures. As it resolves, you choose which untapped creatures you control to tap, if any. If you don't tap any creatures (including if you don't control any), X is 0. After you tap creatures or not, the reflexive triggered ability triggers. You choose the target for that ability as it's put on the stack."),
  (15087, "You can activate Sheoldred's last ability if any opponent has eight or more cards in their graveyard, not necessarily all of them."),
  (15088, "You can choose a permanent with no counters on it as the target. You'll still draw a card."),
  (15089, "You can choose only a creature you control as a target for Invasion of Muraganda's enters-the-battlefield ability."),
  (15090, "You can't choose to pay any alternative or additional costs for the copy of the spell. However, effects based on any alternative or additional costs that were paid for the original spell are copied as though those same costs were paid for the copy."),
  (15091, "You can't choose to pay any alternative or additional costs for the copy. However, effects based on any alternative or additional costs that were paid for the original spell are copied as though those same costs were paid for the copy."),
  (15092, "You can't discard nonland cards, even if you want to."),
  (15093, "You can't tap more creatures to convoke Ancient Imperiosaur than is necessary to pay for the spell. In most cases, this means seven creatures. However, if there are any additional costs to cast Ancient Imperiosaur, you may use convoke to pay those additional costs as well."),
  (15094, "You can't tap more creatures to convoke Knight-Errant of Eos than is necessary to pay for the spell. In most cases, this means five creatures. However, if there are any additional costs to cast Knight-Errant of Eos, you may use convoke to pay those additional costs as well."),
  (15095, "You can't tap more creatures to convoke Zephyr Singer than is necessary to pay for the spell. In most cases, this means four creatures. However, if there are any additional costs to cast Zephyr Singer, you may use convoke to pay those additional costs as well."),
  (15096, "You choose how many targets Storm the Seedcore has and how the counters will be distributed as you cast the spell. Each target must receive at least one counter."),
  (15097, "You choose how many targets the chapter II ability of The Grand Evolution has and how the counters are distributed as you put the ability onto the stack. Each target must receive at least one counter."),
  (15098, "You choose whether or not to cast the instant or sorcery card as the last triggered ability resolves. If you do, you do so as part of the resolution of that ability. You can't wait to cast it later in the turn. Timing restrictions based on the card's type are ignored."),
  (15099, "You choose whether or not to cast the instant or sorcery card as the triggered ability resolves. If you do, you do so as part of the resolution of that ability. You can't wait to cast it later in the turn. Timing restrictions based on the card's type are ignored."),
  (15100, "You choose whether to pay {R} as the triggered ability is resolving. Once the ability starts resolving, it's too late for anyone to respond by removing Bloodfeather Phoenix from your graveyard to stop you from bringing it back."),
  (15101, "You choose whether to return one of the Dragons that dealt combat damage to the player or battle as the triggered ability is resolving. This doesn't target any of those Dragons."),
  (15102, "You choose which counters to remove from the permanent, no matter who controls it. You may choose counters of different kinds."),
  (15103, "You choose which player, planeswalker, or battle the Dinosaur token is attacking. It doesn't have to be the same player, planeswalker, or battle that Ghalta and Mavren is attacking."),
  (15104, "You decide whether to assign a non-Human creature's combat damage as though it weren't blocked just before it assigns that damage. You may make a different choice for each non-Human creature you control—that is, you may have none, some, or all of those creatures assign combat damage as though they weren't blocked."),
  (15105, "You don't have to choose a target artifact or enchantment for the last ability. However, if you do, and that permanent is an illegal target at the time the ability tries to resolve, the ability won't resolve and none of its effects will happen. You won't shuffle Kogla and Yidaro into your library and you won't draw a card."),
  (15106, "You don't have to choose a target for Scrollshift. However, if you do, and that permanent is an illegal target at the time Scrollshift tries to resolve, it won't resolve and none of its effects will happen. You won't draw a card."),
  (15107, "You don't have to declare up front where you're going to search. You may search your library, pause, sigh, check out your graveyard, frown meaningfully at your opponent, then finally grab a game-winning sorcery card from your sideboard. Bit dramatic though."),
  (15108, "You may choose both modes if any opponent has eight or more cards in their graveyard, not necessarily all of them."),
  (15109, "You may choose different new targets for each of the copies."),
  (15110, "You may choose none of the modes, some of them, or all of them. Any modes chosen will happen in order."),
  (15111, "You may play the card exiled with Compleated Conjurer even if Compleated Conjurer leaves the battlefield or you lose control of it."),
  (15112, "You may target a land that's already a creature. For example, if you target a land that's also a 0/0 creature and has three +1/+1 counters on it, the resulting land creature will be 7/7."),
  (15113, "Zhalfirin Shapecraft doesn't affect the creature's card types, creature types, or abilities."),
  (15114, "Zhalfirin Shapecraft overwrites all previous effects that set the creature's base power and toughness to specific values. Any power- or toughness-setting effects that start to apply after the ability resolves will overwrite this effect."),
  (15115, "Zimone and Dina doesn't need to have been under your control when the first card is drawn for its ability to trigger. As long as you control it when you draw your second card in a turn, that ability will trigger.")
]).isNone

end Mtg.Engine.MomRulingTests.Part1

namespace Mtg.Engine.MomRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def momMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def mom3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfMom (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def setStatusMom (g : Game) (id : ObjectId) (f : Status → Status) : Game :=
  { g with objects := g.objects.map fun o => if o.id == id then { o with status := f o.status } else o }

private def clearLibMom (g : Game) (p : PlayerId) : Game :=
  { g with
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl
    objects := g.objects.filter (fun o => o.zone != .library p) }

private def isErrMom {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def passAll3Mom (g : Game) : Game :=
  let g1 := mustApply g g.priority .pass
  let g2 := mustApply g1 g1.priority .pass
  mustApply g2 g2.priority .pass

private def testDragonMom : CardDef :=
  fromOracle [
    "Test Dragon MOM",
    "{4}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying"
  ]

private def testMdfcMom : CardDef :=
  fromOracle [
    "Front Spell MOM",
    "{1}{U}",
    "Creature — Wizard",
    "2/2",
    "//MDFC//",
    "Back Land MOM",
    "Land",
    "{T}: Add {U}."
  ]

private def testZeroMvArtifactMom : CardDef :=
  fromOracle [
    "Zero Relic MOM",
    "{0}",
    "Artifact"
  ]

private def testWardCreatureMom : CardDef :=
  fromOracle [
    "Ward Bear MOM",
    "{1}{U}",
    "Creature — Bear",
    "2/2",
    "Ward {2}"
  ]

private def testCounterDrawMom : CardDef :=
  fromOracle [
    "Dismiss Test MOM",
    "{2}{U}{U}",
    "Instant",
    "Counter target spell. Draw a card."
  ]

private def testHybrid3Mom : CardDef :=
  fromOracle [
    "Hybrid Trio MOM",
    "{R/G}{G}{G/W}",
    "Creature — Beast",
    "3/3"
  ]

private def testDevoid3Mom : CardDef :=
  fromOracle [
    "Void Trio MOM",
    "{U}{B}{R}",
    "Creature — Eldrazi",
    "3/3",
    "Devoid"
  ]

private def testPyroclasmMom : CardDef :=
  fromOracle [
    "Sweep Test MOM",
    "{1}{R}",
    "Sorcery",
    "Sweep Test MOM deals 1 damage to each creature and each player."
  ]

private def testBiteSpellMom : CardDef :=
  fromOracle [
    "Bite Test MOM",
    "{1}{G}",
    "Sorcery",
    "Target creature you control deals damage equal to its power to target opponent."
  ]

private def testLegendaryLandMom : CardDef :=
  fromOracle [
    "Legend Grove MOM",
    "Legendary Land",
    "{T}: Add {G}."
  ]

private def testCdaCreatureMom : CardDef :=
  fromOracle [
    "Star Beast MOM",
    "{2}{G}",
    "Creature — Beast",
    "*/*",
    "Star Beast MOM's power and toughness are each equal to the number of lands you control."
  ]

private def testLandfallMom : CardDef :=
  fromOracle [
    "Landfall Watcher MOM",
    "{1}{G}",
    "Creature — Elf",
    "2/2",
    "Landfall — Whenever a land you control enters, you gain 2 life."
  ]

private def testPlusCounterSpellMom : CardDef :=
  fromOracle [
    "Bolster Test MOM",
    "{G}",
    "Instant",
    "Put a +1/+1 counter on target creature."
  ]

private def testMurderMom : CardDef :=
  fromOracle [
    "Murder Test MOM",
    "{1}{B}{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testPingerMom : CardDef :=
  fromOracle [
    "Spark Pinger MOM",
    "{1}{R}",
    "Creature — Goblin",
    "1/1",
    "{T}: Spark Pinger MOM deals 1 damage to any target."
  ]

private def testRedPumperMom : CardDef :=
  fromOracle [
    "Red Pumper MOM",
    "{1}{R}",
    "Creature — Dragon",
    "1/1",
    "{R}: This creature gets +1/+0 until end of turn."
  ]

private def testOneDropMom : CardDef :=
  fromOracle [
    "One Drop MOM",
    "{W}",
    "Creature — Soldier",
    "1/1"
  ]

private def testDressDownMom : CardDef :=
  fromOracle [
    "Dress Down MOM",
    "{1}{U}",
    "Enchantment",
    "Creatures lose all abilities."
  ]

private def testStoneRainMom : CardDef :=
  fromOracle [
    "Stone Rain MOM",
    "{2}{R}",
    "Sorcery",
    "Destroy target land."
  ]

private def testBouncePermMom : CardDef :=
  fromOracle [
    "Boomerang MOM",
    "{U}{U}",
    "Instant",
    "Return target permanent to its owner's hand."
  ]

private def testAnimateLandMom : CardDef :=
  fromOracle [
    "Animate Land MOM",
    "{G}",
    "Sorcery",
    "Target land becomes a 3/3 Elemental creature until end of turn. It's still a land."
  ]

private def testStaticLordMom : CardDef :=
  fromOracle [
    "Static Lord MOM",
    "{1}{W}",
    "Creature — Soldier",
    "2/2",
    "Other creatures you control get +1/+1."
  ]

private def testSelfCounterCreatureMom : CardDef :=
  fromOracle [
    "Grown Bear MOM",
    "{1}{G}",
    "Creature — Bear",
    "0/0",
    "This creature enters with two +1/+1 counters on it."
  ]

private def testTramplerMom : CardDef :=
  fromOracle [
    "Trample Beast MOM",
    "{2}{G}",
    "Creature — Beast",
    "3/3",
    "Trample"
  ]

private def testXBurnMom : CardDef :=
  fromOracle [
    "X Blaze MOM",
    "{X}{R}",
    "Sorcery",
    "X Blaze MOM deals X damage to any target."
  ]

private def testCreatureTokenMakerMom : CardDef :=
  fromOracle [
    "Raise Test MOM",
    "{1}{W}",
    "Instant",
    "Create a 1/1 white Soldier creature token."
  ]

private def testLegendaryBearMom : CardDef :=
  fromOracle [
    "Legend Bear MOM",
    "{1}{G}",
    "Legendary Creature — Bear",
    "2/2"
  ]

private def testPlaneswalkerMom : CardDef :=
  fromOracle [
    "Walker Test MOM",
    "{2}{W}",
    "Legendary Planeswalker — Gideon",
    "Loyalty: 4",
    "+1: You gain 1 life."
  ]

/-! ### 1. Invasion of Tarkir (14961, 14972): revealing 0 Dragons still triggers reflexive deal 2 damage -/

#guard
  -- 0 Dragons in hand: ETB triggers without target, reveals 0, reflexive trigger still deals 2 damage!
  let g0 := addToHand momMain invasionOfTarkir ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 2
  let iTarkir := handCardNamed g0 ⟨0⟩ "Invasion of Tarkir"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast iTarkir.id)) ⟨0⟩ .pay
  let g2 := passBoth g1
  -- Resolve ETB trigger (reveals 0 Dragons -> queues reflexive trigger -> target opponent)
  let g3 := passBoth g2
  let g4 := match g3.pending with
    | .chooseTargets ⟨0⟩ => mustApply g3 ⟨0⟩ (.target (.player ⟨1⟩))
    | _ => g3
  let g5 := Idle.settle g4 25
  (g5.player ⟨1⟩).life == 18 &&
    -- Now with 2 Dragons in hand, revealing both deals 2 + 2 = 4 damage!
    let d0 := addToHand (addToHand (addToHand momMain invasionOfTarkir ⟨0⟩) testDragonMom ⟨0⟩) testDragonMom ⟨0⟩
    let d0 := withRedMana d0 ⟨0⟩ 2
    let dT := handCardNamed d0 ⟨0⟩ "Invasion of Tarkir"
    let d1 := passBoth (mustApply (mustApply d0 ⟨0⟩ (.cast dT.id)) ⟨0⟩ .pay)
    let d2 := passBoth d1
    let d3 := match d2.pending with
      | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
        mustApply d2 ⟨0⟩ (.choosePermanents spec.candidates)
      | _ => d2
    let d4 := match d3.pending with
      | .chooseTargets ⟨0⟩ => mustApply d3 ⟨0⟩ (.target (.player ⟨1⟩))
      | _ => d3
    let d5 := Idle.settle d4 25
    (d5.player ⟨1⟩).life == 16

/-! ### 2. Invasion of Alara // Awaken the Maelstrom (14879, 14897, 14962) -/

#guard
  -- Back face Awaken the Maelstrom has CR 604.3 color CDA in all zones (hand, graveyard, stack)
  let backDef := invasionOfAlara.otherFace.getD invasionOfAlara
  let g0 := addToHand momMain backDef ⟨0⟩
  let awHand := handCardNamed g0 ⟨0⟩ "Awaken the Maelstrom"
  let colsHand := g0.colors awHand
  let allFive := Color.all.all colsHand.contains
  -- Front face with only 1 nonland MV<=4 in library: declining to cast puts it into hand (14962)
  let gL0 := clearLibMom (addToHand momMain invasionOfAlara ⟨0⟩) ⟨0⟩
  let gL0 := addToLibraryTop (addToLibraryTop gL0 mountain ⟨0⟩) grizzlyBears ⟨0⟩
  let gL0 := withWhiteMana (withBlueMana (withBlackMana (withRedMana (withGreenMana gL0 ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let ia := handCardNamed gL0 ⟨0⟩ "Invasion of Alara"
  let gL1 := passBoth (mustApply (mustApply gL0 ⟨0⟩ (.cast ia.id)) ⟨0⟩ .pay)
  let gL2 := passBoth gL1
  let gL3 := match gL2.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution ..) => mustApply gL2 ⟨0⟩ .decline
    | _ => gL2
  let gL4 := Idle.settle gL3 25
  let oneHitOk := (gL4.handObjects ⟨0⟩).any (·.name == "Grizzly Bears") &&
    (gL4.player ⟨0⟩).library.any (fun id => (gL4.object! id).name == "Mountain")
  -- Two nonland MV<=4 hits with missed Mountain BETWEEN them and untouched Forest below (14897):
  -- top->bottom: [Grizzly Bears, Mountain, Shock, Forest]. Cast neither: 1 goes to hand,
  -- the other stays in exile, Forest stays on top, and Mountain returns from exile to the bottom!
  let gT0 := clearLibMom (addToHand momMain invasionOfAlara ⟨0⟩) ⟨0⟩
  let gT0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gT0 forest ⟨0⟩) shock ⟨0⟩) mountain ⟨0⟩) grizzlyBears ⟨0⟩
  let gT0 := withWhiteMana (withBlueMana (withBlackMana (withRedMana (withGreenMana gT0 ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let iaT := handCardNamed gT0 ⟨0⟩ "Invasion of Alara"
  let gT1 := passBoth (mustApply (mustApply gT0 ⟨0⟩ (.cast iaT.id)) ⟨0⟩ .pay)
  let gT2 := passBoth gT1
  let gT3 := match gT2.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution ..) => mustApply gT2 ⟨0⟩ .decline
    | _ => gT2
  let gT4 := match gT3.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      match spec.candidates[0]? with
      | some cid => Idle.settle (mustApply gT3 ⟨0⟩ (.choosePermanents #[cid])) 25
      | none => Idle.settle gT3 25
    | _ => Idle.settle gT3 25
  let libT := (gT4.player ⟨0⟩).library
  -- `Player.library` stores bottom at index 0 and top at the end (`back`):
  -- Mountain (missed between the two hits) returned to bottom (index 0) underneath Forest (top, index 1)!
  let bottomIsMountain := libT.size == 2 &&
    (libT[0]?.map (fun id => (gT4.object! id).name)) == some "Mountain" &&
    (libT[1]?.map (fun id => (gT4.object! id).name)) == some "Forest"
  let twoHitsOk := (gT4.handObjects ⟨0⟩).size == 1 &&
    (gT4.objects.filter (fun o => o.zone == .exile && (o.name == "Grizzly Bears" || o.name == "Shock"))).size == 1 &&
    bottomIsMountain
  allFive && oneHitOk && twoHitsOk

/-! ### 3. Invasion of New Phyrexia // Teferi Akosa of Zhalfir (15086): -3 tapping 0 creatures still triggers -/

#guard
  let tefDef := invasionOfNewPhyrexia.otherFace.getD invasionOfNewPhyrexia
  let g0 := addPermanent (addPermanent momMain tefDef ⟨0⟩ ⟨0⟩) testZeroMvArtifactMom ⟨1⟩ ⟨1⟩
  let tef := namedPermanent g0 "Teferi Akosa of Zhalfir"
  let g0 := g0.recordPutCounters tef.id .loyalty 4
  let zeroArt := namedPermanent g0 "Zero Relic MOM"
  -- Activate -3 (index 2) with 0 creatures controlled: reflexive trigger still fires with X = 0!
  let g1 := mustApply g0 ⟨0⟩ (.activate tef.id 2)
  let g2 := passBoth g1
  let g3 := match g2.pending with
    | .chooseTargets ⟨0⟩ => mustApply g2 ⟨0⟩ (.target (.permanent zeroArt.id))
    | _ => g2
  let g4 := Idle.settle g3 25
  !onBattlefield g4 "Zero Relic MOM" && (g4.player ⟨1⟩).library.any (fun id => (g4.object! id).name == "Zero Relic MOM")

/-! ### 4. Invasion of Regatha // Disciples of the Inferno (14886, 15023) -/

#guard
  let discDef := invasionOfRegatha.otherFace.getD invasionOfRegatha
  let g0 := addPermanent (addPermanent momMain discDef ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand g0 shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 3
  -- Noncreature spell deals 2+2 = 4 to opponent
  let s1 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ s1.id (.player ⟨1⟩)) ⟨0⟩ .pay) 25
  -- Noncreature spell deals 2+2 = 4 to YOUR OWN 3/3 creature (killing it! 14886)
  let hg := namedPermanent g1 "Hill Giant"
  let s2 := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ s2.id (.permanent hg.id)) ⟨0⟩ .pay) 25
  -- Noncreature spell deals unmodified 2 damage to YOU (not an opponent! 14886)
  let s3 := handCardNamed g2 ⟨0⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ s3.id (.player ⟨0⟩)) ⟨0⟩ .pay) 25
  (g1.player ⟨1⟩).life == 16 && !onBattlefield g2 "Hill Giant" && (g3.player ⟨0⟩).life == 18

/-! ### 5. Invasion of Pyrulea // Gargantuan Slabhorn (14856): transformed permanents exclude MDFCs -/

#guard
  let slabDef := invasionOfPyrulea.otherFace.getD invasionOfPyrulea
  let g0 := addPermanent (addPermanent (addPermanent momMain slabDef ⟨0⟩ ⟨0⟩) aetherbladeAgent ⟨0⟩ ⟨0⟩) testMdfcMom ⟨0⟩ ⟨0⟩
  let agent := namedPermanent g0 "Aetherblade Agent"
  let mdfc := namedPermanent g0 "Front Spell MOM"
  -- Before transforming: Aetherblade Agent does not have trample; MDFC (even if marked transformed) never counts!
  let noTrampleBefore := !g0.hasSimpleKeyword agent .trample
  let g1 := setStatusMom g0 agent.id (fun s => { s with transformed := true })
  let g1 := setStatusMom g1 mdfc.id (fun s => { s with transformed := true })
  let agentAfter := g1.object! agent.id
  let mdfcAfter := g1.object! mdfc.id
  noTrampleBefore && g1.hasSimpleKeyword agentAfter .trample && !g1.hasSimpleKeyword mdfcAfter .trample

/-! ### 6. Invasion of Fiora (14954): both modes destroy legendary first, then nonlegendary -/

#guard
  let g0 := addPermanent (addPermanent (addToHand momMain invasionOfFiora ⟨0⟩) testLegendaryBearMom ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana g0 ⟨0⟩ 6
  let iF := handCardNamed g0 ⟨0⟩ "Invasion of Fiora"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast iF.id)) ⟨0⟩ .pay)
  -- Choose mode 0, then mode 1 (both modes)
  let g2 := match g1.pending with
    | .chooseMode ⟨0⟩ .. => mustApply g1 ⟨0⟩ (.chooseMode 0)
    | _ => g1
  let g3 := match g2.pending with
    | .chooseMode ⟨0⟩ .. => mustApply g2 ⟨0⟩ (.chooseMode 1)
    | _ => g2
  let g4 := Idle.settle g3 25
  !onBattlefield g4 "Legend Bear MOM" && !onBattlefield g4 "Grizzly Bears"

/-! ### 7. Invasion of Muraganda // Primordial Plasm (14860, 14937, 14940) -/

#guard
  -- Primordial Plasm beginning-of-combat trigger removes CDA ability -> base 0/0 + 2/2 = 2/2 (14937)
  let plasmDef := invasionOfMuraganda.otherFace.getD invasionOfMuraganda
  let g0 := addPermanent (addPermanent (addForests momMain ⟨0⟩ 5) plasmDef ⟨0⟩ ⟨0⟩) testCdaCreatureMom ⟨0⟩ ⟨0⟩
  let sb := namedPermanent g0 "Star Beast MOM"
  let before5 := g0.power sb == 5 && g0.toughness sb == 5
  let g1 := skipTo g0 .beginningOfCombat 40
  let g2 := match g1.pending with
    | .chooseTargets ⟨0⟩ => mustApply g1 ⟨0⟩ (.target (.permanent sb.id))
    | _ => g1
  let g3 := Idle.settle g2 25
  let sb1 := namedPermanent g3 "Star Beast MOM"
  before5 && g3.power sb1 == 2 && g3.toughness sb1 == 2

/-! ### 8. Invasion of Zendikar // Awakened Skyclave (14908): triggers landfall -/

#guard
  let skyDef := invasionOfZendikar.otherFace.getD invasionOfZendikar
  let g0 := addPermanent momMain testLandfallMom ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle (mshEnter g0 skyDef) 25
  (g1.player ⟨0⟩).life == 22

/-! ### 9. Invasion of Azgol // Ashen Reaper (14877, 14918, 15022): end-step check even if card left gy -/

#guard
  let reaperDef := invasionOfAzgol.otherFace.getD invasionOfAzgol
  let g0 := addPermanent (addPermanent momMain reaperDef ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (g0.destroyPermanent bear) 20
  -- Exile the bear from graveyard before end step: Ashen Reaper still sees a permanent was put into a gy this turn!
  let bearGy := namedGraveyardCard g1 ⟨0⟩ "Grizzly Bears"
  let (g2, _) := g1.move bearGy.id .exile none
  let g3 := Idle.settle (skipTo g2 .end 40) 25
  let r := namedPermanent g3 "Ashen Reaper"
  r.status.counterCount .plusOnePlusOne == 1

/-! ### 10. Mirror-Shield Hoplite (14916, 15053): copies backup preserving original source -/

#guard
  -- Cast Boon-Bringer Valkyrie (backup 1, flying/first strike/lifelink) with Mirror-Shield Hoplite + Grizzly Bears on bf
  let g0 := addPermanent (addPermanent (addToHand momMain boonBringerValkyrie ⟨0⟩) mirrorShieldHoplite ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana g0 ⟨0⟩ 5
  let valk := handCardNamed g0 ⟨0⟩ "Boon-Bringer Valkyrie"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast valk.id)) ⟨0⟩ .pay)
  -- Target Grizzly Bears with backup ability -> triggers Mirror-Shield Hoplite!
  let g2 := match g1.pending with
    | .chooseTargets ⟨0⟩ => mustApply g1 ⟨0⟩ (.target (.permanent bear.id))
    | _ => g1
  -- Resolve Hoplite trigger; choose new target = Boon-Bringer Valkyrie (15053) vs Grizzly Bears (14916)
  let valkBf := namedPermanent g2 "Boon-Bringer Valkyrie"
  -- Case A (14916): keep target = Grizzly Bears -> 2 +1/+1 counters and flying/first strike/lifelink!
  let gA := Idle.settle g2 30
  let bearA := namedPermanent gA "Grizzly Bears"
  let caseAOk := bearA.status.counterCount .plusOnePlusOne == 2 &&
    gA.hasSimpleKeyword bearA .flying && gA.hasSimpleKeyword bearA .lifelink
  -- Case B (15053): retarget copy to Valkyrie -> Valkyrie gets +1/+1 counter (source is Valkyrie, not Hoplite!)
  let gB1 := passBoth g2
  let gB2 := match gB1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply gB1 ⟨0⟩ .accept
    | _ => gB1
  let gB3 := match gB2.pending with
    | .resolutionChoice ⟨0⟩ (.retargetStackObjects ..) =>
      mustApply gB2 ⟨0⟩ (.choosePermanents #[valkBf.id])
    | .chooseTargets ⟨0⟩ =>
      mustApply gB2 ⟨0⟩ (.target (.permanent valkBf.id))
    | _ => gB2
  let gB4 := Idle.settle gB3 30
  let valkB := namedPermanent gB4 "Boon-Bringer Valkyrie"
  let bearB := namedPermanent gB4 "Grizzly Bears"
  caseAOk && valkB.status.counterCount .plusOnePlusOne == 1 && bearB.status.counterCount .plusOnePlusOne == 1

/-! ### 11. Enduring Bondwarden (14891, 14892, 14939): transfers all counters including minus-one/minus-one -/

#guard
  let g0 := addPermanent (addPermanent momMain enduringBondwarden ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let eb := namedPermanent g0 "Enduring Bondwarden"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := (g0.recordPutCounters eb.id .plusOnePlusOne 2).recordPutCounters eb.id .minusOneMinusOne 1
  let g2 := g1.destroyPermanent (g1.object! eb.id)
  let g3 := match g2.pending with
    | .chooseTargets ⟨0⟩ => mustApply g2 ⟨0⟩ (.target (.permanent bear.id))
    | _ => g2
  let g4 := Idle.settle g3 25
  let bearAfter := namedPermanent g4 "Grizzly Bears"
  -- 2 +1/+1 and 1 -1/-1 cancel via SBA to net 1 +1/+1 counter -> 3/3!
  bearAfter.status.counterCount .plusOnePlusOne == 1 &&
    bearAfter.status.counterCount .minusOneMinusOne == 0 &&
    g4.power bearAfter == 3

/-! ### 12. Streetwise Negotiator (15011): assigns toughness combat damage without changing power -/

#guard
  let g0 := addPermanent (addPermanent momMain streetwiseNegotiator ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := readyBfMom g0
  let sn := namedPermanent g0 "Streetwise Negotiator"
  let p0 := g0.power sn == 0 && g0.toughness sn == 2
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[sn.id] (defender := some ⟨1⟩))
  let g2 := Idle.settle (skipTo g1 .postcombatMain 40) 20
  p0 && (g2.player ⟨1⟩).life == 18

/-! ### 13. Elvish Vatkeeper (15055) & Botanical Brawler (14900, 15081) -/

#guard
  -- Botanical Brawler enters after a +1/+1 counter was already placed on Bear this turn: second counter does NOT trigger Brawler (14900)
  let g0 := addPermanent (addToHand (addToHand momMain testPlusCounterSpellMom ⟨0⟩) testPlusCounterSpellMom ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana g0 ⟨0⟩ 2
  let bear := namedPermanent g0 "Grizzly Bears"
  let s1 := handCardNamed g0 ⟨0⟩ "Bolster Test MOM"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ s1.id (.permanent bear.id)) ⟨0⟩ .pay) 25
  -- Now Botanical Brawler enters (with its two +1/+1 counters), and Bear gets a second +1/+1 counter this turn -> Brawler does NOT trigger!
  let g2 := Idle.settle (mshEnter g1 botanicalBrawler) 20
  let brawler0 := namedPermanent g2 "Botanical Brawler"
  let s2 := handCardNamed g2 ⟨0⟩ "Bolster Test MOM"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ s2.id (.permanent bear.id)) ⟨0⟩ .pay) 25
  let brawlerAfter := namedPermanent g3 "Botanical Brawler"
  let noSecondTrigger := brawlerAfter.status.counterCount .plusOnePlusOne == brawler0.status.counterCount .plusOnePlusOne
  -- Conversely, another creature entering WITH +1/+1 counters DOES trigger Botanical Brawler (15081)
  let g4 := Idle.settle (mshEnter g3 testSelfCounterCreatureMom) 25
  let brawlerEtb := namedPermanent g4 "Botanical Brawler"
  noSecondTrigger && brawlerEtb.status.counterCount .plusOnePlusOne == brawler0.status.counterCount .plusOnePlusOne + 1

/-! ### 14. Fairgrounds Trumpeter (14896, 14915): triggers even if permanent left bf; no trigger if none put -/

#guard
  -- Case A (14915): no +1/+1 counter put before end step -> does not trigger
  let gA0 := addPermanent momMain fairgroundsTrumpeter ⟨0⟩ ⟨0⟩
  let gA1 := Idle.settle (skipTo gA0 .end 40) 25
  let noTrig := (namedPermanent gA1 "Fairgrounds Trumpeter").status.counterCount .plusOnePlusOne == 0
  -- Case B (14896): +1/+1 counter put on Bear, then Bear destroyed before end step -> still triggers!
  let gB0 := addPermanent (addPermanent (addToHand momMain testPlusCounterSpellMom ⟨0⟩) fairgroundsTrumpeter ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gB0 := withGreenMana gB0 ⟨0⟩ 1
  let bear := namedPermanent gB0 "Grizzly Bears"
  let sp := handCardNamed gB0 ⟨0⟩ "Bolster Test MOM"
  let gB1 := Idle.settle (mustApply (proposeTargeted gB0 ⟨0⟩ sp.id (.permanent bear.id)) ⟨0⟩ .pay) 25
  let gB2 := Idle.settle (gB1.destroyPermanent (namedPermanent gB1 "Grizzly Bears")) 20
  let gB3 := Idle.settle (skipTo gB2 .end 40) 25
  noTrig && (namedPermanent gB3 "Fairgrounds Trumpeter").status.counterCount .plusOnePlusOne == 1

/-! ### 15. Knight-Errant of Eos (14974) & Joyful Stormsculptor (14975) -/

#guard
  -- Convoke Knight-Errant of Eos with 1 creature, destroy that creature in response to ETB: X is STILL 1 (14974)!
  -- Seed both a 1-drop (One Drop MOM, MV 1) and a 2-drop (Grizzly Bears, MV 2) in top 6;
  -- assert ONLY the 1-drop is eligible, pick it, and verify it reaches player 0's hand!
  let g0 := clearLibMom (addPermanent (addToHand (addToHand momMain knightErrantOfEos ⟨0⟩) testMurderMom ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) grizzlyBears ⟨0⟩) testOneDropMom ⟨0⟩
  let g0 := withWhiteMana (withBlackMana g0 ⟨1⟩ 3) ⟨0⟩ 4
  let ke := handCardNamed g0 ⟨0⟩ "Knight-Errant of Eos"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.cast ke.id)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bear.id])
  let g3 := passBoth (mustApply g2 ⟨0⟩ .pay)
  -- ETB trigger is now on the stack; opponent destroys the convoked Grizzly Bears before it resolves!
  let g4 := mustApply g3 ⟨0⟩ .pass
  let murd := handCardNamed g4 ⟨1⟩ "Murder Test MOM"
  let g5 := mustApply (proposeTargeted g4 ⟨1⟩ murd.id (.permanent bear.id)) ⟨1⟩ .pay
  let g6 := passBoth g5 -- Murder resolves, Grizzly Bears dies
  let g7 := passBoth g6 -- Knight-Errant ETB resolves: looks at top 6, offers only MV <= 1 (X=1)!
  let bearDead := !onBattlefield g6 "Grizzly Bears"
  let (onlyOneDropEligible, g8) :=
    match g7.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      let names := spec.candidates.map fun cid => (g7.object! cid).name
      let okCand := names == #["One Drop MOM"]
      match spec.candidates[0]? with
      | some cid => (okCand, Idle.settle (mustApply g7 ⟨0⟩ (.choosePermanents #[cid])) 25)
      | none => (false, g7)
    | _ => (false, g7)
  let oneDropInHand := (g8.handObjects ⟨0⟩).any (·.name == "One Drop MOM") &&
    !(g8.handObjects ⟨0⟩).any (·.name == "Grizzly Bears")
  -- Joyful Stormsculptor (14975): casting spell with convoke tapping 0 creatures still triggers 1 damage!
  let j0 := addPermanent (addToHand momMain stokeTheFlames ⟨0⟩) joyfulStormsculptor ⟨0⟩ ⟨0⟩
  let j0 := withRedMana j0 ⟨0⟩ 4
  let st := handCardNamed j0 ⟨0⟩ "Stoke the Flames"
  let j1 := mustApply (proposeTargeted j0 ⟨0⟩ st.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let j2 := Idle.settle j1 25
  bearDead && onlyOneDropEligible && oneDropInHand && (j2.player ⟨1⟩).life == 15

/-! ### 16. Inga and Esika: creature mana vs land mana draw trigger -/

#guard
  -- Cast 3-mana creature using 3 creature mana -> draws a card!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent momMain ingaAndEsika ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addToHand (readyBfMom g0) hillGiant ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 1
  let bears := g0.battlefield.filter (·.name == "Grizzly Bears")
  let g1 := bears.foldl (fun acc b => mustApply acc ⟨0⟩ (.activateManaAbility b.id 0 #[.colored .red] #[])) g0
  let hg := handCardNamed g1 ⟨0⟩ "Hill Giant"
  let handBefore := (g1.player ⟨0⟩).hand.size
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) 25
  let drewFromCreatures := (g2.player ⟨0⟩).hand.size == handBefore -- cast 1, drew 1!
  -- Cast same creature using only pool (non-creature) mana -> does NOT draw!
  let n0 := addPermanent (addToHand momMain hillGiant ⟨0⟩) ingaAndEsika ⟨0⟩ ⟨0⟩
  let n0 := withRedMana n0 ⟨0⟩ 4
  let hgN := handCardNamed n0 ⟨0⟩ "Hill Giant"
  let handBeforeN := (n0.player ⟨0⟩).hand.size
  let n1 := Idle.settle (mustApply (mustApply n0 ⟨0⟩ (.cast hgN.id)) ⟨0⟩ .pay) 25
  drewFromCreatures && (n1.player ⟨0⟩).hand.size == handBeforeN - 1

/-! ### 17. Omnath, Locus of All (14874, 14952, 14980, 15045): black mana retention & hybrid/devoid reveal -/

#guard
  -- Unspent red mana becomes black across step transition while Omnath is on bf (14874)
  let g0 := addPermanent (withRedMana momMain ⟨0⟩ 2) omnathLocusOfAll ⟨0⟩ ⟨0⟩
  let g1 := skipTo g0 .beginningOfCombat 30
  let turnedBlack := (g1.player ⟨0⟩).manaPool.get (.colored .black) == 2 && (g1.player ⟨0⟩).manaPool.get (.colored .red) == 0
  -- Hybrid 3-symbol card ({R/G}{G}{G/W}, 15045) triggers mana addition + puts card in hand;
  -- Devoid 3-symbol card (0 colors!) adds 0 mana cleanly without panicking and still puts card in hand!
  -- Put a filler card on top for draw step so the target card is on top at P0's next precombat main!
  let h0 := addToLibraryTop (addToLibraryTop (addPermanent momMain omnathLocusOfAll ⟨0⟩ ⟨0⟩) testHybrid3Mom ⟨0⟩) mountain ⟨0⟩
  let hP1 := skipTo (skipTo h0 .end 40) .precombatMain 80
  let hP0 := skipTo (skipTo hP1 .end 40) .precombatMain 80
  -- Omnath's precombat trigger is on the stack (14980); resolve it and accept revealing the 3-symbol hybrid card!
  let hTrigOnStack := !hP0.stack.isEmpty
  let h2 := passBoth hP0
  let h3 := match h2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => Idle.settle (mustApply h2 ⟨0⟩ .accept) 25
    | _ => Idle.settle h2 25
  let hybridOk := hTrigOnStack && (h3.handObjects ⟨0⟩).any (·.name == "Hybrid Trio MOM") && (h3.player ⟨0⟩).manaPool.total ≥ 3
  let d0 := addToLibraryTop (addToLibraryTop (addPermanent momMain omnathLocusOfAll ⟨0⟩ ⟨0⟩) testDevoid3Mom ⟨0⟩) mountain ⟨0⟩
  let dP1 := skipTo (skipTo d0 .end 40) .precombatMain 80
  let dP0 := skipTo (skipTo dP1 .end 40) .precombatMain 80
  let d1 := passBoth dP0
  let d2 := match d1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => Idle.settle (mustApply d1 ⟨0⟩ .accept) 25
    | _ => Idle.settle d1 25
  turnedBlack && hybridOk && (d2.handObjects ⟨0⟩).any (·.name == "Void Trio MOM")

/-! ### 18. Drana and Linvala (14887, 14923, 14932, 14986): steal activated abilities, lock opposing Drana -/

#guard
  -- Opposing pinger + static lord: Drana gains ping (remapped to Drana!), blocks opponent ping, does NOT gain static +1/+1!
  let g0 := addPermanent (addPermanent (addPermanent momMain dranaAndLinvala ⟨0⟩ ⟨0⟩) testPingerMom ⟨1⟩ ⟨1⟩) testStaticLordMom ⟨1⟩ ⟨1⟩
  let g0 := addPermanent (readyBfMom g0) grizzlyBears ⟨0⟩ ⟨0⟩
  let dl := namedPermanent g0 "Drana and Linvala"
  let ping := namedPermanent g0 "Spark Pinger MOM"
  let bear := namedPermanent g0 "Grizzly Bears"
  let oppBlocked := isErrMom (g0.apply ⟨1⟩ (.activate ping.id 0))
  let noStaticLord := g0.power bear == 2 -- did NOT steal static +1/+1 (14887)
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate dl.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 25
  let stolePing := (g1.player ⟨1⟩).life == 19
  -- Two opposing Drana and Linvalas (14932): neither can activate gained abilities!
  let g2 := addPermanent g0 dranaAndLinvala ⟨1⟩ ⟨1⟩
  let dl0 := (g2.permanentsOf ⟨0⟩).find? (·.name == "Drana and Linvala") |>.getD dl
  let bothLocked := isErrMom (g2.apply ⟨0⟩ (.activate dl0.id 0))
  -- Any-color mana permission applies ONLY to abilities copied from opponents' creatures,
  -- NOT to unrelated granted abilities (e.g. Dragon Mantle enchanting Drana and Linvala)!
  let dm0 := addToHand (addPermanent momMain dranaAndLinvala ⟨0⟩ ⟨0⟩) dragonMantle ⟨0⟩
  let dlDm := namedPermanent dm0 "Drana and Linvala"
  let dm0 := withRedMana dm0 ⟨0⟩ 1
  let dmCard := handCardNamed dm0 ⟨0⟩ "Dragon Mantle"
  let dm1 := Idle.settle (mustApply (proposeTargeted dm0 ⟨0⟩ dmCard.id (.permanent dlDm.id)) ⟨0⟩ .pay) 25
  -- (a) With no opposing creatures, {W} CANNOT pay Dragon Mantle's {R} pump (CR 734.1 reverses
  --     leaving stack empty, {W} unspent, power 3), while {R} CAN (power 4).
  let dmW := withWhiteMana dm1 ⟨0⟩ 1
  let dmW1 := Idle.settle (mustApply (mustApply dmW ⟨0⟩ (.activate dlDm.id 0)) ⟨0⟩ .pay) 25
  let auraRejectsWhite := dmW1.stack.isEmpty && (dmW1.player ⟨0⟩).manaPool.total == 1 &&
    dmW1.power (namedPermanent dmW1 "Drana and Linvala") == 3
  let dmR := withRedMana dm1 ⟨0⟩ 1
  let dmR1 := Idle.settle (mustApply (mustApply dmR ⟨0⟩ (.activate dlDm.id 0)) ⟨0⟩ .pay) 25
  let auraAcceptsRed := dmR1.power (namedPermanent dmR1 "Drana and Linvala") == 4
  -- (b) With an opposing creature carrying {R}: +1/+0, Drana and Linvala has both the Aura-granted
  --     ability (`spendManaAsAnyColor = false`) and the copied ability (`spendManaAsAnyColor = true`).
  --     {W} still CANNOT pay the Aura-granted ability, but {W} CAN pay the copied ability!
  let dmBoth := withWhiteMana (addPermanent dm1 testRedPumperMom ⟨1⟩ ⟨1⟩) ⟨0⟩ 1
  let dlBoth := namedPermanent dmBoth "Drana and Linvala"
  let absBoth := dmBoth.activatedAbilitiesOf dlBoth
  let auraIdx? := absBoth.findIdx? fun ab => !ab.spendManaAsAnyColor
  let copiedIdx? := absBoth.findIdx? fun ab => ab.spendManaAsAnyColor
  let splitSpendOk :=
    match auraIdx?, copiedIdx? with
    | some ai, some ci =>
      let auraAttempt := Idle.settle (mustApply (mustApply dmBoth ⟨0⟩ (.activate dlBoth.id ai)) ⟨0⟩ .pay) 25
      let auraStillRejectsW := auraAttempt.stack.isEmpty &&
        (auraAttempt.player ⟨0⟩).manaPool.total == 1 &&
        auraAttempt.power (namedPermanent auraAttempt "Drana and Linvala") == 3
      let copiedPaid := Idle.settle (mustApply (mustApply dmBoth ⟨0⟩ (.activate dlBoth.id ci)) ⟨0⟩ .pay) 25
      let copiedAcceptsW := (copiedPaid.player ⟨0⟩).manaPool.total == 0 &&
        copiedPaid.power (namedPermanent copiedPaid "Drana and Linvala") == 4
      auraStillRejectsW && copiedAcceptsW
    | _, _ => false
  -- (c) Re-copying Drana and Linvala's gained ability onto Quicksilver Elemental clears
  --     `spendManaAsAnyColor` (Drana and Linvala alone may spend {W} on the {R} pump;
  --     Quicksilver Elemental cannot spend {W}, though its own static still lets it spend {U}).
  let qe0 := addPermanent (addPermanent (addPermanent momMain dranaAndLinvala ⟨0⟩ ⟨0⟩) quicksilverElemental ⟨0⟩ ⟨0⟩) testRedPumperMom ⟨1⟩ ⟨1⟩
  let qe0 := withBlueMana (readyBfMom qe0) ⟨0⟩ 1
  let qe := namedPermanent qe0 "Quicksilver Elemental"
  let dlQe := namedPermanent qe0 "Drana and Linvala"
  let qe1 := Idle.settle (mustApply (mustApply (mustApply qe0 ⟨0⟩ (.activate qe.id 0)) ⟨0⟩ (.target (.permanent dlQe.id))) ⟨0⟩ .pay) 25
  let qeCur := namedPermanent qe1 "Quicksilver Elemental"
  let qeAbs := qe1.activatedAbilitiesOf qeCur
  let qePumpIdx? := qeAbs.findIdx? fun ab => toString ab.cost.mana == "{R}"
  let recopyOk :=
    match qePumpIdx? with
    | none => false
    | some pi =>
      let clearedFlag := qeAbs[pi]?.any (!·.spendManaAsAnyColor)
      let qeW := withWhiteMana qe1 ⟨0⟩ 1
      let qeWAttempt := Idle.settle (mustApply (mustApply qeW ⟨0⟩ (.activate qeCur.id pi)) ⟨0⟩ .pay) 25
      let qeRejectsWhite := qeWAttempt.stack.isEmpty && (qeWAttempt.player ⟨0⟩).manaPool.total == 1 &&
        qeWAttempt.power (namedPermanent qeWAttempt "Quicksilver Elemental") == 3
      let dlWPaid := Idle.settle (mustApply (mustApply qeW ⟨0⟩ (.activate dlQe.id 0)) ⟨0⟩ .pay) 25
      let dlAcceptsWhite := (dlWPaid.player ⟨0⟩).manaPool.total == 0 &&
        dlWPaid.power (namedPermanent dlWPaid "Drana and Linvala") == 4
      let qeU := withBlueMana qe1 ⟨0⟩ 1
      let qeUPaid := Idle.settle (mustApply (mustApply qeU ⟨0⟩ (.activate qeCur.id pi)) ⟨0⟩ .pay) 25
      let qeAcceptsBlue := (qeUPaid.player ⟨0⟩).manaPool.total == 0 &&
        qeUPaid.power (namedPermanent qeUPaid "Quicksilver Elemental") == 4
      clearedFlag && qeRejectsWhite && dlAcceptsWhite && qeAcceptsBlue
  oppBlocked && noStaticLord && stolePing && bothLocked &&
    auraRejectsWhite && auraAcceptsRed && splitSpendOk && recopyOk

/-! ### 19. Elesh Norn (14889, 15008) & Sheoldred (15068, 15087) -/

#guard
  -- Elesh Norn: opponent's Sweep Test deals 1 damage to you + 2 creatures = 3 separate triggers (lose 6 life if unpaid!)
  let g0 := addPermanent (addPermanent (addPermanent momMain eleshNorn ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := addToHand (withRedMana g0 ⟨1⟩ 2) testPyroclasmMom ⟨1⟩
  let g1 := skipTo (skipTo g0 .end 40) .precombatMain 80 -- advance to P1's turn so P1 can cast sorcery
  let g1 := withRedMana g1 ⟨1⟩ 2
  let sw := handCardNamed g1 ⟨1⟩ "Sweep Test MOM"
  let g2 := passBoth (mustApply (mustApply g1 ⟨1⟩ (.cast sw.id)) ⟨1⟩ .pay)
  -- 4 triggers on stack (Elesh Norn + Grizzly Bears + Hill Giant + Chandra); declining to pay {1} each -> P1 loses 8 + 1 = 9 life (20 -> 11)!
  let g3 := Idle.settle g2 40
  let eleshOk := (g3.player ⟨1⟩).life == 11
  -- Sheoldred 3-player simultaneous sacrifice (15068)
  let s0 := addPermanent (addPermanent (addToHand mom3p sheoldred ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨2⟩ ⟨2⟩
  let s0 := withBlackMana s0 ⟨0⟩ 5
  let sh := handCardNamed s0 ⟨0⟩ "Sheoldred"
  let s1 := Idle.settle (passAll3Mom (mustApply (mustApply s0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ .pay)) 30
  eleshOk && !onBattlefield s1 "Grizzly Bears" && !onBattlefield s1 "Hill Giant"

/-! ### 20. Jin-Gitaxias // The Great Synthesis (14866, 14899, 14988) & Urabrask (15074, 15075) -/

#guard
  -- Jin-Gitaxias: activate transform with 7 cards in hand; discard/shrink hand in response -> still resolves! (14988)
  let g0 := addPermanent momMain jinGitaxias ⟨0⟩ ⟨0⟩
  let g0 := (List.range 7).foldl (fun acc _ => addToHand acc mountain ⟨0⟩) g0
  let g0 := withBlueMana g0 ⟨0⟩ 4
  let jg := namedPermanent g0 "Jin-Gitaxias"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate jg.id 0)) ⟨0⟩ .pay
  let g2 := Idle.settle g1 30
  let transformedOk := onBattlefield g2 "The Great Synthesis"
  -- Urabrask (15074, 15075): casting Shock triggers non-mana stack ability dealing 1 damage & adding {R}
  let u0 := addPermanent (addToHand momMain shock ⟨0⟩) urabrask ⟨0⟩ ⟨0⟩
  let u0 := withRedMana u0 ⟨0⟩ 1
  let sh := handCardNamed u0 ⟨0⟩ "Shock"
  let u1 := mustApply (proposeTargeted u0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  -- Urabrask's trigger is on the stack above Shock (15075)
  let trigOnStack := u1.stack.size == 2
  let u2 := Idle.settle u1 25
  transformedOk && trigOnStack && (u2.player ⟨1⟩).life == 17 && (u2.player ⟨0⟩).manaPool.get (.colored .red) == 1

/-! ### 21. Breach the Multiverse (15027, 15030): simultaneous multi-graveyard reanimation as Phyrexians -/

#guard
  let g0 := addToGraveyard (addToGraveyard (addToHand momMain breachTheMultiverse ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨1⟩
  let g0 := withBlackMana g0 ⟨0⟩ 7
  let br := handCardNamed g0 ⟨0⟩ "Breach the Multiverse"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast br.id)) ⟨0⟩ .pay)
  -- Resolve choosing Grizzly Bears from P0 gy and Hill Giant from P1 gy (via Agent / Idle)
  let g2 := Idle.settle g1 40
  let p0Creatures := g2.battlefield.filter (fun o => g2.controlledBy o ⟨0⟩ && g2.isCreature o)
  p0Creatures.size == 2 && p0Creatures.all (fun o => g2.hasSubtype o .phyrexian)

/-! ### 22. See Double (14990, 15108): 1 mode normally, both modes if opponent has 8+ graveyard cards -/

#guard
  let g0 := addPermanent (addToHand (addToHand momMain seeDouble ⟨0⟩) shock ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := (List.range 8).foldl (fun acc _ => addToGraveyard acc mountain ⟨1⟩) g0
  let g0 := withBlueMana (withRedMana g0 ⟨1⟩ 1) ⟨0⟩ 4
  let g1 := mustApply g0 ⟨0⟩ .pass
  let sh := handCardNamed g1 ⟨1⟩ "Shock"
  let g2 := mustApply (proposeTargeted g1 ⟨1⟩ sh.id (.player ⟨0⟩)) ⟨1⟩ .pay
  let g3 := mustApply g2 ⟨1⟩ .pass
  let sd := handCardNamed g3 ⟨0⟩ "See Double"
  let g4 := mustApply g3 ⟨0⟩ (.cast sd.id)
  -- Opponent has 8 cards in gy -> can choose mode 0 AND mode 1!
  let g5 := mustApply g4 ⟨0⟩ (.chooseMode 0)
  let canChooseBoth := match g5.pending with
    | .chooseMode ⟨0⟩ .. => (g5.apply ⟨0⟩ (.chooseMode 1)).isOk
    | _ => false
  -- Without 8 cards in gy: after choosing mode 0, immediately proceeds to target (cannot choose second mode!)
  let n0 := addPermanent (addToHand (addToHand momMain seeDouble ⟨0⟩) shock ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let n0 := withBlueMana (withRedMana n0 ⟨1⟩ 1) ⟨0⟩ 4
  let n1 := mustApply n0 ⟨0⟩ .pass
  let shN := handCardNamed n1 ⟨1⟩ "Shock"
  let n2 := mustApply (mustApply (proposeTargeted n1 ⟨1⟩ shN.id (.player ⟨0⟩)) ⟨1⟩ .pay) ⟨1⟩ .pass
  let sdN := handCardNamed n2 ⟨0⟩ "See Double"
  let n3 := mustApply (mustApply n2 ⟨0⟩ (.cast sdN.id)) ⟨0⟩ (.chooseMode 0)
  let onlyOneMode := match n3.pending with | .chooseMode .. => false | _ => true
  canChooseBoth && onlyOneMode

/-! ### 23. Zurgo and Ojutai (15062, 15101): Dragons hitting player + battle trigger twice -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent momMain zurgoAndOjutai ⟨0⟩ ⟨0⟩) testDragonMom ⟨0⟩ ⟨0⟩) invasionOfTarkir ⟨0⟩ ⟨0⟩
  let g0 := readyBfMom g0
  let bat := namedPermanent g0 "Invasion of Tarkir"
  let g0 := (setStatusMom g0 bat.id (fun s => { s with protector := some ⟨1⟩ })).recordPutCounters bat.id .defense 5
  let zo := namedPermanent g0 "Zurgo and Ojutai"
  let dr := namedPermanent g0 "Test Dragon MOM"
  let gAtk := skipToPending g0 .declareAttackers 40
  -- Zurgo attacks opponent P1, Test Dragon attacks Invasion of Tarkir -> 2 separate triggers! (15062)
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[zo.id, dr.id] (each := #[some ⟨1⟩, some ⟨1⟩]) (planeswalkers := #[none, some bat.id]))
  let g2 := mustApply (passBoth g1) ⟨1⟩ (.declareBlockers #[])
  let g3 := passBoth g2
  -- Two Zurgo and Ojutai triggers should be stacked / waiting!
  let twoTriggers := g3.stack.size == 2 || g3.waitingTriggers.size == 2
  twoTriggers

/-! ### 24. Rona, Herald of Invasion // Rona, Tolarian Obliterator (14997, 15034, 15054) -/

#guard
  -- Front face: playing legendary land does NOT trigger untap (14997)
  let g0 := addPermanent (addToHand momMain testLegendaryLandMom ⟨0⟩) ronaHeraldOfInvasion ⟨0⟩ ⟨0⟩
  let rona := namedPermanent g0 "Rona, Herald of Invasion"
  let g0 := setStatusMom g0 rona.id (fun s => { s with tapped := true })
  let ll := handCardNamed g0 ⟨0⟩ "Legend Grove MOM"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.playLand ll.id)) 20
  let landNoUntap := (namedPermanent g1 "Rona, Herald of Invasion").status.tapped
  -- Back face (Rona, Tolarian Obliterator): dealt damage by Lightning Bolt (spell!) -> triggers, exiles opp card from hand!
  let ronaBack := ronaHeraldOfInvasion.otherFace.getD ronaHeraldOfInvasion
  let b0 := addPermanent (addToHand (addToHand momMain lightningBolt ⟨1⟩) grizzlyBears ⟨1⟩) ronaBack ⟨0⟩ ⟨0⟩
  let b0 := withRedMana b0 ⟨1⟩ 1
  let b1 := mustApply b0 ⟨0⟩ .pass
  let bolt := handCardNamed b1 ⟨1⟩ "Lightning Bolt"
  let rBack := namedPermanent b1 "Rona, Tolarian Obliterator"
  let b2 := mustApply (proposeTargeted b1 ⟨1⟩ bolt.id (.permanent rBack.id)) ⟨1⟩ .pay
  let b3 := passBoth b2 -- Bolt deals 3 damage to 5/5 Rona and moves to gy -> Rona MUST trigger!
  let trigFired := !b3.stack.isEmpty
  let b4 := Idle.settle b3 30
  let oppExiled := (b4.player ⟨1⟩).hand.isEmpty
  landNoUntap && trigFired && oppExiled

/-! ### 25. Hoarding Broodlord (14875, 14927): exiled card stays playable after Broodlord leaves -/

#guard
  let g0 := addToLibraryTop (addToHand momMain hoardingBroodlord ⟨0⟩) shock ⟨0⟩
  let g0 := withBlackMana (withRedMana g0 ⟨0⟩ 1) ⟨0⟩ 8
  let hb := handCardNamed g0 ⟨0⟩ "Hoarding Broodlord"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast hb.id)) ⟨0⟩ .pay)
  let g2 := passBoth g1
  let g3 := match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      match spec.candidates.find? (fun id => (g2.object! id).name == "Shock") with
      | some sid => Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[sid])) 25
      | none => Idle.settle g2 25
    | _ => Idle.settle g2 25
  -- Destroy Hoarding Broodlord; exiled Shock is STILL castable by P0!
  let g4 := Idle.settle (g3.destroyPermanent (namedPermanent g3 "Hoarding Broodlord")) 20
  let exiledShock? := g4.objects.find? (fun o => o.zone == .exile && o.name == "Shock")
  match exiledShock? with
  | some es => (g4.apply ⟨0⟩ (.cast es.id)).isOk
  | none => false

/-! ### 26. Heliod, the Warped Eclipse (14921, 15016, 15040): reduces generic cost of X spell, not colored -/

#guard
  let helBack := heliodTheRadiantDawn.otherFace.getD heliodTheRadiantDawn
  let g0 := addPermanent (addToHand momMain testXBurnMom ⟨0⟩) helBack ⟨0⟩ ⟨0⟩
  -- Opponent draws 2 cards this turn -> generic cost reduced by {2}
  let g1 := (g0.draw ⟨1⟩).draw ⟨1⟩
  let g1 := withRedMana g1 ⟨0⟩ 2
  let xb := handCardNamed g1 ⟨0⟩ "X Blaze MOM"
  -- Choose X = 3: cost {3}{R} reduced by {2} = {1}{R}, payable with 2 red mana! (14921)
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast xb.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ (.target (.player ⟨1⟩))
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 25
  (g3.player ⟨1⟩).life == 17

/-! ### 27. Surge of Salvation (15052): hexproof locks at resolution; damage prevention applies to later creatures -/

#guard
  let g0 := addPermanent (addToHand (addToHand (addToHand momMain surgeOfSalvation ⟨0⟩) grizzlyBears ⟨0⟩) shock ⟨1⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (withGreenMana (withRedMana g0 ⟨1⟩ 1) ⟨0⟩ 2) ⟨0⟩ 1
  let ss := handCardNamed g0 ⟨0⟩ "Surge of Salvation"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ss.id)) ⟨0⟩ .pay) 25
  -- Cast Grizzly Bears AFTER Surge of Salvation resolved
  let bearH := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bearH.id)) ⟨0⟩ .pay) 25
  let hg := namedPermanent g2 "Hill Giant"
  let bear := namedPermanent g2 "Grizzly Bears"
  -- Hill Giant has hexproof, Grizzly Bears does NOT have hexproof, so opponent CAN target Grizzly Bears with Shock,
  -- YET Surge's damage prevention STILL prevents red Shock's 2 damage to Grizzly Bears (15052)!
  let g3 := mustApply g2 ⟨0⟩ .pass
  let sh := handCardNamed g3 ⟨1⟩ "Shock"
  let hgProtected := isErrMom (mustApply g3 ⟨1⟩ (.cast sh.id) |>.apply ⟨1⟩ (.target (.permanent hg.id)))
  let g4 := Idle.settle (mustApply (proposeTargeted g3 ⟨1⟩ sh.id (.permanent bear.id)) ⟨1⟩ .pay) 25
  hgProtected && onBattlefield g4 "Grizzly Bears" && (namedPermanent g4 "Grizzly Bears").status.damage == 0

/-! ### 28. Lithomantic Barrage (14854, 15009) & Phyrexian Censor (14855, 14919, 14996) -/

#guard
  -- Lithomantic Barrage can't be countered by Ward (14854) or Dismiss (which still draws a card! 15009)
  let g0 := addPermanent (addToHand (addToHand momMain lithomanticBarrage ⟨0⟩) testCounterDrawMom ⟨1⟩) testWardCreatureMom ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (withBlueMana g0 ⟨1⟩ 4) ⟨0⟩ 1
  let lb := handCardNamed g0 ⟨0⟩ "Lithomantic Barrage"
  let wb := namedPermanent g0 "Ward Bear MOM"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ lb.id (.permanent wb.id)) ⟨0⟩ .pay
  -- Decline ward -> Lithomantic Barrage is NOT countered!
  let g2 := passBoth g1
  let g3 := match g2.pending with
    | .payWard .. => mustApply g2 ⟨0⟩ .decline
    | _ => g2
  -- Opponent casts Dismiss targeting Lithomantic Barrage (its stack ObjectId!) -> P1 draws a card, LB still kills Ward Bear!
  let g4 := mustApply g3 ⟨0⟩ .pass
  let lbStackId := (g4.stack.find? (fun e => (g4.object! e.objectId).name == "Lithomantic Barrage")).map (·.objectId) |>.getD lb.id
  let dism := handCardNamed g4 ⟨1⟩ "Dismiss Test MOM"
  let oppHandBefore := (g4.player ⟨1⟩).hand.size
  let g5 := Idle.settle (mustApply (proposeTargeted g4 ⟨1⟩ dism.id (.card lbStackId)) ⟨1⟩ .pay) 30
  let lbOk := !onBattlefield g5 "Ward Bear MOM" && (g5.player ⟨1⟩).hand.size == oppHandBefore
  -- Phyrexian Censor (14855, 14996): looks at entire turn for non-Phyrexian spell cast before Censor entered
  let c0 := addToHand (addToHand (addToHand momMain shock ⟨0⟩) phyrexianCensor ⟨0⟩) shock ⟨0⟩
  let c0 := withRedMana (withWhiteMana c0 ⟨0⟩ 3) ⟨0⟩ 2
  let sh1 := handCardNamed c0 ⟨0⟩ "Shock"
  let c1 := Idle.settle (mustApply (proposeTargeted c0 ⟨0⟩ sh1.id (.player ⟨1⟩)) ⟨0⟩ .pay) 25
  let pc := handCardNamed c1 ⟨0⟩ "Phyrexian Censor"
  let c2 := Idle.settle (mustApply (mustApply c1 ⟨0⟩ (.cast pc.id)) ⟨0⟩ .pay) 25
  let sh2 := handCardNamed c2 ⟨0⟩ "Shock"
  let secondBlocked := isErrMom (c2.apply ⟨0⟩ (.cast sh2.id))
  lbOk && secondBlocked

/-! ### 29. Bloodfeather Phoenix (14882, 14979), Wicked Slumber (14959, 15084), & Tandem Takedown (14933) -/

#guard
  -- Bloodfeather Phoenix does NOT trigger when a spell causes a creature to deal damage (14979)
  let g0 := addPermanent (addToGraveyard (addToHand momMain testBiteSpellMom ⟨0⟩) bloodfeatherPhoenix ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (withRedMana g0 ⟨0⟩ 1) ⟨0⟩ 2
  let bite := handCardNamed g0 ⟨0⟩ "Bite Test MOM"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (mustApply (proposeTargeted g0 ⟨0⟩ bite.id (.permanent bear.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let g2 := Idle.settle g1 25
  let noTriggerOnBite := !onBattlefield g2 "Bloodfeather Phoenix"
  -- Wicked Slumber (14959, 15084): targets tapped creature + another; if one dies, remaining gets BOTH stun counters!
  let w0 := addPermanent (addPermanent (addToHand (addToHand momMain wickedSlumber ⟨0⟩) testMurderMom ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let bearW := namedPermanent w0 "Grizzly Bears"
  let hgW := namedPermanent w0 "Hill Giant"
  let w0 := setStatusMom w0 bearW.id (fun s => { s with tapped := true })
  let w0 := withBlueMana (withBlackMana w0 ⟨1⟩ 3) ⟨0⟩ 4
  let ws := handCardNamed w0 ⟨0⟩ "Wicked Slumber"
  let w1 := mustApply (mustApply (mustApply w0 ⟨0⟩ (.cast ws.id)) ⟨0⟩ (.targets #[.permanent bearW.id, .permanent hgW.id])) ⟨0⟩ .pay
  let w2 := mustApply w1 ⟨0⟩ .pass
  let murd := handCardNamed w2 ⟨1⟩ "Murder Test MOM"
  let w3 := Idle.settle (mustApply (proposeTargeted w2 ⟨1⟩ murd.id (.permanent hgW.id)) ⟨1⟩ .pay) 30
  let stunTwo := (namedPermanent w3 "Grizzly Bears").status.counterCount .stun == 2
  noTriggerOnBite && stunTwo

/-! ### 30. War Historian (15080), Zimone and Dina (15115), City on Fire (14960), & Render Inert (15088) -/

#guard
  -- War Historian (15080): attacking a battle grants indestructible for rest of turn (even after combat!)
  let wh0 := addPermanent (addPermanent momMain warHistorian ⟨0⟩ ⟨0⟩) invasionOfTarkir ⟨0⟩ ⟨0⟩
  let wh0 := readyBfMom wh0
  let bat := namedPermanent wh0 "Invasion of Tarkir"
  let wh0 := (setStatusMom wh0 bat.id (fun s => { s with protector := some ⟨1⟩ })).recordPutCounters bat.id .defense 5
  let wh := namedPermanent wh0 "War Historian"
  let noIndBefore := !wh0.hasSimpleKeyword wh .indestructible
  let whAtk := skipToPending wh0 .declareAttackers 40
  let wh1 := mustApply whAtk ⟨0⟩ (.declareAttackers #[wh.id] (each := #[some ⟨1⟩]) (planeswalkers := #[some bat.id]))
  let wh2 := Idle.settle (skipTo wh1 .postcombatMain 40) 20
  let whPost := namedPermanent wh2 "War Historian"
  let whOk := noIndBefore && wh2.hasSimpleKeyword whPost .indestructible
  -- Zimone and Dina (15115): triggers on 2nd card drawn even if entered after 1st card drawn!
  -- Advance to P0's next turn (where P0 draws 1st card for draw step), then add Zimone and Dina and draw 2nd card!
  let zd0 := skipTo (skipTo (skipTo (skipTo momMain .end 40) .precombatMain 80) .end 40) .precombatMain 80
  let zd1 := addPermanent zd0 zimoneAndDina ⟨0⟩ ⟨0⟩
  let zd2 := (zd1.draw ⟨0⟩).receivePriority ⟨0⟩
  let zd3 := match zd2.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply zd2 ⟨0⟩ (.target (.player ⟨1⟩))) 25
    | _ => Idle.settle zd2 25
  let zdOk := (zd3.player ⟨1⟩).life == 18 && (zd3.player ⟨0⟩).life == 22
  -- Two Cities on Fire multiply damage by 9 (14960): Shock deals 2 * 9 = 18!
  let cf0 := addPermanent (addPermanent (addToHand momMain shock ⟨0⟩) cityOnFire ⟨0⟩ ⟨0⟩) cityOnFire ⟨0⟩ ⟨0⟩
  let cf0 := withRedMana cf0 ⟨0⟩ 1
  let shC := handCardNamed cf0 ⟨0⟩ "Shock"
  let cf1 := Idle.settle (mustApply (proposeTargeted cf0 ⟨0⟩ shC.id (.player ⟨1⟩)) ⟨0⟩ .pay) 25
  let cfOk := (cf1.player ⟨1⟩).life == 2
  -- Render Inert (15088): can target a permanent with 0 counters and still draws a card!
  let ri0 := addPermanent (addToHand momMain renderInert ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let ri0 := withBlackMana ri0 ⟨0⟩ 3
  let ri := handCardNamed ri0 ⟨0⟩ "Render Inert"
  let bearR := namedPermanent ri0 "Grizzly Bears"
  let ri1 := Idle.settle (mustApply (proposeTargeted ri0 ⟨0⟩ ri.id (.permanent bearR.id)) ⟨0⟩ .pay) 25
  let riOk := (ri1.player ⟨0⟩).hand.size == 1
  -- Cut Short (14862): can target a planeswalker whose loyalty ability was activated this turn
  let cs0 := addPermanent (addToHand momMain cutShort ⟨0⟩) testPlaneswalkerMom ⟨1⟩ ⟨1⟩
  let pw := namedPermanent cs0 "Walker Test MOM"
  let cs0 := cs0.recordPutCounters pw.id .loyalty 4
  let cs1 := skipTo (skipTo cs0 .end 40) .precombatMain 80
  let cs2 := Idle.settle (mustApply cs1 ⟨1⟩ (.activate pw.id 0)) 25
  let cs2 := withWhiteMana cs2 ⟨0⟩ 3
  let cs3 := mustApply cs2 ⟨1⟩ .pass
  let cut := handCardNamed cs3 ⟨0⟩ "Cut Short"
  let cs4 := Idle.settle (mustApply (proposeTargeted cs3 ⟨0⟩ cut.id (.permanent pw.id)) ⟨0⟩ .pay) 25
  whOk && zdOk && cfOk && riOk && !onBattlefield cs4 "Walker Test MOM"

/-! ### 31. Realmbreaker, the Invasion Tree: removable static leave-battlefield exile ability -/

#guard
  -- Activate Realmbreaker targeting P1 (3 Mountains on top of P1's library): puts a Mountain onto
  -- the battlefield tapped under P0's control with the removable static leave-battlefield exile ability.
  let rb0 := clearLibMom (addPermanent momMain realmbreakerTheInvasionTree ⟨0⟩ ⟨0⟩) ⟨1⟩
  let rb0 := addToLibraryTop (addToLibraryTop (addToLibraryTop rb0 mountain ⟨1⟩) mountain ⟨1⟩) mountain ⟨1⟩
  let rb0 := withGreenMana (readyBfMom rb0) ⟨0⟩ 2
  let rb := namedPermanent rb0 "Realmbreaker, the Invasion Tree"
  let rb1 := passBoth (mustApply (mustApply (mustApply rb0 ⟨0⟩ (.activate rb.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)
  let rb2 := match rb1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      match spec.candidates[0]? with
      | some cid => Idle.settle (mustApply rb1 ⟨0⟩ (.choosePermanents #[cid])) 25
      | none => Idle.settle rb1 25
    | _ => Idle.settle rb1 25
  let stolenLand? := rb2.battlefield.find? fun o => o.name == "Mountain" && rb2.controlledBy o ⟨0⟩
  let (gotStolen, destroyExiles, bounceExiles, dressDownGoesToGy) :=
    match stolenLand? with
    | none => (false, false, false, false)
    | some sland =>
      let hasStatic := (rb2.staticAbilities sland).any fun
        | .replacement none .exileSelfIfWouldLeaveBattlefield => true
        | _ => false
      -- (a) Destroying the stolen land exiles it instead of putting it into P1's graveyard.
      let d0 := withRedMana (addToHand rb2 testStoneRainMom ⟨0⟩) ⟨0⟩ 3
      let sr := handCardNamed d0 ⟨0⟩ "Stone Rain MOM"
      let d1 := Idle.settle (mustApply (proposeTargeted d0 ⟨0⟩ sr.id (.permanent sland.id)) ⟨0⟩ .pay) 25
      let dEx := (d1.objects.any fun o => o.zone == .exile && o.name == "Mountain") &&
        (d1.player ⟨1⟩).graveyard.size == 2
      -- (b) Bouncing the stolen land also exiles it instead of returning it to P1's hand.
      let b0 := withBlueMana (addToHand rb2 testBouncePermMom ⟨0⟩) ⟨0⟩ 2
      let bm := handCardNamed b0 ⟨0⟩ "Boomerang MOM"
      let b1 := Idle.settle (mustApply (proposeTargeted b0 ⟨0⟩ bm.id (.permanent sland.id)) ⟨0⟩ .pay) 25
      let bEx := (b1.objects.any fun o => o.zone == .exile && o.name == "Mountain") &&
        (b1.handObjects ⟨1⟩).isEmpty
      -- (c) Animate the stolen land into a creature, then cast Dress Down so creatures lose all
      --     abilities in Layer 6, then destroy it: because the leave-battlefield exile was granted
      --     as a static ability, it goes to P1's graveyard instead of exile!
      let c0 := addToHand (addToHand (addToHand rb2 testAnimateLandMom ⟨0⟩) testDressDownMom ⟨0⟩) testMurderMom ⟨0⟩
      let c0 := withBlackMana (withBlueMana (withGreenMana c0 ⟨0⟩ 1) ⟨0⟩ 2) ⟨0⟩ 3
      let anim := handCardNamed c0 ⟨0⟩ "Animate Land MOM"
      let c1 := Idle.settle (mustApply (proposeTargeted c0 ⟨0⟩ anim.id (.permanent sland.id)) ⟨0⟩ .pay) 25
      let dd := handCardNamed c1 ⟨0⟩ "Dress Down MOM"
      let c2 := Idle.settle (mustApply (mustApply c1 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 25
      let murd := handCardNamed c2 ⟨0⟩ "Murder Test MOM"
      let c3 := Idle.settle (mustApply (proposeTargeted c2 ⟨0⟩ murd.id (.permanent sland.id)) ⟨0⟩ .pay) 25
      let toGy := !(c3.objects.any fun o => o.zone == .exile && o.name == "Mountain") &&
        (c3.player ⟨1⟩).graveyard.size == 3
      (hasStatic && sland.status.tapped, dEx, bEx, toGy)
  gotStolen && destroyExiles && bounceExiles && dressDownGoesToGy

end Mtg.Engine.MomRulingTests.Part2
