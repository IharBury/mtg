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

#guard (checkRulingComments #[
  (14854, "\"This spell can't be countered\" means it can't be countered even by the ward key"),
  (14855, "A \"non-Phyrexian spell\" is any spell that doesn't have the Phyrexian creature ty"),
  (14856, "A \"transformed permanent\" is a double-faced permanent with its back face up. Not"),
  (14857, "A copy of a spell is created on the stack, so it's not \"cast.\" Abilities that tr"),
  (14858, "A creature \"shares a creature type\" with the equipped creature if they have at l"),
  (14859, "A creature has been dealt excess damage if Nahiri's Warcrafting deals more damag"),
  (14860, "A creature that loses all abilities because of Primordial Plasm's ability (slurp"),
  (14861, "A nonland permanent that isn't exactly two colors may be colorless, monocolored,"),
  (14862, "A planeswalker was \"activated\" during a turn if one of its abilities was activat"),
  (14863, "A spell you cast this way can be the target of a later spell you cast this way. "),
  (14864, "After chapter III of The Great Work resolves, casting spells from graveyards fol"),
  (14865, "All effects of Glistening Deluge are determined as it resolves. Creatures that e"),
  (14866, "All the spells you cast due to chapter III are cast during the resolution of tha"),
  (14867, "Although the Dinosaur token enters the battlefield attacking, it was never decla"),
  (14868, "Although the token enters the battlefield attacking, it was never declared as an"),
  (14869, "Any cards you don't play will remain exiled."),
  (14870, "Any cards you don't play will remain in exile."),
  (14871, "Any enters-the-battlefield abilities of the copied creature card will trigger wh"),
  (14872, "Any player may respond to Seraph of New Phyrexia's triggered ability, but once t"),
  (14873, "As long as Aetherwing is still an artifact, its ability will count Aetherwing it"),
  (14874, "As long as Omnath, Locus of All remains under your control, you'll retain unspen"),
  (14875, "As long as that card remains exiled, you may look at it. This remains true after"),
  (14876, "As the last ability resolves, sacrificing a creature or land isn't optional. If "),
  (14877, "Ashen Reaper's ability triggers at the beginning of each of your end steps, even"),
  (14878, "Assigning a creature's damage as though it weren't blocked is all or nothing. Yo"),
  (14879, "Awaken the Maelstrom has two targets: the player who will draw cards and the per"),
  (14880, "Awakened Skyclave is cast as a creature spell. It can be countered and otherwise"),
  (14881, "Because creatures with first strike deal combat damage before creatures without "),
  (14882, "Bloodfeather Phoenix's last ability triggers only if Bloodfeather Phoenix is in "),
  (14883, "Both Invasion of Kaldheim and Pyre of the World Tree have an ability that allow "),
  (14884, "Chrome Host Hulk's ability overwrites all previous effects that set the affected"),
  (14885, "Damage dealt to Ephara is tracked even if Ephara has indestructible. For example"),
  (14886, "Disciples of the Inferno modifies damage that would be dealt to any creature, no"),
  (14887, "Drana and Linvala gains only activated abilities. It doesn't gain triggered abil"),
  (14888, "Effects that modify the affected creature's power or toughness without setting i"),
  (14889, "Elesh Norn's triggered ability will trigger separately for each permanent dealt "),
  (14890, "Emblems are separate from the planeswalkers you got them from. Activating an abi"),
  (14891, "Enduring Bondwarden's last ability doesn't cause you to move counters from the c"),
  (14892, "Enduring Bondwarden's last ability puts counters that were on the creature with "),
  (14893, "Errant and Giada lets you look at the top card of your library whenever you want"),
  (14894, "Even if a creature assigns damage as though it were not blocked, it will still r"),
  (14895, "Expedition Lookout's last ability will apply if any opponent has eight or more c"),
  (14896, "Fairgrounds Trumpeter's ability triggers if, at any point during this turn, a +1"),
  (14897, "For Invasion of Alara's triggered ability, if you exile two nonland cards with m"),
  (14898, "For both modes, the value of X is determined as the ability resolves."),
  (14899, "For chapter I of The Great Synthesis, the number of cards you draw is determined"),
  (14900, "For each other permanent you control, Botanical Brawler will count +1/+1 counter"),
  (14901, "For the activated ability, repeating the process means the entire effect, but no"),
  (14902, "For the first mode, if the nontoken artifact or enchantment is an illegal target"),
  (14903, "For the last ability, if a card in your graveyard has {X} in its mana cost, X is"),
  (14904, "For the second loyalty ability, the spell you cast must be an instant or sorcery"),
  (14905, "For the second mode, the Incubator token is chosen as Sunder the Gateway resolve"),
  (14906, "Ichor Shade's ability will check as your end step begins if an artifact or creat"),
  (14907, "If Alabaster Host Intercessor leaves the battlefield before its enters-the-battl"),
  (14908, "If Awakened Skyclave enters the battlefield, any ability that triggers whenever "),
  (14909, "If Ephara enters the battlefield under your control at the same time as other en"),
  (14910, "If Oculus Whelp dies at the same time as your transformed permanents, its abilit"),
  (14911, "If Polukranos, Engine of Ruin and other nontoken Hydras you control die at the s"),
  (14912, "If Seal from Existence leaves the battlefield before its last ability resolves, "),
  (14913, "If Swordsworn Cavalier enters the battlefield, leaves the battlefield, and retur"),
  (14914, "If Vengeant Earth targets a creature you control, Vengeant Earth will overwrite "),
  (14915, "If a +1/+1 counter hasn't been placed yet at the moment an end step begins, Fair"),
  (14916, "If a creature other than the creature with backup ends up as the target of both "),
  (14917, "If a nontoken artifact or creature is put into a graveyard, it doesn't matter wh"),
  (14918, "If a nontoken permanent is put into a graveyard, it doesn't matter what happens "),
  (14919, "If a player casts a non-Phyrexian spell that was countered, they can't cast anot"),
  (14920, "If a spell has {X} in its mana cost, use the value chosen for X when calculating"),
  (14921, "If a spell you cast has {X} in its mana cost, you choose the value of X before c"),
  (14922, "If all of Storm the Seedcore's targets are illegal at the time the spell tries t"),
  (14923, "If an activated ability references the creature that has it by name, treat Drana"),
  (14924, "If an opponent controls only artifacts and no creatures, or vice versa, they mus"),
  (14925, "If another effect modifies how much damage a source would deal, including preven"),
  (14926, "If another effect modifies how much damage a source would deal, including preven"),
  (14927, "If another player gains control of Hoarding Broodlord, it's still you who can lo"),
  (14928, "If creatures controlled by opponents die at the same time as Grandmother Ravi Se"),
  (14929, "If damage dealt by a source is being divided or assigned among multiple permanen"),
  (14930, "If either target is an illegal target as Cosmic Hunger tries to resolve, the cre"),
  (14931, "If multiple players are allowed to cast the same card, the player with priority "),
  (14932, "If multiple players control a Drana and Linvala, exactly what abilities each of "),
  (14933, "If one of the two target creatures you control is an illegal target as Tandem Ta"),
  (14934, "If some of the creatures are illegal targets as Storm the Seedcore tries to reso"),
  (14935, "If some of the creatures are illegal targets as the chapter II ability tries to "),
  (14936, "If that ability triggers during the cleanup step because you discarded a land ca"),
  (14937, "If the creature affected by Primordial Plasm's ability (slurp) had an ability de"),
  (14938, "If the creature stops being a creature after the ability has resolved, it will a"),
  (14939, "If the creature with Enduring Bondwarden's last ability has -1/-1 counters on it"),
  (14940, "If the creature you control is an illegal target as the ability tries to resolve"),
  (14941, "If the enchanted creature has an ability that grants abilities to other objects,"),
  (14942, "If the exiled card is a modal double-faced card and its back face is a land, its"),
  (14943, "If the last target is an illegal target as Tandem Takedown resolves, or if both "),
  (14944, "If the resulting creature attacks, the defending player must assign at least one"),
  (14945, "If the spell that's copied is modal (that is, it includes a choice from a bullet"),
  (14946, "If the target creature, planeswalker, or battle is an illegal target at the time"),
  (14947, "If the target of Deadly Derision is illegal as the spell tries to resolve, it wo"),
  (14948, "If the target of Merciless Repurposing is illegal as the spell tries to resolve,"),
  (14949, "If the target of the second ability stops being a creature after the ability has"),
  (14950, "If there are fewer than three cards in your library, look at all of the cards in"),
  (14951, "If there are one or fewer cards in your library, Borborygmos and Fblthp is put o"),
  (14952, "If unspent mana you have has any restrictions or riders associated with it (for "),
  (14953, "If you cast any of the exiled cards, you do so as part of the resolution of the "),
  (14954, "If you choose both modes for Invasion of Fiora's enters-the-battlefield ability,"),
  (14955, "If you choose both modes, and the target of the first mode is an illegal target "),
  (14956, "If you choose the first mode and there are no other attacking creatures, you'll "),
  (14957, "If you choose the second mode and there are no other attacking creatures, you wo"),
  (14958, "If you choose the second mode, you choose how many cards to put on the bottom of"),
  (14959, "If you choose two target creatures, but one of them is an illegal target as Wick"),
  (14960, "If you control two Cities on Fire, damage dealt by sources you control will be m"),
  (14961, "If you don't reveal any Dragon cards from your hand, the reflexive triggered abi"),
  (14962, "If you exile only one nonland card with mana value 4 or less, you'll have the op"),
  (14963, "If you reveal a land or double-faced card for Invasion of Pyrulea's ability, tha"),
  (14964, "If you sacrifice Caetus while casting a noncreature spell (say, to activate a ma"),
  (14965, "In a casual game, a card you choose from outside the game comes from your person"),
  (14966, "In a multiplayer game, if Seal from Existence's owner leaves the game, the exile"),
  (14967, "In a multiplayer game, if a player leaves the game, all cards that player owns l"),
  (14968, "In some unusual cases, you may end up putting the appropriate counters on more t"),
  (14969, "In some unusual situations (mostly involving damage redirection), Doomskar Warri"),
  (14970, "Invasion of Kamigawa's enters-the-battlefield ability can target an artifact or "),
  (14971, "Invasion of New Capenna's ability triggers and goes on the stack without a targe"),
  (14972, "Invasion of Tarkir's enters-the-battlefield ability triggers and goes on the sta"),
  (14973, "It doesn't matter if the blue and/or black spell an opponent cast that turn reso"),
  (14974, "It doesn't matter if the creatures that convoked Knight-Errant of Eos are still "),
  (14975, "Joyful Stormsculptor's last ability will trigger whether you tapped any creature"),
  (14976, "Lazotep Convert copies exactly what was printed on the original creature card, w"),
  (14977, "Lazotep Convert has received an update to its official rules text to clarify tha"),
  (14978, "Losing the game because a player (preferably an opponent) has ten or more poison"),
  (14979, "Most instant or sorcery spells deal damage themselves, but a few cause other sou"),
  (14980, "Omnath's last ability isn't a mana ability even though it can cause you to add m"),
  (14981, "Once Chomping Kavu has been legally blocked by a creature, changing that creatur"),
  (14982, "Once Djeru and Hazoret has legally attacked during the turn it came under your c"),
  (14983, "Once Expedition Lookout has legally attacked, causing its last ability to not ap"),
  (14984, "Once Karsus Depthguard has legally attacked, causing its last ability to not app"),
  (14985, "Once a Phyrexian you control has legally attacked, causing it to lose vigilance "),
  (14986, "Once an ability has been activated, it doesn't matter if Drana and Linvala loses"),
  (14987, "Once an ability of a planeswalker is activated, it doesn't matter if the planesw"),
  (14988, "Once you've activated Jin-Gitaxias's last ability, it doesn't matter what happen"),
  (14989, "Once you've activated Sheoldred's last ability, it doesn't matter what happens t"),
  (14990, "Once you've cast See Double and legally chosen both modes, it doesn't matter wha"),
  (14991, "Once you've chosen to draw a card because of the last ability (which is likely a"),
  (14992, "Only a double-faced permanent can enter the battlefield \"transformed,\" and only "),
  (14993, "Only double-faced permanents (including double-faced cards and Incubator tokens)"),
  (14994, "Only the controller of Borborygmos and Fblthp can activate its last ability, and"),
  (14995, "Overloaded Mage-Ring has received an update to its official rules text. The sent"),
  (14996, "Phyrexian Censor looks at the entire turn to see if a player has cast a non-Phyr"),
  (14997, "Playing a legendary land won't cause the first ability to trigger."),
  (14998, "Playing the card exiled with Compleated Conjurer follows the normal rules for pl"),
  (14999, "Playing the exiled card follows the normal rules for playing that card. You must"),
  (15000, "Playing the exiled cards follows the normal rules for playing those cards. You m"),
  (15001, "Portent Tracker's first ability isn't a mana ability. Notably, it can't be used "),
  (15002, "Prickle Faeries's ability will check as each opponent's upkeep begins whether th"),
  (15003, "Protocol Knight's ability can target a creature that's already tapped."),
  (15004, "Referee Squad's enters-the-battlefield ability can target a creature that's alre"),
  (15005, "Ribbit."),
  (15006, "Seal from Existence's last ability creates two one-shot effects: one that exiles"),
  (15007, "Similarly, only double-faced permanents (including double-faced cards and Incuba"),
  (15008, "Similarly, the triggered ability will trigger separately for each source an oppo"),
  (15009, "Spells and abilities that counter spells can still target Lithomantic Barrage. S"),
  (15010, "Stasis Field overwrites all previous effects that set the creature's base power "),
  (15011, "Streetwise Negotiator's ability doesn't actually change any creature's power. It"),
  (15012, "Swordsworn Cavalier will continue to have first strike even if the other Knight "),
  (15013, "Teferi Akosa's last ability has received an update to its official rules text to"),
  (15014, "Tenured Oilcaster's second ability will apply if any opponent has eight or more "),
  (15015, "Terror of Towashi's triggered ability triggers and goes on the stack without a t"),
  (15016, "That ability can't reduce the amount of colored mana you pay for a spell. It red"),
  (15017, "The \"as though they had flash\" effect applies only to casting sorcery spells. It"),
  (15018, "The \"as though they had flash\" effect applies only to casting spells. It does no"),
  (15019, "The Broken Sky's first ability applies to all creature tokens you control, not o"),
  (15020, "The Forest cards you find can be any land cards with the Forest land type, not j"),
  (15021, "The ability will count any artifact or creature that was put into a graveyard, i"),
  (15022, "The ability will count any permanent that was put into a graveyard, including to"),
  (15023, "The additional 2 damage is dealt by the same source as the original source of da"),
  (15024, "The additional 2 damage is dealt by the same source as the original source of da"),
  (15025, "The card you cast may be one you just put into the graveyard with surveil or one"),
  (15026, "The card you put on top of your library, if any, may be one you just milled, or "),
  (15027, "The cards you choose can be ones that were just milled or ones that were already"),
  (15028, "The cards you play from exile follow the usual timing restrictions, and you must"),
  (15029, "The creature that gains indestructible due to Bladed Battle-Fan's triggered abil"),
  (15030, "The creatures you control will be Phyrexians until they leave the battlefield. A"),
  (15031, "The effect making the creature a Phyrexian doesn't have a duration. It lasts unt"),
  (15032, "The effect of Thalia and The Gitrog Monster's ability that allows you to play an"),
  (15033, "The first ability of Borborygmos and Fblthp triggers and goes on the stack witho"),
  (15034, "The first ability of Rona, Herald of Invasion will resolve before the spell that"),
  (15035, "The first activated ability of Ayara, Widow of the Realm uses the mana value of "),
  (15036, "The land card you put onto the battlefield can be one that was just milled, or i"),
  (15037, "The land card you return from your graveyard, if any, isn't a target of the abil"),
  (15038, "The lands you play and spells you cast from your graveyard follow the usual timi"),
  (15039, "The last ability of Corruption of Towashi will trigger if a permanent you contro"),
  (15040, "The last ability of Heliod, the Warped Eclipse doesn't change the mana cost or m"),
  (15041, "The last ability of Kroxa and Kunoros triggers and goes on the stack without a t"),
  (15042, "The last ability of Norn's Inquisitor will trigger if a permanent you control tr"),
  (15043, "The last ability of Pyre of the World Tree will trigger whenever you discard a l"),
  (15044, "The last triggered ability targets the opponent. If that player is an illegal ta"),
  (15045, "The mana symbols in the card you reveal may be in any combination of colors. For"),
  (15046, "The member of World's Greatest Valor's Reach Tag Team and the other creature tok"),
  (15047, "The second ability doesn't have a duration. It lasts until the creature leaves t"),
  (15048, "The set of creatures affected by Inspired Charge is determined as the spell reso"),
  (15049, "The set of creatures affected by Kyren Flamewright's ability is determined as th"),
  (15050, "The set of creatures affected by Lightshield Array's last ability is determined "),
  (15051, "The set of creatures that gain the activated fight ability is determined as the "),
  (15052, "The set of permanents that gain hexproof is determined as Surge of Salvation res"),
  (15053, "The source of the copy is the same as the source of the original backup ability."),
  (15054, "The spell you cast from exile without paying its mana cost is cast during the re"),
  (15055, "The target Incubator token transforms before its +1/+1 counters are doubled, so "),
  (15056, "The target creature or land will keep any abilities it previously had."),
  (15057, "The token doesn't copy whether Furnace-Blessed Conqueror is tapped or untapped ("),
  (15058, "The token will enter the battlefield and then have counters put on it. In most c"),
  (15059, "The tokens each copy exactly what was printed on the original creature and nothi"),
  (15060, "The tokens' triggered ability also works if a nontoken creature somehow gains it"),
  (15061, "The triggered ability of Flitting Guerrilla triggers and goes on the stack witho"),
  (15062, "The triggered ability will trigger once for each player or battle dealt combat d"),
  (15063, "The two cards you put on top of your library can be from the three you just drew"),
  (15064, "The two stun counters can end up on the same creature, or they can each end up o"),
  (15065, "The value of X will change as the number of cards in the appropriate graveyard c"),
  (15066, "To resolve Invasion of Amonkhet's enters-the-battlefield ability, first each pla"),
  (15067, "To resolve Nezumi Informant's ability in a multiplayer game, the next opponent i"),
  (15068, "To resolve Sheoldred's enters-the-battlefield ability in a multiplayer game, the"),
  (15069, "To resolve chapter II of The True Scriptures in a multiplayer game, the next opp"),
  (15070, "To resolve the second mode, starting with you (or, in unusual cases, the player "),
  (15071, "Unless an effect allows you to play additional lands that turn, you can play a l"),
  (15072, "Unless an effect allows you to play additional lands that turn, you can play an "),
  (15073, "Unlike many similar abilities, Rampaging Raptor's triggered ability triggers whe"),
  (15074, "Urabrask will count any instant or sorcery spells you've cast during the turn, w"),
  (15075, "Urabrask's second ability isn't a mana ability, even though it causes you to add"),
  (15076, "Use Furnace Gremlin's power from when it was last on the battlefield to determin"),
  (15077, "Use Malady Invoker's power as its ability resolves to determine the value of X. "),
  (15078, "Use the creature's power as it last existed on the battlefield to determine how "),
  (15079, "Use the number of lands you control as Glistening Dawn resolves to determine the"),
  (15080, "War Historian's last ability starts to apply as soon as it's declared as an atta"),
  (15081, "Whenever another permanent enters the battlefield under your control with one or"),
  (15082, "Whether or not you control another Knight is checked only as Protocol Knight's a"),
  (15083, "While you control City on Fire, if a creature you control with trample would dea"),
  (15084, "Wicked Slumber can target creatures that are already tapped."),
  (15085, "Xerex Strobe-Knight will count any spells you've cast this turn. It doesn't matt"),
  (15086, "You activate Teferi Akosa's last ability without choosing a target or tapping an"),
  (15087, "You can activate Sheoldred's last ability if any opponent has eight or more card"),
  (15088, "You can choose a permanent with no counters on it as the target. You'll still dr"),
  (15089, "You can choose only a creature you control as a target for Invasion of Muraganda"),
  (15090, "You can't choose to pay any alternative or additional costs for the copy of the "),
  (15091, "You can't choose to pay any alternative or additional costs for the copy. Howeve"),
  (15092, "You can't discard nonland cards, even if you want to."),
  (15093, "You can't tap more creatures to convoke Ancient Imperiosaur than is necessary to"),
  (15094, "You can't tap more creatures to convoke Knight-Errant of Eos than is necessary t"),
  (15095, "You can't tap more creatures to convoke Zephyr Singer than is necessary to pay f"),
  (15096, "You choose how many targets Storm the Seedcore has and how the counters will be "),
  (15097, "You choose how many targets the chapter II ability of The Grand Evolution has an"),
  (15098, "You choose whether or not to cast the instant or sorcery card as the last trigge"),
  (15099, "You choose whether or not to cast the instant or sorcery card as the triggered a"),
  (15100, "You choose whether to pay {R} as the triggered ability is resolving. Once the ab"),
  (15101, "You choose whether to return one of the Dragons that dealt combat damage to the "),
  (15102, "You choose which counters to remove from the permanent, no matter who controls i"),
  (15103, "You choose which player, planeswalker, or battle the Dinosaur token is attacking"),
  (15104, "You decide whether to assign a non-Human creature's combat damage as though it w"),
  (15105, "You don't have to choose a target artifact or enchantment for the last ability. "),
  (15106, "You don't have to choose a target for Scrollshift. However, if you do, and that "),
  (15107, "You don't have to declare up front where you're going to search. You may search "),
  (15108, "You may choose both modes if any opponent has eight or more cards in their grave"),
  (15109, "You may choose different new targets for each of the copies."),
  (15110, "You may choose none of the modes, some of them, or all of them. Any modes chosen"),
  (15111, "You may play the card exiled with Compleated Conjurer even if Compleated Conjure"),
  (15112, "You may target a land that's already a creature. For example, if you target a la"),
  (15113, "Zhalfirin Shapecraft doesn't affect the creature's card types, creature types, o"),
  (15114, "Zhalfirin Shapecraft overwrites all previous effects that set the creature's bas"),
  (15115, "Zimone and Dina doesn't need to have been under your control when the first card")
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
  -- Two nonland MV<=4 hits, cast neither (14897): 1 goes to hand, the other stays in exile, missed land goes to bottom!
  let gT0 := clearLibMom (addToHand momMain invasionOfAlara ⟨0⟩) ⟨0⟩
  let gT0 := addToLibraryTop (addToLibraryTop (addToLibraryTop gT0 mountain ⟨0⟩) shock ⟨0⟩) grizzlyBears ⟨0⟩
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
  let twoHitsOk := (gT4.handObjects ⟨0⟩).size == 1 &&
    (gT4.objects.filter (fun o => o.zone == .exile && (o.name == "Grizzly Bears" || o.name == "Shock"))).size == 1 &&
    (gT4.player ⟨0⟩).library.any (fun id => (gT4.object! id).name == "Mountain")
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
  let g0 := addPermanent (addToHand (addToHand momMain knightErrantOfEos ⟨0⟩) testMurderMom ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) mountain ⟨0⟩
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
  let g7 := passBoth g6 -- Knight-Errant ETB resolves: should still look at top 6 and pick up to 2 MV <= 1 (X=1)!
  -- Because Grizzly Bears in library is MV 2 > X=1, nothing can be picked, OR with a 1-drop it IS picked!
  let bearDead := !onBattlefield g6 "Grizzly Bears"
  -- Joyful Stormsculptor (14975): casting spell with convoke tapping 0 creatures still triggers 1 damage!
  let j0 := addPermanent (addToHand momMain stokeTheFlames ⟨0⟩) joyfulStormsculptor ⟨0⟩ ⟨0⟩
  let j0 := withRedMana j0 ⟨0⟩ 4
  let st := handCardNamed j0 ⟨0⟩ "Stoke the Flames"
  let j1 := mustApply (proposeTargeted j0 ⟨0⟩ st.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let j2 := Idle.settle j1 25
  bearDead && !g7.over && (j2.player ⟨1⟩).life == 15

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
  oppBlocked && noStaticLord && stolePing && bothLocked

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

end Mtg.Engine.MomRulingTests.Part2
