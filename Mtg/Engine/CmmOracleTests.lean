import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.CommanderMasters
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Commander Masters (CMM) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Commander Masters* (CMM) is recorded
in `uniqueOracleRulings` (1,492 unique comments across 549 ruled cards / 2,065
card-ruling pairs: 508 new CMM rulings `13858–14365` plus 984 shared with
earlier sets). Full CMM catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official CMM rulings across:
- **Zilortha, Strength Incarnate** (`13862`, `13863`, `13892`, `13904`):
  Power-based lethal damage, 0-power survival at 0 damage vs. death at 1 damage,
  CR 704.5f 0-toughness death, delayed death when Zilortha leaves, and trample
  lethal assignment using power.
- **Alms Collector** (`13881`, `14029`, `14090`, `14091`, `14165`, `14283`):
  Multi-card opponent draw replacement (1+1), single-card draws untouched,
  non-reapplication under draw doublers, and 3-player CR 616.1 choice between
  two opponents' Alms Collectors.
- **Sower of Discord** (`13989`, `13990`, `14197`, `14359`):
  As-enters two-player link (auto-chosen in 2-player, prompted in 3-player) and
  cross-player life-loss trigger on damage.
- **Gideon Jura** (`13958`, `13959`, `13960`, `13982`, `14009`):
  `+2` dynamic attack requirement during target opponent's next turn (including
  creatures entering with haste that turn, clearing if Gideon leaves) and `0`
  animation + damage prevention.
- **Oath of Teferi, The Chain Veil, & Teferi, Temporal Archmage** (`13878`,
  `13906`, `13933`, `13953`, `13955`, `14061`, `14103`, `14119`, `14245`, `14263`):
  Non-stacking Oath of Teferi 2x cap, cumulative Chain Veil bonus applying to
  planeswalkers entering later that turn, Oath + Chain Veil 3x stacking, and
  Teferi's `-10` emblem granting instant-speed loyalty activation on opponents'
  turns.
- **Zhulodok, Void Gorger** (`14169`, `14254`):
  Double cascade (`Cascade, cascade`) on colorless MV ≥ 7 spells cast from hand,
  excluding MV < 7 spells and non-hand casts.
- **Tromokratis** (`14236`, `14288`):
  Conditional hexproof outside combat and all-or-nothing blocking requirement.
- **Entourage of Trest** (`13943`, `14006`):
  ETB monarch designation and +1 additional blocker capacity while monarch.
- **Odric, Master Tactician** (`13880`, `14087`, `14317`):
  Attacker's controller chooses blockers when attacking with 3+ other creatures.
- **Teyo, Geometric Tactician** (`13992`, `14133`, `14204`, `14205`):
  3-player left vs. right nearest-opponent attack restriction and override.
- **Calix, Destiny's Hand** (`14025`, `14083`):
  `-3` CR 610.3 exile until target controlled enchantment leaves the battlefield.
- **Semester's End** (`14292`):
  Next-end-step return with conditional `+1/+1` (creature) and loyalty
  (planeswalker) counters.
- **Faerie Artisans** (`13870`, `14055`, `14069`, `14107`, `14268`):
  Artifact copy token on opponent's nontoken creature ETB and exiling previously
  created Artisans tokens.
- **Jace, Mirror Mage** (`14051`, `14067`, `14265`, `14266`, `14308`, `14316`):
  Kicked nonlegendary starting-loyalty-1 copy token and `0:` draw-reveal loyalty
  loss equal to mana value.
- **Abundant Harvest, Harsh Mercy, Minds Aglow, Custodi Squire, Guff Rewrites
  History, Leori, Sparktouched Hunter, The Wanderer, Omnath, Locus of Mana,
  Firemind Vessel, Interplanar Beacon, Demonlord Belzenlok, & Ashling the
  Pilgrim** (`13859`, `13894`, `13912`, `13920`, `13930`, `13981`, `13993`,
  `14005`, `14016`, `14137`, `14222`, `14300`, `14319`, `14350`, `14358`).
-/

namespace Mtg.Engine.CmmRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14747
#guard uniqueCmmOracleRulingCount == 1492
#guard uniqueCmmOracleRulings.all (fun r => (cmmRuling r.id).id == r.id)
#guard uniqueCmmOracleRulings.all (fun r => r.sets.any (· == "cmm"))
#guard (uniqueCmmOracleRulings.filter (fun r => r.id ≥ 13858)).size == 508

/-! ### Complete verbatim check for all 508 new CMM rulings (13858–14365) -/

#guard (checkRulingComments #[
  (13858, "\"Exiled this way\" refers to the exile instruction that's part of the ability's"),
  (13859, "\"That much damage\" refers to the number of +1/+1 counters removed from Ashling"),
  (13860, "A Wizard spell is one with the creature type Wizard. Spells that are Wizard-th"),
  (13861, "A creature cast using suspend will enter the battlefield with haste. It will h"),
  (13862, "A creature with 0 power isn't destroyed unless it has at least 1 damage marked"),
  (13863, "A creature with 0 toughness is put into its owner's graveyard. This state-base"),
  (13864, "A noncreature enchantment with a +1/+1 counter on it will be unaffected by tha"),
  (13865, "A planeswalker that becomes a creature due to Sarkhan's first loyalty ability "),
  (13866, "A planeswalker that becomes a creature due to Sparkshaper Visionary's ability "),
  (13867, "A player may have more than one of Chandra's emblems. Each one's ability trigg"),
  (13868, "A spell or ability that counters spells can still target Chandra. When that sp"),
  (13869, "A split card only counts once for Cryptic Serpent's ability, even if it's both"),
  (13870, "A token creature that's a copy of a player's commander isn't a commander."),
  (13871, "Abilities that Slivers grant, as well as power/toughness boosts, are cumulativ"),
  (13872, "Abilities that Slivers grant, as well as power/toughness boosts, are cumulativ"),
  (13873, "Abilities that define a creature's power and toughness apply while that card i"),
  (13874, "Abstruse Archaic's ability can copy activated and triggered abilities of dunge"),
  (13875, "Abstruse Archaic's ability targets an ability that is on the stack and creates"),
  (13876, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effec"),
  (13877, "Adamant effects check what mana was actually spent to cast a spell. If an effe"),
  (13878, "After the last ability resolves, you'll essentially be able to activate a loya"),
  (13879, "Akiri's first ability has you draw just one card per player you attack with an"),
  (13880, "All blocking declarations must still be legal."),
  (13881, "Alms Collector's replacement effect applies to an instruction to draw more tha"),
  (13882, "An ability of a permanent that triggers when a card is put into a graveyard \"f"),
  (13883, "An ability that triggers when a permanent becomes the target of a spell resolv"),
  (13884, "An ability that triggers when a player casts a spell resolves before the spell"),
  (13885, "An ability that turns a land into a creature also sets that creature's power a"),
  (13886, "An indestructible counter on a permanent gives that permanent indestructible."),
  (13887, "Any \"at the beginning of the next end step\" triggered abilities won't get the "),
  (13888, "Any abilities that trigger during the resolution of Divergent Transformations "),
  (13889, "Any damage dealt to you by a Human will cause Mikaeus's ability to trigger, in"),
  (13890, "Any exiled cards you don't cast remain in exile."),
  (13891, "Any instruction, including Sidisi's first ability, that tells you to put multi"),
  (13892, "Any time the game is checking whether damage is lethal or if a creature should"),
  (13893, "As the triggered ability resolves, first the player whose turn it is chooses a"),
  (13894, "Ashling the Pilgrim's ability counts resolutions, not activations. Any such ab"),
  (13895, "Auras attached to the exiled creature will be put into their owners' graveyard"),
  (13896, "Auras attached to the exiled permanents will be put into their owners' graveya"),
  (13897, "Balan's activated ability has no timing restriction. You can activate it any t"),
  (13898, "Because all attackers are chosen at once, a spell cast this way can't affect w"),
  (13899, "Because damage remains marked on a creature until it's removed as the turn end"),
  (13900, "Because damage remains marked on a creature until the cleanup step or an effec"),
  (13901, "Because damage remains marked on a creature until the damage is removed as the"),
  (13902, "Because damage remains marked on a creature until the damage is removed as the"),
  (13903, "Because damage remains marked on a creature until the damage is removed as the"),
  (13904, "Because damage remains marked on a creature until the damage is removed as the"),
  (13905, "Because it's a loyalty ability, Narset's first ability isn't a mana ability. I"),
  (13906, "Because the last ability modifies the rules of the game, it affects not only p"),
  (13907, "Believe it or not, Ripley counts spells that were cast even if they didn't res"),
  (13908, "Blood Aspirant can be sacrificed to pay for the cost of its own last ability."),
  (13909, "Blood Aspirant's first ability is a triggered ability, not an activated abilit"),
  (13910, "Bolster itself doesn't target any creature, though some spells and abilities t"),
  (13911, "Bolster itself doesn't target any creature, though some spells and abilities t"),
  (13912, "Both mana produced by Interplanar Beacon's last ability may be spent on the sa"),
  (13913, "Braids's effect doesn't count as playing a land if you put one onto the battle"),
  (13914, "Captain Ripley Vance need not be on the battlefield to witness the first two s"),
  (13915, "Cards exiled by Ulamog's first and third abilities are exiled face up."),
  (13916, "Cards with no mana cost, like land cards, have a mana value of zero."),
  (13917, "Check the target creature's power as Titan's Presence resolves to see if it's "),
  (13918, "Constricting Sliver gives Slivers you control an ability that causes a zone ch"),
  (13919, "Copies are created even if the spell or ability that caused Repeated Reverbera"),
  (13920, "Copying a loyalty ability doesn't add or remove loyalty counters from any obje"),
  (13921, "Copying a spell is not the same as casting a spell."),
  (13922, "Courser of Kruphix doesn't change when you can play lands. You can do so only "),
  (13923, "Crawling Infestation must be on the battlefield for its ability to trigger. If"),
  (13924, "Crippling Fear affects only creatures that aren't of the chosen type that are "),
  (13925, "Cryptic Serpent's ability can't reduce its cost to less than {U}{U}."),
  (13926, "Cryptic Serpent's ability doesn't change its mana cost or mana value. It just "),
  (13927, "Damage dealt by the Sliver due to its triggered ability isn't combat damage, e"),
  (13928, "Damage dealt to a Sliver with indestructible is still marked on that creature."),
  (13929, "Demon's Disciple can be the creature sacrificed for its own ability."),
  (13930, "Demonlord Belzenlok's ability causes it to deal an amount of damage to you all"),
  (13931, "Despite the similarities between horsemanship and flying, horsemanship doesn't"),
  (13932, "Drown in Sorrow affects only creatures on the battlefield at the time it resol"),
  (13933, "Each additional time The Chain Veil's last ability resolves will allow you to "),
  (13934, "Each attacking creature is a separate source of damage. For example, if two 3/"),
  (13935, "Each creature controlled by an opponent blocks only if it's able to do so as t"),
  (13936, "Each creature with lifelink dealing combat damage causes a separate life-gaini"),
  (13937, "Each creature your opponents control blocks if able, even if that creature was"),
  (13938, "Each of the Oaths is legendary: if you control more than one of any particular"),
  (13939, "Each token you create copies the original characteristics of the token it's co"),
  (13940, "Effects that modify a creature's power and/or toughness, such as the one creat"),
  (13941, "Efficient Construction's triggered ability resolves before the spell that caus"),
  (13942, "Emblems aren't permanents and can't be exiled or destroyed. Once you have an e"),
  (13943, "Entourage of Trest checks if you're the monarch only as blockers are declared."),
  (13944, "Equipped creatures attacking a planeswalker or battle won't cause Akiri's firs"),
  (13945, "Erebos's last ability can target the creature you'll sacrifice to pay its cost"),
  (13946, "Even if you control a particular Oath, you can cast another of that Oath to ta"),
  (13947, "Exalted abilities will resolve before blockers are declared."),
  (13948, "Exalted bonuses last until end of turn. If an effect creates an additional com"),
  (13949, "Exclude can target a creature spell that can't be countered. When Exclude reso"),
  (13950, "Face-down spells are creature spells, but they have mana value 0."),
  (13951, "Feast of Succession affects only creatures on the battlefield at the time it r"),
  (13952, "Flux Channeler's ability resolves before the spell that caused it to trigger. "),
  (13953, "For Oath of Teferi's second ability, you may activate the same ability of a pl"),
  (13954, "For each library, the search is complete only when you explicitly say it is. F"),
  (13955, "For the first ability, it doesn't matter whether the planeswalker is still on "),
  (13956, "Geode Golem's triggered ability triggers even if it's dealt lethal damage at t"),
  (13957, "Geode Golem's triggered ability triggers even if your commander isn't in the c"),
  (13958, "Gideon Jura's first ability applies during each combat phase of the affected p"),
  (13959, "Gideon Jura's first ability causes creatures to attack him if able. If, during"),
  (13960, "Gideon Jura's first ability doesn't lock in what it applies to. That's because"),
  (13961, "Gideon Jura's third ability causes him to become a creature with the creature "),
  (13962, "Guildless Commons will return itself to its owner's hand if you control no oth"),
  (13963, "Hamza's first ability affects only generic mana costs. It can't reduce the tot"),
  (13964, "Heart-Piercer Bow (not the equipped creature) is the source of the triggered a"),
  (13965, "Heliod can be the target of its own triggered ability."),
  (13966, "Heliod's triggered ability triggers just once for each life-gaining event, whe"),
  (13967, "Herald of the Pantheon can reduce alternative costs such as bestow costs."),
  (13968, "Herald of the Pantheon's first ability can't reduce the colored mana requireme"),
  (13969, "If Alharu has a +1/+1 counter on it and dies, its ability triggers for itself."),
  (13970, "If Anax dies at the same time as another nontoken creature you control, its ab"),
  (13971, "If Balan deals first-strike damage and then gains double strike (most likely b"),
  (13972, "If Bane of Bala Ged attacks a planeswalker, the defending player may exile tha"),
  (13973, "If Battle at the Helvault leaves the battlefield before its first or second ch"),
  (13974, "If Bloodspore Thrinax enters the battlefield at the same time as other creatur"),
  (13975, "If Blur Sliver leaves the battlefield during combat, any attacking Sliver crea"),
  (13976, "If Body Double copies a Vesuvan Shapeshifter which then copies another creatur"),
  (13977, "If Bonescythe Sliver leaves the battlefield after other Sliver creatures you c"),
  (13978, "If Cartographer's Hawk leaves the battlefield before its triggered ability res"),
  (13979, "If Chandra's last ability doesn't deal damage (most likely because the damage "),
  (13980, "If Cloudshredder Sliver leaves the battlefield during combat, any attacking Sl"),
  (13981, "If Custodi Squire is not on the battlefield when its ability resolves, the vot"),
  (13982, "If Gideon Jura becomes a creature due to his third ability, that doesn't count"),
  (13983, "If Gideon Jura becomes a creature, he may be affected by \"summoning sickness.\""),
  (13984, "If Judith dies at the same time as one or more other nontoken creatures you co"),
  (13985, "If Love Song of Night and Day's first chapter ability can't legally target an "),
  (13986, "If Mobilized District becomes a creature the same turn it enters the battlefie"),
  (13987, "If Omarthis, Ghostfire Initiate's last ability causes its controller to manife"),
  (13988, "If Shirei leaves the battlefield and returns to the battlefield after a creatu"),
  (13989, "If Sower of Discord is dealt lethal damage at the same time that one of the ch"),
  (13990, "If Sower of Discord's controller is dealt damage that causes them to lose the "),
  (13991, "If Striking Sliver leaves the battlefield after Sliver creatures you control h"),
  (13992, "If Teyo, Geometric Tactician's last ability and another similar effect disagre"),
  (13993, "If The Wanderer would be dealt lethal damage at the same time as you and/or ot"),
  (13994, "If Valduk leaves the battlefield after its ability has resolved, the tokens ar"),
  (13995, "If Valduk leaves the battlefield after its ability has triggered but before it"),
  (13996, "If X is 10 or more, the creature card you just put onto the battlefield will g"),
  (13997, "If Yisan isn't on the battlefield when its ability resolves, use the number of"),
  (13998, "If a Dragon you control enters the battlefield attacking, it won't cause The U"),
  (13999, "If a Human deals damage to you at the same time that Mikaeus is dealt lethal d"),
  (14000, "If a Sliver is dealt damage by multiple sources at once (such as by two creatu"),
  (14001, "If a Sliver leaves the battlefield before its enters-the-battlefield ability r"),
  (14002, "If a Sliver you control leaves the battlefield, only the card that particular "),
  (14003, "If a card copied by the token had any \"when [this permanent] enters the battle"),
  (14004, "If a card has {X} in its mana cost, X is zero when it's in any zone but the st"),
  (14005, "If a choice has no votes, it can't have the most votes. If all choices have ze"),
  (14006, "If a creature blocks two creatures, its combat damage is assigned to those cre"),
  (14007, "If a creature card in your library or graveyard has {X} in its mana cost, X is"),
  (14008, "If a creature card is put into your graveyard during your main phase and the s"),
  (14009, "If a creature controlled by the affected player can't attack Gideon Jura (beca"),
  (14010, "If a creature dying at the same time as Teysa (including Teysa itself dying) c"),
  (14011, "If a creature enters the battlefield under your control and gains haste, but t"),
  (14012, "If a creature has multiple instances of afflict, each triggers separately."),
  (14013, "If a creature is attacking a planeswalker, the controller of that planeswalker"),
  (14014, "If a creature is dealt lethal damage at the same time that you gain life, it c"),
  (14015, "If a creature you control with a +1/+1 counter on it dies at the same time as "),
  (14016, "If a green mana you produce has certain restrictions or riders associated with"),
  (14017, "If a non-Human creature you control without a +1/+1 counter dies at the same t"),
  (14018, "If a permanent has +1/+1 counters and -1/-1 counters on it, they're removed in"),
  (14019, "If a permanent you control is both a creature and a planeswalker, Ajani's seco"),
  (14020, "If a player attacks with more than one creature, that player chooses how to pa"),
  (14021, "If a spell has {X} in its mana cost, you must choose 0 as the value of X if yo"),
  (14022, "If a spell or ability causes you to put cards into your hand without specifica"),
  (14023, "If a spell or ability targets you, but not a permanent you control, you can't "),
  (14024, "If a spell targets Myriad Construct more than once, its last ability triggers "),
  (14025, "If an Aura is being put onto the battlefield at the same time as an enchantmen"),
  (14026, "If an artifact or creature has an ability allowing you to sacrifice it for man"),
  (14027, "If an effect allows you to cast a spell without paying its mana cost, you can'"),
  (14028, "If an effect instructs you to sacrifice a creature, and you control any creatu"),
  (14029, "If an effect puts cards into a player's hand without using the word \"draw\" at "),
  (14030, "If an effect takes a card Kaho exiled out of the exile zone, then you can't us"),
  (14031, "If an instant or sorcery spell you cast has {X} in its mana cost, you choose t"),
  (14032, "If an opponent sacrifices a nontoken permanent as part of paying the cost of a"),
  (14033, "If an opponent sacrifices an Aura, you'll choose what it enchants as you retur"),
  (14034, "If another creature dies at the same time as Murder of Crows, its last ability"),
  (14035, "If another player gains control of Kaho, that player may cast any of the cards"),
  (14036, "If any abilities trigger while players are shuffling cards into their library "),
  (14037, "If any triggered abilities do trigger during the process of ending the turn, t"),
  (14038, "If both your hand and graveyard are empty as Day's Undoing starts resolving, y"),
  (14039, "If each player has fewer than seven cards in their library as Magus of the Whe"),
  (14040, "If multiple effects modify how damage is dealt, the player being dealt damage "),
  (14041, "If no card of the chosen type is found before your library empties, you don't "),
  (14042, "If no player controls more lands than you do, you'll still search and shuffle "),
  (14043, "If one or more Saprolings you control die at the same time as Slimefoot, Slime"),
  (14044, "If one or more creatures you control die at the same time as Erebos, its trigg"),
  (14045, "If one player controls more than one Bonder's Ornament, that player draws just"),
  (14046, "If one player's creatures are exiled this way, that player repeats this proces"),
  (14047, "If tapping a land produces more than one type of mana, you choose one type tha"),
  (14048, "If the artifact affected by Vronos, Masked Inquisitor's last ability is attach"),
  (14049, "If the artifact affected by Vronos, Masked Inquisitor's last ability was alrea"),
  (14050, "If the artifact or creature put onto the battlefield with Nahiri's third abili"),
  (14051, "If the card draw from Jace's last ability is modified by a replacement effect,"),
  (14052, "If the card in exile isn't a creature card (perhaps because it was a land that"),
  (14053, "If the colorless spell has {X} in its mana cost, use the value chosen for X wh"),
  (14054, "If the controller of a creature exiled this way has no creature cards left in "),
  (14055, "If the copied permanent is copying something else (for example, if the copied "),
  (14056, "If the creature becomes an illegal target by the time Ravaging Blaze tries to "),
  (14057, "If the creature is already tapped, it just gains indestructible until end of t"),
  (14058, "If the creature type of a Sliver changes so it's no longer a Sliver, it will n"),
  (14059, "If the defending player controls only one permanent, that permanent will be ex"),
  (14060, "If the equipped creature isn't on the battlefield as the triggered ability res"),
  (14061, "If the exiled card is an Aura, that card's owner chooses what it will enchant "),
  (14062, "If the first ability returns an Aura card to the battlefield, you choose what "),
  (14063, "If the loyalty ability has -X in its cost, the copy uses the same value of X."),
  (14064, "If the mana cost of a card in your library includes {X}, X is considered to be"),
  (14065, "If the mana cost of the nonland card includes {X}, X is considered to be 0."),
  (14066, "If the mana produced by the land has any additional restrictions or riders, th"),
  (14067, "If the mana value of the drawn card is greater than Jace's loyalty, you remove"),
  (14068, "If the nonland card doesn't have a mana cost, its mana value is 0."),
  (14069, "If the permanent copied by the token had any \"when [this permanent] enters the"),
  (14070, "If the permanent was an Aura or an Equipment, it becomes unattached from whate"),
  (14071, "If the permanent you put onto the battlefield has an ability that triggers at "),
  (14072, "If the player has less than twenty cards in their library, exile all of them. "),
  (14073, "If the revealed card doesn't have an odd mana value or if that card does but y"),
  (14074, "If the sacrificed permanent that caused the second ability to trigger somehow "),
  (14075, "If the spell being copied has an X whose value was determined as it was cast ("),
  (14076, "If the spell being copied is modal (that is, it says \"Choose one —\" or the lik"),
  (14077, "If the spell or ability that's copied has an X whose value was determined as i"),
  (14078, "If the target creature is a legal target but can't be destroyed, most likely b"),
  (14079, "If the target creature is an illegal target by the time Blood Aspirant's last "),
  (14080, "If the target creature is an illegal target by the time Transmogrifying Wand's"),
  (14081, "If the target creature's power is greater than 2 as the first activated abilit"),
  (14082, "If the target creature's power is greater than X as Aryel's last ability tries"),
  (14083, "If the target enchantment you control leaves the battlefield or otherwise beco"),
  (14084, "If the third mode is chosen multiple times, each of those modes represents a s"),
  (14085, "If the top card of your library changes while you're casting a spell, playing "),
  (14086, "If there are additional costs to cast an enchantment spell, apply those before"),
  (14087, "If there's a cost associated with having a creature block and you choose for t"),
  (14088, "If there's an {X} in the mana cost of the card you discard, that X is 0. Any {"),
  (14089, "If there's no target for the triggered ability of Forebear's Blade, or if the "),
  (14090, "If two players each control an Alms Collector and a third player would draw tw"),
  (14091, "If two players each control an Alms Collector and an effect instructs them to "),
  (14092, "If two players' creatures are exiled this way, start with the player whose tur"),
  (14093, "If you activate Gideon Jura's third ability and then unpreventable damage is d"),
  (14094, "If you attack with multiple creatures, but then all but one are removed from c"),
  (14095, "If you can't cast a card, perhaps because there are no legal targets available"),
  (14096, "If you cast a card \"without paying its mana cost,\" you can't choose to cast it"),
  (14097, "If you cast a card \"without paying its mana cost,\" you can't choose to cast it"),
  (14098, "If you cast one Repeated Reverberation after another, you'll copy the second R"),
  (14099, "If you cast one creature spell from your graveyard and then have a new Karador"),
  (14100, "If you cast this spell by paying its entwine cost, you will be able to prolife"),
  (14101, "If you change the creature type of a Sliver you control so it's no longer a Sl"),
  (14102, "If you control Norn's Annex, your opponents can choose not to attack with a cr"),
  (14103, "If you control Teferi's emblem, the rule that says you can activate a loyalty "),
  (14104, "If you control The Chain Veil (from the Magic 2015 core set) and its activated"),
  (14105, "If you control four or more legendary permanents that are creatures and/or pla"),
  (14106, "If you control more than one legendary Sliver with the same name and the \"lege"),
  (14107, "If you control multiple Faerie Artisans, each one's ability only exiles tokens"),
  (14108, "If you control no planeswalkers as the last ability resolves, you won't scry a"),
  (14109, "If you copy a spell that has an adamant ability, no mana was spent to cast the"),
  (14110, "If you create a token that's a copy of Anax, its last ability triggers when it"),
  (14111, "If you declare exactly one creature as an attacker, each exalted ability on ea"),
  (14112, "If you don't control an Army, the Sliver Army token you create enters the batt"),
  (14113, "If you don't find a creature card with mana value X or less, creatures you con"),
  (14114, "If you don't sacrifice Myriad Construct as its last ability resolves (perhaps "),
  (14115, "If you find a noncreature artifact with Nahiri's third ability, it will still "),
  (14116, "If you leave a multiplayer game, your opponents keep any emblems Chandra gave "),
  (14117, "If you reselect which player or planeswalker an attacking creature is attackin"),
  (14118, "If you sacrifice a permanent as part of casting a spell or activating an abili"),
  (14119, "If you somehow control more than one Oath of Teferi, you won't be able to acti"),
  (14120, "If you somehow control two Teysas, a creature dying causes abilities to trigge"),
  (14121, "If you use this on a multi-card draw, each replaced draw is handled separately"),
  (14122, "If you win the flip, Boompile is destroyed along with all the other nonland pe"),
  (14123, "If you wish to cast the revealed card without paying its mana cost, you must c"),
  (14124, "If you wish to cast your commander without paying its mana cost, you must cast"),
  (14125, "If your library is empty, Abundance can prevent you from losing the game for b"),
  (14126, "If your life total is brought to 0 or less at the same time that nontoken crea"),
  (14127, "If, during a player's declare attackers step, a creature is tapped, is affecte"),
  (14128, "In a Two-Headed Giant game, Chandra's first ability grants an emblem to each o"),
  (14129, "In a Two-Headed Giant game, Serrated Scorpion's ability causes the opposing te"),
  (14130, "In a Two-Headed Giant game, a creature \"attacks alone\" if it's the only creatu"),
  (14131, "In a Two-Headed Giant game, creatures can attack planeswalkers your teammate c"),
  (14132, "In a multiplayer game, if the Sliver's owner leaves the game, the exiled card "),
  (14133, "In a multiplayer game, players may use any mutually agreeable method to determ"),
  (14134, "In some cases involving linked abilities, an ability requires information abou"),
  (14135, "In the rare case that you control multiple Army creatures (perhaps because you"),
  (14136, "Instant and sorcery cards with miracle allow a player to cast a card immediate"),
  (14137, "Interplanar Beacon's first ability resolves before the spell that caused it to"),
  (14138, "It doesn't matter how many cards are in your hand as the last ability resolves"),
  (14139, "It doesn't matter whose graveyard the permanent is put into, only that it was "),
  (14140, "Jace's first ability creates a delayed triggered ability that triggers wheneve"),
  (14141, "Judith's last ability triggers when Judith dies if it's not a token."),
  (14142, "Kaho's activated ability refers only to cards exiled by its triggered ability."),
  (14143, "Kozilek's triggered ability checks to see if you have fewer than seven cards i"),
  (14144, "Land cards exiled this way remain exiled."),
  (14145, "Loyal Unicorn's effect will prevent all combat damage that would be dealt to c"),
  (14146, "Melek doesn't affect the timing rules associated with when you can cast the ca"),
  (14147, "Melek's last ability will copy any instant or sorcery spell you cast from your"),
  (14148, "Mizzix's last ability can't reduce the amount of colored mana you pay for a sp"),
  (14149, "Mizzix's last ability doesn't change the mana cost or mana value of any spell."),
  (14150, "Multiple Norn's Annexes controlled by the same player will each impose a cost "),
  (14151, "Narset's second ability goes on the stack without a target. While that ability"),
  (14152, "Neither sacrificed creature can be the target of Whisper's ability."),
  (14153, "No player may take action between the time you reveal which creature card you'"),
  (14154, "Not of This World doesn't check whether the targets of the spell or ability it"),
  (14155, "Not of This World's first ability checks the current state of the targets of t"),
  (14156, "Not of This World's second ability checks the current state of the targets of "),
  (14157, "Note that if an Aura is returned to the battlefield this way, whatever the Aur"),
  (14158, "Omarthis, Ghostfire Initiate's second ability will trigger any time you put on"),
  (14159, "Once Loyal Unicorn's lieutenant ability has resolved while you control your co"),
  (14160, "Once Omnath leaves the battlefield, you have until the end of the current step"),
  (14161, "Once Sarkhan's first loyalty ability has resolved, each planeswalker you contr"),
  (14162, "Once Sparkshaper Visionary's ability has resolved, each of the chosen planeswa"),
  (14163, "Once Subira's last ability resolves, check to see if the delayed triggered abi"),
  (14164, "Once a creature with power 2 or less has been blocked, Subira's middle ability"),
  (14165, "Once a replacement effect has been applied to an event, it can't be applied ag"),
  (14166, "Once the ability resolves and the bonus is applied, that bonus won't change, e"),
  (14167, "Once the triggered ability resolves, the ability will continue until you eithe"),
  (14168, "Once you announce that you're activating Aryel's last ability, no player may t"),
  (14169, "Once you announce that you're casting a spell, players can't take action until"),
  (14170, "Once you announce you're casting a creature spell, no player may take actions "),
  (14171, "Once you begin to cast the spell, losing control of Karador won't affect the s"),
  (14172, "Only creatures you control when Predatory Rampage resolves will get +3/+3. Cre"),
  (14173, "Other than the casting restriction, the legendary supertype on a sorcery carri"),
  (14174, "Phyrexian Ingester will get bonuses based on the card's power and toughness in"),
  (14175, "Piles can be empty. If one of the piles is empty, you choose to put all the re"),
  (14176, "Playing a land from the top of your library counts as your land play for the t"),
  (14177, "Predatory Rampage doesn't force any creature to attack."),
  (14178, "Ravaging Blaze targets only the creature. It doesn't target any player, even i"),
  (14179, "Removing lore counters won't cause a previous chapter ability to trigger. If l"),
  (14180, "Repeated Reverberation's ability will copy any instant or sorcery spell or loy"),
  (14181, "Replacement effects that modify creatures of a certain type as they enter will"),
  (14182, "Reselecting which player or planeswalker a creature is attacking doesn't cause"),
  (14183, "Reselecting which player or planeswalker a creature is attacking ignores all r"),
  (14184, "Satyr Enchanter's triggered ability resolves before the spell that caused it t"),
  (14185, "Say you activate Gideon Jura's third ability, then an opponent gains control o"),
  (14186, "Scytheclaw's triggered ability triggers and resolves after combat damage is de"),
  (14187, "Several creatures with outlast also grant an ability to creatures you control "),
  (14188, "Shirei's ability can't return any creatures that died before Shirei entered th"),
  (14189, "Shirei's ability only triggers if the creature's power immediately before leav"),
  (14190, "Shirei's ability triggers if a creature you own with power 1 or less dies unde"),
  (14191, "Sidisi's last ability triggers any time creature cards are put into your grave"),
  (14192, "Sinew Sliver's ability does give itself +1/+1."),
  (14193, "Skittering Cicada's last ability resolves before the spell that caused it to t"),
  (14194, "Skittering Cicada's second ability applies only to casting spells. It does not"),
  (14195, "Slivers in this set affect only Sliver creatures you control. They don't grant"),
  (14196, "Some effects put creatures onto the battlefield attacking. Since those creatur"),
  (14197, "Sower of Discord's triggered ability causes the second player to lose life. Th"),
  (14198, "Spikeshot Goblin's power is determined as its ability resolves. If Spikeshot G"),
  (14199, "Sun Quan's ability affects Sun Quan itself."),
  (14200, "Supernatural Stamina's effect works only once. If the targeted creature dies a"),
  (14201, "Sythis, Harvest Hand's ability doesn't trigger when it is cast."),
  (14202, "Tapping Aryel to activate either of its abilities while it's attacking doesn't"),
  (14203, "Temur Battle Rage checks whether you control a creature with power 4 or greate"),
  (14204, "Teyo, Geometric Tactician's last ability affects only what players and planesw"),
  (14205, "Teyo, Geometric Tactician's last ability doesn't affect creatures that enter t"),
  (14206, "Teysa affects a creature's own \"when this creature dies\" triggered abilities a"),
  (14207, "Teysa's effect doesn't copy the triggered ability; it just causes the ability "),
  (14208, "The \"legend rule\" cares about legendary permanents with the exact same English"),
  (14209, "The \"legend rule\" checks the full names of legendary permanents. You can contr"),
  (14210, "The +1/+1 bonus that Mikaeus gives to other non-Human creatures you control is"),
  (14211, "The Construct token you're creating doesn't count towards X for the ability th"),
  (14212, "The Dwarf Berserker creature token enters the battlefield as a 2/1 creature. A"),
  (14213, "The Equipment that's unattached remains on the battlefield."),
  (14214, "The Sliver that enters the battlefield is the source of the ability that exile"),
  (14215, "The Ur-Dragon's triggered ability resolves after all attackers have been chose"),
  (14216, "The ability Harmonic Sliver grants itself triggers when it enters the battlefi"),
  (14217, "The ability granted by Spiteful Sliver will trigger even if the Sliver is deal"),
  (14218, "The ability of Chandra's emblem triggers at the beginning of the upkeep of the"),
  (14219, "The ability of Daretti's emblem will return the artifact card only if it's sti"),
  (14220, "The ability only applies while this card is on the battlefield."),
  (14221, "The ability that defines Anax's power works in all zones, not just the battlef"),
  (14222, "The card-drawing part of the effect is not optional. A player can't choose to "),
  (14223, "The cards are exiled face up. Casting the noncreature cards exiled this way fo"),
  (14224, "The chapter III ability doesn't target any of the tokens. You choose which one"),
  (14225, "The colorless creature card stays revealed until Calamity of the Titans leaves"),
  (14226, "The colorless creature card stays revealed until Titan's Presence leaves the s"),
  (14227, "The colorless creature card you reveal doesn't have to still be in your hand a"),
  (14228, "The colorless creature card you reveal doesn't have to still be in your hand a"),
  (14229, "The controller of each creature attacking you or a planeswalker you control pa"),
  (14230, "The controller of the Sliver that enters the battlefield controls the triggere"),
  (14231, "The copies made by Repeated Reverberation's ability are created on the stack, "),
  (14232, "The copies will have the same targets as the spell or ability they're copying "),
  (14233, "The copy of the loyalty ability resolves before the loyalty ability it's copyi"),
  (14234, "The cost to activate a creature's outlast ability includes the tap symbol ({T}"),
  (14235, "The creature put onto the battlefield by Chainer's activated ability is black "),
  (14236, "The defending player may block Tromokratis with each creature they control. If"),
  (14237, "The delayed triggered ability created by Leori's last ability, as well as the "),
  (14238, "The delayed triggered ability that makes you sacrifice the creatures will trig"),
  (14239, "The emblem created by Narset's last ability is colorless. The damage it deals "),
  (14240, "The emblem's ability doesn't consider who controls the source dealing damage t"),
  (14241, "The enchanted permanent loses any card types, subtypes, and colors it previous"),
  (14242, "The equipped creature can't be sacrificed for any reason. If an effect instruc"),
  (14243, "The exiled card returns to the battlefield immediately after the Sliver leaves"),
  (14244, "The exiled card will return even if the Sliver whose ability exiled it doesn't"),
  (14245, "The exiled card will return to the battlefield at the beginning of the next en"),
  (14246, "The exiled card will return to the battlefield under its owner's control."),
  (14247, "The first ability applies when this card is not on the battlefield. The second"),
  (14248, "The first ability only affects the declaration of attackers. If a creature is "),
  (14249, "The granted ability applies to any spell (including Aura spells), activated ab"),
  (14250, "The last ability will count any creature that died, no matter who controlled i"),
  (14251, "The legality of a spell's targets is checked only as that spell begins to reso"),
  (14252, "The mana generated by Renowned Weaponsmith's first ability can't be spent to a"),
  (14253, "The mana value of a spell doesn't change, even if it's been cast using an alte"),
  (14254, "The mana value of a split card is determined by the combined mana value of its"),
  (14255, "The mana value of a split card, such as a card with aftermath from the Amonkhe"),
  (14256, "The number of Equipment attached to Kemba is determined as the ability resolve"),
  (14257, "The number of creatures that have died that turn is checked as the last abilit"),
  (14258, "The permanents are exiled before blockers are chosen."),
  (14259, "The replacement effect of Chandra's last ability will exile the target creatur"),
  (14260, "The resulting artifact creature will be able to attack on your turn if it's be"),
  (14261, "The second ability is a state trigger. Once it triggers, it won't trigger agai"),
  (14262, "The second ability triggers whenever an opponent sacrifices a nontoken permane"),
  (14263, "The second loyalty ability you activate doesn't have to be the same as the fir"),
  (14264, "The spell or ability you target with Not of This World may have any number of "),
  (14265, "The token created by Jace's triggered ability doesn't have the legendary super"),
  (14266, "The token from Jace's triggered ability copies exactly what is printed on Jace"),
  (14267, "The token is a Zombie creature in addition to its other types and is black ins"),
  (14268, "The token is an artifact in addition to its other types. This is a copiable va"),
  (14269, "The tokens created by the myriad ability enter the battlefield tapped even tho"),
  (14270, "The trigger event doesn't have to specifically refer to \"creatures.\" In these "),
  (14271, "The two creatures that are put onto the battlefield are put onto the battlefie"),
  (14272, "The value of X is calculated as Tuya Bearclaw's ability resolves. If you contr"),
  (14273, "The value of X is determined as Commodore Guff's third ability resolves."),
  (14274, "The value of X is determined as Oreskos Explorer's triggered ability resolves."),
  (14275, "The value of X is determined only as Oviya Pashiri's last ability resolves. Th"),
  (14276, "This card is put directly into your hand. It is not drawn."),
  (14277, "This card's controller controls the triggered ability, but the controller of t"),
  (14278, "This replacement effect replaces the draw, so nothing that triggers on a draw "),
  (14279, "To activate the last ability, there must be a legal target: a spell on the sta"),
  (14280, "To amass Slivers 2, if you don't control an Army creature, create a 0/0 black "),
  (14281, "To determine the total cost of a spell, start with the mana cost or alternativ"),
  (14282, "To determine the total cost of a spell, start with the mana cost or alternativ"),
  (14283, "To determine whether a player is instructed to draw multiple once or instructe"),
  (14284, "To determine whether you create two tokens, check the power of the creature th"),
  (14285, "To draw cards equal to the difference, first determine how many cards you'll d"),
  (14286, "To proliferate, you can choose any permanent that has a counter, including one"),
  (14287, "Treat Body Double as though it were the chosen card entering. Any \"As this car"),
  (14288, "Tromokratis (like all attacking and blocking creatures) remains an attacking o"),
  (14289, "Ulamog's first ability resolves independently of Ulamog once they've both been"),
  (14290, "Unless the effect that creates a token specifies a different name, the name of"),
  (14291, "Unlike with cards like Quicksilver Elemental, the costs of the activated abili"),
  (14292, "Use the characteristics of each permanent as it returns to the battlefield to "),
  (14293, "Use the equipped creature's power as the triggered ability resolves to determi"),
  (14294, "Valduk counts all Auras and Equipment attached to it, not only Auras and Equip"),
  (14295, "Vronos, Masked Inquisitor's last ability causes the target artifact to lose an"),
  (14296, "Vronos, Masked Inquisitor's last ability doesn't remove any abilities the targ"),
  (14297, "When Constricting Sliver enters the battlefield, the ability it gives itself w"),
  (14298, "When casting a card this way, ignore timing restrictions based on the card's t"),
  (14299, "When resolving Jace's third ability, you search each player's library (includi"),
  (14300, "When the ability resolves, it counts the number of times that same ability fro"),
  (14301, "When the last ability resolves, it creates a copy of the spell. You control th"),
  (14302, "When the second ability resolves, Endrek Sahr will be sacrificed regardless of"),
  (14303, "When the second ability resolves, you must return the card to the battlefield,"),
  (14304, "When using improvise to cast a spell with {X} in its mana cost, first choose t"),
  (14305, "While playing with the top card of your library revealed, if you draw multiple"),
  (14306, "While proliferating, if you choose a permanent or player with multiple kinds o"),
  (14307, "While resolving Erebos's triggered ability, you can't pay more than 2 life to "),
  (14308, "While resolving Jace's last ability, you must reveal the card before it's mixe"),
  (14309, "While resolving Myrsmith's ability, you can't pay more than {1} to get more th"),
  (14310, "While the \"legend rule\" doesn't apply to Slivers you control, you can control "),
  (14311, "Whisper can be one of the creatures sacrificed to activate its ability."),
  (14312, "You can activate Nahiri's first ability with no intention of discarding a card"),
  (14313, "You can activate Subira's last ability if your hand is empty. You simply disca"),
  (14314, "You can activate the middle ability targeting a legendary creature that's alre"),
  (14315, "You can cast Feast of Succession to become the monarch while no creatures are "),
  (14316, "You can control one legendary Jace, Mirror Mage in addition to any number of n"),
  (14317, "You can decide that a creature won't block."),
  (14318, "You can discard a card even if Narset leaves the battlefield before her middle"),
  (14319, "You can keep unspent green mana indefinitely while Omnath is on the battlefiel"),
  (14320, "You can tap any untapped Knights you control, including ones you haven't contr"),
  (14321, "You can tap any untapped white creatures you control to pay for Battle Screech"),
  (14322, "You can't cast Divergent Transformations without two target creatures. If a ta"),
  (14323, "You can't cast an Aura with \"enchant creature\" targeting Cacophony Unleashed u"),
  (14324, "You can't choose \"artifact\" or \"colorless\" as Shelter asks you to choose a col"),
  (14325, "You can't choose more modes for Vindictive Lich's triggered ability than you h"),
  (14326, "You can't do anything in between drawing a card and discarding a card, includi"),
  (14327, "You can't play any land cards exiled with Narset."),
  (14328, "You can't try to attach an Aura or Equipment to Heavenly Blademaster if that A"),
  (14329, "You cast the cards by putting them on the stack one at a time, choosing modes,"),
  (14330, "You choose an opponent while Sandstone Oracle's ability is resolving. No playe"),
  (14331, "You choose the creature type as Crippling Fear resolves, and then creatures no"),
  (14332, "You choose the target for Dread Return before paying any of its costs, so it's"),
  (14333, "You choose which Equipment to unattach as Akiri's second ability resolves. Una"),
  (14334, "You choose which artifact to sacrifice as the second ability resolves. You mus"),
  (14335, "You create just one Spirit token, not one for each +1/+1 counter that was on t"),
  (14336, "You decide whether to pay {2} as the enters-the-battlefield ability resolves. "),
  (14337, "You determine which creature to put counters on as the spell or ability that i"),
  (14338, "You determine which creature to put counters on as the spell or ability that i"),
  (14339, "You do not have to find a plains or forest card if you do not want to."),
  (14340, "You don't attach any Auras or Equipment until Heavenly Blademaster's triggered"),
  (14341, "You don't choose an opponent to determine how many suspect counters are placed"),
  (14342, "You don't have to choose a card to copy. If you don't, Body Double enters as a"),
  (14343, "You don't have to choose a mode for each opponent. For example, you could make"),
  (14344, "You don't reveal the card to your opponent."),
  (14345, "You draw a card and discard a card all while Looter il-Kor's ability is resolv"),
  (14346, "You draw a card and discard a card while Windrider Wizard's last ability is re"),
  (14347, "You draw one card for each Dragon you controlled that attacked, even if some o"),
  (14348, "You finish casting a spell, including paying its costs, before Mizzix's first "),
  (14349, "You flip a coin as Boompile's ability resolves. No player may take actions bet"),
  (14350, "You get the bonus only the third time the ability resolves. You won't get the "),
  (14351, "You may activate the first ability with no targets. If you do, you simply put "),
  (14352, "You may cast Portal Mage outside of a declare attackers step. If Portal Mage e"),
  (14353, "You may choose Pollenbright Druid as the target of its own ability."),
  (14354, "You may choose to discard zero cards as the first ability resolves. In that ca"),
  (14355, "You may choose yourself."),
  (14356, "You may only put one permanent card from your hand onto the battlefield, no ma"),
  (14357, "You must choose an existing creature type, such as Fish or Artificer. You can'"),
  (14358, "You must choose an existing planeswalker type, such as Chandra or Guff."),
  (14359, "You must choose two different players. You can be one of those players."),
  (14360, "You must pay all costs and follow all normal timing rules for cards played thi"),
  (14361, "You must pay all costs and follow all normal timing rules for cards played wit"),
  (14362, "You pick a card on resolution."),
  (14363, "You pick one of your opponents when Jace's second ability resolves. The abilit"),
  (14364, "You still pay all costs for that spell, including additional costs. You may al"),
  (14365, "Your opponent still chooses which attacking creature each creature they contro")
]).isNone

end Mtg.Engine.CmmRulingTests.Part1

namespace Mtg.Engine.CmmRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def cmmMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def cmmMain3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfCmm (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErrCmm {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def setMonarchCmm (g : Game) (p : PlayerId) : Game :=
  { g with players := g.players.map fun pl => { pl with isMonarch := pl.id == p } }

private def hasInHandCmm (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.player p).hand.any fun oid => (g.findObject? oid).any (fun o => g.name o == nm)

private def setLibraryTopCmm (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
  let gClear := { g with
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }
  cards.reverse.foldl (fun acc c => addToLibraryTop acc c p) gClear

private def addPlaneswalkerCmm (g : Game) (c : CardDef) (p : PlayerId) : Game :=
  let g1 := addPermanent g c p p
  let loy := c.loyalty.getD 0
  if loy == 0 then g1
  else
    let id := g1.battlefield.back!.id
    { g1 with objects := g1.objects.map fun o =>
      if o.id == id then { o with status := { o.status with counters := CounterBag.set o.status.counters .loyalty loy.toNat } } else o }

private def setLoyaltyCmm (g : Game) (oid : ObjectId) (n : Nat) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.id == oid then { o with status := { o.status with counters := CounterBag.set o.status.counters .loyalty n } } else o }

private def nextTurnMainCmm (g : Game) : Game :=
  skipTo (skipTo g .end 50) .precombatMain 50

private def testZeroFourCmm : CardDef :=
  fromOracle [
    "Wall ZeroFour CMM",
    "{1}{W}",
    "Creature — Wall",
    "0/4"
  ]

private def testSevenThreeCmm : CardDef :=
  fromOracle [
    "Glass Giant CMM",
    "{3}{R}",
    "Creature — Giant",
    "7/3"
  ]

private def testBigTramplerCmm : CardDef :=
  fromOracle [
    "Mega Trampler CMM",
    "{5}{G}",
    "Creature — Wurm",
    "9/9",
    "Trample"
  ]

private def testMinusFourCmm : CardDef :=
  fromOracle [
    "Shrink Toughness CMM",
    "{B}",
    "Instant",
    "Target creature gets -0/-4 until end of turn."
  ]

private def testDivinationCmm : CardDef :=
  fromOracle [
    "Study Two CMM",
    "{2}{U}",
    "Sorcery",
    "Draw two cards."
  ]

private def testCantripCmm : CardDef :=
  fromOracle [
    "Study One CMM",
    "{U}",
    "Sorcery",
    "Draw a card."
  ]

private def testThoughtReflectionCmm : CardDef :=
  fromOracle [
    "Double Draw Ench CMM",
    "{4}{U}",
    "Enchantment",
    "If you would draw a card, draw two cards instead."
  ]

private def testDredgeCmm : CardDef :=
  fromOracle [
    "Grave Dredger CMM",
    "{1}{G}",
    "Creature — Plant",
    "1/1",
    "Dredge 2"
  ]

private def testHasteBearCmm : CardDef :=
  fromOracle [
    "Swift Runner CMM",
    "{1}{R}",
    "Creature — Goblin",
    "2/2",
    "Haste"
  ]

private def testSevenDropColorlessCmm : CardDef :=
  fromOracle [
    "Seven Golem CMM",
    "{7}",
    "Artifact Creature — Golem",
    "7/7"
  ]

private def testFourDropColorlessCmm : CardDef :=
  fromOracle [
    "Four Golem CMM",
    "{4}",
    "Artifact Creature — Golem",
    "4/4"
  ]

private def testVanillaEnchCmm : CardDef :=
  fromOracle [
    "Plain Ward CMM",
    "{1}{W}",
    "Enchantment"
  ]

private def testNaturalizeCmm : CardDef :=
  fromOracle [
    "Break Ench CMM",
    "{1}{G}",
    "Instant",
    "Destroy target enchantment."
  ]

private def testOnePingCmm : CardDef :=
  fromOracle [
    "Tiny Ping CMM",
    "{R}",
    "Instant",
    "Tiny Ping CMM deals 1 damage to any target."
  ]

private def testGoblinCmm : CardDef :=
  fromOracle [
    "Red Goblin CMM",
    "{R}",
    "Creature — Goblin",
    "1/1"
  ]

private def testElfCmm : CardDef :=
  fromOracle [
    "Green Elf CMM",
    "{G}",
    "Creature — Elf",
    "1/1"
  ]

private def testFiveDropSpellCmm : CardDef :=
  fromOracle [
    "Five Drop Beast CMM",
    "{4}{G}",
    "Creature — Beast",
    "5/5"
  ]

private def testSimplePwCmm : CardDef :=
  fromOracle [
    "Simple Jace CMM",
    "{2}{U}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 3",
    "+1: You gain 1 life."
  ]

private def testSacOutletCmm : CardDef :=
  fromOracle [
    "Sac Altar CMM",
    "{1}",
    "Artifact",
    "Sacrifice a creature: You gain 1 life."
  ]

private def testUntapArtCmm : CardDef :=
  fromOracle [
    "Untapper Key CMM",
    "{1}",
    "Artifact",
    "{T}: Untap target artifact."
  ]

/-! ### 1. Zilortha, Strength Incarnate (13862, 13863, 13892, 13904) -/

#guard
  let g0 := readyBfCmm (addPermanent (addPermanent (addPermanent (addPermanent cmmMain
    zilorthaStrengthIncarnate ⟨0⟩ ⟨0⟩) testSevenThreeCmm ⟨0⟩ ⟨0⟩) testZeroFourCmm ⟨0⟩ ⟨0⟩) testSacOutletCmm ⟨0⟩ ⟨0⟩)
  let g0 := withRedMana (withBlackMana (addToHand (addToHand (addToHand g0 lightningBolt ⟨0⟩) testOnePingCmm ⟨0⟩) testMinusFourCmm ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  -- Ruling 13862: 0/4 Wall survives with 0 damage under Zilortha.
  let wallStillAlive0 := onBattlefield g0 "Wall ZeroFour CMM"
  -- Deal 3 damage to 7/3 Glass Giant -> survives under Zilortha (3 < 7 power)!
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let giant := namedPermanent g0 "Glass Giant CMM"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 15
  let giantSurvives3 := onBattlefield g1 "Glass Giant CMM" && (g1.object! giant.id).status.damage == 3
  -- Ruling 13862: Deal 1 damage to 0/4 Wall -> dies immediately under Zilortha (1 ≥ 0 power and damage > 0)!
  let ping := handCardNamed g1 ⟨0⟩ "Tiny Ping CMM"
  let wall := namedPermanent g1 "Wall ZeroFour CMM"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast ping.id)) ⟨0⟩ (.target (.permanent wall.id))) ⟨0⟩ .pay) 15
  let wallDiesAt1 := !onBattlefield g2 "Wall ZeroFour CMM"
  -- Ruling 13904: Sacrifice Zilortha -> marked 3 damage on 7/3 Giant now becomes lethal vs toughness 3!
  let altar := namedPermanent g2 "Sac Altar CMM"
  let zil := namedPermanent g2 "Zilortha, Strength Incarnate"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate altar.id 0)) ⟨0⟩ (.choosePermanents #[zil.id])) 15
  let giantDiesWhenZilLeaves := !onBattlefield g3 "Glass Giant CMM"
  -- Ruling 13863: 0 toughness still dies to CR 704.5f even with 7 power under Zilortha!
  let gT0 := addPermanent (addPermanent cmmMain zilorthaStrengthIncarnate ⟨0⟩ ⟨0⟩) testSevenThreeCmm ⟨0⟩ ⟨0⟩
  let gT0 := withBlackMana (addToHand gT0 testMinusFourCmm ⟨0⟩) ⟨0⟩ 1
  let shrink := handCardNamed gT0 ⟨0⟩ "Shrink Toughness CMM"
  let giantT := namedPermanent gT0 "Glass Giant CMM"
  let gT1 := Idle.settle (mustApply (mustApply (mustApply gT0 ⟨0⟩ (.cast shrink.id)) ⟨0⟩ (.target (.permanent giantT.id))) ⟨0⟩ .pay) 15
  let zeroToughStillDies := !onBattlefield gT1 "Glass Giant CMM"
  -- Ruling 13892: Trample 9/9 attacker blocked by P1's 7/3 under P1's Zilortha assigns 7 to blocker, only 2 tramples over!
  let gTr0 := readyBfCmm (addPermanent (addPermanent (addPermanent cmmMain
    testBigTramplerCmm ⟨0⟩ ⟨0⟩) zilorthaStrengthIncarnate ⟨1⟩ ⟨1⟩) testSevenThreeCmm ⟨1⟩ ⟨1⟩)
  let wurm := namedPermanent gTr0 "Mega Trampler CMM"
  let blk := namedPermanent gTr0 "Glass Giant CMM"
  let gTr1 := skipToPending gTr0 .declareAttackers 15
  let gTr2 := skipToPending (mustApply gTr1 ⟨0⟩ (.declareAttackers #[wurm.id])) .declareBlockers 15
  let gTr3 := skipTo (mustApply gTr2 ⟨1⟩ (.declareBlockers #[(blk.id, wurm.id)])) .postcombatMain 30
  let trampleUsesPower := (gTr3.player ⟨1⟩).life == 18
  wallStillAlive0 && giantSurvives3 && wallDiesAt1 && giantDiesWhenZilLeaves &&
    zeroToughStillDies && trampleUsesPower

/-! ### 2. Alms Collector (13881, 14029, 14090, 14091, 14165, 14283) -/

#guard
  -- 2a. Opponent casts Draw 2 -> replaced with opponent draws 1 AND Alms Collector's controller draws 1!
  let g0 := addPermanent cmmMain almsCollector ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (addToHand (addToHand g0 testDivinationCmm ⟨0⟩) testCantripCmm ⟨0⟩) ⟨0⟩ 5
  let divCard := handCardNamed g0 ⟨0⟩ "Study Two CMM"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast divCard.id)) ⟨0⟩ .pay) 20
  let replacedTwoDraw := (g1.player ⟨0⟩).hand.size == 2 && (g1.player ⟨1⟩).hand.size == 1
  -- 2b. Single-card draw is NOT replaced!
  let canCard := handCardNamed g1 ⟨0⟩ "Study One CMM"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast canCard.id)) ⟨0⟩ .pay) 20
  let singleDrawUntouched := (g2.player ⟨0⟩).hand.size == 2 && (g2.player ⟨1⟩).hand.size == 1
  -- 2c. Thought Reflection (opponent) + Alms Collector (P1): P0 draws 1 -> doubled to 2 -> replaced by Alms Collector
  --     into 1+1 (and Thought Reflection doubles P0's 1? No, Thought Reflection already applied once to this event!
  --     So P0 draws 1 and P1 draws 1, without re-triggering Alms Collector or Thought Reflection!).
  let gTR0 := addPermanent (addPermanent cmmMain testThoughtReflectionCmm ⟨0⟩ ⟨0⟩) almsCollector ⟨1⟩ ⟨1⟩
  let gTR0 := withBlueMana (addToHand gTR0 testCantripCmm ⟨0⟩) ⟨0⟩ 1
  let canTR := handCardNamed gTR0 ⟨0⟩ "Study One CMM"
  let gTR1 := Idle.settle (mustApply (mustApply gTR0 ⟨0⟩ (.cast canTR.id)) ⟨0⟩ .pay) 20
  let trPlusAlms := (gTR1.player ⟨0⟩).hand.size == 1 && (gTR1.player ⟨1⟩).hand.size == 1
  -- 2d. 3-player CR 616.1: P1 and P2 BOTH control Alms Collector; P0 casts Draw 2 -> P0 chooses which applies!
  let g3p0 := addPermanent (addPermanent cmmMain3p almsCollector ⟨1⟩ ⟨1⟩) almsCollector ⟨2⟩ ⟨2⟩
  let g3p0 := withBlueMana (addToHand g3p0 testDivinationCmm ⟨0⟩) ⟨0⟩ 3
  let div3 := handCardNamed g3p0 ⟨0⟩ "Study Two CMM"
  let g3p1 := passBoth (mustApply (mustApply g3p0 ⟨0⟩ (.cast div3.id)) ⟨0⟩ .pay)
  let g3p1 := if g3p1.pending == .none then mustApply g3p1 ⟨2⟩ .pass else g3p1
  let prompted3p := match g3p1.pending with | .chooseReplacement p choices => p == ⟨0⟩ && choices.size == 2 | _ => false
  let g3p2 := match g3p1.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (rid : ReplacementId) => rid.player == some (⟨2⟩ : PlayerId)) with
      | some rid => Idle.settle (mustApply g3p1 p (.chooseReplacement rid)) 20
      | none => g3p1
    | _ => g3p1
  let chosenP2Draws := (g3p2.player ⟨0⟩).hand.size == 1 && (g3p2.player ⟨1⟩).hand.size == 0 && (g3p2.player ⟨2⟩).hand.size == 1
  replacedTwoDraw && singleDrawUntouched && trPlusAlms && prompted3p && chosenP2Draws

/-! ### 3. Sower of Discord (13989, 13990, 14197, 14359) -/

#guard
  -- 3a. 2-player: auto-chooses both players; Shock to P1 also causes P0 to lose 2 life!
  let g0 := withBlackMana (withRedMana (addToHand (addToHand cmmMain sowerOfDiscord ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 6
  let sower := handCardNamed g0 ⟨0⟩ "Sower of Discord"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sower.id)) ⟨0⟩ .pay) 20
  let sowerBf := namedPermanent g1 "Sower of Discord"
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 20
  let twoPlayerOk := sowerBf.status.chosenPlayer == some ⟨0⟩ &&
    sowerBf.status.secondChosenPlayer == some ⟨1⟩ &&
    (g2.player ⟨1⟩).life == 18 && (g2.player ⟨0⟩).life == 18
  -- 3b. 3-player: prompts chooseReplacement with 3 unordered distinct pairs; choosing (P1, P2) links P1 & P2 only!
  let g3p0 := withBlackMana (withRedMana (addToHand (addToHand cmmMain3p sowerOfDiscord ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 6
  let sower3 := handCardNamed g3p0 ⟨0⟩ "Sower of Discord"
  let g3p1 := mustApply (passBoth (mustApply (mustApply g3p0 ⟨0⟩ (.cast sower3.id)) ⟨0⟩ .pay)) ⟨2⟩ .pass
  let threePairsPrompt := match g3p1.pending with | .chooseReplacement p cs => p == ⟨0⟩ && cs.size == 3 | _ => false
  let g3p2 := match g3p1.pending with
    | .chooseReplacement p cs =>
      match cs.find? (fun rid => rid.kind == .asEntersChooseTwoPlayers ⟨1⟩ ⟨2⟩) with
      | some rid => Idle.settle (mustApply g3p1 p (.chooseReplacement rid)) 20
      | none => g3p1
    | _ => g3p1
  let sh3 := handCardNamed g3p2 ⟨0⟩ "Shock"
  let g3p3 := Idle.settle (mustApply (mustApply (mustApply g3p2 ⟨0⟩ (.cast sh3.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  let threePlayerOk := (g3p3.player ⟨0⟩).life == 20 && (g3p3.player ⟨1⟩).life == 18 && (g3p3.player ⟨2⟩).life == 18
  twoPlayerOk && threePairsPrompt && threePlayerOk

/-! ### 4. Gideon Jura (13958, 13959, 13960, 13982, 14009) -/

#guard
  let g0 := addPlaneswalkerCmm cmmMain gideonJura ⟨0⟩
  let g0 := addToHand g0 testHasteBearCmm ⟨1⟩
  let gid := namedPermanent g0 "Gideon Jura"
  -- Activate Gideon +2 targeting P1.
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate gid.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let gidLoyalty8 := (g1.object! gid.id).status.loyaltyCounters == 8
  -- Advance to P1's precombatMain and cast Swift Runner (Haste) on P1's turn!
  let g2 := withRedMana (nextTurnMainCmm g1) ⟨1⟩ 2
  let runner := handCardNamed g2 ⟨1⟩ "Swift Runner CMM"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨1⟩ (.cast runner.id)) ⟨1⟩ .pay) 20
  let runnerBf := namedPermanent g3 "Swift Runner CMM"
  let g4 := skipToPending g3 .declareAttackers 15
  -- Declaring no attackers or attacking P0 must be rejected; attacking Gideon Jura must succeed!
  let cantSkipAtk := isErrCmm (g4.apply ⟨1⟩ (.declareAttackers #[]))
  let cantAtkPlayer := isErrCmm (g4.apply ⟨1⟩ (.declareAttackers #[runnerBf.id]))
  let canAtkGideon := (g4.apply ⟨1⟩ (.declareAttackers #[runnerBf.id] (planeswalkers := #[some gid.id]))).isOk
  -- Gideon 0: animates into 6/6 Human Soldier creature and prevents all damage to him this turn!
  let gA0 := addPlaneswalkerCmm cmmMain gideonJura ⟨0⟩
  let gA0 := withRedMana (addToHand gA0 lightningBolt ⟨1⟩) ⟨1⟩ 1
  let gidA := namedPermanent gA0 "Gideon Jura"
  let gA1 := Idle.settle (mustApply gA0 ⟨0⟩ (.activate gidA.id 2)) 15
  let isAnimated := gA1.isCreature (gA1.object! gidA.id) && gA1.power (gA1.object! gidA.id) == 6 && gA1.toughness (gA1.object! gidA.id) == 6
  let gA2 := mustApply gA1 ⟨0⟩ .pass
  let boltA := handCardNamed gA2 ⟨1⟩ "Lightning Bolt"
  let gA3 := Idle.settle (mustApply (mustApply (mustApply gA2 ⟨1⟩ (.cast boltA.id)) ⟨1⟩ (.target (.permanent gidA.id))) ⟨1⟩ .pay) 20
  let dmgPrevented := (gA3.object! gidA.id).status.loyaltyCounters == 6 && (gA3.object! gidA.id).status.damage == 0
  gidLoyalty8 && cantSkipAtk && cantAtkPlayer && canAtkGideon && isAnimated && dmgPrevented

/-! ### 5. Oath of Teferi, The Chain Veil, & Teferi, Temporal Archmage emblem -/

#guard
  -- 5a. Oath of Teferi: 2 loyalty activations allowed, 3rd rejected; 2 Oaths do NOT stack to 3!
  let gO0 := addPlaneswalkerCmm (addPermanent (addPermanent cmmMain oathOfTeferi ⟨0⟩ ⟨0⟩) oathOfTeferi ⟨0⟩ ⟨0⟩) testSimplePwCmm ⟨0⟩
  let pw := namedPermanent gO0 "Simple Jace CMM"
  let gO1 := Idle.settle (mustApply gO0 ⟨0⟩ (.activate pw.id 0)) 15
  let gO2 := Idle.settle (mustApply gO1 ⟨0⟩ (.activate pw.id 0)) 15
  let thirdRejectedWith2Oaths := isErrCmm (gO2.apply ⟨0⟩ (.activate pw.id 0))
  -- 5b. The Chain Veil: applies even to planeswalkers entering LATER that turn (13906), and stacks cumulatively (13933)!
  let gV0 := addPermanent (addPermanent cmmMain theChainVeil ⟨0⟩ ⟨0⟩) testUntapArtCmm ⟨0⟩ ⟨0⟩
  let gV0 := withBlueMana (gV0.addMana ⟨0⟩ .colorless 8) ⟨0⟩ 3
  let gV0 := addToHand gV0 testSimplePwCmm ⟨0⟩
  let veil := namedPermanent gV0 "The Chain Veil"
  let key := namedPermanent gV0 "Untapper Key CMM"
  let gV1 := Idle.settle (mustApply (mustApply gV0 ⟨0⟩ (.activate veil.id 0)) ⟨0⟩ .pay) 15
  let gV2 := Idle.settle (mustApply (mustApply gV1 ⟨0⟩ (.activate key.id 0)) ⟨0⟩ (.target (.permanent veil.id))) 15
  let gV3 := Idle.settle (mustApply (mustApply gV2 ⟨0⟩ (.activate veil.id 0)) ⟨0⟩ .pay) 15
  -- Now cast Simple Jace AFTER both Chain Veil activations -> can activate 3 times!
  let pwCard := handCardNamed gV3 ⟨0⟩ "Simple Jace CMM"
  let gV4 := Idle.settle (mustApply (mustApply gV3 ⟨0⟩ (.cast pwCard.id)) ⟨0⟩ .pay) 15
  let pwV := namedPermanent gV4 "Simple Jace CMM"
  let gV5 := Idle.settle (mustApply gV4 ⟨0⟩ (.activate pwV.id 0)) 15
  let gV6 := Idle.settle (mustApply gV5 ⟨0⟩ (.activate pwV.id 0)) 15
  let gV7 := Idle.settle (mustApply gV6 ⟨0⟩ (.activate pwV.id 0)) 15
  let fourthRejected := isErrCmm (gV7.apply ⟨0⟩ (.activate pwV.id 0))
  let veilThreeTimes := (gV7.player ⟨0⟩).life == 23 && fourthRejected
  -- 5c. Teferi, Temporal Archmage -10 emblem: instant-speed loyalty activation on opponent's turn!
  let gT0 := addPlaneswalkerCmm (addPlaneswalkerCmm cmmMain teferiTemporalArchmage ⟨0⟩) testSimplePwCmm ⟨0⟩
  let tef := namedPermanent gT0 "Teferi, Temporal Archmage"
  let gT0 := setLoyaltyCmm gT0 tef.id 10
  let gT1 := Idle.settle (mustApply gT0 ⟨0⟩ (.activate tef.id 2)) 15
  -- Advance to P1's precombatMain and have P1 pass priority to P0.
  let gT2 := mustApply (nextTurnMainCmm gT1) ⟨1⟩ .pass
  let pwT := namedPermanent gT2 "Simple Jace CMM"
  let gT3 := Idle.settle (mustApply gT2 ⟨0⟩ (.activate pwT.id 0)) 15
  let instantLoyaltyWorks := (gT3.player ⟨0⟩).life == 21
  (gO2.player ⟨0⟩).life == 22 && thirdRejectedWith2Oaths && veilThreeTimes && instantLoyaltyWorks

/-! ### 6. Zhulodok, Void Gorger (14169, 14254): double cascade on MV ≥ 7 colorless from hand -/

#guard
  let g0 := addPermanent cmmMain zhulodokVoidGorger ⟨0⟩ ⟨0⟩
  let g0 := setLibraryTopCmm g0 ⟨0⟩ #[grizzlyBears, testElfCmm, mountain]
  let g0 := (addToHand (addToHand g0 testSevenDropColorlessCmm ⟨0⟩) testFourDropColorlessCmm ⟨0⟩).addMana ⟨0⟩ .colorless 11
  -- Cast MV 4 colorless spell -> NO cascade triggers!
  let fourG := handCardNamed g0 ⟨0⟩ "Four Golem CMM"
  let gFour := mustApply (mustApply g0 ⟨0⟩ (.cast fourG.id)) ⟨0⟩ .pay
  let noCascadeOn4 := gFour.stack.size == 1
  -- Cast MV 7 colorless spell from hand -> TWO cascade triggers on stack (total stack size 3)!
  let sevenG := handCardNamed g0 ⟨0⟩ "Seven Golem CMM"
  let gSeven := mustApply (mustApply g0 ⟨0⟩ (.cast sevenG.id)) ⟨0⟩ .pay
  let doubleCascadeOn7 := gSeven.stack.size == 3
  noCascadeOn4 && doubleCascadeOn7

/-! ### 7. Tromokratis (14236, 14288): conditional hexproof & all-or-nothing blocking -/

#guard
  let g0 := readyBfCmm (addPermanent (addPermanent (addPermanent cmmMain
    tromokratis ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) testElfCmm ⟨1⟩ ⟨1⟩)
  let g0 := withRedMana (addToHand g0 shock ⟨1⟩) ⟨1⟩ 1
  let tromo := namedPermanent g0 "Tromokratis"
  let bear := namedPermanent g0 "Grizzly Bears"
  let elf := namedPermanent g0 "Green Elf CMM"
  -- Outside combat: Tromokratis has hexproof -> P1's Shock cannot target it!
  let gPri := mustApply g0 ⟨0⟩ .pass
  let sh1 := handCardNamed gPri ⟨1⟩ "Shock"
  let gShStart := mustApply gPri ⟨1⟩ (.cast sh1.id)
  let hexproofOutsideCombat := isErrCmm (gShStart.apply ⟨1⟩ (.target (.permanent tromo.id)))
  -- Attacking: Tromokratis loses hexproof and can't be blocked unless ALL defending creatures block it!
  let gAtk1 := skipToPending g0 .declareAttackers 15
  let gAtk2 := mustApply gAtk1 ⟨0⟩ (.declareAttackers #[tromo.id])
  -- P1 can now legally target attacking Tromokratis with Shock!
  let gAtkP1 := mustApply gAtk2 ⟨0⟩ .pass
  let sh2 := handCardNamed gAtkP1 ⟨1⟩ "Shock"
  let canTargetAttacking := (mustApply gAtkP1 ⟨1⟩ (.cast sh2.id) |>.apply ⟨1⟩ (.target (.permanent tromo.id))).isOk
  -- Advance to declare blockers: blocking with only 1 of 2 creatures rejected; blocking with BOTH accepted; unblocked accepted!
  let gBlk := skipToPending gAtk2 .declareBlockers 15
  let partialBlockRejected := isErrCmm (gBlk.apply ⟨1⟩ (.declareBlockers #[(bear.id, tromo.id)]))
  let fullBlockAccepted := (gBlk.apply ⟨1⟩ (.declareBlockers #[(bear.id, tromo.id), (elf.id, tromo.id)])).isOk
  let noBlockAccepted := (gBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk
  hexproofOutsideCombat && canTargetAttacking && partialBlockRejected && fullBlockAccepted && noBlockAccepted

/-! ### 8. Entourage of Trest (13943, 14006): monarch ETB + additional blocker capacity -/

#guard
  let g0 := readyBfCmm (addPermanent (addPermanent (addPermanent cmmMain
    grizzlyBears ⟨0⟩ ⟨0⟩) testElfCmm ⟨0⟩ ⟨0⟩) entourageOfTrest ⟨1⟩ ⟨1⟩)
  let bear := namedPermanent g0 "Grizzly Bears"
  let elf := namedPermanent g0 "Green Elf CMM"
  let ent := namedPermanent g0 "Entourage of Trest"
  let gAtk := skipToPending g0 .declareAttackers 15
  let gBlkNoMonarch := skipToPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[bear.id, elf.id])) .declareBlockers 15
  -- Without being monarch, Entourage cannot block 2 attackers!
  let cantBlock2NotMonarch := isErrCmm (gBlkNoMonarch.apply ⟨1⟩ (.declareBlockers #[(ent.id, bear.id), (ent.id, elf.id)]))
  -- While P1 is monarch, Entourage CAN block 2 attackers!
  let gBlkMonarch := setMonarchCmm gBlkNoMonarch ⟨1⟩
  let canBlock2AsMonarch := (gBlkMonarch.apply ⟨1⟩ (.declareBlockers #[(ent.id, bear.id), (ent.id, elf.id)])).isOk
  cantBlock2NotMonarch && canBlock2AsMonarch

/-! ### 9. Odric, Master Tactician (13880, 14087, 14317): attacker chooses blockers -/

#guard
  let g0 := readyBfCmm (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent cmmMain
    odricMasterTactician ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testElfCmm ⟨0⟩ ⟨0⟩) testGoblinCmm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let p0Creatures := g0.battlefield.filter fun o => o.controller == some ⟨0⟩ && g0.isCreature o
  let g1 := skipToPending g0 .declareAttackers 15
  let g2 := skipToPending (mustApply g1 ⟨0⟩ (.declareAttackers (p0Creatures.map (·.id)))) .declareBlockers 20
  -- P0 (NOT P1!) is the actor in `.declareBlockers` and can declare `#[]` (no blockers)!
  let actorIsP0 := g2.actor == some (⟨0⟩ : PlayerId)
  let p1Rejected := isErrCmm (g2.apply ⟨1⟩ (.declareBlockers #[]))
  let g3 := skipTo (mustApply g2 ⟨0⟩ (.declareBlockers #[])) .postcombatMain 30
  -- All 4 attackers hit unblocked (3 + 2 + 1 + 1 = 7 damage -> P1 at 13 life)!
  actorIsP0 && p1Rejected && (g3.player ⟨1⟩).life == 13

/-! ### 10. Teyo, Geometric Tactician (13992, 14133, 14204, 14205): 3-player left/right & conflict -/

#guard
  let g0 := readyBfCmm (addPermanent (addPlaneswalkerCmm cmmMain3p teyoGeometricTactician ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let teyo := namedPermanent g0 "Teyo, Geometric Tactician"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- Activate -2 and choose Left (0): P0's nearest opponent left is P1 (idx 1), NOT P2 (idx 2)!
  let gL1 := mustApply (passBoth (mustApply g0 ⟨0⟩ (.activate teyo.id 1))) ⟨2⟩ .pass
  let gL2 := Idle.settle (mustApply gL1 ⟨0⟩ (.chooseMode 0)) 15
  let gLAtk := skipToPending gL2 .declareAttackers 15
  let leftAllowsP1 := (gLAtk.apply ⟨0⟩ (.declareAttackers #[bear.id] (defender := some ⟨1⟩))).isOk
  let leftBlocksP2 := isErrCmm (gLAtk.apply ⟨0⟩ (.declareAttackers #[bear.id] (defender := some ⟨2⟩)))
  -- Activate -2 and choose Right (1): P0's nearest opponent right is P2 (idx 2), NOT P1 (idx 1)!
  let gR1 := mustApply (passBoth (mustApply g0 ⟨0⟩ (.activate teyo.id 1))) ⟨2⟩ .pass
  let gR2 := Idle.settle (mustApply gR1 ⟨0⟩ (.chooseMode 1)) 15
  let gRAtk := skipToPending gR2 .declareAttackers 15
  let rightAllowsP2 := (gRAtk.apply ⟨0⟩ (.declareAttackers #[bear.id] (defender := some ⟨2⟩))).isOk
  let rightBlocksP1 := isErrCmm (gRAtk.apply ⟨0⟩ (.declareAttackers #[bear.id] (defender := some ⟨1⟩)))
  -- Ruling 13992 (3-player conflict): P0's Teyo chooses Left on Turn 1, then P1's Teyo chooses Right on Turn 2;
  -- both effects stay active and disagree -> players can't attack ANY player or planeswalker (only #[] is legal)!
  let gC0 := readyBfCmm (addPermanent (addPlaneswalkerCmm (addPlaneswalkerCmm cmmMain3p
    teyoGeometricTactician ⟨0⟩) teyoGeometricTactician ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let teyoP0 := (gC0.battlefield.find? fun o => o.controller == some ⟨0⟩ && gC0.name o == "Teyo, Geometric Tactician").get!
  let teyoP1 := (gC0.battlefield.find? fun o => o.controller == some ⟨1⟩ && gC0.name o == "Teyo, Geometric Tactician").get!
  let bearP1 := (gC0.battlefield.find? fun o => o.controller == some ⟨1⟩ && gC0.name o == "Grizzly Bears").get!
  let gC1 := mustApply (passBoth (mustApply gC0 ⟨0⟩ (.activate teyoP0.id 1))) ⟨2⟩ .pass
  let gC2 := Idle.settle (mustApply gC1 ⟨0⟩ (.chooseMode 0)) 15
  let gC3 := nextTurnMainCmm gC2
  let gC4 := mustApply (passBoth (mustApply gC3 ⟨1⟩ (.activate teyoP1.id 1))) ⟨0⟩ .pass
  let gC5 := Idle.settle (mustApply gC4 ⟨1⟩ (.chooseMode 1)) 15
  let gCAtk := skipToPending gC5 .declareAttackers 20
  let conflictBlocksP2 := isErrCmm (gCAtk.apply ⟨1⟩ (.declareAttackers #[bearP1.id] (defender := some ⟨2⟩)))
  let conflictBlocksP0 := isErrCmm (gCAtk.apply ⟨1⟩ (.declareAttackers #[bearP1.id] (defender := some ⟨0⟩)))
  let conflictBlocksPw := isErrCmm (gCAtk.apply ⟨1⟩ (.declareAttackers #[bearP1.id] (planeswalkers := #[some teyoP0.id])))
  let conflictAllowsNone := (gCAtk.apply ⟨1⟩ (.declareAttackers #[])).isOk
  -- Matching directions (both Left): P1 can still attack nearest left (P2) and cannot attack P0!
  let gM5 := Idle.settle (mustApply gC4 ⟨1⟩ (.chooseMode 0)) 15
  let gMAtk := skipToPending gM5 .declareAttackers 20
  let matchAllowsP2 := (gMAtk.apply ⟨1⟩ (.declareAttackers #[bearP1.id] (defender := some ⟨2⟩))).isOk
  let matchBlocksP0 := isErrCmm (gMAtk.apply ⟨1⟩ (.declareAttackers #[bearP1.id] (defender := some ⟨0⟩)))
  -- Ruling 13992 (2-player): disagreeing Left + Right with only 2 players still allows attacking the sole opponent!
  let g2p0 := readyBfCmm (addPermanent (addPlaneswalkerCmm (addPlaneswalkerCmm cmmMain
    teyoGeometricTactician ⟨0⟩) teyoGeometricTactician ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let t2P0 := (g2p0.battlefield.find? fun o => o.controller == some ⟨0⟩ && g2p0.name o == "Teyo, Geometric Tactician").get!
  let t2P1 := (g2p0.battlefield.find? fun o => o.controller == some ⟨1⟩ && g2p0.name o == "Teyo, Geometric Tactician").get!
  let b2P1 := (g2p0.battlefield.find? fun o => o.controller == some ⟨1⟩ && g2p0.name o == "Grizzly Bears").get!
  let g2p1 := Idle.settle (mustApply (passBoth (mustApply g2p0 ⟨0⟩ (.activate t2P0.id 1))) ⟨0⟩ (.chooseMode 0)) 15
  let g2p2 := nextTurnMainCmm g2p1
  let g2p3 := Idle.settle (mustApply (passBoth (mustApply g2p2 ⟨1⟩ (.activate t2P1.id 1))) ⟨1⟩ (.chooseMode 1)) 15
  let g2pAtk := skipToPending g2p3 .declareAttackers 20
  let twoPlayerStillAttacks := (g2pAtk.apply ⟨1⟩ (.declareAttackers #[b2P1.id])).isOk
  leftAllowsP1 && leftBlocksP2 && rightAllowsP2 && rightBlocksP1 &&
    conflictBlocksP2 && conflictBlocksP0 && conflictBlocksPw && conflictAllowsNone &&
    matchAllowsP2 && matchBlocksP0 && twoPlayerStillAttacks

/-! ### 11. Calix, Destiny's Hand (14025, 14083): -3 exile until target enchantment leaves -/

#guard
  let g0 := addPermanent (addPermanent (addPlaneswalkerCmm cmmMain calixDestinysHand ⟨0⟩)
    testVanillaEnchCmm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToHand g0 testNaturalizeCmm ⟨1⟩) ⟨1⟩ 2
  let calix := namedPermanent g0 "Calix, Destiny's Hand"
  let ward := namedPermanent g0 "Plain Ward CMM"
  let oppBear := namedPermanent g0 "Grizzly Bears"
  -- Activate Calix -3 targeting oppBear and P0's Plain Ward.
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate calix.id 1)) ⟨0⟩ (.target (.permanent oppBear.id))) ⟨0⟩ (.target (.permanent ward.id))) 20
  let exiledBear := !onBattlefield g1 "Grizzly Bears"
  -- P1 destroys Plain Ward -> Grizzly Bears returns immediately!
  let g2 := mustApply g1 ⟨0⟩ .pass
  let nat := handCardNamed g2 ⟨1⟩ "Break Ench CMM"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast nat.id)) ⟨1⟩ (.target (.permanent ward.id))) ⟨1⟩ .pay) 20
  let returnedBear := onBattlefield g3 "Grizzly Bears"
  exiledBear && returnedBear

/-! ### 12. Semester's End (14292): conditional +1/+1 and loyalty counters on return -/

#guard
  let g0 := addPlaneswalkerCmm (addPermanent cmmMain grizzlyBears ⟨0⟩ ⟨0⟩) testSimplePwCmm ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 semestersEnd ⟨0⟩) ⟨0⟩ 4
  let bear := namedPermanent g0 "Grizzly Bears"
  let pw := namedPermanent g0 "Simple Jace CMM"
  let sem := handCardNamed g0 ⟨0⟩ "Semester's End"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sem.id)) ⟨0⟩ (.targets #[.permanent bear.id, .permanent pw.id])) ⟨0⟩ .pay) 20
  let bothExiled := !onBattlefield g1 "Grizzly Bears" && !onBattlefield g1 "Simple Jace CMM"
  -- Advance to end step -> both return: Grizzly Bears with a +1/+1 counter (3/3), Simple Jace with 4 loyalty (3 + 1)!
  let g2 := skipTo g1 .end 25
  let g2 := Idle.settle g2 20
  let bearBack := namedPermanent g2 "Grizzly Bears"
  let pwBack := namedPermanent g2 "Simple Jace CMM"
  bothExiled && bearBack.status.plusOnePlusOne == 1 && pwBack.status.loyaltyCounters == 4

/-! ### 13. Faerie Artisans (13870, 14055, 14069, 14107, 14268) -/

#guard
  let g0 := addPermanent cmmMain faerieArtisans ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToHand (addToHand g0 grizzlyBears ⟨0⟩) testGoblinCmm ⟨0⟩) ⟨0⟩ 2
  -- P0 casts Grizzly Bears -> P1's Faerie Artisans creates an artifact token copy of Grizzly Bears!
  let bearC := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bearC.id)) ⟨0⟩ .pay) 25
  let p1Tokens1 := g1.battlefield.filter fun o => o.controller == some ⟨1⟩ && o.printed.isToken
  let firstIsArtifactBear := p1Tokens1.size == 1 && p1Tokens1[0]?.any (fun o => g1.name o == "Grizzly Bears" && g1.isArtifact o)
  -- P0 casts Red Goblin -> P1's Faerie Artisans creates artifact Red Goblin AND exiles the Grizzly Bears token!
  let g1 := withRedMana g1 ⟨0⟩ 1
  let gobC := handCardNamed g1 ⟨0⟩ "Red Goblin CMM"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast gobC.id)) ⟨0⟩ .pay) 25
  let p1Tokens2 := g2.battlefield.filter fun o => o.controller == some ⟨1⟩ && o.printed.isToken
  let secondReplacesFirst := p1Tokens2.size == 1 && p1Tokens2[0]?.any (fun o => g2.name o == "Red Goblin CMM" && g2.isArtifact o)
  firstIsArtifactBear && secondReplacesFirst

/-! ### 14. Jace, Mirror Mage (14051, 14067, 14265, 14266, 14308, 14316) -/

#guard
  let countRevealsSince (g : Game) (idx : Nat) : Nat :=
    ((g.events.extract idx g.events.size).filter fun e =>
      match e.change with
      | .rules (.player (.revealed ..)) => true
      | _ => false).size
  let g0 := setLibraryTopCmm (withBlueMana (addToHand cmmMain jaceMirrorMage ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ #[grizzlyBears]
  let jaceC := handCardNamed g0 ⟨0⟩ "Jace, Mirror Mage"
  -- Cast Jace kicked (announceKicker true)!
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast jaceC.id)) ⟨0⟩ (.announceKicker true)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 25
  let jaces := g2.battlefield.filter fun o => o.controller == some ⟨0⟩ && g2.name o == "Jace, Mirror Mage"
  let orig? := jaces.find? (!·.printed.isToken)
  let tok? := jaces.find? (·.printed.isToken)
  let kickedCopyOk := jaces.size == 2 &&
    orig?.any (fun o => o.status.loyaltyCounters == 4 && g2.hasSupertype o .legendary) &&
    tok?.any (fun o => o.status.loyaltyCounters == 1 && !g2.hasSupertype o .legendary)
  -- Unmodified `0:` ability -> draws and reveals Grizzly Bears (MV 2), removes 2 loyalty counters (4 -> 2)!
  let evBeforeUnmod := g2.events.size
  let g3 := match orig? with
    | some orig => Idle.settle (mustApply g2 ⟨0⟩ (.activate orig.id 1)) 20
    | none => g2
  let zeroAbilityOk := orig?.any (fun o => (g3.object! o.id).status.loyaltyCounters == 2) &&
    hasInHandCmm g3 ⟨0⟩ "Grizzly Bears" && countRevealsSince g3 evBeforeUnmod == 1
  -- Ruling 14051 (Thought Reflection): draw replaced by 2 draws -> NO card revealed, NO loyalty removed!
  let gTR0 := setLibraryTopCmm (addPermanent (addPlaneswalkerCmm cmmMain jaceMirrorMage ⟨0⟩)
    testThoughtReflectionCmm ⟨0⟩ ⟨0⟩) ⟨0⟩ #[grizzlyBears, mountain]
  let jaceTR := namedPermanent gTR0 "Jace, Mirror Mage"
  let evBeforeTR := gTR0.events.size
  let gTR1 := Idle.settle (mustApply gTR0 ⟨0⟩ (.activate jaceTR.id 1)) 20
  let thoughtReflSkipsRevealAndLoss :=
    (gTR1.player ⟨0⟩).hand.size == 2 &&
    hasInHandCmm gTR1 ⟨0⟩ "Grizzly Bears" && hasInHandCmm gTR1 ⟨0⟩ "Mountain" &&
    countRevealsSince gTR1 evBeforeTR == 0 &&
    (gTR1.object! jaceTR.id).status.loyaltyCounters == 4
  -- Ruling 14051 (two Thought Reflections -> interactive chooseReplacement pause -> 4 draws, 0 reveals, 0 loyalty lost)!
  let gTR2_0 := setLibraryTopCmm (addPermanent (addPermanent (addPlaneswalkerCmm cmmMain jaceMirrorMage ⟨0⟩)
    testThoughtReflectionCmm ⟨0⟩ ⟨0⟩) testThoughtReflectionCmm ⟨0⟩ ⟨0⟩) ⟨0⟩
    #[grizzlyBears, mountain, forest, testElfCmm]
  let jaceTR2 := namedPermanent gTR2_0 "Jace, Mirror Mage"
  let evBeforeTR2 := gTR2_0.events.size
  let gTR2_1 := passBoth (mustApply gTR2_0 ⟨0⟩ (.activate jaceTR2.id 1))
  let gTR2_2 := match gTR2_1.pending with
    | .chooseReplacement p cs =>
      match cs[0]? with
      | some rid => Idle.settle (mustApply gTR2_1 p (.chooseReplacement rid)) 25
      | none => gTR2_1
    | _ => gTR2_1
  let dualReflSkipsRevealAndLoss :=
    (gTR2_2.player ⟨0⟩).hand.size == 4 &&
    countRevealsSince gTR2_2 evBeforeTR2 == 0 &&
    (gTR2_2.object! jaceTR2.id).status.loyaltyCounters == 4
  -- Ruling 14051 (interactive Dredge): accepting Dredge skips reveal & loyalty loss; declining reveals & removes loyalty!
  let gDr0 := setLibraryTopCmm (addToGraveyard (addPlaneswalkerCmm cmmMain jaceMirrorMage ⟨0⟩)
    testDredgeCmm ⟨0⟩) ⟨0⟩ #[grizzlyBears, mountain, forest]
  let jaceDr := namedPermanent gDr0 "Jace, Mirror Mage"
  let evBeforeDr := gDr0.events.size
  let gDrPrompt := passBoth (mustApply gDr0 ⟨0⟩ (.activate jaceDr.id 1))
  let gDrAccept := match gDrPrompt.pending with
    | .chooseReplacement p cs =>
      match cs.find? (fun rid => match rid.kind with | .dredgeDraw .. => true | _ => false) with
      | some rid => Idle.settle (mustApply gDrPrompt p (.chooseReplacement rid)) 25
      | none => gDrPrompt
    | _ => gDrPrompt
  let gDrDecline := match gDrPrompt.pending with
    | .chooseReplacement p cs =>
      match cs.find? (fun rid => rid.kind == .declineDredgeDraw) with
      | some rid => Idle.settle (mustApply gDrPrompt p (.chooseReplacement rid)) 25
      | none => gDrPrompt
    | _ => gDrPrompt
  let dredgeAcceptOk := hasInHandCmm gDrAccept ⟨0⟩ "Grave Dredger CMM" &&
    countRevealsSince gDrAccept evBeforeDr == 0 &&
    (gDrAccept.object! jaceDr.id).status.loyaltyCounters == 4
  let dredgeDeclineOk := hasInHandCmm gDrDecline ⟨0⟩ "Grizzly Bears" &&
    countRevealsSince gDrDecline evBeforeDr == 1 &&
    (gDrDecline.object! jaceDr.id).status.loyaltyCounters == 2
  kickedCopyOk && zeroAbilityOk && thoughtReflSkipsRevealAndLoss &&
    dualReflSkipsRevealAndLoss && dredgeAcceptOk && dredgeDeclineOk

/-! ### 15. Abundant Harvest: choose land vs. nonland -/

#guard
  let g0 := setLibraryTopCmm (withGreenMana (addToHand cmmMain abundantHarvest ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ #[grizzlyBears, forest, testElfCmm]
  let harv := handCardNamed g0 ⟨0⟩ "Abundant Harvest"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast harv.id)) ⟨0⟩ .pay)
  -- Mode 0 = land -> skips Grizzly Bears, puts Forest into hand!
  let gLand := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 0)) 20
  -- Mode 1 = nonland -> immediately puts Grizzly Bears into hand!
  let gNonland := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 1)) 20
  hasInHandCmm gLand ⟨0⟩ "Forest" && !hasInHandCmm gLand ⟨0⟩ "Grizzly Bears" &&
    hasInHandCmm gNonland ⟨0⟩ "Grizzly Bears"

/-! ### 16. Harsh Mercy: each player chooses a creature type -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent cmmMain grizzlyBears ⟨0⟩ ⟨0⟩) testGoblinCmm ⟨1⟩ ⟨1⟩) testElfCmm ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand g0 harshMercy ⟨0⟩) ⟨0⟩ 3
  let hm := handCardNamed g0 ⟨0⟩ "Harsh Mercy"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast hm.id)) ⟨0⟩ .pay)
  -- P0 chooses Bear, P1 chooses Goblin -> Elf is destroyed, Bear and Goblin survive!
  let pickSubtypeIdx (g : Game) (sub : CardSubtype) : Nat :=
    match g.pending with
    | .resolutionChoice _ (.chooseOption (.subtype ts ..)) =>
      (ts.findIdx? (· == sub)).getD 0
    | _ => 0
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode (pickSubtypeIdx g1 .bear))
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.chooseMode (pickSubtypeIdx g2 .goblin))) 20
  onBattlefield g3 "Grizzly Bears" && onBattlefield g3 "Red Goblin CMM" && !onBattlefield g3 "Green Elf CMM"

/-! ### 17. Minds Aglow (14222): join forces mana payment & draw X -/

#guard
  let g0 := withBlueMana (addToHand cmmMain mindsAglow ⟨0⟩) ⟨0⟩ 1
  let g0 := (g0.addMana ⟨0⟩ .colorless 2).addMana ⟨1⟩ .colorless 1
  let ma := handCardNamed g0 ⟨0⟩ "Minds Aglow"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ma.id)) ⟨0⟩ .pay)
  -- P0 pays 2, P1 pays 1 -> total X = 3 -> each player draws 3 cards!
  let g2 := mustApply g1 ⟨0⟩ (.chooseX 2)
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.chooseX 1)) 20
  (g3.player ⟨0⟩).hand.size == 3 && (g3.player ⟨1⟩).hand.size == 3

/-! ### 18. Custodi Squire (13981, 14005): will of the council graveyard return -/

#guard
  let g0 := addToGraveyard (addToGraveyard cmmMain grizzlyBears ⟨0⟩) testElfCmm ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 custodiSquire ⟨0⟩) ⟨0⟩ 5
  let sq := handCardNamed g0 ⟨0⟩ "Custodi Squire"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sq.id)) ⟨0⟩ .pay))
  -- Both P0 and P1 vote for Grizzly Bears -> Grizzly Bears returns to hand, Green Elf stays in graveyard!
  let pickGyIdx (g : Game) (nm : String) : ObjectId :=
    match g.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      (spec.candidates.find? fun oid => (g.findObject? oid).any (fun o => g.name o == nm)).getD ⟨0⟩
    | _ => ⟨0⟩
  let bearGy := pickGyIdx g1 "Grizzly Bears"
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bearGy])
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.choosePermanents #[bearGy])) 20
  hasInHandCmm g3 ⟨0⟩ "Grizzly Bears" && !hasInHandCmm g3 ⟨0⟩ "Green Elf CMM"

/-! ### 19. Guff Rewrites History: shuffle targets & exile until nonland to cast free -/

#guard
  let g0 := setLibraryTopCmm (setLibraryTopCmm
    (addPermanent (addPermanent cmmMain grizzlyBears ⟨0⟩ ⟨0⟩) testGoblinCmm ⟨1⟩ ⟨1⟩)
    ⟨0⟩ #[mountain, testElfCmm]) ⟨1⟩ #[forest, testZeroFourCmm]
  let g0 := withRedMana (addToHand g0 guffRewritesHistory ⟨0⟩) ⟨0⟩ 3
  let guff := handCardNamed g0 ⟨0⟩ "Guff Rewrites History"
  let p0Bear := namedPermanent g0 "Grizzly Bears"
  let p1Gob := namedPermanent g0 "Red Goblin CMM"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast guff.id)) ⟨0⟩ (.targets #[.permanent p0Bear.id, .permanent p1Gob.id])) ⟨0⟩ .pay
  let g2 := passBoth g1
  -- Deterministic resolution: resolve random shuffle if needed, then verify each player gets cast prompt or resolves cleanly!
  let rec settleSimple (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .none =>
        if g.stack.isEmpty then g else settleSimple (Idle.settle g 10) n
      | .resolveRandom (.shuffleLibrary p) => settleSimple (mustApply g p (.supplyOrder #[])) n
      | .resolveRandom (.orderInto ids _ _ _) =>
        match g.actor with
        | some p => settleSimple (mustApply g p (.supplyOrder ids)) n
        | none => g
      | .resolutionChoice p (.castDuringResolution spec) =>
        match spec.eligible[0]? with
        | some oid => settleSimple (Idle.settle (mustApply g p (.cast oid)) 10) n
        | none => settleSimple (Idle.settle (mustApply g p .decline) 10) n
      | _ => g
  let g3 := settleSimple g2 40
  -- Both P0 and P1 cast a nonland permanent for free (each has 1 creature on battlefield)!
  let p0Count := (g3.battlefield.filter fun o => o.controller == some ⟨0⟩ && g3.isCreature o).size
  let p1Count := (g3.battlefield.filter fun o => o.controller == some ⟨1⟩ && g3.isCreature o).size
  p0Count == 1 && p1Count == 1

/-! ### 20. Leori, Sparktouched Hunter (13920, 14063, 14237, 14358): planeswalker type copy -/

#guard
  let g0 := readyBfCmm (addPlaneswalkerCmm (addPermanent cmmMain leoriSparktouchedHunter ⟨0⟩ ⟨0⟩) testSimplePwCmm ⟨0⟩)
  let leori := namedPermanent g0 "Leori, Sparktouched Hunter"
  let pw := namedPermanent g0 "Simple Jace CMM"
  let g1 := skipToPending g0 .declareAttackers 15
  let g2 := skipToPending (mustApply g1 ⟨0⟩ (.declareAttackers #[leori.id])) .declareBlockers 15
  let g3 := mustApply g2 ⟨1⟩ (.declareBlockers #[])
  -- Advance until Leori's combat-damage trigger resolves and prompts for a planeswalker type!
  let g4 := passBoth (skipTo g3 .combatDamage 20)
  let jaceIdx := match g4.pending with
    | .resolutionChoice _ (.chooseOption (.subtype ts ..)) => (ts.findIdx? (· == .jace)).getD 0
    | _ => 0
  let g5 := skipTo (Idle.settle (mustApply g4 ⟨0⟩ (.chooseMode jaceIdx)) 15) .postcombatMain 20
  -- Activate Simple Jace (+1: You gain 1 life) -> copied by Leori -> P0 gains 2 life total, Jace only gained +1 loyalty (13920)!
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ (.activate pw.id 0)) 25
  (g6.player ⟨0⟩).life == 22 && (g6.object! pw.id).status.loyaltyCounters == 4

/-! ### 21. The Wanderer (13993): prevents noncombat damage, allows combat damage -/

#guard
  let g0 := readyBfCmm (addPermanent (addPlaneswalkerCmm cmmMain theWanderer ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := readyBfCmm (addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩)
  let g0 := withRedMana (addToHand (addToHand g0 shock ⟨1⟩) shock ⟨1⟩) ⟨1⟩ 2
  let g1 := mustApply g0 ⟨0⟩ .pass
  let shPlayer := handCardNamed g1 ⟨1⟩ "Shock"
  let p0Bear := (g1.battlefield.find? fun o => o.controller == some ⟨0⟩ && g1.name o == "Grizzly Bears").get!
  -- Noncombat damage to P0 prevented!
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast shPlayer.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 15
  let g2p := mustApply g2 ⟨0⟩ .pass
  let shBear := handCardNamed g2p ⟨1⟩ "Shock"
  -- Noncombat damage to P0's Grizzly Bears prevented!
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2p ⟨1⟩ (.cast shBear.id)) ⟨1⟩ (.target (.permanent p0Bear.id))) ⟨1⟩ .pay) 15
  -- Combat damage on P1's turn is NOT prevented!
  let g4 := nextTurnMainCmm g3
  let p1Bear := (g4.battlefield.find? fun o => o.controller == some ⟨1⟩ && g4.name o == "Grizzly Bears").get!
  let g5 := skipToPending g4 .declareAttackers 15
  let g6 := skipTo (mustApply g5 ⟨1⟩ (.declareAttackers #[p1Bear.id])) .postcombatMain 30
  (g3.player ⟨0⟩).life == 20 && (g3.object! p0Bear.id).status.damage == 0 && (g6.player ⟨0⟩).life == 18

/-! ### 22. Omnath, Locus of Mana (14016, 14160, 14319): keeps green mana & +1/+1 per {G} -/

#guard
  let g0 := addPermanent cmmMain omnathLocusOfMana ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (withRedMana g0 ⟨0⟩ 2) ⟨0⟩ 3
  let omn := namedPermanent g0 "Omnath, Locus of Mana"
  let boostedInMain := g0.power omn == 4 && g0.toughness omn == 4
  -- Advance to postcombatMain: red mana empties, green mana stays, Omnath still 4/4!
  let g1 := skipTo g0 .postcombatMain 30
  let omn1 := namedPermanent g1 "Omnath, Locus of Mana"
  let greenKeptRedLost := (g1.player ⟨0⟩).manaPool.green == 3 &&
    (g1.player ⟨0⟩).manaPool.red == 0 &&
    g1.power omn1 == 4 && g1.toughness omn1 == 4
  boostedInMain && greenKeptRedLost

/-! ### 23. Firemind Vessel & Interplanar Beacon (13912, 14137): two mana of different colors -/

#guard
  let g0 := addPermanent (addPermanent cmmMain firemindVessel ⟨0⟩ ⟨0⟩) interplanarBeacon ⟨0⟩ ⟨0⟩
  let vessel := namedPermanent g0 "Firemind Vessel"
  let beacon := namedPermanent g0 "Interplanar Beacon"
  -- Firemind Vessel rejects same-color {W}{W}, accepts distinct {W}{U}!
  let vesselSameRejected := isErrCmm (g0.apply ⟨0⟩ (.activateManaAbility vessel.id 0 #[.colored .white, .colored .white] #[]))
  let gV1 := mustApply g0 ⟨0⟩ (.activateManaAbility vessel.id 0 #[.colored .white, .colored .blue] #[])
  let vesselAddedWU := (gV1.player ⟨0⟩).manaPool.white == 1 &&
    (gV1.player ⟨0⟩).manaPool.blue == 1
  -- Interplanar Beacon `{1}, {T}` adds 2 different colors restricted to planeswalker spells!
  let gB0 := addToHand (addToHand (g0.addMana ⟨0⟩ .colorless 2) teyoGeometricTactician ⟨0⟩) grizzlyBears ⟨0⟩
  let beaconSameRejected := isErrCmm (gB0.apply ⟨0⟩ (.activateManaAbility beacon.id 1 #[.colored .white, .colored .white] #[]))
  let gB1 := mustApply gB0 ⟨0⟩ (.activateManaAbility beacon.id 1 #[.colored .white, .colored .blue] #[])
  -- Can cast Teyo ({2}{W}) with {C} + {W}{U} planeswalker mana (and triggers Beacon +1 life)!
  let teyoC := handCardNamed gB1 ⟨0⟩ "Teyo, Geometric Tactician"
  let gB2 := Idle.settle (mustApply (mustApply gB1 ⟨0⟩ (.cast teyoC.id)) ⟨0⟩ .pay) 20
  let pwCastOk := onBattlefield gB2 "Teyo, Geometric Tactician" && (gB2.player ⟨0⟩).life == 21
  -- Cannot cast Grizzly Bears ({1}{G}) using Interplanar Beacon's planeswalker-only {W}{G}!
  let gBNo := mustApply (addToHand (g0.addMana ⟨0⟩ .colorless 1) grizzlyBears ⟨0⟩) ⟨0⟩
    (.activateManaAbility beacon.id 1 #[.colored .white, .colored .green] #[])
  let bearC := handCardNamed gBNo ⟨0⟩ "Grizzly Bears"
  let gBNoAfter := mustApply (mustApply gBNo ⟨0⟩ (.cast bearC.id)) ⟨0⟩ .pay
  let nonPwRejected := (gBNoAfter.player ⟨0⟩).hand.contains bearC.id
  vesselSameRejected && vesselAddedWU && beaconSameRejected && pwCastOk && nonPwRejected

/-! ### 24. Demonlord Belzenlok (13930, 14065, 14068, 14144, 14167, 14255) -/

#guard
  -- Top of library: Mountain (land, exiled), Five Drop Beast (MV 5 -> hand, repeat!), Forest (land, exiled), Grizzly Bears (MV 2 -> hand, stop!).
  -- Result: 2 cards put into hand (Beast + Bear), 2 damage dealt (NOT 4!).
  let g0 := setLibraryTopCmm (withBlackMana (addToHand cmmMain demonlordBelzenlok ⟨0⟩) ⟨0⟩ 6) ⟨0⟩
    #[mountain, testFiveDropSpellCmm, forest, grizzlyBears]
  let belz := handCardNamed g0 ⟨0⟩ "Demonlord Belzenlok"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast belz.id)) ⟨0⟩ .pay) 25
  hasInHandCmm g1 ⟨0⟩ "Five Drop Beast CMM" && hasInHandCmm g1 ⟨0⟩ "Grizzly Bears" &&
    (g1.player ⟨0⟩).hand.size == 2 && (g1.player ⟨0⟩).life == 18

/-! ### 25. Ashling the Pilgrim (13859, 13894, 14300, 14350) -/

#guard
  let g0 := addPermanent (addPermanent cmmMain ashlingThePilgrim ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withRedMana g0 ⟨0⟩ 6
  let ash := namedPermanent g0 "Ashling the Pilgrim"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate ash.id 0)) ⟨0⟩ .pay) 15
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate ash.id 0)) ⟨0⟩ .pay) 15
  let after2 := (g2.object! ash.id).status.plusOnePlusOne == 2 && (g2.player ⟨0⟩).life == 20 && (g2.player ⟨1⟩).life == 20
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate ash.id 0)) ⟨0⟩ .pay) 20
  -- 3rd resolution removes all 3 counters and deals 3 damage to each creature and each player (killing Ashling and Grizzly Bears)!
  after2 && !onBattlefield g3 "Ashling the Pilgrim" && !onBattlefield g3 "Grizzly Bears" &&
    (g3.player ⟨0⟩).life == 17 && (g3.player ⟨1⟩).life == 17

end Mtg.Engine.CmmRulingTests.Part2
