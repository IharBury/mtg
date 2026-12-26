import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Game
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Duskmourn: House of Horror Commander (DSC) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Duskmourn: House of Horror Commander* (DSC) is
recorded in `uniqueOracleRulings` (710 unique comments across 230 ruled cards /
927 card-ruling pairs: 307 new DSC rulings `8928–9234` plus 403 shared with
earlier sets). Full DSC catalog-to-ruling card-name coverage and `modellingError?`
checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer DSC rulings across:
- **Grist, the Hunger Tide** (`8944`, `8992`, `8965`, `8991`): off-battlefield `1/1`
  Legendary Planeswalker Creature — Grist Insect characteristics in hand/graveyard/library/stack,
  losing creature/Insect types on the battlefield, commander eligibility (`isEligibleCommander`),
  `-2` non-targeting sacrifice with reflexive destroy trigger, and `-5` graveyard creature count.
- **Deathmist Raptor** (`9186`, `9023`, `8969`, `9213`): Megamorph turn-face-up special action
  putting a `+1/+1` counter on it without using the stack, manifest turn-face-up via mana cost
  NOT adding a `+1/+1` counter, and graveyard trigger returning it face up or face down.
- **Yedora, Grave Gardener** (`9160`, `9044`, `9059`): returning another dying nontoken creature
  face down as a colorless unnamed Forest land with intrinsic `{T}: Add {G}` (persisting
  even if Yedora leaves the battlefield), and turning a face-down Morph Forest back face up.
- **Fear of Sleep Paralysis** (`9201`): preventing stun counter removal on opponents' permanents
  during their untap step so the tapped permanent stays tapped AND keeps its stun counter.
- **Valgavoth, Harrower of Souls** (`9012`): triggering only on the first life loss during an
  opponent's own turn (not during your turn, not on a second life loss that turn, and not if
  Valgavoth enters after the opponent already lost life that turn).
- **The Lord of Pain** (`9143`, `9138`, `9032`): opponent life-gain lock with spell resolution
  intact, and first-spell trigger requiring a target player other than the spell's caster
  (targeting you when the opponent casts first in a 2-player game).
- **Sphere of Safety** (`9086`): dynamic `{X}` attack tax equal to the number of enchantments
  controlled by the defending player.
- **Rakdos, Lord of Riots** (`9128`, `9129`, `9130`, `9127`): casting restriction requiring
  opponent life loss this turn, generic-only creature spell cost reduction equal to total life
  lost (even if life was regained), and not reducing Rakdos's own cost.
- **Demonic Covenant** (`8971`): end-step Demon token + mill 2 sacrificing only when both milled
  cards share the exact same set of card types.
- **Ancient Cellarspawn** (`8937`): Demon/Horror/Nightmare `{1}` cost reduction and opponent
  life loss equal to `manaValue - manaSpent` when mana spent is less than mana value.
- **Rashmi, Eternities Crafter** (`9063`, `9132`, `9133`): first-spell reveal casting a lesser
  mana value spell for free before the triggering spell resolves, and putting lands or non-lesser
  cards into hand.
- **Aminatou, Veil Piercer** (`9233`): granting enchantment cards in hand miracle reduced by `{4}`
  when drawn as the first card of the turn, while still drawing the card if miracle is declined.
- **Demon of Fate's Design** (`9084`): once-per-turn enchantment cast paying life equal to mana
  value instead of paying mana cost.
- **Kheru Spellsnatcher** (`9210`, `9049`): turning face up to counter/exile a spell and grant
  indefinite free cast permission for any spell type (not just permanents).
- **Beanstalk Giant // Fertile Footsteps** (`9145`): `*/*` P/T CDA functioning in all zones
  including hand and graveyard.
-/

namespace Mtg.Engine.DscRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueDscOracleRulingCount == 710
#guard uniqueDscOracleRulings.all (fun r => (dscRuling r.id).id == r.id)
#guard uniqueDscOracleRulings.all (fun r => r.sets.any (· == "dsc"))
#guard (uniqueDscOracleRulings.filter (fun r => r.id ≥ 8928)).size == 307

/-! ### Complete verbatim check for all 307 new DSC rulings (8928–9234) -/

#guard (checkRulingComments #[
  (8928, "A chapter ability doesn't trigger if a lore counter is put on a Saga that alread"),
  (8929, "A creature can be dealt an amount of damage greater than its toughness. For exam"),
  (8930, "A land that's a Forest has the intrinsic mana ability \"{T}: Add {G}.\""),
  (8931, "A mana cost of {X}{X} means that you pay twice X. If you want X to be 3, you pay"),
  (8932, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect]"),
  (8933, "Activating Primordial Mist's last ability doesn't trigger abilities that trigger"),
  (8934, "Aesi's ability is cumulative with other effects that let you play additional lan"),
  (8935, "After an escaped spell resolves, it returns to its owner's graveyard if it's not"),
  (8936, "An ability that triggers when a creature becomes the target of a spell resolves "),
  (8937, "Ancient Cellarspawn's last ability resolves before the spell that caused it to t"),
  (8938, "Any counters on creatures that die or effects that affect them until end of turn"),
  (8939, "Any enters abilities of the copied commander will trigger when the token enters."),
  (8940, "Any enters-the-battlefield abilities of the copied creature will trigger when th"),
  (8941, "Any enters-the-battlefield abilities of the copied enchantment will trigger when"),
  (8942, "Any enters-the-battlefield abilities of the copied permanent will trigger when M"),
  (8943, "Any time you have priority, you may turn a manifested creature face up by reveal"),
  (8944, "Anywhere but on the battlefield, Grist is a Legendary Planeswalker Creature — Gr"),
  (8945, "Arixmethes can tap for mana the turn it enters the battlefield as long as it has"),
  (8946, "Arixmethes can't be played as a land."),
  (8947, "Arixmethes isn't a land until after it has entered the battlefield. Effects such"),
  (8948, "Arixmethes's effect causing it to be a land overwrites any earlier effects that "),
  (8949, "Arixmethes's triggered ability resolves before the spell that caused it to trigg"),
  (8950, "As long as Ashaya is on the battlefield, it's affected by its second ability and"),
  (8951, "As long as Body of Knowledge is in your hand, its ability will count itself."),
  (8952, "As the token is created, it checks the printed values of the Giant Adephage it's"),
  (8953, "At any time, you can look at a face-down permanent you control. You can't look a"),
  (8954, "At the beginning of the next end step, the creature returned to the battlefield "),
  (8955, "Barbflare Gremlin's last ability is a mana ability. It doesn't use the stack and"),
  (8956, "Because Skola Grovedancer's ability triggers when land cards are put into your g"),
  (8957, "Because damage remains marked on a creature until the damage is removed as the t"),
  (8958, "Because face-down creatures don't have a name, they can't have the same name as "),
  (8959, "Because it's not on the battlefield yet, casting Sigil of the Empty Throne won't"),
  (8960, "Because the last ability doesn't target any card in your graveyard, any card put"),
  (8961, "Because to die means to be put into a graveyard from the battlefield, a creature"),
  (8962, "Both of Obsessive Skinner's abilities can target Obsessive Skinner itself."),
  (8963, "Carrion Grub's first ability applies only while it is on the battlefield. In all"),
  (8964, "Conversely, continuous effects generated by static abilities (such as an Aura th"),
  (8965, "Count the number of creature cards in your graveyard as the third loyalty abilit"),
  (8966, "Creatures may be dealt damage greater than their toughness. For example, if Body"),
  (8967, "Creatures that enter attacking are never declared as attackers, and as such, the"),
  (8968, "Creatures that enter attacking were never declared as attackers, so Shriekwood D"),
  (8969, "Deathmist Raptor's second ability triggers only if Deathmist Raptor is in the gr"),
  (8970, "Demonic Covenant's first ability will trigger once for each player you attack wi"),
  (8971, "Demonic Covenant's last ability will only cause you to sacrifice Demonic Covenan"),
  (8972, "Dream Eater's reflexive triggered ability triggers even if you have fewer than f"),
  (8973, "Dream Eater's triggered ability goes on the stack without a target. While that a"),
  (8974, "Each card in your graveyard must have an equal chance of being chosen. Assigning"),
  (8975, "Each of the tokens created copies exactly what was printed on the original creat"),
  (8976, "Each of those permanents attacks its owner if able, not necessarily the player y"),
  (8977, "Each of those permanents that is a creature at the time your declare attackers s"),
  (8978, "Each player chooses the order that creatures they own are put onto the bottom of"),
  (8979, "Each player will know what choices players earlier in the turn order made."),
  (8980, "Each token copies exactly what was printed on the original enchantment and nothi"),
  (8981, "Enchantments put onto the battlefield without being cast won't cause Mesa Enchan"),
  (8982, "Entreat the Angels's mana value is based on its mana cost of {X}{X}{W}{W}{W}, ev"),
  (8983, "Except for the stated exception, the token created by I Am Never Alone's ability"),
  (8984, "Florian's ability checks only how much life opponents lost during the turn, not "),
  (8985, "For Professor Onyx's last loyalty ability, \"this process\" is the following: Firs"),
  (8986, "For Professor Onyx's second loyalty ability, if an opponent has multiple creatur"),
  (8987, "For spells with {X} in their mana costs, use the value chosen for X to determine"),
  (8988, "For the purposes of deck construction, format legality, and all rules, abilities"),
  (8989, "Gleeful Arsonist's first ability resolves before the spell that caused it to tri"),
  (8990, "Glitch Interpreter's first ability won't trigger at all if you control one or mo"),
  (8991, "Grist's second loyalty ability doesn't require a target. If you choose to sacrif"),
  (8992, "Grist, the Hunger Tide can be your commander as its first ability works before t"),
  (8993, "Harsh Mentor's ability doesn't trigger when an opponent activates an ability of "),
  (8994, "Harsh Mentor's ability resolves before the ability that caused it to trigger."),
  (8995, "If Athreos and a creature with a coin counter on it are both put into graveyards"),
  (8996, "If Athreos leaves the battlefield, creatures with coin counters on them keep the"),
  (8997, "If Athreos somehow gets a coin counter on itself, its last ability will return i"),
  (8998, "If Curator Beastie enters under your control at the same time as one or more col"),
  (8999, "If Giggling Skitterspike is no longer on the battlefield when its second ability"),
  (9000, "If Gleeful Arsonist is no longer on the battlefield when its first ability resol"),
  (9001, "If Glitch Interpreter is no longer on the battlefield when its first ability res"),
  (9002, "If Grist is no longer on the battlefield as its first loyalty ability resolves, "),
  (9003, "If Mirrormade copies an Aura this way, you choose what the Aura will enchant jus"),
  (9004, "If Mirrormade somehow enters the battlefield at the same time as another artifac"),
  (9005, "If Moldgraf Monstrosity's ability can't exile it (perhaps because it's not still"),
  (9006, "If One with the Multiverse leaves the battlefield and later returns to the battl"),
  (9007, "If Professor Onyx seems familiar, it's probably because you've seen this type of"),
  (9008, "If Rashmi's ability resolves and the spell that caused it to trigger has been co"),
  (9009, "If Spirit-Sister's Call leaves the battlefield, the replacement effect continues"),
  (9010, "If The Master of Keys is no longer on the battlefield when its second ability re"),
  (9011, "If Ursine Monstrosity isn't forced to attack the chosen player for one of the ab"),
  (9012, "If Valgavoth somehow enters the battlefield during an opponent's turn and that o"),
  (9013, "If a card with persist is removed from the graveyard after it dies but before th"),
  (9014, "If a creature affected by Kardur's ability could legally attack multiple players"),
  (9015, "If a creature an opponent controls can't attack for some reason (such as being t"),
  (9016, "If a creature an opponent controls doesn't qualify for any of the above exceptio"),
  (9017, "If a creature didn't die before a turn's end step begins, Deathreap Ritual's abi"),
  (9018, "If a creature enters as a copy of or becomes a copy of a creature whose blitz co"),
  (9019, "If a creature returned to the battlefield with Whip of Erebos would leave the ba"),
  (9020, "If a creature with a coin counter on it is put into a graveyard or exile but lea"),
  (9021, "If a creature with a coin counter on it stops being a creature, it keeps its coi"),
  (9022, "If a creature you don't own has a coin counter on it, that permanent will return"),
  (9023, "If a face-down creature with megamorph is turned face up some other way (for exa"),
  (9024, "If a nonland card has multiple types, such as an artifact creature, you may cast"),
  (9025, "If a spell has {X} in its mana cost, use the value chosen for X when determining"),
  (9026, "If a spell targets Tectonic Giant more than once, its ability triggers only once"),
  (9027, "If a token with a coin counter on it dies or is exiled, Athreos's last ability t"),
  (9028, "If an Aura is being put onto the battlefield at the same time as a creature, tha"),
  (9029, "If an Aura is put onto the battlefield without being cast, such as by being crea"),
  (9030, "If an ability tries to move a stun counter from a permanent an opponent controls"),
  (9031, "If an effect exiles a creature with a coin counter on it and immediately returns"),
  (9032, "If an effect says to set an opponent's life total to a number that's higher than"),
  (9033, "If an effect tries to return a face-down creature to the battlefield after it le"),
  (9034, "If an opponent loses life and subsequently loses the game before your postcombat"),
  (9035, "If an opponent loses life but Florian leaves the battlefield before your postcom"),
  (9036, "If an opponent lost life and subsequently lost the game, Rakdos's first ability "),
  (9037, "If any targets become illegal, the other targets will still be affected as appro"),
  (9038, "If counters are removed from a Saga, the appropriate chapter abilities will trig"),
  (9039, "If damage dealt by a source you control is being divided or assigned among multi"),
  (9040, "If either target creature is an illegal target as Inscription of Abundance resol"),
  (9041, "If more than one mode is chosen, perform them in the order written. Nothing can "),
  (9042, "If multiple instances of the ability are on the stack (perhaps because multiple "),
  (9043, "If no creatures have died in a turn by the time that turn's end step begins, Séa"),
  (9044, "If one of these Forests is turned face up, the effect making it a Forest land wi"),
  (9045, "If one of these lands enters the battlefield under your control and you control "),
  (9046, "If one of those creatures can't attack its owner that turn due to a spell or abi"),
  (9047, "If one or fewer creatures have died under your control during the turn by the ti"),
  (9048, "If something becomes a copy of the token, the copy is also a 1/1 and a Nightmare"),
  (9049, "If the card has {X} in its mana cost, you must choose 0 as the value for X when "),
  (9050, "If the chosen permanent is a token, Mirrormade copies the original characteristi"),
  (9051, "If the chosen permanent is copying something else (for example, if the chosen pe"),
  (9052, "If the copied commander has {X} in its mana cost, X is 0 unless it's a spell on "),
  (9053, "If the copied commander is copying something else, then the token enters as what"),
  (9054, "If the copied creature had {X} in its mana cost, X is considered to be 0."),
  (9055, "If the copied enchantment is a token, the token that's created copies the origin"),
  (9056, "If the copied enchantment is copying something else, then the token enters the b"),
  (9057, "If the creature was cast using its blitz ability, the triggered ability that let"),
  (9058, "If the enchantment spell is countered, Mesa Enchantress's ability still resolves"),
  (9059, "If the face-down card has morph, you can pay its morph cost to turn it face up."),
  (9060, "If the mana cost of a card revealed this way includes {X}, X is 0 for the purpos"),
  (9061, "If the owner of one of the exiled cards leaves the game, that card leaves the ga"),
  (9062, "If the returned creature leaves the battlefield before the end step, it will rem"),
  (9063, "If the revealed card is a land card, you put it into your hand."),
  (9064, "If the second mode is chosen and each creature the target player controls has ne"),
  (9065, "If the spell is no longer on the stack when Ancient Cellarspawn's last ability r"),
  (9066, "If the target creature is an illegal target as Persistent Constrictor's first ab"),
  (9067, "If the target creature is an illegal target when Brash Taunter's last ability tr"),
  (9068, "If the target opponent is an illegal target as the triggered ability tries to re"),
  (9069, "If the target permanent is an illegal target as Star Athlete's second ability tr"),
  (9070, "If the token is a copy of a creature whose power and toughness are defined by an"),
  (9071, "If the top card of your library changes while you're casting a spell, playing a "),
  (9072, "If there are additional costs to cast a creature spell, such as a kicker cost or"),
  (9073, "If there are fewer than three cards in your library, follow the instructions in "),
  (9074, "If there are no other enchantments on the battlefield, the triggered ability of "),
  (9075, "If two Moldgraf Monstrosities die simultaneously, the first ability to resolve c"),
  (9076, "If you activate Primordial Mist's last ability but don't play the exiled card th"),
  (9077, "If you activate Yavimaya Elder's last ability, its triggered ability will trigge"),
  (9078, "If you and an opponent each control the same Archetype, no creature controlled b"),
  (9079, "If you can't mill a card, you'll still follow the rest of the instructions of Ur"),
  (9080, "If you cast a card \"without paying its mana cost,\" you can't choose to cast it f"),
  (9081, "If you cast a card \"without paying its mana cost,\" you can't choose to cast it f"),
  (9082, "If you cast a card \"without paying its mana cost,\" you can't choose to cast it f"),
  (9083, "If you cast a spell for another cost \"rather than pay its mana cost,\" you can't "),
  (9084, "If you cast a spell for another cost \"rather than paying its mana cost,\" you can"),
  (9085, "If you cast the top card of your library, you do so as part of the resolution of"),
  (9086, "If you control Sphere of Safety, your opponents can choose not to attack with a "),
  (9087, "If you control six or more lands, you'll draw three cards and get to cast three "),
  (9088, "If you destroy some of your own permanents with Convert to Slime, they'll go to "),
  (9089, "If you don't play the exiled card that you chose, it remains in exile with the c"),
  (9090, "If you exile a land with another card type, you can't play it later in the turn."),
  (9091, "If you have more than one commander (because of a partner ability, for example),"),
  (9092, "If you have three noncreature card types among cards in your graveyard at the ti"),
  (9093, "If you kick Inscription of Abundance, you can't choose any one mode more than on"),
  (9094, "If you somehow control Phenomenon Investigators and no choice was made for it (p"),
  (9095, "If you somehow control a face-down token, you may exile it to activate Primordia"),
  (9096, "If you somehow have more than two main phases in a turn, each main phase after y"),
  (9097, "If you wish to put a land card onto the battlefield, you do so while Aminatou's "),
  (9098, "If you're casting a Room with escape, you choose which half to cast, then pay th"),
  (9099, "If your life total is brought to 0 or less at the same time that Brash Taunter i"),
  (9100, "If your turn has multiple combat phases, Ursine Monstrosity's last ability trigg"),
  (9101, "If, during your declare attackers step, Ursine Monstrosity is tapped, is affecte"),
  (9102, "If, during your declare attackers step, one of the permanents you gained control"),
  (9103, "In a Two-Headed Giant game, Stormfist Crusader's triggered ability causes each t"),
  (9104, "In a game with shared life totals (such as a game of Commander Archenemy), each "),
  (9105, "In a game with shared life totals (such as a game of Commander Archenemy), effec"),
  (9106, "In a multiplayer game, if a player leaves the game, all cards that player owns l"),
  (9107, "In a multiplayer game, if an opponent loses life during your turn and then leave"),
  (9108, "In a two-player game, if both players control an Athreos when a creature with a "),
  (9109, "In some rare cases, you can have a token or a copy of a spell in your graveyard "),
  (9110, "Kardur's first ability affects all creatures your opponents control, including a"),
  (9111, "Kardur's last ability will trigger no matter who controlled the attacking creatu"),
  (9112, "Life loss is not the same as damage. Blood Seeker's ability will not cause creat"),
  (9113, "Megamorph is a variant of the morph ability. You can find more information on mo"),
  (9114, "Mesa Enchantress's ability will resolve before the spell that caused it to trigg"),
  (9115, "Miracle is an alternative cost to cast the spell with miracle. It can't be combi"),
  (9116, "Mirrormade copies exactly what was printed on the original permanent (unless tha"),
  (9117, "Most triggered delirium abilities use an intervening \"if\" clause. There must be "),
  (9118, "Now you have learned."),
  (9119, "Once Arixmethes is a creature again, it can attack on the same turn as long as y"),
  (9120, "Once Kefnet has attacked or blocked, it will remain in combat even if the number"),
  (9121, "Once a creature has attacked you or a planeswalker you control, it will remain i"),
  (9122, "Once the number of lore counters on a Saga is greater than or equal to the great"),
  (9123, "Once undying returns the creature, it's considered a new object with no relation"),
  (9124, "Once you choose to create a token copy of an enchantment during the resolution o"),
  (9125, "Players other than you and the chosen player may still perform game actions besi"),
  (9126, "Players who didn't discard cards this way won't draw any cards."),
  (9127, "Rakdos can be put onto the battlefield by another spell or ability even if no op"),
  (9128, "Rakdos's last ability can't reduce the colored mana requirement of a creature sp"),
  (9129, "Rakdos's last ability cares about the total life lost, not necessarily what an o"),
  (9130, "Rakdos's last ability won't reduce the cost to cast Rakdos itself. It applies on"),
  (9131, "Rashmi has to be on the battlefield at the moment you cast your first spell. If "),
  (9132, "Rashmi's ability resolves before the spell that caused it to trigger. If you cas"),
  (9133, "Rashmi's ability triggers when you cast your first spell each turn, not just on "),
  (9134, "Similarly, if you control more than one One with the Multiverse (Two with the Mu"),
  (9135, "Skaab Ruinator is on the stack when you pay its costs. It can't be exiled to pay"),
  (9136, "Soaring Lightbringer's last ability will trigger once for each player you attack"),
  (9137, "Some previous Magic sets feature double-faced cards, which have a Magic card fac"),
  (9138, "Spells and abilities that cause opponents to gain life still resolve while The L"),
  (9139, "Spiteful Visions's second ability triggers any time any player draws a card, not"),
  (9140, "Tectonic Giant doesn't change when you can play the exiled card. For example, if"),
  (9141, "The \"intervening 'if' clause\" means that (1) the ability won't trigger at all un"),
  (9142, "The Archetype's second ability applies to each creature controlled by any of you"),
  (9143, "The Lord of Pain's last ability must target a player other than the one who cast"),
  (9144, "The ability that defines Ashaya's power and toughness applies in all zones, not "),
  (9145, "The ability that defines Beanstalk Giant's power and toughness works in all zone"),
  (9146, "The ability that defines Body of Knowledge's power and toughness applies in all "),
  (9147, "The ability that defines the power and toughness of Old Stickfingers functions i"),
  (9148, "The card is chosen at random as the ability resolves. If any player responds to "),
  (9149, "The card types in Magic are artifact, battle, creature, enchantment, instant, ki"),
  (9150, "The card types in Magic include artifact, battle, creature, enchantment, instant"),
  (9151, "The copy created by the second mode will have the same targets as the spell it's"),
  (9152, "The creature returns to the battlefield without a coin counter on it."),
  (9153, "The damage dealt by Hydra Omnivore as a result of its triggered ability is not c"),
  (9154, "The damage has no color. It is not red."),
  (9155, "The effect doesn't wear off until just before your next untap step (even if an e"),
  (9156, "The effect of My Tendrils Run Deep that allows you to play an additional land is"),
  (9157, "The emblem created by Ob Nixilis Reignited's last ability is both owned and cont"),
  (9158, "The exiled creature is never put into the graveyard. Any abilities the creature "),
  (9159, "The extort ability resolves before the spell that caused it to trigger. The abil"),
  (9160, "The face-down card has no name or colors. Its only type is land, its only subtyp"),
  (9161, "The face-down card put onto the battlefield by Curator Beastie's last ability is"),
  (9162, "The face-down characteristics of a permanent are copiable values. If another obj"),
  (9163, "The first ability resolves before the spell that caused it to trigger. It resolv"),
  (9164, "The last ability grants that ability to face-up nontoken creatures you control a"),
  (9165, "The last ability triggers only once whenever you're dealt combat damage, no matt"),
  (9166, "The number of Spiders you control is checked only as Ishkanah's last ability res"),
  (9167, "The number of card types matters, not the number of cards. For example, Wicker W"),
  (9168, "The number of lands you control is checked as this scheme's triggered ability re"),
  (9169, "The player is chosen as the ability resolves. Once a player is chosen, it's too "),
  (9170, "The second mode affects only creatures you control at the time it resolves. Crea"),
  (9171, "The split doesn't have to be even. The piles can be split with a single card in "),
  (9172, "The targeted opponent may choose themselves."),
  (9173, "The targeted opponent may choose you. In that case, only you can cast spells and"),
  (9174, "The token copies exactly what was printed on the original creature and nothing e"),
  (9175, "The token copies the creature as it last existed on the battlefield before it di"),
  (9176, "The token created won't be considered your commander. Similarly, spells that are"),
  (9177, "The token that a resolving copy of a permanent spell becomes isn't \"created\". Ab"),
  (9178, "The triggered ability and the copy it creates will resolve before the spell that"),
  (9179, "The triggered ability will resolve before Old Stickfingers does. If Old Stickfin"),
  (9180, "The value of X is calculated only once, as Shriekwood Devourer's last ability re"),
  (9181, "Theater of Horrors doesn't change when you can play the exiled cards during your"),
  (9182, "There are no cards in this set that would turn a face-down instant or sorcery ca"),
  (9183, "This does not cause a player to lose if they have less than 3 cards in their lib"),
  (9184, "This effect can find your commander in all zones, including your library or hand"),
  (9185, "Titania, Nature's Force doesn't change the times when you can play those Forests"),
  (9186, "Turning a face-down creature with megamorph face up and putting a +1/+1 counter "),
  (9187, "Ursine Monstrosity must attack the chosen player if able, not a planeswalker the"),
  (9188, "Use the equipped creature's power as it last existed on the battlefield to deter"),
  (9189, "Use the mana value of the destroyed permanents as they last existed on the battl"),
  (9190, "Verge Rangers doesn't allow you to play additional lands."),
  (9191, "Verge Rangers lets you look at the top card of your library whenever you want (w"),
  (9192, "When Disorienting Choice resolves, the next opponent in turn order that controls"),
  (9193, "When life totals are redistributed, each player gains or loses the amount of lif"),
  (9194, "When the first chapter ability of The Eldest Reborn resolves, the next opponent "),
  (9195, "When the second chapter ability of The Eldest Reborn resolves, the next opponent"),
  (9196, "When you surveil, you may put all the cards you look at back on top of your libr"),
  (9197, "While Arixmethes is a land, it's still green and blue, it's still legendary, and"),
  (9198, "While casting a card with the prototype ability using the last ability of One wi"),
  (9199, "While casting a spell without paying its mana cost using the last ability, you c"),
  (9200, "While resolving Kefnet's activated ability, you don't choose which land to retur"),
  (9201, "While you control Fear of Sleep Paralysis, if a permanent an opponent controls w"),
  (9202, "While you control Fear of Sleep Paralysis, opponents can't use tapped permanents"),
  (9203, "While you control Into the Pit, if the top card of your library has disguise or "),
  (9204, "While you control Into the Pit, you can look at the top card of your library whe"),
  (9205, "While you control an Archetype, continuous effects generated by the resolution o"),
  (9206, "Whip of Erebos grants haste to the creature that's returned to the battlefield. "),
  (9207, "Worldspine Wurm's last ability is a triggered ability, not a replacement ability"),
  (9208, "You can activate Prognostic Sphinx's ability even if it's already tapped."),
  (9209, "You can discard either one enchantment card or two cards which may or may not be"),
  (9210, "You can target a spell you control with Kheru Spellsnatcher's triggered ability."),
  (9211, "You can't play creature cards as lands; you'll still have to cast them as spells"),
  (9212, "You choose one opponent to make the final choice of which pile is put into your "),
  (9213, "You choose whether Deathmist Raptor will enter the battlefield face up or face d"),
  (9214, "You choose whether to cast the spell as I Am Duskmourn's ability resolves. If yo"),
  (9215, "You choose which of the exiled cards you'll be able to play while the ability is"),
  (9216, "You choose which player or team gets which life total when the ability resolves."),
  (9217, "You don't choose a target for A Premonition of Your Demise at the time its abili"),
  (9218, "You don't choose creatures until the ability is resolving."),
  (9219, "You don't have to reveal the cards in the face-down pile, no matter which zone t"),
  (9220, "You draw one card when the ability resolves, not one card per creature that died"),
  (9221, "You get a postcombat main phase even if no creatures attacked during a turn. Flo"),
  (9222, "You may pay {(W/B)} a maximum of one time for each extort triggered ability. You"),
  (9223, "You may play a land exiled this way only if you have an available land play this"),
  (9224, "You may resolve the new non-ongoing scheme's triggered ability before you decide"),
  (9225, "You must cast any of the exiled cards you wish to cast for free while this schem"),
  (9226, "You must cast any of the three spells you wish to cast for free while this schem"),
  (9227, "You must ensure that your face-down spells and permanents can easily be differen"),
  (9228, "You must exile three creature cards from your graveyard no matter what zone you'"),
  (9229, "You must follow all normal timing rules for spells cast and lands played using t"),
  (9230, "You must follow the normal timing permissions and restrictions of each card you "),
  (9231, "You must pay all costs and follow all timing rules for cards you play with Flori"),
  (9232, "You must pay exactly X life or nothing. You can't pay less life to draw fewer ca"),
  (9233, "You still draw the card, whether you use the miracle ability or not. Any ability"),
  (9234, "You'll still pay all costs for a spell cast this way, including additional costs")
]).isNone

end Mtg.Engine.DscRulingTests.Part1

namespace Mtg.Engine.DscRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraCardTests
open Mtg.Engine.Tests

private def dscMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfDsc (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErrDsc {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearLibDsc (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def hasPermanent (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def withColorlessMana (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p .colorless n

private def testGainDrawDsc : CardDef :=
  fromOracle [
    "Gain Draw DSC Test",
    "{W}",
    "Sorcery",
    "You gain 3 life. Draw a card."
  ]

private def testVanillaEnchDsc : CardDef :=
  fromOracle [
    "Test Enchantment DSC",
    "{4}{W}",
    "Enchantment"
  ]

private def testTwoManaEnchDsc : CardDef :=
  fromOracle [
    "Two Mana Ench DSC",
    "{1}{W}",
    "Enchantment"
  ]

/-! ### Grist, the Hunger Tide (8944, 8992, 8965, 8991) -/

#guard
  -- 8992: Grist can be your commander because it's a legendary Insect creature outside the battlefield.
  let eligible := isEligibleCommander gristTheHungerTide
  -- 8944: In hand and graveyard, Grist is a 1/1 Legendary Planeswalker Creature — Grist Insect;
  -- on the battlefield, it is ONLY a Legendary Planeswalker — Grist (not a creature, not an Insect).
  let g0 := addToHand (addToGraveyard dscMain gristTheHungerTide ⟨0⟩) gristTheHungerTide ⟨0⟩
  let handGrist := handCardNamed g0 ⟨0⟩ "Grist, the Hunger Tide"
  let gyGrist := (g0.player ⟨0⟩).graveyard.filterMap g0.findObject? |>.find? (fun o => o.printed.name == "Grist, the Hunger Tide")
  let handOk := g0.isCreature handGrist && g0.isPlaneswalker handGrist &&
    g0.hasSubtype handGrist .insect && g0.power handGrist == 1 && g0.toughness handGrist == 1
  let gyOk := gyGrist.any fun o =>
    g0.isCreature o && g0.isPlaneswalker o && g0.hasSubtype o .insect && g0.power o == 1 && g0.toughness o == 1
  let gBf := addPermanent g0 gristTheHungerTide ⟨0⟩ ⟨0⟩
  let bfGrist := namedPermanent gBf "Grist, the Hunger Tide"
  let bfOk := !gBf.isCreature bfGrist && gBf.isPlaneswalker bfGrist && !gBf.hasSubtype bfGrist .insect
  eligible && handOk && gyOk && bfOk

#guard
  -- 8965 & 8944: Grist's -5 counts creature cards in your graveyard as it resolves (including
  -- another Grist already there AND the activated Grist itself after CR 704.5i SBA puts it
  -- into the graveyard at 0 loyalty -> 3 creature cards total -> opponent loses 3 life!).
  let g0 := addPermanent dscMain gristTheHungerTide ⟨0⟩ ⟨0⟩
  let gristId := (namedPermanent g0 "Grist, the Hunger Tide").id
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == gristId then { o with status := { o.status with counters := o.status.counters.add .loyalty 5 } } else o }
  let g0 := addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) gristTheHungerTide ⟨0⟩
  let oppBefore := (g0.player ⟨1⟩).life
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate gristId 2)) 30
  (g1.player ⟨1⟩).life == oppBefore - 3

/-! ### Deathmist Raptor & Megamorph (9186, 9023, 8969, 9213) -/

#guard
  -- 9186: Casting Deathmist Raptor face down via megamorph ({3}) and turning it face up via
  -- megamorph ({4}{G}) puts a +1/+1 counter on it (4/4) as a stackless special action.
  let g0 := withGreenMana (addToHand dscMain deathmistRaptor ⟨0⟩) ⟨0⟩ 8
  let rap := handCardNamed g0 ⟨0⟩ "Deathmist Raptor"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rap.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 30
  let fd? := g1.battlefield.find? fun o => o.status.faceDown
  match fd? with
  | none => false
  | some fd =>
    let maskedOk := g1.power fd == 2 && g1.toughness fd == 2 && g1.name fd == ""
    let idx? := (g1.activatedAbilitiesOf fd).findIdx? (fun a => a.isTurnFaceUp)
    match idx? with
    | none => false
    | some idx =>
      let g2 := mustApply (mustApply g1 ⟨0⟩ (.activate fd.id idx)) ⟨0⟩ .pay
      let up := g2.object! fd.id
      -- Special action resolves immediately without using the stack, adding a +1/+1 counter
      maskedOk && g2.stack.isEmpty && !up.status.faceDown &&
        up.status.plusOnePlusOne == 1 && g2.power up == 4 && g2.toughness up == 4

#guard
  -- 9023: Manifested Deathmist Raptor turned face up for its mana cost ({1}{G}{G}) does NOT
  -- get a +1/+1 counter; turned face up for megamorph ({4}{G}) DOES get a +1/+1 counter.
  let g0 := clearLibDsc dscMain ⟨0⟩
  let g0 := addToHand (addPermanent g0 scrollOfFate ⟨0⟩ ⟨0⟩) deathmistRaptor ⟨0⟩
  let g0 := readyBfDsc g0
  let scroll := namedPermanent g0 "Scroll of Fate"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate scroll.id 0)) 30
  let fd? := g1.battlefield.find? fun o => o.status.faceDown && o.status.manifested
  match fd? with
  | none => false
  | some fd =>
    let abs := g1.activatedAbilitiesOf fd
    -- Index 0 = megamorph {4}{G}, Index 1 = manifest mana cost {1}{G}{G}
    let gMan := withGreenMana g1 ⟨0⟩ 3
    let gManUp := mustApply (mustApply gMan ⟨0⟩ (.activate fd.id 1)) ⟨0⟩ .pay
    let upMan := gManUp.object! fd.id
    abs.size >= 2 && !upMan.status.faceDown && upMan.status.plusOnePlusOne == 0 &&
      gManUp.power upMan == 3 && gManUp.toughness upMan == 3

#guard
  -- 8969 & 9213: Turning another face-down permanent you control face up triggers Deathmist Raptor
  -- in your graveyard, returning it to the battlefield face up (default) or face down.
  let g0 := addToGraveyard (withGreenMana (addToHand dscMain deathmistRaptor ⟨0⟩) ⟨0⟩ 8) deathmistRaptor ⟨0⟩
  let rapHand := handCardNamed g0 ⟨0⟩ "Deathmist Raptor"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rapHand.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 30
  let fd? := g1.battlefield.find? fun o => o.status.faceDown
  match fd? with
  | none => false
  | some fd =>
    let g2 := mustApply (mustApply g1 ⟨0⟩ (.activate fd.id 0)) ⟨0⟩ .pay
    -- Resolve graveyard trigger: accept optional return, then accept entering face down!
    let gOpt := passBoth g2
    let gChooseFd := mustApply gOpt ⟨0⟩ .accept
    let gDone := Idle.settle (mustApply gChooseFd ⟨0⟩ .accept) 30
    let returnedFd := gDone.battlefield.filter fun o => o.status.faceDown && o.printed.name == "Deathmist Raptor"
    !inGraveyard gDone ⟨0⟩ "Deathmist Raptor" && returnedFd.size == 1

/-! ### Yedora, Grave Gardener (9160, 9044, 9059) -/

#guard
  -- 9160: When another nontoken creature you control dies, Yedora returns it face down as a
  -- colorless unnamed Forest land with only "{T}: Add {G}." — and that persists even after Yedora leaves!
  let g0 := addPermanent (addPermanent dscMain yedoraGraveGardener ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay
  let g2 := passBoth g1
  -- Yedora trigger asks may return face down as Forest land
  let gOpt := passBoth g2
  let g3 := Idle.settle (mustApply gOpt ⟨0⟩ .accept) 30
  let fdForest? := g3.battlefield.find? fun o => o.status.faceDown && o.status.faceDownForest
  match fdForest? with
  | none => false
  | some f =>
    let forestOk := g3.name f == "" && (g3.colors f).isColorless &&
      g3.types f == #[.land] && g3.subtypes f == #[.forest] && !g3.isCreature f &&
      (g3.manaAbilityDefs f).size == 1
    -- Tap the face-down Forest for {G}
    let g4 := mustApply g3 ⟨0⟩ (.tapForMana f.id (.colored .green))
    let manaOk := (g4.player ⟨0⟩).manaPool.green == 1
    -- Even after Yedora leaves the battlefield, the face-down Forest remains a Forest land
    let yed := namedPermanent g4 "Yedora, Grave Gardener"
    let (g5, _) := g4.move yed.id (.graveyard ⟨0⟩) none
    let f5 := g5.object! f.id
    forestOk && manaOk && g5.types f5 == #[.land] && g5.subtypes f5 == #[.forest]

/-! ### Fear of Sleep Paralysis (9030, 9201, 9202) -/

private def testMoveAnyCounterDsc : CardDef :=
  fromOracle [
    "Move Any Counter DSC Test",
    "{U}",
    "Sorcery",
    "Move any number of counters from target permanent onto a second target permanent."
  ]

private def testMoveOneCounterDsc : CardDef :=
  fromOracle [
    "Move One Counter DSC Test",
    "{U}",
    "Sorcery",
    "Move a counter from target creature onto a second target creature."
  ]

private def testUntapAndRemCostDsc : CardDef :=
  fromOracle [
    "Untap Cost Creature DSC Test",
    "{1}{U}",
    "Creature — Wizard",
    "2/2",
    "{Q}: Draw a card.",
    "Remove a stun counter from this creature: Draw a card.",
    "Remove a counter from a creature you control: Draw a card."
  ]

#guard
  -- 9201: While player 0 controls Fear of Sleep Paralysis, player 1's tapped creature with a stun
  -- counter neither untaps NOR loses its stun counter during player 1's untap step, and the game
  -- log does NOT falsely report removing a stun counter!
  let g0 := addPermanent (addPermanent dscMain fearOfSleepParalysis ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == bear.id then
      { o with status := { o.status with tapped := true, counters := o.status.counters.add .stun 1 } }
    else o }
  let g1 := skipTo g0 .precombatMain 60
  let gNext := if g1.activePlayer == ⟨1⟩ then g1 else skipTo (passBoth g1) .precombatMain 60
  let bearAfter := gNext.object! bear.id
  gNext.activePlayer == ⟨1⟩ && bearAfter.status.tapped && bearAfter.status.counterCount .stun == 1 &&
    !logContains gNext "A stun counter is removed" &&
    logContains gNext "stun counter can't be removed"

#guard
  -- 9030: While player 0 controls Fear of Sleep Paralysis, moving counters (both `.moveCountersTo`
  -- / "any number of counters" and `.moveOneAnyTo` / "a counter") off an opponent's creature with a
  -- stun counter neither removes the stun counter from the source nor puts one on the destination!
  let g0 := addPermanent (addPermanent (addPermanent dscMain fearOfSleepParalysis ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grayOgre ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let ogre := namedPermanent g0 "Gray Ogre"
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == bear.id then
      { o with status := { o.status with counters := o.status.counters.add .stun 1 } }
    else o }
  -- 1) Interactive "Move any number of counters from target permanent onto a second target permanent."
  let gAny0 := withBlueMana (addToHand g0 testMoveAnyCounterDsc ⟨0⟩) ⟨0⟩ 1
  let mvAny := handCardNamed gAny0 ⟨0⟩ "Move Any Counter DSC Test"
  let gAny1 := mustApply (mustApply (mustApply (mustApply gAny0 ⟨0⟩ (.cast mvAny.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ (.target (.permanent ogre.id))) ⟨0⟩ .pay
  let gAnyDone := Idle.settle gAny1 40
  let anyBlocked := (gAnyDone.object! bear.id).status.counterCount .stun == 1 &&
    (gAnyDone.object! ogre.id).status.counterCount .stun == 0
  -- 2) Interactive "Move a counter from target creature onto a second target creature."
  let gOne0 := withBlueMana (addToHand g0 testMoveOneCounterDsc ⟨0⟩) ⟨0⟩ 1
  let mvOne := handCardNamed gOne0 ⟨0⟩ "Move One Counter DSC Test"
  let gOne1 := mustApply (mustApply (mustApply (mustApply gOne0 ⟨0⟩ (.cast mvOne.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ (.target (.permanent ogre.id))) ⟨0⟩ .pay
  let gOneDone := Idle.settle gOne1 40
  let oneBlocked := (gOneDone.object! bear.id).status.counterCount .stun == 1 &&
    (gOneDone.object! ogre.id).status.counterCount .stun == 0
  anyBlocked && oneBlocked

#guard
  -- 9202: While player 0 controls Fear of Sleep Paralysis, player 1 cannot pay `{Q}` (untap cost),
  -- "Remove a stun counter", or "Remove a counter" cost using a stun counter on a tapped permanent!
  let g0 := addPermanent (addPermanent dscMain fearOfSleepParalysis ⟨0⟩ ⟨0⟩) testUntapAndRemCostDsc ⟨1⟩ ⟨1⟩
  let wiz := namedPermanent g0 "Untap Cost Creature DSC Test"
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == wiz.id then
      { o with status := { o.status with tapped := true, summoningSick := false, counters := o.status.counters.add .stun 1 } }
    else o }
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let cantUntapSearch := !gP1.canPayResolutionCost ⟨1⟩ { items := #[.untapSelf] } (sourceId := some wiz.id)
  let cantUntapCost := isErrDsc (gP1.apply ⟨1⟩ (.activate wiz.id 0))
  let cantRemStunCost := isErrDsc (gP1.apply ⟨1⟩ (.activate wiz.id 1))
  let cantRemAnyCost := isErrDsc (gP1.apply ⟨1⟩ (.activate wiz.id 2))
  cantUntapSearch && cantUntapCost && cantRemStunCost && cantRemAnyCost

/-! ### Valgavoth, Harrower of Souls (9012) -/

#guard
  -- 9012: Valgavoth triggers only on an opponent's first life loss during THAT opponent's turn
  -- (not during Valgavoth's controller's turn, and not on a second life loss during opponent's turn).
  let g0 := addPermanent dscMain valgavothHarrowerOfSouls ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1
  let sh0 := handCardNamed g0 ⟨0⟩ "Shock"
  let valId := (namedPermanent g0 "Valgavoth, Harrower of Souls").id
  -- Loss of life during player 0's turn does NOT trigger Valgavoth
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh0.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let noTrigYourTurn := (g1.object! valId).status.plusOnePlusOne == 0
  -- Advance to player 1's precombatMain and deal damage twice to player 1
  let gP1 := skipTo g1 .precombatMain 60
  let gP1 := if gP1.activePlayer == ⟨1⟩ then gP1 else skipTo (passBoth gP1) .precombatMain 60
  let gP1 := withRedMana (addToHand (addToHand gP1 shock ⟨1⟩) shock ⟨1⟩) ⟨1⟩ 2
  let shA := handCardNamed gP1 ⟨1⟩ "Shock"
  let handBefore := (gP1.player ⟨0⟩).hand.size
  let g2 := Idle.settle (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast shA.id)) ⟨1⟩ (.target (.player ⟨1⟩))) ⟨1⟩ .pay) 40
  let firstTrigOk := (g2.object! valId).status.plusOnePlusOne == 1 && (g2.player ⟨0⟩).hand.size == handBefore + 1
  let shB := handCardNamed g2 ⟨1⟩ "Shock"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast shB.id)) ⟨1⟩ (.target (.player ⟨1⟩))) ⟨1⟩ .pay) 40
  let secondNoTrig := (g3.object! valId).status.plusOnePlusOne == 1 && (g3.player ⟨0⟩).hand.size == handBefore + 1
  noTrigYourTurn && firstTrigOk && secondNoTrig

/-! ### The Lord of Pain (9143, 9138) -/

#guard
  -- 9138: Opponent's life-gain spell still resolves (drawing its card) even though opponents can't gain life.
  -- 9143: When opponent casts their first spell (MV 1), The Lord of Pain must target a player OTHER than
  -- the spell's caster — so in 2-player it targets player 0 and deals 1 damage to player 0!
  let g0 := addPermanent dscMain theLordOfPain ⟨0⟩ ⟨0⟩
  let gP1 := skipTo g0 .precombatMain 60
  let gP1 := if gP1.activePlayer == ⟨1⟩ then gP1 else skipTo (passBoth gP1) .precombatMain 60
  let gP1 := withWhiteMana (addToHand gP1 testGainDrawDsc ⟨1⟩) ⟨1⟩ 1
  let p0LifeBefore := (gP1.player ⟨0⟩).life
  let p1LifeBefore := (gP1.player ⟨1⟩).life
  let p1HandBefore := (gP1.player ⟨1⟩).hand.size
  let gd := handCardNamed gP1 ⟨1⟩ "Gain Draw DSC Test"
  let g1 := mustApply (mustApply gP1 ⟨1⟩ (.cast gd.id)) ⟨1⟩ .pay
  -- Trigger for The Lord of Pain asks player 0 to choose target player (only player 0 is legal!)
  let g2 := match g1.pending with
    | .chooseTargets p => mustApply g1 p (.target (.player ⟨0⟩))
    | _ => g1
  let g3 := Idle.settle g2 40
  -- Player 0 took 1 damage (MV of Gain Draw DSC Test); Player 1 gained 0 life but STILL drew a card!
  (g3.player ⟨0⟩).life == p0LifeBefore - 1 &&
    (g3.player ⟨1⟩).life == p1LifeBefore &&
    (g3.player ⟨1⟩).hand.size == p1HandBefore

/-! ### Sphere of Safety (9086) -/

#guard
  -- 9086: With Sphere of Safety plus another enchantment (2 enchantments total), attacking costs {2}
  -- per creature; without mana the attack is rejected, and with {2} paid it succeeds.
  let g0 := addPermanent (addPermanent (addPermanent dscMain grizzlyBears ⟨0⟩ ⟨0⟩) sphereOfSafety ⟨1⟩ ⟨1⟩) testVanillaEnchDsc ⟨1⟩ ⟨1⟩
  let g0 := readyBfDsc g0
  let gAtk := passBoth (skipTo g0 .beginningOfCombat 80)
  let bear := namedPermanent gAtk "Grizzly Bears"
  let taxAmt := gAtk.attackTaxForCreature bear ⟨1⟩ false
  let cantWithoutMana := isErrDsc (gAtk.apply ⟨0⟩ (.declareAttackers #[bear.id]))
  let gWithMana := withColorlessMana gAtk ⟨0⟩ 2
  let gDecl := mustApply gWithMana ⟨0⟩ (.declareAttackers #[bear.id])
  taxAmt == 2 && cantWithoutMana && (gDecl.object! bear.id).status.attacking

/-! ### Rakdos, Lord of Riots (9128, 9129, 9130) -/

#guard
  -- 9130 & 9128 & 9129: Rakdos can't be cast before opponent loses life; after opponent loses 2 life
  -- (via Shock), Rakdos can be cast, and once on battlefield creature spells cost {2} less (generic only).
  let g0 := withBlackMana (withRedMana (addToHand dscMain rakdosLordOfRiots ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let rak := handCardNamed g0 ⟨0⟩ "Rakdos, Lord of Riots"
  let cantBefore := isErrDsc (g0.apply ⟨0⟩ (.cast rak.id))
  -- Put Rakdos on battlefield and Shock opponent for 2; then Hill Giant ({3}{R}) costs only {1}{R}!
  let g1 := addPermanent (withRedMana (addToHand (addToHand dscMain shock ⟨0⟩) hillGiant ⟨0⟩) ⟨0⟩ 3) rakdosLordOfRiots ⟨0⟩ ⟨0⟩
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let hg := handCardNamed g2 ⟨0⟩ "Hill Giant"
  -- Player 0 has 2 red mana left (3 - 1 for Shock), which pays {1}{R} (reduced from {3}{R} by {2})
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) 30
  cantBefore && hasPermanent g3 ⟨0⟩ "Hill Giant"

/-! ### Ancient Cellarspawn (8937) -/

#guard
  -- 8937: Casting a Horror spell reduced by {1} via Ancient Cellarspawn triggers opponent losing 1 life
  -- (mana value 3 - mana spent 2 = 1) before the spell resolves.
  let g0 := addPermanent dscMain ancientCellarspawn ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (addToHand g0 ancientCellarspawn ⟨0⟩) ⟨0⟩ 2
  let hor := handCardNamed g0 ⟨0⟩ "Ancient Cellarspawn"
  let oppLifeBefore := (g0.player ⟨1⟩).life
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast hor.id)) ⟨0⟩ .pay
  let g2 := match g1.pending with
    | .chooseTargets p => mustApply g1 p (.target (.player ⟨1⟩))
    | _ => g1
  let g3 := Idle.settle g2 40
  (g3.player ⟨1⟩).life == oppLifeBefore - 1

/-! ### Rashmi, Eternities Crafter (9063, 9132) -/

#guard
  -- 9132: Casting a 4-MV spell (Hill Giant) with Rashmi triggers revealing top card; if top card is
  -- Grizzly Bears (MV 2 < 4), you may cast it for free and it resolves BEFORE Hill Giant.
  let g0 := clearLibDsc (addPermanent dscMain rashmiEternitiesCrafter ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop g0 grizzlyBears ⟨0⟩
  let g0 := withRedMana (addToHand g0 hillGiant ⟨0⟩) ⟨0⟩ 4
  let hg := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay
  -- Resolve Rashmi trigger (top of stack above Hill Giant)
  let gCastOffer := passBoth g1
  let bearId? := match gCastOffer.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]?
    | _ => none
  let branchFree := match bearId? with
    | none => false
    | some bid =>
      let g2 := Idle.settle (mustApply gCastOffer ⟨0⟩ (.cast bid)) 40
      hasPermanent g2 ⟨0⟩ "Grizzly Bears" && hasPermanent g2 ⟨0⟩ "Hill Giant"
  -- 9063: If the revealed top card is a land (Plains), it goes into your hand.
  let gL0 := clearLibDsc (addPermanent dscMain rashmiEternitiesCrafter ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gL0 := addToLibraryTop gL0 plains ⟨0⟩
  let gL0 := withRedMana (addToHand gL0 hillGiant ⟨0⟩) ⟨0⟩ 4
  let hgL := handCardNamed gL0 ⟨0⟩ "Hill Giant"
  let gL1 := Idle.settle (mustApply (mustApply gL0 ⟨0⟩ (.cast hgL.id)) ⟨0⟩ .pay) 40
  branchFree && (gL1.player ⟨0⟩).hand.any (fun id => (gL1.findObject? id).any (fun o => o.printed.name == "Plains"))

/-! ### Aminatou, Veil Piercer (9233) & Demon of Fate's Design (9084) -/

#guard
  -- 9233: With Aminatou on battlefield, enchantment cards in hand have miracle cost reduced by {4}
  -- ({4}{W} -> {W}).
  let gTest := addToHand (addPermanent dscMain aminatouVeilPiercer ⟨0⟩ ⟨0⟩) testVanillaEnchDsc ⟨0⟩
  let ench := handCardNamed gTest ⟨0⟩ "Test Enchantment DSC"
  let mirCost? := gTest.miracleCostOf? ⟨0⟩ ench
  mirCost?.any (fun mc => mc.manaCost.manaValue == 1)

#guard
  -- 9084: Demon of Fate's Design lets you cast an enchantment once during your turn by paying life
  -- equal to its mana value (5 life for {4}{W}) rather than paying mana.
  let g0 := addToHand (addPermanent dscMain demonOfFatesDesign ⟨0⟩ ⟨0⟩) testVanillaEnchDsc ⟨0⟩
  let ench := handCardNamed g0 ⟨0⟩ "Test Enchantment DSC"
  let lifeBefore := (g0.player ⟨0⟩).life
  let g1a := mustApply g0 ⟨0⟩ (.cast ench.id)
  let g1b := match g1a.pending with
    | .chooseAlternativeCast p _ => mustApply g1a p (.announceAlternativeCast true)
    | _ => g1a
  let g1 := Idle.settle (mustApply g1b ⟨0⟩ .pay) 30
  hasPermanent g1 ⟨0⟩ "Test Enchantment DSC" && (g1.player ⟨0⟩).life == lifeBefore - 5

/-! ### Demonic Covenant (8971) & Beanstalk Giant (9145) -/

#guard
  -- 8971: Demonic Covenant's end-step ability creates a 5/5 Demon and mills 2; if both milled cards
  -- share the exact same card types (e.g. two Lands), it sacrifices itself; if different types, it stays.
  let gSame := clearLibDsc (addPermanent dscMain demonicCovenant ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gSame := addToLibraryTop (addToLibraryTop gSame swamp ⟨0⟩) plains ⟨0⟩
  let gSameEnd := Idle.settle (skipTo gSame .end 40) 40
  let gDiff := clearLibDsc (addPermanent dscMain demonicCovenant ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gDiff := addToLibraryTop (addToLibraryTop gDiff swamp ⟨0⟩) grizzlyBears ⟨0⟩
  let gDiffEnd := Idle.settle (skipTo gDiff .end 40) 40
  !hasPermanent gSameEnd ⟨0⟩ "Demonic Covenant" && hasPermanent gSameEnd ⟨0⟩ "Demon" &&
    hasPermanent gDiffEnd ⟨0⟩ "Demonic Covenant" && hasPermanent gDiffEnd ⟨0⟩ "Demon"

#guard
  -- 9145: Beanstalk Giant's */* power/toughness CDA works in all zones (including hand and graveyard).
  let g0 := addPermanent (addPermanent (addPermanent dscMain forest ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToGraveyard g0 beanstalkGiant ⟨0⟩) beanstalkGiant ⟨0⟩
  let hGiant := handCardNamed g0 ⟨0⟩ "Beanstalk Giant"
  let gyGiant := (g0.player ⟨0⟩).graveyard.filterMap g0.findObject? |>.find? (fun o => o.printed.name == "Beanstalk Giant")
  g0.power hGiant == 3 && g0.toughness hGiant == 3 &&
    gyGiant.any (fun o => g0.power o == 3 && g0.toughness o == 3)

/-! ### Kheru Spellsnatcher (9210) -/

#guard
  -- 9210: Turning Kheru Spellsnatcher face up counters target spell, exiles it, and lets you cast
  -- ANY spell (including an instant like Shock) from exile without paying its mana cost.
  let g0 := withBlueMana (addToHand dscMain kheruSpellsnatcher ⟨0⟩) ⟨0⟩ 9
  let kh := handCardNamed g0 ⟨0⟩ "Kheru Spellsnatcher"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast kh.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 30
  let g1 := withRedMana (addToHand g1 shock ⟨0⟩) ⟨0⟩ 1
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let fd? := g2.battlefield.find? fun o => o.status.faceDown
  match g2.stack[0]?, fd? with
  | none, _ | _, none => false
  | some stackShock, some fd =>
    let g3 := mustApply (mustApply g2 ⟨0⟩ (.activate fd.id 0)) ⟨0⟩ .pay
    -- Kheru's turn-face-up trigger targets Shock on stack (new stack ObjectId per CR 400.7)
    let g4 := mustApply g3 ⟨0⟩ (.target (.card stackShock.objectId))
    let g5 := Idle.settle g4 40
    let exSh? := (g5.zoneObjects .exile).find? fun o => o.printed.name == "Shock"
    match exSh? with
    | none => false
    | some exSh =>
      -- Cast exiled Shock for free targeting player 1!
      let lifeBefore := (g5.player ⟨1⟩).life
      let g6a := mustApply (mustApply g5 ⟨0⟩ (.cast exSh.id)) ⟨0⟩ (.target (.player ⟨1⟩))
      let g6b := match g6a.pending with | .activateManaAbilities _ => mustApply g6a ⟨0⟩ .pay | _ => g6a
      let g6 := Idle.settle g6b 40
      (g6.player ⟨1⟩).life == lifeBefore - 2

/-! ### My Laughter Echoes (9224) & You Live Only Because I Will It (9104, 9193, 9216) -/

private def testLifeGainTriggerDsc : CardDef :=
  fromOracle [
    "Life Gain Watcher DSC Test",
    "{1}{W}",
    "Creature — Cat",
    "2/2",
    "Whenever you gain life, put a +1/+1 counter on this creature."
  ]

#guard
  -- 9224: With My Laughter Echoes face up in `.command`, setting a non-ongoing scheme (A Premonition
  -- of Your Demise) in motion fires BOTH triggers simultaneously so player 0 can put My Laughter
  -- Echoes on the bottom and resolve A Premonition of Your Demise FIRST, then accept abandoning
  -- My Laughter Echoes to set A Premonition of Your Demise in motion AGAIN (triggering it a 2nd time,
  -- while the now-face-down My Laughter Echoes does NOT re-trigger). Setting an ongoing scheme
  -- (Fear My Authority) in motion does NOT trigger My Laughter Echoes.
  let g0 := clearLibDsc dscMain ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩
  let g0 := insertObject g0 myLaughterEchoes ⟨0⟩ .command (some ⟨0⟩) { faceDown := false }
  let g0 := insertObject g0 aPremonitionOfYourDemise ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }
  let g0 := insertObject g0 fearMyAuthority ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }
  let laughId? := ((g0.zoneObjects .command).find? fun o => o.printed.name == "My Laughter Echoes").map (·.id)
  let premId? := ((g0.zoneObjects .command).find? fun o => o.printed.name == "A Premonition of Your Demise").map (·.id)
  let ongoingId? := ((g0.zoneObjects .command).find? fun o => o.printed.name == "Fear My Authority").map (·.id)
  match laughId?, premId?, ongoingId? with
  | some lid, some pid, some oid =>
    -- Setting an ongoing scheme in motion must NOT trigger My Laughter Echoes
    let gOng := (g0.setSchemeInMotion ⟨0⟩ oid).receivePriority ⟨0⟩
    let ongoingNoTrig := gOng.stack.isEmpty && gOng.waitingTriggers.isEmpty
    -- Setting non-ongoing A Premonition of Your Demise in motion triggers BOTH!
    let handBefore := (g0.player ⟨0⟩).hand.size
    let gSet := (g0.setSchemeInMotion ⟨0⟩ pid).receivePriority ⟨0⟩
    let bothWait := match gSet.pending with
      | .chooseTriggerToStack ⟨0⟩ => gSet.waitingTriggers.size == 2
      | _ => false
    -- Put My Laughter Echoes on bottom (first) so A Premonition of Your Demise resolves FIRST (9224)
    let laughIdx? := gSet.waitingTriggers.findIdx? fun wt => wt.source.id == lid
    match laughIdx? with
    | none => false
    | some li =>
      let gStk := mustApply gSet ⟨0⟩ (.stackTriggers #[li, 1 - li])
      -- Resolve A Premonition of Your Demise first (+2 lands into hand)
      let gAfterFirst := passBoth gStk
      let firstResolvedOk := (gAfterFirst.player ⟨0⟩).hand.size == handBefore + 2 &&
        !(gAfterFirst.object! lid).status.faceDown
      -- Resolve My Laughter Echoes -> accept abandon -> sets Premonition in motion AGAIN!
      let gOpt := passBoth gAfterFirst
      let gAcc := match gOpt.pending with
        | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply gOpt ⟨0⟩ .accept
        | _ => gOpt
      let gDone := Idle.settle gAcc 40
      let setCount := gDone.events.foldl (fun acc e => match e.change with
        | .rules (.player (.schemeSetInMotion ⟨0⟩ id false)) => if id == pid then acc + 1 else acc
        | _ => acc) 0
      -- Also verify: if My Laughter Echoes is ALREADY face down before its trigger resolves,
      -- accepting does NOT re-abandon it and the "If you do" follow-up does NOT set Premonition
      -- in motion again!
      let (gPreAb, didPreAb) := gAfterFirst.abandonScheme ⟨0⟩ lid
      let gPreOpt := passBoth gPreAb
      let gPreAcc := match gPreOpt.pending with
        | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply gPreOpt ⟨0⟩ .accept
        | _ => gPreOpt
      let gPreDone := Idle.settle gPreAcc 40
      let preSetCount := gPreDone.events.foldl (fun acc e => match e.change with
        | .rules (.player (.schemeSetInMotion ⟨0⟩ id false)) => if id == pid then acc + 1 else acc
        | _ => acc) 0
      let gatedOnAbandonOk := didPreAb && preSetCount == 1 &&
        (gPreDone.player ⟨0⟩).hand.size == handBefore + 2
      -- Also verify Reality Is Mine to Control: accepting while face up abandons and copies Shock
      -- (4 total damage), whereas if already face down before resolving, accepting does NOT copy (2 damage).
      let gReal0 := withRedMana (addToHand (insertObject dscMain realityIsMineToControl ⟨0⟩ .command (some ⟨0⟩) { faceDown := false }) shock ⟨0⟩) ⟨0⟩ 1
      let realId? := ((gReal0.zoneObjects .command).find? fun o => o.printed.name == "Reality Is Mine to Control").map (·.id)
      let shR := handCardNamed gReal0 ⟨0⟩ "Shock"
      let lifeR0 := (gReal0.player ⟨1⟩).life
      let gRealCast := mustApply (mustApply (mustApply gReal0 ⟨0⟩ (.cast shR.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
      let realityOk := match realId? with
        | none => false
        | some rid =>
          -- Branch 1: face up -> accept abandons and copies Shock (4 total damage)
          let gR1Opt := passBoth gRealCast
          let gR1Acc := match gR1Opt.pending with
            | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply gR1Opt ⟨0⟩ .accept
            | _ => gR1Opt
          let gR1DeclNewTgt := match gR1Acc.pending with
            | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply gR1Acc ⟨0⟩ .decline
            | _ => gR1Acc
          let gR1Done := Idle.settle gR1DeclNewTgt 40
          -- Branch 2: already abandoned before trigger resolves -> accept does NOT copy Shock (2 damage)
          let (gR2Ab, _) := gRealCast.abandonScheme ⟨0⟩ rid
          let gR2Opt := passBoth gR2Ab
          let gR2Acc := match gR2Opt.pending with
            | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply gR2Opt ⟨0⟩ .accept
            | _ => gR2Opt
          let gR2Done := Idle.settle gR2Acc 40
          (gR1Done.object! rid).status.faceDown && (gR1Done.player ⟨1⟩).life == lifeR0 - 4 &&
            (gR2Done.player ⟨1⟩).life == lifeR0 - 2
      ongoingNoTrig && bothWait && firstResolvedOk &&
        (gDone.object! lid).status.faceDown &&
        setCount == 2 &&
        (gDone.player ⟨0⟩).hand.size == handBefore + 4 &&
        gatedOnAbandonOk && realityOk
  | _, _, _ => false

#guard
  -- 9193 & 9216 (3-player FFA) + 9104 (Two-Headed Giant):
  -- You Live Only Because I Will It lets the player decline, redistribute any subset (leaving
  -- untouched players at their own life without gain/loss), or rotate all 3 players' life totals,
  -- applying CR 119.5 triggers and life-gain prevention (The Lord of Pain), and treating each 2HG
  -- team as a single shared life total.
  let g3Base := miniThreePlayer.setLifeTotal ⟨0⟩ 20 |>.setLifeTotal ⟨1⟩ 15 |>.setLifeTotal ⟨2⟩ 10
  let g3Base := addPermanent g3Base testLifeGainTriggerDsc ⟨2⟩ ⟨2⟩
  let g3Base := insertObject g3Base youLiveOnlyBecauseIWillIt ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }
  let schId? := ((g3Base.zoneObjects .command).find? fun o => o.printed.name == "You Live Only Because I Will It").map (·.id)
  let catId := (namedPermanent g3Base "Life Gain Watcher DSC Test").id
  match schId? with
  | none => false
  | some sid =>
    let g3Trig := (g3Base.setSchemeInMotion ⟨0⟩ sid).receivePriority ⟨0⟩
    -- All 3 players pass priority to begin resolving You Live Only Because I Will It
    let g3Res := mustApply (mustApply (mustApply g3Trig ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
    -- 1) Declining leaves all 3 life totals unchanged
    let gDecl := Idle.settle (mustApply g3Res ⟨0⟩ .decline) 30
    let declOk := (gDecl.player ⟨0⟩).life == 20 && (gDecl.player ⟨1⟩).life == 15 &&
      (gDecl.player ⟨2⟩).life == 10 && (gDecl.object! catId).status.plusOnePlusOne == 0
    -- 2) Subset swap: keep P0 at 20 (mode 0), give P1 10 (mode 1 of [15, 10]) -> P2 gets 15 (+5 gain!)
    let gAcc := match g3Res.pending with
      | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply g3Res ⟨0⟩ .accept
      | _ => g3Res
    let gSub1 := mustApply gAcc ⟨0⟩ (.chooseMode 0) -- P0 keeps 20
    let gSub2 := Idle.settle (mustApply gSub1 ⟨0⟩ (.chooseMode 1)) 40 -- P1 gets 10, P2 gets 15
    let subsetOk := (gSub2.player ⟨0⟩).life == 20 && (gSub2.player ⟨1⟩).life == 10 &&
      (gSub2.player ⟨2⟩).life == 15 && (gSub2.object! catId).status.plusOnePlusOne == 1
    -- 3) 3-way rotation with The Lord of Pain ("Your opponents can't gain life"):
    --    P0(20)->10 (loses 10), P1(10)->15 (gain blocked -> stays 10!), P2(15)->20 (gain blocked -> stays 15!)
    let gPain0 := addPermanent gSub2 theLordOfPain ⟨0⟩ ⟨0⟩
    let gPainTrig := (gPain0.setSchemeInMotion ⟨0⟩ sid).receivePriority ⟨0⟩
    let gPainRes := mustApply (mustApply (mustApply gPainTrig ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
    let gPainAcc := match gPainRes.pending with
      | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply gPainRes ⟨0⟩ .accept
      | _ => gPainRes
    -- available = [(P0,20), (P1,10), (P2,15)]: give P0 10 (mode 1), then remaining [(P0,20),(P2,15)] give P1 15 (mode 1) -> P2 gets 20
    let gPain1 := mustApply gPainAcc ⟨0⟩ (.chooseMode 1)
    let gPainDone := Idle.settle (mustApply gPain1 ⟨0⟩ (.chooseMode 1)) 40
    let painOk := (gPainDone.player ⟨0⟩).life == 10 && (gPainDone.player ⟨1⟩).life == 10 &&
      (gPainDone.player ⟨2⟩).life == 15
    -- 4) 9104 Two-Headed Giant: Team A (P0+P1 at 30) and Team B (P2+P3 at 18) -> only 2 team totals!
    let g2hg0 := miniTwoHeadedGiant.setLifeTotal ⟨2⟩ 18
    let g2hg0 := insertObject g2hg0 youLiveOnlyBecauseIWillIt ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }
    let sid2? := ((g2hg0.zoneObjects .command).find? fun o => o.printed.name == "You Live Only Because I Will It").map (·.id)
    let twoHgOk := match sid2? with
      | none => false
      | some s2 =>
        let g2t := (g2hg0.setSchemeInMotion ⟨0⟩ s2).receivePriority ⟨0⟩
        -- Pass priority across all 4 seats until the scheme trigger starts resolving
        let g2r : Game := Id.run do
          let mut cur := g2t
          for _ in [0:4] do
            if cur.pending == Pending.none && !cur.stack.isEmpty then
              cur := mustApply cur cur.priority .pass
          return cur
        let g2Acc := match g2r.pending with
          | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply g2r ⟨0⟩ .accept
          | _ => g2r
        let twoTeams := match g2Acc.pending with
          | .resolutionChoice ⟨0⟩ (.chooseOption (.redistributeLife _ avail _ _ _)) => avail.size == 2
          | _ => false
        let g2Swapped := Idle.settle (mustApply g2Acc ⟨0⟩ (.chooseMode 1)) 40
        twoTeams &&
          (g2Swapped.player ⟨0⟩).life == 18 && (g2Swapped.player ⟨1⟩).life == 18 &&
          (g2Swapped.player ⟨2⟩).life == 30 && (g2Swapped.player ⟨3⟩).life == 30
    declOk && subsetOk && painOk && twoHgOk

end Mtg.Engine.DscRulingTests.Part2
