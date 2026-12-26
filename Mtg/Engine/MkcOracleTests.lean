import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.MurdersAtKarlovManor
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.RavnicaClueEdition
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Murders at Karlov Manor Commander (MKC) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Murders at Karlov Manor Commander* (MKC) is recorded in
`uniqueOracleRulings` (682 unique comments across 217 ruled cards / 1,005 card-ruling pairs:
211 new MKC rulings `11853–12063` plus 471 shared with earlier sets; official Scryfall `wotc`
rulings fill the 3 split cards omitted by the new Gatherer web frontend). Full MKC
catalog-to-ruling card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer MKC rulings and mechanics across:
- **Eye of Duskmantle** (`11853`, `12057`): playing surveilled lands and casting surveilled spells
  by paying life equal to mana value, excluding cards kept on top during surveil and milled later.
- **Foreboding Steamboat** (`11905`, `11999`): APNAP two-creature exile until leaves,
  leaves-before-resolve non-exile, and attack graveyard-put + investigate.
- **Marvo, Deep Operative**: attack clash, `PlayerEvent.wonClash`, draw, free MV ≤ 8 cast from hand,
  and MV 9 rejection.
- **Gisela, Blade of Goldnight** (`11897`, `11929`, `11933`) & **Selfless Squire** (`11994`, `11995`):
  damage doubling to opponents, half-rounded-up prevention to you/your permanents, and Selfless
  Squire triggering on any prevented damage including Gisela's.
- **Esix, Fractal Bloom** (`11949`, `11951`, `11957`, `12034`, `12035`): first-token-creation copy
  replacement (including noncreature tokens), decline consuming the turn window, and prior-token
  window consumption before Esix enters.
- **Panoptic Projektor** (`11956`, `11984`, `11985`, `11989`), **Printlifter Ooze**, & **Hooded Hydra**
  (`11898`, `11906`): doubling turned-face-up triggers (3x with two copies), Ooze counting itself on
  turn-face-up, and non-doubling of Hooded Hydra's `"As ~ is turned face up"` replacement.
- **Watcher of Hours**: exile-zone time-counter removal trigger surveilling 1.
- **Enhanced Surveillance** (`11890`, `11952`, `12004`): optional +2 surveil and additive +4 with two.
- **Whispering Snitch** (`11962`) & **Erdwal Illuminator**: first-surveil-each-turn pre-entry check,
  first-investigate-each-turn extra investigate, and non-trigger on direct Clue token creation.
- **Necromancy** (`11973`, `12005`, `12018`): instant-speed own-flash cleanup sacrifice (CR 514.3a)
  vs. sorcery-speed persistence.
- **Tezzeret, Betrayer of Flesh** (`11912`, `11943`, `11944`, `12001`): `{2}` reduction on first
  artifact activated ability each turn, `{0}` / mana-ability consumption, and `-2` Vehicle animation.
- **Neheb, the Eternal** (`11871`, `11925`, `11974`, `12055`): counting life lost by opponents who
  gained life back or lost the game earlier in the turn.
- **Immortal Obligation**: `duty` counter goad + cant-attack-you + cant-block-your-creatures, and
  lifting all three when the `duty` counter is removed.
- **Hot Pursuit** (`11899`, `11908`): leaves-before-ETB suspects without goading, and ≥2 lost players
  gaining control of goaded/suspected creatures.
- **Agitator Ant** (`11867`, `11915`), **Orzhov Advokist** (`11921`, `11982`, `11983`, `12043`),
  **Serene Sleuth**: APNAP counter placement, goad-only-if-counters-placed, persistent no-attack
  restriction across Advokist departure and new creatures, and Sleuth clearing goad.
- **Stalking Leonin** (`11911`, `11958`, `11959`, `12032`): secret opponent choice, reveal exile,
  and stolen Leonin activation rejection.
- **Mob Verdict** (`11887`, `12038`) & **Prisoner's Dilemma** (`11874`): 3-player secret council
  damage + draws, and silence/snitch all-silence/all-snitch/mixed damage branches.
- **Feather, Radiant Arbiter** (`11892`, `11920`, `11938`, `11945`, `12006`, `12023`, `12053`):
  single-target noncreature spell copying for `{2}` per chosen creature, non-retriggering copies,
  and Aura spell copy entering as a token.
- **Signature MKC Cards**: *Innocuous Researcher* (`12033`), *Obscuring Aether* (`11976`),
  *Havoc Eater*, *Smuggler's Share*, *Kaust, Eyes of the Glade* (`12011`), *River of Tears*
  (`11990`, `12029`), *Frontier Warmonger* (`11882`), *Connive // Concoct* (`11879`, `12010`),
  and *Dusk // Dawn* (`11856`, `11860`, `12041`).
-/

namespace Mtg.Engine.MkcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueMkcOracleRulingCount == 682
#guard uniqueMkcOracleRulings.all (fun r => (mkcRuling r.id).id == r.id)
#guard uniqueMkcOracleRulings.all (fun r => r.sets.any (· == "mkc"))
#guard (uniqueMkcOracleRulings.filter (fun r => r.id ≥ 11853)).size == 211

/-! ### Complete verbatim check for all 211 new MKC rulings (11853–12063) -/

#guard (checkRulingComments #[
  (11853, "\"Cards in your graveyard you've surveilled this turn\" includes cards you put int"),
  (11854, "A creature removed from combat by Labyrinth of Skophos remains tapped if it was "),
  (11855, "A creature with unleash can't block if it has any +1/+1 counter on it, not just "),
  (11856, "A spell with aftermath cast from a graveyard will always be exiled afterward, wh"),
  (11857, "Afflict causes the defending player to lose life; it's not damage or combat dama"),
  (11858, "Afflict resolves before combat damage is dealt. If this loss of life brings a pl"),
  (11859, "After the additional beginning phase, the game proceeds to the ending phase (unl"),
  (11860, "All split cards have two card faces on a single card, and you put a split card o"),
  (11861, "Alternatively, if the target spell is still a legal target but can't be countere"),
  (11862, "An Equipment without reconfigure that's also a creature can't be attached to any"),
  (11863, "An ability that triggers \"whenever you surveil\" triggers after you're done surve"),
  (11864, "An ability that triggers \"whenever you surveil\" triggers after you're done surve"),
  (11865, "Ancient Stone Idol's cost is reduced for each attacking creature, not just creat"),
  (11866, "Any effects that applied to Lazav before it becomes a copy of another card will "),
  (11867, "As Agitator Ant's ability resolves, first you choose which creature you control,"),
  (11868, "As Killer Service's second ability resolves, you may sacrifice any token, not ju"),
  (11869, "Because Lazav isn't entering the battlefield when it becomes a copy of a card, a"),
  (11870, "Because damage remains marked on a creature until the damage is removed as the t"),
  (11871, "Because it triggers at the beginning of a phase, Neheb's last ability isn't a ma"),
  (11872, "Bloodthirsty Blade has no equip ability. There's normally no way to have it atta"),
  (11873, "Boros Reckoner's first ability will trigger even if it is dealt lethal damage. F"),
  (11874, "Choices are made during the resolution of Prisoner's Dilemma, so any responses t"),
  (11875, "Chulane's triggered ability doesn't count as playing a land. It can put a land c"),
  (11876, "Chulane's triggered ability resolves before the spell that caused it to trigger."),
  (11877, "Clues stop being Equipment if Armed with Proof leaves the battlefield. If any of"),
  (11878, "Clues you control will keep any abilities they previously had while they're crea"),
  (11879, "Connive's effect lasts indefinitely. It doesn't wear off during the cleanup step"),
  (11880, "Count the number of attacking creatures when Tesak, Judith's Hellhound's last ab"),
  (11881, "Creatures may still attack planeswalkers you control without their controller pa"),
  (11882, "Creatures your opponents control attacking one of your opponents will cause Fron"),
  (11883, "Damage dealt by Boros Reckoner due to its first ability isn't combat damage, eve"),
  (11884, "Damage dealt to Anya is tracked even if Anya has indestructible. For example, if"),
  (11885, "Disinformation Campaign's last ability triggers only if it's on the battlefield."),
  (11886, "Dogged Detective doesn't need to be in the graveyard when the first card is draw"),
  (11887, "Each player must vote for another player. They can't abstain."),
  (11888, "Each split card has two names. If an effect instructs you to choose a card name,"),
  (11889, "Each split card is a single card. For example, if you discard one, you've discar"),
  (11890, "Enhanced Surveillance's last ability can be activated only while it's on the bat"),
  (11891, "Even if you don't attack with any creatures during combat, you'll still get a po"),
  (11892, "Feather, Radiant Arbiter's ability triggers whenever you cast a noncreature spel"),
  (11893, "Final-Word Phantom's last ability applies only to casting spells. It does not, f"),
  (11894, "Gaining the city's blessing after a Detective you control has become blocked won"),
  (11895, "Gideon's Sacrifice doesn't change the source of the damage or whether the damage"),
  (11896, "Gideon's Sacrifice has no effect on damage already dealt earlier in the turn."),
  (11897, "Gisela doubles damage dealt to opponents and permanents your opponents control f"),
  (11898, "Hooded Hydra's last ability isn't a triggered ability. It's a replacement abilit"),
  (11899, "Hot Pursuit's second triggered ability causes you to gain control of all creatur"),
  (11900, "If Ashcloud Phoenix is face down, you can turn it face up for its morph cost, ev"),
  (11901, "If Ashcloud Phoenix leaves the graveyard before its \"dies\" ability resolves, it "),
  (11902, "If Blood Moon is on the battlefield and a player controls a face-down Zoetic Cav"),
  (11903, "If Boros Reckoner is dealt damage by multiple sources at once, such as by two cr"),
  (11904, "If Copy Catchers leaves the battlefield before its triggered ability resolves, t"),
  (11905, "If Foreboding Steamboat leaves the battlefield before its first triggered abilit"),
  (11906, "If Hooded Hydra is face down and it's turned face up some other way than by havi"),
  (11907, "If Hostile Desert becomes a creature the same turn it enters the battlefield, yo"),
  (11908, "If Hot Pursuit leaves the battlefield before its first triggered ability resolve"),
  (11909, "If Rite of the Raging Storm leaves the battlefield before attackers are declared"),
  (11910, "If Soul Snare's ability targets a creature that's attacking a planeswalker you c"),
  (11911, "If Stalking Leonin leaves the battlefield and returns, it's considered a new obj"),
  (11912, "If Tezzeret's second loyalty ability causes a Vehicle to become an artifact crea"),
  (11913, "If a Clue you control is already a creature when Tangletrove Kelp's second abili"),
  (11914, "If a blocking creature is removed from combat, the creature it blocked remains b"),
  (11915, "If a creature can't have +1/+1 counters put on it, its controller can't choose i"),
  (11916, "If a creature is attacking a planeswalker you control, it's not attacking you. S"),
  (11917, "If a creature is attacking a planeswalker, that planeswalker's controller is the"),
  (11918, "If a double-faced card is manifested, it will be put onto the battlefield face d"),
  (11919, "If a permanent spell is copied, it's put onto the battlefield as a token as the "),
  (11920, "If a permanent spell is copied, the copies are put onto the battlefield as a tok"),
  (11921, "If a player chooses to accept Orzhov Advokist's gift, that player can't attack y"),
  (11922, "If a player's starting life total is odd (Commander Vanguard? Sweet.), half that"),
  (11923, "If a spell or ability has a variable number of targets, you can't change how man"),
  (11924, "If an effect puts multiple cards from a library into a graveyard, all of those c"),
  (11925, "If an opponent loses life and subsequently loses the game before your postcombat"),
  (11926, "If an opponent loses life but Neheb leaves the battlefield before your postcomba"),
  (11927, "If another effect allows you to cast a split card with aftermath from a graveyar"),
  (11928, "If another effect allows you to cast a split card with aftermath from any zone o"),
  (11929, "If damage dealt by a source you control is being divided or assigned among multi"),
  (11930, "If damage is dealt to Anya and to your opponents at the same time, Anya may gain"),
  (11931, "If multiple creatures block a creature with afflict, afflict triggers only once."),
  (11932, "If multiple phases are added to the same point in your turn, the most recently c"),
  (11933, "If multiple replacement effects would modify how damage would be dealt, the play"),
  (11934, "If the chosen creature or planeswalker isn't on the battlefield or isn't a creat"),
  (11935, "If the copied card has an ability that can be activated only once each turn, cop"),
  (11936, "If the creature card put onto the battlefield has protection from black (or anyt"),
  (11937, "If the mana cost of the revealed card includes {X}, X is considered to be 0."),
  (11938, "If the spell that's copied is modal (that is, it says \"Choose one —\" or the like"),
  (11939, "If the target creature is a face-down creature that can't be turned face up for "),
  (11940, "If the target spell has {X} in its mana cost, use the value chosen for X when de"),
  (11941, "If the target spell is an illegal target as Counterpoint tries to resolve, it wo"),
  (11942, "If there are enough attacking creatures, Ancient Stone Idol's cost can be reduce"),
  (11943, "If you activate Tezzeret's second loyalty ability targeting a Vehicle, it will h"),
  (11944, "If you begin to activate an ability that costs mana before activating any mana a"),
  (11945, "If you cast a noncreature spell that has multiple targets, but it's targeting Fe"),
  (11946, "If you cast a spell this way and that card is exiled, it's considered a new obje"),
  (11947, "If you cast more than one Gideon's Sacrifice in one turn, all damage that would "),
  (11948, "If you cast the first half of a split card with aftermath during your turn, you'"),
  (11949, "If you choose a legendary creature, the copies will also be legendary. If this r"),
  (11950, "If you choose new targets for a spell or ability, those new targets must be lega"),
  (11951, "If you choose not to apply the replacement effect, you will not get the choice t"),
  (11952, "If you control a second Enhanced Surveillance, their effects both apply and you "),
  (11953, "If you control more than one Armed with Proof, creatures equipped with Clue Equi"),
  (11954, "If you control no creatures or planeswalkers as Gideon's Sacrifice resolves, not"),
  (11955, "If you control ten permanents but don't control a permanent or resolving spell w"),
  (11956, "If you control two copies of Panoptic Projektor, a face-down permanent turning f"),
  (11957, "If you create one or more tokens during your turn, and then Esix comes under you"),
  (11958, "If you didn't choose an opponent when Stalking Leonin entered the battlefield, y"),
  (11959, "If you have multiple Stalking Leonins, you may choose a different opponent for e"),
  (11960, "If you somehow have more than two main phases in a turn, each main phase after y"),
  (11961, "If you somehow have more than two main phases in a turn, each main phase other t"),
  (11962, "If you surveil before Whispering Snitch enters the battlefield, surveilling agai"),
  (11963, "If you're dealt damage that causes your life total to become 0 or less, you lose"),
  (11964, "In a Two-Headed Giant game, Twilight Prophet's last ability causes the opposing "),
  (11965, "In a Two-Headed Giant game, Whispering Snitch's ability causes the opposing team"),
  (11966, "In a Two-Headed Giant game, if you control more than one creature that can attac"),
  (11967, "In the unusual case where Copy Catchers becomes a copy of something else while i"),
  (11968, "Lazav copies exactly what was printed on the original card and nothing else, exc"),
  (11969, "Lifecrafter's Bestiary's second triggered ability resolves before the spell that"),
  (11970, "Mission Briefing doesn't change when you can cast the chosen card. For example, "),
  (11971, "Mission Briefing is still on the stack while you choose an instant or sorcery ca"),
  (11972, "More damage can be redirected to the chosen creature than it has toughness or to"),
  (11973, "Necromancy enters as an enchantment and then becomes an Enchant Creature Aura as"),
  (11974, "Neheb's ability checks only how much life opponents lost during the turn, not by"),
  (11975, "No player may take actions between the time you surveil and the time you return "),
  (11976, "Note that Obscuring Aether doesn't have a morph cost. Once it's turned face down"),
  (11977, "Obscuring Aether has no effect on spells that instruct you to manifest cards."),
  (11978, "Once Ashcloud Phoenix returns to the battlefield face down, each player will kno"),
  (11979, "Once Thoughtbound Phantasm has attacked, removing +1/+1 counters from it won't r"),
  (11980, "Once creatures attack or block, they remain attacking or blocking creatures thro"),
  (11981, "Once you've started to cast a spell with aftermath from your graveyard, the card"),
  (11982, "Orzhov Advokist's ability doesn't target the creatures that receive +1/+1 counte"),
  (11983, "Orzhov Advokist's effect keeps creatures from attacking you even if Orzhov Advok"),
  (11984, "Panoptic Projektor's last ability affects a permanent's own abilities that trigg"),
  (11985, "Panoptic Projektor's last ability doesn't copy the triggered ability; it just ca"),
  (11986, "Price of Fame can target a creature that's indestructible. It won't be destroyed"),
  (11987, "Price of Fame's mana value is 4, even if it costs {2} less to cast."),
  (11988, "Putting a +1/+1 counter on a creature with unleash that's already blocking won't"),
  (11989, "Replacement effects are unaffected by Panoptic Projektor's last ability. For exa"),
  (11990, "River of Tears produces {B} only after you've played a land, not after you've pu"),
  (11991, "Sacrificing Seal of Cleansing is the cost to activate its ability. Once you acti"),
  (11992, "Sacrificing Soul Snare is part of the cost to activate the ability. Once you act"),
  (11993, "Saryth's first ability doesn't care whether Saryth is tapped or untapped. The sa"),
  (11994, "Selfless Squire's first triggered ability prevents all damage that would be deal"),
  (11995, "Selfless Squire's second triggered ability doesn't trigger only when damage is p"),
  (11996, "Some cards have triggered abilities with an intervening \"if\" clause that checks "),
  (11997, "Some spells that instruct you to surveil require targets. You can't cast a spell"),
  (11998, "Split cards with aftermath have a new frame treatment—the half you can cast from"),
  (11999, "Starting with the player whose turn it is, each player in turn order chooses two"),
  (12000, "Take the Bait doesn't give the opponent whose turn it is an additional main phas"),
  (12001, "Tezzeret, Betrayer of Flesh's first ability reduces the cost of the first activa"),
  (12002, "The additional beginning phase all happens during the current turn. Any effects "),
  (12003, "The additional beginning phase will be a lot like your normal beginning phase. D"),
  (12004, "The additional cards you look at due to Enhanced Surveillance's ability are part"),
  (12005, "The bringing of the creature onto the battlefield and then putting Necromancy on"),
  (12006, "The copies created by Feather, Radiant Arbiter's last ability are created on the"),
  (12007, "The copies of Follow the Bodies created by its gravestorm ability are created on"),
  (12008, "The cost reduction ability of Ephara's Dispersal doesn't affect its mana cost or"),
  (12009, "The creature card you choose doesn't need to be a card you put in your graveyard"),
  (12010, "The creature card you return with Concoct may be one that you just surveilled in"),
  (12011, "The creature must have been turned face up before dealing combat damage to a pla"),
  (12012, "The draw step is after the upkeep step, so you'll scry 1 before you draw for the"),
  (12013, "The face-down permanent must be a creature both before it's turned face up and w"),
  (12014, "The first triggered ability can trigger only once each turn. It doesn't matter w"),
  (12015, "The instant or sorcery card you choose may be one that you just surveilled into "),
  (12016, "The last activated ability doesn't target any creature cards in graveyards. You "),
  (12017, "The mana value of a split card, such as cards with aftermath from the Amonkhet b"),
  (12018, "The sacrifice occurs only if you cast it using its own ability. If you cast it u"),
  (12019, "The same is true for the last ability and the fifth card drawn."),
  (12020, "The token copy will have Copy Catchers's abilities and will be able to create co"),
  (12021, "The token doesn't copy whether Copy Catchers is tapped or untapped, whether it h"),
  (12022, "The token is named Clue Token and has the artifact subtype Clue. Clue isn't a cr"),
  (12023, "The token that a resolving copy of a permanent spell becomes isn't \"created\" and"),
  (12024, "The tokens are normal artifacts. For example, one can be sacrificed to activate "),
  (12025, "The tokens aren't named Elemental. They are named only Lightning Rager. The rule"),
  (12026, "The total cost to cast a spell is locked in before you pay that cost. For exampl"),
  (12027, "The trigger occurs when you use the Morph ability to turn the card face up, or w"),
  (12028, "The triggered ability Case of the Shifting Visage has when it's solved and the c"),
  (12029, "The turn you play River of Tears, it will produce {B} when tapped for mana."),
  (12030, "The unleash ability applies no matter where the creature is entering the battlef"),
  (12031, "The value of X is locked in as the last ability resolves. The bonus it grants wo"),
  (12032, "There are several ways to secretly choose an opponent, including writing that pl"),
  (12033, "There's no window for you to cast spells after untapping all lands you control b"),
  (12034, "This effect applies before anything that modifies how those tokens enter the bat"),
  (12035, "This effect can apply to any token, not just creature tokens. For example, you c"),
  (12036, "Untapping and goading the attacking creatures won't remove them from combat, eve"),
  (12037, "Use the number of +1/+1 counters that were on Hooded Hydra the last time it was "),
  (12038, "Votes are cast during the resolution of Mob Verdict, so any responses to Mob Ver"),
  (12039, "When Zoetic Cavern is turned face up, any Auras on it that can't legally enchant"),
  (12040, "When putting a card onto the battlefield that requires a definition for its valu"),
  (12041, "While not on the stack, the characteristics of a split card are the combination "),
  (12042, "While resolving Lifecrafter's Bestiary's second triggered ability, you can't pay"),
  (12043, "While resolving Orzhov Advokist's ability, you choose a creature you control or "),
  (12044, "You can choose to put zero tokens or all the tokens onto the battlefield. You ca"),
  (12045, "You can look at a face-down permanent you control any time. You can't look at fa"),
  (12046, "You can target a creature that's already suspected with Nelly Borca, Impulsive A"),
  (12047, "You can't cast a spell without choosing legal targets. If all of those targets b"),
  (12048, "You can't choose to pay any alternative or additional costs for the copies. Howe"),
  (12049, "You can't sacrifice a Clue to activate its own ability and also to activate anot"),
  (12050, "You can't sacrifice a Clue to activate its own ability and also to activate the "),
  (12051, "You cast the card from your graveyard as Counterpoint resolves. You can't wait t"),
  (12052, "You compare Den Protector's power to the power of any creature trying to block i"),
  (12053, "You control all the copies, and you choose the order the copies are put on the s"),
  (12054, "You do not have to find a Dragon card if you do not want to, even if you have on"),
  (12055, "You get a postcombat main phase even if no creatures attacked during a turn. Neh"),
  (12056, "You make the choice to have the creature with unleash enter the battlefield with"),
  (12057, "You may only cast spells this way by paying the appropriate amount of life. You "),
  (12058, "You must ensure that your face-down spells and permanents can easily be differen"),
  (12059, "You only gain the life when the triggered ability resolves. If you are reduced t"),
  (12060, "You put only one +1/+1 counter on Dimir Spybug each time you surveil, no matter "),
  (12061, "You put only one +1/+1 counter on Thoughtbound Phantasm each time you surveil, n"),
  (12062, "You still control Bloodthirsty Blade while it's equipped to an opponent's creatu"),
  (12063, "You'll surveil before resolving any abilities that trigger on the target creatur")
]).isNone

-- All three MKC split cards are associated with their split-card and card-specific rulings.
#guard
  let conniveOk := #[11879, 11975, 12010].all fun rid => (mkcRuling rid).cards.contains "Connive // Concoct"
  let duskOk := #[11856, 11860, 11888, 11889, 11927, 11928, 11948, 11981, 11998, 12041].all fun rid =>
    (mkcRuling rid).cards.contains "Dusk // Dawn"
  let discOk := #[11683, 11726].all fun rid =>
    (mkcRuling rid).sets.contains "mkc" && (mkcRuling rid).cards.contains "Discovery // Dispersal"
  conniveOk && duskOk && discOk

end Mtg.Engine.MkcRulingTests.Part1

namespace Mtg.Engine.MkcRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def mkcMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def mkcThreePlayerMain : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfMkc (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentMkc (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermanentsMkc (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

private def isErrMkc {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearLibMkc (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) => if pl.id == p then { pl with library := #[] } else pl }

private def pickReplMkc (g : Game) (idx : Nat) : ReplacementId :=
  match g.pending with
  | .chooseReplacement _ cs => cs[idx]!
  | _ => panic! "expected chooseReplacement"

private def passThreeMkc (g : Game) : Game :=
  mustApply (mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass

private def testSurveil2Mkc : CardDef :=
  fromOracle [
    "Surveil Two MKC Test",
    "{U}",
    "Sorcery",
    "Surveil 2."
  ]

private def testMill1Mkc : CardDef :=
  fromOracle [
    "Mill One MKC Test",
    "{U}",
    "Sorcery",
    "Mill a card."
  ]

private def testInvestigate1Mkc : CardDef :=
  fromOracle [
    "Investigate Once MKC Test",
    "{U}",
    "Sorcery",
    "Investigate."
  ]

private def testDirectClueMkc : CardDef :=
  fromOracle [
    "Direct Clue MKC Test",
    "{U}",
    "Sorcery",
    "Create a Clue token."
  ]

private def testDeal5AnyMkc : CardDef :=
  fromOracle [
    "Lava Bolt MKC Test",
    "{R}",
    "Instant",
    "This spell deals 5 damage to any target."
  ]

private def testMv8Mkc : CardDef :=
  fromOracle [
    "Eight Mana Beast MKC Test",
    "{7}{G}",
    "Creature — Beast",
    "8/8"
  ]

private def testMv9Mkc : CardDef :=
  fromOracle [
    "Nine Mana Leviathan MKC Test",
    "{8}{U}",
    "Creature — Leviathan",
    "9/9"
  ]

private def testAuraPumpMkc : CardDef :=
  fromOracle [
    "Test Aura MKC",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2."
  ]

private def testRemoveCounterMkc : CardDef :=
  fromOracle [
    "Strip Counter MKC Test",
    "{B}",
    "Instant",
    "Remove a duty counter from target creature."
  ]

private def testNoCountersMkc : CardDef :=
  fromOracle [
    "Solemnity Lite MKC Test",
    "{W}",
    "Enchantment",
    "Creatures can't have counters put on them."
  ]

private def testArtifactTwoManaMkc : CardDef :=
  fromOracle [
    "Relic Tap MKC Test",
    "{1}",
    "Artifact",
    "{2}, {T}: Draw a card."
  ]

private def testArtifactZeroMkc : CardDef :=
  fromOracle [
    "Free Relic MKC Test",
    "{1}",
    "Artifact",
    "{0}: You gain 1 life."
  ]

private def testVehicleMkc : CardDef :=
  fromOracle [
    "Test Cart MKC",
    "{2}",
    "Artifact — Vehicle",
    "5/3",
    "Crew 3"
  ]

private def testPutLandMkc : CardDef :=
  fromOracle [
    "Ramp Drop MKC Test",
    "{G}",
    "Sorcery",
    "Put a land card from your hand onto the battlefield."
  ]

private def testExilePermMkc : CardDef :=
  fromOracle [
    "Vanish MKC Test",
    "{W}",
    "Instant",
    "Exile target permanent."
  ]

private def testControlMagicMkc : CardDef :=
  fromOracle [
    "Steal Perm MKC Test",
    "{U}",
    "Sorcery",
    "Gain control of target creature."
  ]

/-! ### 1. Eye of Duskmantle (`11853`, `12057`) -/

-- Play a surveilled land and cast a surveilled creature paying life = MV (no mana needed);
-- cards kept on top during surveil and milled later are NOT playable (ruling 11853).
#guard
  let g0 := clearLibMkc (withBlueMana (addToHand (addToHand (addPermanent mkcMain
    eyeOfDuskmantle ⟨0⟩ ⟨0⟩) testSurveil2Mkc ⟨0⟩) testMill1Mkc ⟨0⟩) ⟨0⟩ 2) ⟨0⟩
  -- Top of library (back of array): Grizzly Bears (top), Forest (2nd), Hill Giant (3rd)
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 hillGiant ⟨0⟩) forest ⟨0⟩) grizzlyBears ⟨0⟩
  let s2 := handCardNamed g0 ⟨0⟩ "Surveil Two MKC Test"
  let gSurv := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast s2.id)) ⟨0⟩ .pay)
  let looked := gSurv.scryLookedIds ⟨0⟩ 2
  -- Put Grizzly Bears into graveyard, keep Forest on top!
  let bearId := (looked.find? fun id => (gSurv.object! id).printed.name == "Grizzly Bears").get!
  let forestId := (looked.find? fun id => (gSurv.object! id).printed.name == "Forest").get!
  let gAfterSurv := Idle.settle (mustApply gSurv ⟨0⟩ (.surveil #[forestId] #[bearId])) 40
  -- Mill Forest into graveyard via other means (ruling 11853: NOT surveilled into graveyard!)
  let m1 := handCardNamed gAfterSurv ⟨0⟩ "Mill One MKC Test"
  let gAfterMill := Idle.settle (mustApply (mustApply gAfterSurv ⟨0⟩ (.cast m1.id)) ⟨0⟩ .pay) 40
  -- Forest is in graveyard (CR 400.7 new ID) but was NOT put there by surveil -> cannot play!
  let forestGy := namedGraveyardCard gAfterMill ⟨0⟩ "Forest"
  let bearGy := namedGraveyardCard gAfterMill ⟨0⟩ "Grizzly Bears"
  let forestRejected := isErrMkc (gAfterMill.apply ⟨0⟩ (.playLand forestGy.id))
  -- Grizzly Bears WAS surveilled into graveyard -> castable paying 2 life (ruling 12057: must pay life even with mana available)!
  let gWithMana := withGreenMana (gAfterMill.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1
  let gCastBear := Idle.settle (mustApply (mustApply gWithMana ⟨0⟩ (.cast bearGy.id)) ⟨0⟩ .pay) 40
  forestRejected &&
    hasPermanentMkc gCastBear ⟨0⟩ "Grizzly Bears" &&
    (gCastBear.player ⟨0⟩).life == (g0.player ⟨0⟩).life - 2 &&
    (gCastBear.player ⟨0⟩).manaPool.green == 1 &&
    (gCastBear.player ⟨0⟩).manaPool.colorless == 1

-- Surveilled land put directly into graveyard via surveil IS playable with Eye of Duskmantle.
#guard
  let g0 := clearLibMkc (withBlueMana (addToHand (addPermanent mkcMain
    eyeOfDuskmantle ⟨0⟩ ⟨0⟩) testSurveil2Mkc ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let g0 := addToLibraryTop g0 forest ⟨0⟩
  let s2 := handCardNamed g0 ⟨0⟩ "Surveil Two MKC Test"
  let gSurv := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast s2.id)) ⟨0⟩ .pay)
  let looked := gSurv.scryLookedIds ⟨0⟩ 1
  let forestId := looked[0]!
  let gAfterSurv := Idle.settle (mustApply gSurv ⟨0⟩ (.surveil #[] #[forestId])) 40
  let forestGy := namedGraveyardCard gAfterSurv ⟨0⟩ "Forest"
  let gPlayed := mustApply gAfterSurv ⟨0⟩ (.playLand forestGy.id)
  hasPermanentMkc gPlayed ⟨0⟩ "Forest"

/-! ### 2. Foreboding Steamboat (`11905`, `11999`) -/

-- Leaves battlefield before ETB resolves -> chosen creatures are NOT exiled at all (ruling 11905).
#guard
  let g0 := withWhiteMana (withBlackMana (addToHand (addToHand
    (addPermanent (addPermanent (mkcMain.addMana ⟨0⟩ .colorless 3)
      grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
    forebodingSteamboat ⟨0⟩) testExilePermMkc ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 1
  let boat := handCardNamed g0 ⟨0⟩ "Foreboding Steamboat"
  let gEtbStack := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast boat.id)) ⟨0⟩ .pay)
  let boatPerm := namedPermanent gEtbStack "Foreboding Steamboat"
  let exSp := handCardNamed gEtbStack ⟨0⟩ "Vanish MKC Test"
  let gDone := Idle.settle (mustApply (proposeTargeted gEtbStack ⟨0⟩ exSp.id (.permanent boatPerm.id)) ⟨0⟩ .pay) 40
  !hasPermanentMkc gDone ⟨0⟩ "Foreboding Steamboat" &&
    hasPermanentMkc gDone ⟨0⟩ "Grizzly Bears" &&
    hasPermanentMkc gDone ⟨1⟩ "Hill Giant"

-- Attacking with Foreboding Steamboat puts ONE exiled card into owner's graveyard and investigates.
#guard
  let g0 := readyBfMkc (withBlackMana (addToHand
    (addPermanent (addPermanent (addPermanent (mkcMain.addMana ⟨0⟩ .colorless 3)
      grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) canyonMinotaur ⟨1⟩ ⟨1⟩)
    forebodingSteamboat ⟨0⟩) ⟨0⟩ 2)
  let boat := handCardNamed g0 ⟨0⟩ "Foreboding Steamboat"
  -- Auto-selects since each player has <= 2 nontoken non-Vehicle creatures
  let gAfterEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast boat.id)) ⟨0⟩ .pay) 40
  let boatPerm := namedPermanent gAfterEtb "Foreboding Steamboat"
  -- Add a 2-power creature to crew Steamboat, remove summoning sickness on Steamboat
  let gCrewReady := readyBfMkc (addPermanent gAfterEtb grayOgre ⟨0⟩ ⟨0⟩)
  let ogre := namedPermanent gCrewReady "Gray Ogre"
  let gCrew := Idle.settle (mustApply (mustApply gCrewReady ⟨0⟩ (.activate boatPerm.id 0)) ⟨0⟩ (.choosePermanents #[ogre.id])) 40
  let gAtk := skipToPending gCrew .declareAttackers 40
  let gAttacked := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[boatPerm.id]))
  -- Choose exactly 1 exiled card to put into graveyard
  let exiledBear := (gAttacked.objects.find? (fun o => o.zone == .exile && o.printed.name == "Grizzly Bears")).get!
  let gDone := Idle.settle (mustApply gAttacked ⟨0⟩ (.choosePermanents #[exiledBear.id])) 40
  (gDone.objects.filter (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Grizzly Bears")).size == 1 &&
    (gDone.objects.filter (fun o => o.zone == .exile && o.printed.name == "Hill Giant")).size == 1 &&
    countPermanentsMkc gDone ⟨0⟩ "Clue" == 1 &&
    gDone.events.any fun e => match e.change with | .rules (.player (.investigated p)) => p == ⟨0⟩ | _ => false

-- Foreboding Steamboat: if C concedes at the exile prompt after A and B's creatures were auto-collected,
-- A and B's creatures are still exiled until Foreboding Steamboat leaves the battlefield.
#guard
  let g0 := withBlackMana (addToHand
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent
      (mkcThreePlayerMain.addMana ⟨0⟩ .colorless 3)
      grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
      grayOgre ⟨2⟩ ⟨2⟩) canyonMinotaur ⟨2⟩ ⟨2⟩) ragingGoblin ⟨2⟩ ⟨2⟩)
    forebodingSteamboat ⟨0⟩) ⟨0⟩ 2
  let boat := handCardNamed g0 ⟨0⟩ "Foreboding Steamboat"
  -- First passThree resolves Steamboat onto battlefield (ETB trigger stacks); second resolves ETB and prompts P2
  let gEtb := passThreeMkc (passThreeMkc (mustApply (mustApply g0 ⟨0⟩ (.cast boat.id)) ⟨0⟩ .pay))
  let gDone := Idle.settle (gEtb.concede ⟨2⟩) 40
  let boatPerm := namedPermanent gDone "Foreboding Steamboat"
  let bearEx? := gDone.objects.find? (fun o => o.zone == .exile && o.printed.name == "Grizzly Bears")
  let giantEx? := gDone.objects.find? (fun o => o.zone == .exile && o.printed.name == "Hill Giant")
  let (gRet, _) := gDone.move boatPerm.id (.graveyard ⟨0⟩) none
  !gDone.stillInGame ⟨2⟩ &&
    gDone.pending == .none &&
    !hasPermanentMkc gDone ⟨0⟩ "Grizzly Bears" &&
    !hasPermanentMkc gDone ⟨1⟩ "Hill Giant" &&
    bearEx?.any (fun o => boatPerm.linkedExile.contains o.id) &&
    giantEx?.any (fun o => boatPerm.linkedExile.contains o.id) &&
    hasPermanentMkc gRet ⟨0⟩ "Grizzly Bears" &&
    hasPermanentMkc gRet ⟨1⟩ "Hill Giant"

/-! ### 3. Marvo, Deep Operative (clash win trigger, draw, free MV <= 8 cast, MV 9 rejected) -/

#guard
  let g0 := clearLibMkc (clearLibMkc (readyBfMkc (addToHand (addToHand (addPermanent mkcMain
    marvoDeepOperative ⟨0⟩ ⟨0⟩) testMv8Mkc ⟨0⟩) testMv9Mkc ⟨0⟩)) ⟨0⟩) ⟨1⟩
  -- P0 top = MV 5 (Hill Giant = 4, use testMv8Mkc MV 8 on top, Forest underneath to draw), P1 top = MV 2 (Grizzly Bears)
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) testMv8Mkc ⟨0⟩
  let g0 := addToLibraryTop g0 grizzlyBears ⟨1⟩
  let marvo := namedPermanent g0 "Marvo, Deep Operative"
  let gAtk := skipToPending g0 .declareAttackers 40
  -- Declare Marvo attacking -> clash trigger resolves
  let gClash := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[marvo.id]))
  -- P0 keeps on top (mode 0), P1 keeps on top (mode 0) -> P0 wins clash (8 > 2)!
  let gClash2 := mustApply gClash ⟨0⟩ (.chooseMode 0)
  let gAfterClash := passBoth (mustApply gClash2 ⟨1⟩ (.chooseMode 0))
  -- Now P0's win-clash trigger resolved: drew 1 card, pending chooseObjects to cast MV <= 8 from hand
  let mv8InHand := handCardNamed gAfterClash ⟨0⟩ "Eight Mana Beast MKC Test"
  let mv9InHand := handCardNamed gAfterClash ⟨0⟩ "Nine Mana Leviathan MKC Test"
  let mv9Rejected := isErrMkc (gAfterClash.apply ⟨0⟩ (.choosePermanents #[mv9InHand.id]))
  let gCast := Idle.settle (mustApply gAfterClash ⟨0⟩ (.choosePermanents #[mv8InHand.id])) 40
  mv9Rejected &&
    hasPermanentMkc gCast ⟨0⟩ "Eight Mana Beast MKC Test" &&
    gCast.events.any fun e => match e.change with | .rules (.player (.wonClash p)) => p == ⟨0⟩ | _ => false

/-! ### 4. Gisela, Blade of Goldnight (`11897`, `11929`, `11933`) & Selfless Squire (`11994`, `11995`) -/

-- Gisela doubles damage to opponent (5 -> 10), prevents half rounded up to you (5 -> 3 prevented, 2 dealt),
-- and Selfless Squire triggers on Gisela's prevention to gain 3 +1/+1 counters (ruling 11995)!
#guard
  let g0 := withRedMana (withRedMana (addToHand (addToHand
    (addPermanent (addPermanent mkcMain giselaBladeOfGoldnight ⟨0⟩ ⟨0⟩) selflessSquire ⟨0⟩ ⟨0⟩)
    testDeal5AnyMkc ⟨0⟩) testDeal5AnyMkc ⟨1⟩) ⟨0⟩ 1) ⟨1⟩ 1
  -- P0 bolts P1 for 5 -> doubled to 10 by Gisela
  let bolt0 := handCardNamed g0 ⟨0⟩ "Lava Bolt MKC Test"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ bolt0.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let p1After := (g1.player ⟨1⟩).life
  -- P1 bolts P0 for 5 -> Gisela prevents ceil(5/2) = 3, deals 2 to P0; Selfless Squire gets 3 +1/+1 counters!
  let g1b := mustApply g1 ⟨0⟩ .pass
  let bolt1 := handCardNamed g1b ⟨1⟩ "Lava Bolt MKC Test"
  let g2 := Idle.settle (mustApply (proposeTargeted g1b ⟨1⟩ bolt1.id (.player ⟨0⟩)) ⟨1⟩ .pay) 40
  let squire := namedPermanent g2 "Selfless Squire"
  p1After == (g0.player ⟨1⟩).life - 10 &&
    (g2.player ⟨0⟩).life == (g0.player ⟨0⟩).life - 2 &&
    squire.status.counterCount .plusOnePlusOne == 3

-- Active-effect `PreventionKind.preventHalfDamage` respects its `RecipientFilter` (halving damage to P0 only,
-- leaving damage dealt to P1 un-halved).
#guard
  let gBase := withRedMana (withRedMana (addToHand (addToHand mkcMain
    testDeal5AnyMkc ⟨0⟩) testDeal5AnyMkc ⟨1⟩) ⟨0⟩ 1) ⟨1⟩ 1
  let g0 := gBase.createEffect (.prevention {
    id := { kind := .preventHalfDamage }
    controller := some ⟨0⟩
    affectedPlayer := ⟨0⟩
    kind := .preventHalfDamage noSourceSentinelId (.player .you) true
  } .untilEndOfTurn)
  -- P0 bolts P1 for 5 -> NOT halved because recipient is `.player .you` (P0)
  let bolt0 := handCardNamed g0 ⟨0⟩ "Lava Bolt MKC Test"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ bolt0.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  -- P1 bolts P0 for 5 -> halved rounded up (3 prevented, 2 dealt)
  let g1b := mustApply g1 ⟨0⟩ .pass
  let bolt1 := handCardNamed g1b ⟨1⟩ "Lava Bolt MKC Test"
  let g2 := Idle.settle (mustApply (proposeTargeted g1b ⟨1⟩ bolt1.id (.player ⟨0⟩)) ⟨1⟩ .pay) 40
  (g1.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 5 &&
    (g2.player ⟨0⟩).life == (g0.player ⟨0⟩).life - 2

/-! ### 5. Esix, Fractal Bloom (`11949`, `11951`, `11957`, `12034`, `12035`) -/

-- Accepting and declining Esix each emit exactly one `tokenReplacementUsed` event (no duplicate).
#guard
  let countUsed (g : Game) : Nat :=
    (g.events.filter fun e => match e.change with
      | .rules (.player (.tokenReplacementUsed p _)) => p == ⟨0⟩
      | _ => false).size
  let g0 := withBlueMana (addToHand (addPermanent (addPermanent mkcMain
    esixFractalBloom ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) testInvestigate1Mkc ⟨0⟩) ⟨0⟩ 1
  let inv := handCardNamed g0 ⟨0⟩ "Investigate Once MKC Test"
  let gRepl := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast inv.id)) ⟨0⟩ .pay)
  let gDecline := Idle.settle (mustApply gRepl ⟨0⟩ (.chooseReplacement (pickReplMkc gRepl 0))) 40
  let gAccept := Idle.settle (mustApply gRepl ⟨0⟩ (.chooseReplacement (pickReplMkc gRepl 1))) 40
  countUsed gDecline == 1 && countUsed gAccept == 1 &&
    countPermanentsMkc gAccept ⟨0⟩ "Hill Giant" == 2 &&
    countPermanentsMkc gDecline ⟨0⟩ "Clue" == 1

-- Declining Esix on first token creation burns the once-per-turn window (ruling 11951):
-- second token creation on the same turn does NOT offer Esix again.
#guard
  let g0 := withBlueMana (addToHand (addToHand (addPermanent (addPermanent mkcMain
    esixFractalBloom ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) testInvestigate1Mkc ⟨0⟩) testInvestigate1Mkc ⟨0⟩) ⟨0⟩ 2
  let inv1 := handCardNamed g0 ⟨0⟩ "Investigate Once MKC Test"
  let gRepl := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast inv1.id)) ⟨0⟩ .pay)
  -- Choice 0 declines Esix -> creates normal Clue token
  let g1 := Idle.settle (mustApply gRepl ⟨0⟩ (.chooseReplacement (pickReplMkc gRepl 0))) 40
  -- Cast second Investigate: should NOT pause for Esix!
  let inv2 := handCardNamed g1 ⟨0⟩ "Investigate Once MKC Test"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast inv2.id)) ⟨0⟩ .pay) 40
  g2.pending == .none &&
    countPermanentsMkc g2 ⟨0⟩ "Clue" == 2 &&
    countPermanentsMkc g2 ⟨0⟩ "Hill Giant" == 1

-- Creating a token BEFORE Esix enters burns the once-per-turn window (ruling 11957).
#guard
  let g0 := withBlueMana (addToHand (addToHand (addPermanent mkcMain hillGiant ⟨0⟩ ⟨0⟩)
    testInvestigate1Mkc ⟨0⟩) testInvestigate1Mkc ⟨0⟩) ⟨0⟩ 2
  let inv1 := handCardNamed g0 ⟨0⟩ "Investigate Once MKC Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast inv1.id)) ⟨0⟩ .pay) 40
  let g1b := addPermanent g1 esixFractalBloom ⟨0⟩ ⟨0⟩
  let inv2 := handCardNamed g1b ⟨0⟩ "Investigate Once MKC Test"
  let g2 := Idle.settle (mustApply (mustApply g1b ⟨0⟩ (.cast inv2.id)) ⟨0⟩ .pay) 40
  g2.pending == .none &&
    countPermanentsMkc g2 ⟨0⟩ "Clue" == 2 &&
    countPermanentsMkc g2 ⟨0⟩ "Hill Giant" == 1

/-! ### 6. Panoptic Projektor (`11956`, `11984`, `11989`), Printlifter Ooze, & Hooded Hydra (`11898`) -/

-- Turning face-down Printlifter Ooze face up with only itself on battlefield creates a 1/1 Ooze token
-- (counting Printlifter Ooze itself!); with TWO Panoptic Projektors it triggers 3 times (ruling 11956).
#guard
  let g0 := withGreenMana (addPermanent (addPermanent (mkcMain.addMana ⟨0⟩ .colorless 3)
    panopticProjektor ⟨0⟩ ⟨0⟩) panopticProjektor ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  -- Put Printlifter Ooze onto battlefield face down (disguised)
  let (g1, oozeObj) := g0.allocObject printlifterOoze ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { faceDown := true, faceDownWard := true })
  let gDone := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate oozeObj.id 0)) ⟨0⟩ .pay) 40
  let oozes := (gDone.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gDone.name o == "Ooze")
  -- 1st trigger resolves with 1 other creature (Printlifter Ooze) -> 1 counter;
  -- 2nd trigger sees 2 other creatures -> 2 counters; 3rd sees 3 -> 3 counters!
  oozes.size == 3 && oozes.all (fun o => o.status.counterCount .plusOnePlusOne ≥ 1)

-- Hooded Hydra's "As ~ is turned face up, put five +1/+1 counters on it" is a replacement effect,
-- NOT doubled by Panoptic Projektor (rulings 11898, 11989).
#guard
  let g0 := withGreenMana (addPermanent (mkcMain.addMana ⟨0⟩ .colorless 3)
    panopticProjektor ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let (g1, hydraObj) := g0.allocObject hoodedHydra ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { faceDown := true })
  let gDone := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate hydraObj.id 0)) ⟨0⟩ .pay) 40
  let hydra := gDone.object! hydraObj.id
  !hydra.status.faceDown && hydra.status.counterCount .plusOnePlusOne == 5

/-! ### 7. Watcher of Hours (exile-zone time counter removal trigger -> surveil 1) -/

#guard
  let g0 := clearLibMkc (withBlueMana (addToHand (mkcMain.addMana ⟨0⟩ .colorless 1)
    watcherOfHours ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) mountain ⟨0⟩
  let w := handCardNamed g0 ⟨0⟩ "Watcher of Hours"
  let gSusp := mustApply g0 ⟨0⟩ (.suspend w.id)
  -- Advance to P0's next upkeep -> suspend removes 1 time counter -> Watcher triggers from exile -> surveil 1!
  let gNextUpk := skipToPending gSusp (.surveil ⟨0⟩ 1 1) 120
  let wEx := (gNextUpk.objects.find? (fun o => o.zone == .exile && o.printed.name == "Watcher of Hours")).get!
  wEx.zone == .exile && wEx.status.counterCount .time == 5

-- Removing two time counters from exiled Watcher of Hours in one event triggers it twice (two separate surveil 1s).
#guard
  let g0 := clearLibMkc (withBlueMana (addToHand (mkcMain.addMana ⟨0⟩ .colorless 1)
    watcherOfHours ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) forest ⟨0⟩) mountain ⟨0⟩
  let w := handCardNamed g0 ⟨0⟩ "Watcher of Hours"
  let gSusp := mustApply g0 ⟨0⟩ (.suspend w.id)
  let wEx := (gSusp.objects.find? (fun o => o.zone == .exile && o.printed.name == "Watcher of Hours")).get!
  -- Remove 2 time counters at once -> puts 2 separate triggers on the stack!
  let gRem := (gSusp.recordRemoveCounters wEx.id .time 2 (byPlayer := some ⟨0⟩)).receivePriority ⟨0⟩
  let twoOnStack := gRem.stack.size == 2
  -- First trigger resolves -> surveil 1 (keep top), then second trigger resolves -> second surveil 1!
  let gSurv1 := passBoth gRem
  let isSurv1 := gSurv1.pending == .surveil ⟨0⟩ 1 1
  let gAfter1 := mustApply gSurv1 ⟨0⟩ (.surveil (gSurv1.scryLookedIds ⟨0⟩ 1) #[])
  let gSurv2 := passBoth gAfter1
  let isSurv2 := gSurv2.pending == .surveil ⟨0⟩ 1 1
  let gDone := Idle.settle (mustApply gSurv2 ⟨0⟩ (.surveil (gSurv2.scryLookedIds ⟨0⟩ 1) #[])) 40
  twoOnStack && isSurv1 && isSurv2 && gDone.stack.isEmpty && gDone.pending == .none

/-! ### 8. Enhanced Surveillance (`11890`, `11952`, `12004`) -/

-- Two Enhanced Surveillances stack additively (+2 + +2 = +4 -> surveil 1 becomes surveil 5, ruling 11952).
#guard
  let g0 := clearLibMkc (withBlueMana (addToHand (addPermanent (addPermanent mkcMain
    enhancedSurveillance ⟨0⟩ ⟨0⟩) enhancedSurveillance ⟨0⟩ ⟨0⟩) testSurveil2Mkc ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩)
    mountain ⟨0⟩) forest ⟨0⟩) grizzlyBears ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Surveil Two MKC Test"
  let gOpt1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay)
  let gOpt2 := mustApply gOpt1 ⟨0⟩ .accept
  let gSurv := mustApply gOpt2 ⟨0⟩ .accept
  let looked := gSurv.scryLookedIds ⟨0⟩ 6
  looked.size == 6

/-! ### 9. Whispering Snitch (`11962`) & Erdwal Illuminator -/

-- Surveiling before Whispering Snitch enters prevents it from triggering on a second surveil (ruling 11962).
#guard
  let g0 := clearLibMkc (withBlueMana (addToHand (addToHand mkcMain
    testSurveil2Mkc ⟨0⟩) testSurveil2Mkc ⟨0⟩) ⟨0⟩ 2) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) mountain ⟨0⟩
  let s1 := handCardNamed g0 ⟨0⟩ "Surveil Two MKC Test"
  let gSurv1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast s1.id)) ⟨0⟩ .pay)
  let g1 := Idle.settle (mustApply gSurv1 ⟨0⟩ (.surveil (gSurv1.scryLookedIds ⟨0⟩ 2) #[])) 40
  -- Now Whispering Snitch enters AFTER the first surveil this turn
  let g1b := addPermanent g1 whisperingSnitch ⟨0⟩ ⟨0⟩
  let s2 := handCardNamed g1b ⟨0⟩ "Surveil Two MKC Test"
  let gSurv2 := passBoth (mustApply (mustApply g1b ⟨0⟩ (.cast s2.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply gSurv2 ⟨0⟩ (.surveil (gSurv2.scryLookedIds ⟨0⟩ 2) #[])) 40
  (g2.player ⟨0⟩).life == (g0.player ⟨0⟩).life && (g2.player ⟨1⟩).life == (g0.player ⟨1⟩).life

-- Erdwal Illuminator triggers on first investigate each turn (creating 2 Clues total),
-- NOT on second investigate, and NOT on direct non-investigate Clue creation.
#guard
  let g0 := withBlueMana (addToHand (addToHand (addToHand (addPermanent mkcMain
    erdwalIlluminator ⟨0⟩ ⟨0⟩) testDirectClueMkc ⟨0⟩) testInvestigate1Mkc ⟨0⟩) testInvestigate1Mkc ⟨0⟩) ⟨0⟩ 3
  -- Direct "Create a Clue token." does NOT count as investigating!
  let dc := handCardNamed g0 ⟨0⟩ "Direct Clue MKC Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dc.id)) ⟨0⟩ .pay) 40
  let afterDirect := countPermanentsMkc g1 ⟨0⟩ "Clue"
  -- First real Investigate DOES trigger Erdwal Illuminator (+2 Clues -> 3 total)
  let inv1 := handCardNamed g1 ⟨0⟩ "Investigate Once MKC Test"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast inv1.id)) ⟨0⟩ .pay) 40
  let afterFirstInv := countPermanentsMkc g2 ⟨0⟩ "Clue"
  -- Second real Investigate does NOT trigger Erdwal Illuminator (+1 Clue -> 4 total)
  let inv2 := handCardNamed g2 ⟨0⟩ "Investigate Once MKC Test"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast inv2.id)) ⟨0⟩ .pay) 40
  afterDirect == 1 && afterFirstInv == 3 && countPermanentsMkc g3 ⟨0⟩ "Clue" == 4

/-! ### 10. Necromancy (`11973`, `12005`, `12018`) -/

-- Casting Necromancy at sorcery speed during main phase does NOT sacrifice it at cleanup.
#guard
  let g0 := withBlackMana (addToHand (addToGraveyard (mkcMain.addMana ⟨0⟩ .colorless 2)
    grizzlyBears ⟨0⟩) necromancy ⟨0⟩) ⟨0⟩ 1
  let bearGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let necro := handCardNamed g0 ⟨0⟩ "Necromancy"
  let gCast := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast necro.id)) ⟨0⟩ .pay)
  let gRes := Idle.settle (mustApply gCast ⟨0⟩ (.target (.card bearGy.id))) 40
  let gNext := skipTo gRes .upkeep 60
  hasPermanentMkc gNext ⟨0⟩ "Necromancy" && hasPermanentMkc gNext ⟨0⟩ "Grizzly Bears"

-- Necromancy's enchant restriction is bound strictly to the returned creature: attempting to move
-- Necromancy to a second creature via Codsworth, Handy Helper fails and leaves it on the returned creature.
#guard
  let g0 := readyBfMkc (withBlackMana (addToHand (addToGraveyard
    (addPermanent (addPermanent (mkcMain.addMana ⟨0⟩ .colorless 2)
      hillGiant ⟨0⟩ ⟨0⟩) codsworthHandyHelper ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩) necromancy ⟨0⟩) ⟨0⟩ 1)
  let bearGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let necro := handCardNamed g0 ⟨0⟩ "Necromancy"
  let gCast := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast necro.id)) ⟨0⟩ .pay)
  let gRes := Idle.settle (mustApply gCast ⟨0⟩ (.target (.card bearGy.id))) 40
  let necroPerm := namedPermanent gRes "Necromancy"
  let bearPerm := namedPermanent gRes "Grizzly Bears"
  let giantPerm := namedPermanent gRes "Hill Giant"
  let cods := namedPermanent gRes "Codsworth, Handy Helper"
  let canEnchantBear := gRes.auraObjCanEnchant bearPerm necroPerm
  let cantEnchantGiant := !gRes.auraObjCanEnchant giantPerm necroPerm
  -- Activate Codsworth's attach ability targeting Necromancy and Hill Giant: Necromancy must NOT move!
  let gMoved := Idle.settle
    (mustApply (mustApply (mustApply gRes ⟨0⟩ (.activate cods.id 1)) ⟨0⟩ (.target (.permanent necroPerm.id)))
      ⟨0⟩ (.target (.permanent giantPerm.id))) 40
  let necroAfter := gMoved.object! necroPerm.id
  canEnchantBear && cantEnchantGiant &&
    necroAfter.attachedTo == some bearPerm.id &&
    hasPermanentMkc gMoved ⟨0⟩ "Necromancy" &&
    hasPermanentMkc gMoved ⟨0⟩ "Grizzly Bears"

-- Casting Necromancy at instant speed using its own flash ability DOES sacrifice it at cleanup.
#guard
  let g0 := addToHand (addToGraveyard mkcMain grizzlyBears ⟨0⟩) necromancy ⟨0⟩
  let gCom := withBlackMana ((skipTo g0 .beginningOfCombat 40).addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1
  let bearGy := namedGraveyardCard gCom ⟨0⟩ "Grizzly Bears"
  let necro := handCardNamed gCom ⟨0⟩ "Necromancy"
  let gCast := passBoth (mustApply (mustApply gCom ⟨0⟩ (.cast necro.id)) ⟨0⟩ .pay)
  let gRes := Idle.settle (mustApply gCast ⟨0⟩ (.target (.card bearGy.id))) 40
  let enteredOk := hasPermanentMkc gRes ⟨0⟩ "Necromancy" && hasPermanentMkc gRes ⟨0⟩ "Grizzly Bears"
  let gNext := skipTo gRes .upkeep 60
  enteredOk && !hasPermanentMkc gNext ⟨0⟩ "Necromancy" && !hasPermanentMkc gNext ⟨0⟩ "Grizzly Bears"

-- Ruling 12018: Casting Necromancy at instant speed when another effect grants flash
-- ("You may cast spells as though they had flash.") does NOT sacrifice it at cleanup.
#guard
  let g0 := addToHand (addToGraveyard (addPermanent mkcMain highFaeTrickster ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩) necromancy ⟨0⟩
  let gCom := withBlackMana ((skipTo g0 .beginningOfCombat 40).addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1
  let bearGy := namedGraveyardCard gCom ⟨0⟩ "Grizzly Bears"
  let necro := handCardNamed gCom ⟨0⟩ "Necromancy"
  let gCast := passBoth (mustApply (mustApply gCom ⟨0⟩ (.cast necro.id)) ⟨0⟩ .pay)
  let gRes := Idle.settle (mustApply gCast ⟨0⟩ (.target (.card bearGy.id))) 40
  let gNext := skipTo gRes .upkeep 60
  hasPermanentMkc gNext ⟨0⟩ "Necromancy" && hasPermanentMkc gNext ⟨0⟩ "Grizzly Bears"

/-! ### 11. Tezzeret, Betrayer of Flesh (`11912`, `11943`, `12001`) -/

-- First activated ability of an artifact each turn costs {2} less; second does not;
-- activating a {0} ability of an artifact first consumes the discount (ruling 12001).
#guard
  let g0 := addPermanent (addPermanent (addPermanent mkcMain
    tezzeretBetrayerOfFlesh ⟨0⟩ ⟨0⟩) testArtifactTwoManaMkc ⟨0⟩ ⟨0⟩) testArtifactTwoManaMkc ⟨0⟩ ⟨0⟩
  let relics := (g0.permanentsOf ⟨0⟩).filter (fun o => g0.name o == "Relic Tap MKC Test")
  let r1 := relics[0]!
  let r2 := relics[1]!
  -- Activate r1 with 0 mana in pool -> succeeds thanks to Tezzeret's {2} discount!
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate r1.id 0)) 40
  -- Second artifact ability r2 with 0 mana in pool -> paying fails / reverses (discount already consumed)!
  let gTry2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate r2.id 0)) ⟨0⟩ .pay) 40
  let secondNeedsMana := (gTry2.handObjects ⟨0⟩).size == 1 && !(gTry2.object! r2.id).status.tapped
  -- Separate scenario: activating {0} ability first consumes the discount
  let gZero := addPermanent (addPermanent (addPermanent mkcMain
    tezzeretBetrayerOfFlesh ⟨0⟩ ⟨0⟩) testArtifactZeroMkc ⟨0⟩ ⟨0⟩) testArtifactTwoManaMkc ⟨0⟩ ⟨0⟩
  let freeRelic := namedPermanent gZero "Free Relic MKC Test"
  let paidRelic := namedPermanent gZero "Relic Tap MKC Test"
  let gZero1 := Idle.settle (mustApply gZero ⟨0⟩ (.activate freeRelic.id 0)) 40
  let gZeroTry := Idle.settle (mustApply (mustApply gZero1 ⟨0⟩ (.activate paidRelic.id 0)) ⟨0⟩ .pay) 40
  let consumedByZero := (gZeroTry.handObjects ⟨0⟩).size == 0 && !(gZeroTry.object! paidRelic.id).status.tapped
  (g1.handObjects ⟨0⟩).size == 1 && secondNeedsMana && consumedByZero

-- Tezzeret -2 animates a Vehicle keeping its printed 5/3 P/T without crewing it (rulings 11912, 11943).
#guard
  let g0 := addPermanent (addPermanent mkcMain tezzeretBetrayerOfFlesh ⟨0⟩ ⟨0⟩) testVehicleMkc ⟨0⟩ ⟨0⟩
  let tez := namedPermanent g0 "Tezzeret, Betrayer of Flesh"
  let g0 := g0.addCounters tez .loyalty 4
  let veh := namedPermanent g0 "Test Cart MKC"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate tez.id 1)) ⟨0⟩ (.target (.permanent veh.id))) 40
  let veh1 := g1.object! veh.id
  g1.isCreature veh1 && g1.power veh1 == 5 && g1.toughness veh1 == 3

/-! ### 12. Neheb, the Eternal (`11925`, `11974`, `12055`) -/

-- Neheb counts life lost by an opponent who subsequently lost the game earlier in the turn (ruling 11925).
#guard
  let g0 := addPermanent mkcThreePlayerMain nehebTheEternal ⟨0⟩ ⟨0⟩
  -- P1 loses 20 life and loses the game via SBA before postcombat main phase!
  let g1 := Idle.settle ((g0.loseLife ⟨1⟩ 20).receivePriority ⟨0⟩) 40
  let p1Lost := !g1.stillInGame ⟨1⟩
  let gPost := Idle.settle (skipTo g1 .postcombatMain 40) 40
  p1Lost && (gPost.player ⟨0⟩).manaPool.red ≥ 20

/-! ### 13. Immortal Obligation (`duty` counter goad + cant-attack-you + cant-block-your-creatures) -/

#guard
  let g0 := readyBfMkc (withWhiteMana (addToHand (addToHand
    (addPermanent (addToGraveyard (mkcThreePlayerMain.addMana ⟨0⟩ .colorless 1)
      grizzlyBears ⟨1⟩) hillGiant ⟨0⟩ ⟨0⟩)
    immortalObligation ⟨0⟩) testRemoveCounterMkc ⟨0⟩) ⟨0⟩ 1)
  let bearGy := namedGraveyardCard g0 ⟨1⟩ "Grizzly Bears"
  let oblig := handCardNamed g0 ⟨0⟩ "Immortal Obligation"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ oblig.id (.card bearGy.id)) ⟨0⟩ .pay) 40
  let bear := namedPermanent g1 "Grizzly Bears"
  let giant := namedPermanent g1 "Hill Giant"
  let hasDuty := bear.status.counterCount .duty == 1
  let goadedNow := !(g1.effectiveGoadersOf bear).isEmpty
  let cantAtkP0 := g1.creatureCantAttackDest bear ⟨0⟩
  -- Declare Hill Giant attacking P1: while Grizzly Bears has a duty counter it can't block Hill Giant!
  let gAtk0 := skipToPending g1 .declareAttackers 40
  let gAtk := withBlackMana (mustApply gAtk0 ⟨0⟩ (.declareAttackers #[giant.id] (defender := some ⟨1⟩))) ⟨0⟩ 1
  let bearAtk := gAtk.object! bear.id
  let giantAtk := gAtk.object! giant.id
  let cantBlockGiant := !gAtk.canBlock bearAtk giantAtk
  -- Removing the duty counter lifts all three restrictions (including allowing it to block Hill Giant)!
  let strip := handCardNamed gAtk ⟨0⟩ "Strip Counter MKC Test"
  let g2 := Idle.settle (mustApply (proposeTargeted gAtk ⟨0⟩ strip.id (.permanent bearAtk.id)) ⟨0⟩ .pay) 40
  let bear2 := g2.object! bear.id
  let giant2 := g2.object! giant.id
  hasDuty && goadedNow && cantBlockGiant && cantAtkP0 &&
    bear2.status.counterCount .duty == 0 &&
    (g2.effectiveGoadersOf bear2).isEmpty &&
    g2.canBlock bear2 giant2 &&
    !g2.creatureCantAttackDest bear2 ⟨0⟩

/-! ### 14. Hot Pursuit (`11899`, `11908`) -/

-- Leaving battlefield before Hot Pursuit ETB resolves -> target becomes suspected, NOT goaded (ruling 11908).
#guard
  let g0 := withWhiteMana (withRedMana (addToHand (addToHand
    (addPermanent (mkcMain.addMana ⟨0⟩ .colorless 1) grizzlyBears ⟨1⟩ ⟨1⟩)
    hotPursuit ⟨0⟩) testExilePermMkc ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let hp := handCardNamed g0 ⟨0⟩ "Hot Pursuit"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gEtbStack := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast hp.id)) ⟨0⟩ .pay)
  let gTargeted := mustApply gEtbStack ⟨0⟩ (.target (.permanent bear.id))
  let hpPerm := namedPermanent gTargeted "Hot Pursuit"
  let exSp := handCardNamed gTargeted ⟨0⟩ "Vanish MKC Test"
  let gDone := Idle.settle (mustApply (proposeTargeted gTargeted ⟨0⟩ exSp.id (.permanent hpPerm.id)) ⟨0⟩ .pay) 40
  let bearDone := gDone.object! bear.id
  !hasPermanentMkc gDone ⟨0⟩ "Hot Pursuit" &&
    bearDone.status.suspected &&
    (gDone.effectiveGoadersOf bearDone).isEmpty

/-! ### 15. Agitator Ant (`11915`), Orzhov Advokist (`11921`, `11983`), & Serene Sleuth -/

-- Agitator Ant: creature that can't have counters put on it can't be chosen to get goaded (ruling 11915).
#guard
  let g0 := addPermanent (addPermanent (addPermanent mkcMain
    agitatorAnt ⟨0⟩ ⟨0⟩) testNoCountersMkc ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gDone := Idle.settle (skipTo g0 .end 40) 40
  let bear := namedPermanent gDone "Grizzly Bears"
  bear.status.counterCount .plusOnePlusOne == 0 && (gDone.effectiveGoadersOf bear).isEmpty

-- Agitator Ant: if B concedes at the prompt after A chose a creature, C still gets to choose
-- and both A's and C's creatures get +1/+1 counters and are goaded.
#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent mkcThreePlayerMain
    agitatorAnt ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨1⟩ ⟨1⟩) hillGiant ⟨2⟩ ⟨2⟩
  let gEnd := passThreeMkc (skipTo g0 .end 40)
  let bear := namedPermanent gEnd "Grizzly Bears"
  let gAfterA := mustApply gEnd ⟨0⟩ (.choosePermanents #[bear.id])
  -- B concedes at the Agitator Ant prompt -> C is now prompted!
  let gAfterBConcede := gAfterA.concede ⟨1⟩
  let giant := namedPermanent gAfterBConcede "Hill Giant"
  let gDone := Idle.settle (mustApply gAfterBConcede ⟨2⟩ (.choosePermanents #[giant.id])) 40
  let bearDone := gDone.object! bear.id
  let giantDone := gDone.object! giant.id
  !gDone.stillInGame ⟨1⟩ &&
    bearDone.status.counterCount .plusOnePlusOne == 2 &&
    !(gDone.effectiveGoadersOf bearDone).isEmpty &&
    giantDone.status.counterCount .plusOnePlusOne == 2 &&
    !(gDone.effectiveGoadersOf giantDone).isEmpty

-- Orzhov Advokist: accepting gift bars opponent from attacking you even after Advokist leaves
-- and even with creatures that enter later (rulings 11921, 11983).
#guard
  let g0 := addPermanent (addPermanent mkcMain orzhovAdvokist ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  -- Advance past P0's turn to P1's main phase, then to P0's next upkeep so Advokist triggers!
  let gUpk := skipTo (skipTo (skipTo g0 .end 40) .precombatMain 60) .upkeep 60
  -- P0's turn upkeep -> Advokist triggers: P0 declines, P1 accepts on Grizzly Bears
  let gCh0 := passBoth gUpk
  let gCh1 := mustApply gCh0 ⟨0⟩ .decline
  let bear := namedPermanent gCh1 "Grizzly Bears"
  let gDone := Idle.settle (mustApply gCh1 ⟨1⟩ (.choosePermanents #[bear.id])) 40
  -- Remove Advokist and add a brand-new creature for P1
  let adv := namedPermanent gDone "Orzhov Advokist"
  let (g2, _) := gDone.move adv.id (.graveyard ⟨0⟩) none
  let g3 := readyBfMkc (addPermanent g2 hillGiant ⟨1⟩ ⟨1⟩)
  let newGiant := namedPermanent g3 "Hill Giant"
  (g3.object! bear.id).status.counterCount .plusOnePlusOne == 2 &&
    g3.creatureCantAttackDest newGiant ⟨0⟩

-- Serene Sleuth clears goad from opponent-goaded creatures you control at beginning of combat.
#guard
  let g0 := addPermanent (addPermanent mkcMain sereneSleuth ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.record (GameEvent.designation g0.turnNumber (g0.snapshot bear) (.goaded ⟨1⟩) true
    (cause := .gameRule .staticAbility))
  let goadedBefore := !(g1.effectiveGoadersOf (g1.object! bear.id)).isEmpty
  let gCom := Idle.settle (skipTo g1 .beginningOfCombat 40) 40
  goadedBefore &&
    (gCom.effectiveGoadersOf (gCom.object! bear.id)).isEmpty &&
    countPermanentsMkc gCom ⟨0⟩ "Clue" == 1

/-! ### 16. Stalking Leonin (`11958`, `12032`) -/

-- Stolen Stalking Leonin cannot pay the reveal-secret-player cost (ruling 11958).
#guard
  let g0 := withWhiteMana (addToHand (addToHand (mkcThreePlayerMain.addMana ⟨0⟩ .colorless 2)
    stalkingLeonin ⟨0⟩) testControlMagicMkc ⟨1⟩) ⟨0⟩ 1
  let cat := handCardNamed g0 ⟨0⟩ "Stalking Leonin"
  let gEtb := passThreeMkc (passThreeMkc (mustApply (mustApply g0 ⟨0⟩ (.cast cat.id)) ⟨0⟩ .pay))
  -- P0 secretly chooses P1 (idx 0 among [P1, P2])
  let g1 := Idle.settle (mustApply gEtb ⟨0⟩ (.chooseMode 0)) 40
  let catPerm := namedPermanent g1 "Stalking Leonin"
  -- Advance to P1's main phase, add {U}, and steal Stalking Leonin with P1
  let gP1 := withBlueMana (skipTo (skipTo g1 .end 40) .precombatMain 60) ⟨1⟩ 1
  let steal := handCardNamed gP1 ⟨1⟩ "Steal Perm MKC Test"
  let gStolen := Idle.settle (mustApply (proposeTargeted gP1 ⟨1⟩ steal.id (.permanent catPerm.id)) ⟨1⟩ .pay) 40
  -- Advance to P2's turn and have P2 attack P1: P1 tries to activate stolen Stalking Leonin -> MUST fail!
  let gP2Main := readyBfMkc (addPermanent (skipTo (skipTo gStolen .end 40) .precombatMain 60) grizzlyBears ⟨2⟩ ⟨2⟩)
  let gP2Atk := skipToPending gP2Main .declareAttackers 60
  let atkBear := namedPermanent gP2Atk "Grizzly Bears"
  let gAttacking := mustApply gP2Atk ⟨2⟩ (.declareAttackers #[atkBear.id] (defender := some ⟨1⟩))
  let gP1Prio := mustApply (mustApply gAttacking ⟨2⟩ .pass) ⟨0⟩ .pass
  isErrMkc (gP1Prio.apply ⟨1⟩ (.activate catPerm.id 0))

-- Stalking Leonin publicly reveals the secretly chosen opponent as soon as the activation cost is paid
-- (before the ability resolves on the stack).
#guard
  let g0 := withWhiteMana (addToHand (mkcThreePlayerMain.addMana ⟨0⟩ .colorless 2)
    stalkingLeonin ⟨0⟩) ⟨0⟩ 1
  let cat := handCardNamed g0 ⟨0⟩ "Stalking Leonin"
  let gEtb := passThreeMkc (passThreeMkc (mustApply (mustApply g0 ⟨0⟩ (.cast cat.id)) ⟨0⟩ .pay))
  -- P0 secretly chooses P1 ("Bob", idx 0 among [P1, P2])
  let g1 := Idle.settle (mustApply gEtb ⟨0⟩ (.chooseMode 0)) 40
  let catPerm := namedPermanent g1 "Stalking Leonin"
  -- Advance to P1's combat and have P1 attack P0 with Grizzly Bears
  let gP1Main := readyBfMkc (addPermanent (skipTo (skipTo g1 .end 40) .precombatMain 60) grizzlyBears ⟨1⟩ ⟨1⟩)
  let gP1Atk := skipToPending gP1Main .declareAttackers 60
  let atkBear := namedPermanent gP1Atk "Grizzly Bears"
  let gAttacking := mustApply gP1Atk ⟨1⟩ (.declareAttackers #[atkBear.id] (defender := some ⟨0⟩))
  -- P1 passes priority -> P2 passes priority -> P0 activates Stalking Leonin targeting attacking Bear
  let gP0Prio := mustApply (mustApply gAttacking ⟨1⟩ .pass) ⟨2⟩ .pass
  let logStart := gP0Prio.log.size
  let gAct := mustApply (mustApply gP0Prio ⟨0⟩ (.activate catPerm.id 0)) ⟨0⟩ (.target (.permanent atkBear.id))
  let newLogs := gAct.log.extract logStart gAct.log.size
  let revealedBeforeResolve :=
    !gAct.stack.isEmpty &&
    newLogs.any fun s => s.contains "reveals" && s.contains "Bob"
  let gResolved := Idle.settle gAct 40
  revealedBeforeResolve && !hasPermanentMkc gResolved ⟨1⟩ "Grizzly Bears"

/-! ### 17. Prisoner's Dilemma (`11874`): all-silence = 4, all-snitch = 8 -/

#guard
  let g0 := withRedMana (addToHand (mkcThreePlayerMain.addMana ⟨0⟩ .colorless 3)
    prisonersDilemma ⟨0⟩) ⟨0⟩ 2
  let sp := handCardNamed g0 ⟨0⟩ "Prisoner's Dilemma"
  let gC1 := passThreeMkc (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay)
  -- All silence (mode 0, mode 0) -> 4 damage to each opponent
  let gAllSilence := Idle.settle (mustApply (mustApply gC1 ⟨1⟩ (.chooseMode 0)) ⟨2⟩ (.chooseMode 0)) 40
  -- All snitch (mode 1, mode 1) -> 8 damage to each opponent
  let gAllSnitch := Idle.settle (mustApply (mustApply gC1 ⟨1⟩ (.chooseMode 1)) ⟨2⟩ (.chooseMode 1)) 40
  (gAllSilence.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 4 &&
    (gAllSilence.player ⟨2⟩).life == (g0.player ⟨2⟩).life - 4 &&
    (gAllSnitch.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 8 &&
    (gAllSnitch.player ⟨2⟩).life == (g0.player ⟨2⟩).life - 8

-- Mob Verdict with lifelink and deathtouch (via Judith, Carnage Connoisseur): creature damage uses the
-- full permanent-damage pipeline, gaining life for both player and creature damage and destroying an 8/8!
#guard
  let g0 := withRedMana (addToHand (addPermanent (addPermanent (mkcThreePlayerMain.addMana ⟨0⟩ .colorless 2)
    judithCarnageConnoisseur ⟨0⟩ ⟨0⟩) testMv8Mkc ⟨1⟩ ⟨1⟩) mobVerdict ⟨0⟩) ⟨0⟩ 2
  let sp := handCardNamed g0 ⟨0⟩ "Mob Verdict"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay
  -- Judith's cast trigger prompts mode 0 ("That spell gains deathtouch and lifelink.")
  let gJudithMode := mustApply gCast ⟨0⟩ (.chooseMode 0)
  -- Resolve Judith's trigger, then resolve Mob Verdict into secret council voting
  let gV0 := passThreeMkc (passThreeMkc gJudithMode)
  -- P0 votes P1 (idx 0 among [P1, P2]), P1 votes P0 (idx 0 among [P0, P2]), P2 votes P1 (idx 1 among [P0, P1])
  let gV1 := mustApply gV0 ⟨0⟩ (.chooseMode 0)
  let gV2 := mustApply gV1 ⟨1⟩ (.chooseMode 0)
  let gDone := Idle.settle (mustApply gV2 ⟨2⟩ (.chooseMode 1)) 40
  -- P1 took 4 damage + P1's 8/8 took 4 deathtouch damage -> P0 gained 8 life and the 8/8 died!
  (gDone.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 4 &&
    (gDone.player ⟨0⟩).life == (g0.player ⟨0⟩).life + 8 &&
    !hasPermanentMkc gDone ⟨1⟩ "Eight Mana Beast MKC Test"

-- Conceding as the last chooser in Prisoner's Dilemma or Mob Verdict preserves all earlier choices and resolves!
#guard
  -- 1. Prisoner's Dilemma: P1 chooses silence, then P2 concedes at the prompt -> P1 takes 4 damage.
  let g0 := withRedMana (addToHand (mkcThreePlayerMain.addMana ⟨0⟩ .colorless 3)
    prisonersDilemma ⟨0⟩) ⟨0⟩ 2
  let sp := handCardNamed g0 ⟨0⟩ "Prisoner's Dilemma"
  let gC1 := passThreeMkc (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay)
  let gC2 := mustApply gC1 ⟨1⟩ (.chooseMode 0)
  let gPdDone := Idle.settle (gC2.concede ⟨2⟩) 40
  let pdOk :=
    !gPdDone.stillInGame ⟨2⟩ &&
    gPdDone.pending == .none &&
    gPdDone.stack.isEmpty &&
    (gPdDone.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 4
  -- 2. Mob Verdict: P0 votes P1, P1 votes P0, then P2 concedes at the prompt -> P1 takes 2 + Bear dies, P0 draws 1.
  let m0 := withRedMana (addToHand (addPermanent (mkcThreePlayerMain.addMana ⟨0⟩ .colorless 2)
    grizzlyBears ⟨1⟩ ⟨1⟩) mobVerdict ⟨0⟩) ⟨0⟩ 2
  let mv := handCardNamed m0 ⟨0⟩ "Mob Verdict"
  let gV0 := passThreeMkc (mustApply (mustApply m0 ⟨0⟩ (.cast mv.id)) ⟨0⟩ .pay)
  let gV1 := mustApply gV0 ⟨0⟩ (.chooseMode 0)
  let gV2 := mustApply gV1 ⟨1⟩ (.chooseMode 0)
  let gMvDone := Idle.settle (gV2.concede ⟨2⟩) 40
  let mvOk :=
    !gMvDone.stillInGame ⟨2⟩ &&
    gMvDone.pending == .none &&
    gMvDone.stack.isEmpty &&
    (gMvDone.player ⟨1⟩).life == (m0.player ⟨1⟩).life - 2 &&
    !hasPermanentMkc gMvDone ⟨1⟩ "Grizzly Bears" &&
    (gMvDone.handObjects ⟨0⟩).size == 1
  -- 3. Prisoner's Dilemma: earlier chooser P1 chooses snitch, then P1 concedes while P2 is choosing;
  -- P2 chooses silence -> only remaining opponent chose silence, so P2 takes 4 (not 12)!
  let gC2Snitch := mustApply gC1 ⟨1⟩ (.chooseMode 1)
  let gAfterP1Left := gC2Snitch.concede ⟨1⟩
  let gPdEarlierDone := Idle.settle (mustApply gAfterP1Left ⟨2⟩ (.chooseMode 0)) 40
  let pdEarlierOk :=
    !gPdEarlierDone.stillInGame ⟨1⟩ &&
    gPdEarlierDone.pending == .none &&
    gPdEarlierDone.stack.isEmpty &&
    (gPdEarlierDone.player ⟨2⟩).life == (g0.player ⟨2⟩).life - 4
  pdOk && mvOk && pdEarlierOk

/-! ### 18. Feather, Radiant Arbiter (`11892`, `11920`, `12006`, `12023`) -/

-- Copying an Aura spell targeting Feather puts a token copy attached to the chosen other creature
-- without re-triggering Feather (rulings 11920, 12006).
#guard
  let g0 := withWhiteMana (addToHand (addPermanent (addPermanent (mkcMain.addMana ⟨0⟩ .colorless 2)
    featherRadiantArbiter ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testAuraPumpMkc ⟨0⟩) ⟨0⟩ 1
  let feather := namedPermanent g0 "Feather, Radiant Arbiter"
  let bear := namedPermanent g0 "Grizzly Bears"
  let aura := handCardNamed g0 ⟨0⟩ "Test Aura MKC"
  let gTrig := passBoth (mustApply (proposeTargeted g0 ⟨0⟩ aura.id (.permanent feather.id)) ⟨0⟩ .pay)
  let gDone := Idle.settle (mustApply gTrig ⟨0⟩ (.choosePermanents #[bear.id])) 40
  let tokenAuras := (gDone.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gDone.name o == "Test Aura MKC")
  tokenAuras.size == 1 &&
    gDone.power (gDone.object! feather.id) == 6 &&
    gDone.power (gDone.object! bear.id) == 4

/-! ### 19. Innocuous Researcher (`12033`), Obscuring Aether (`11976`), Havoc Eater, Smuggler's Share, Kaust (`12011`), River of Tears (`11990`), Frontier Warmonger (`11882`), Connive // Concoct (`11879`, `12010`) -/

-- Innocuous Researcher: parley investigates for each nonland revealed, each player draws;
-- accepting end-step untap bars casting spells until next turn (ruling 12033).
#guard
  let g0 := clearLibMkc (clearLibMkc (readyBfMkc (addToHand (withRedMana (addPermanent
    (addPermanent mkcMain innocuousResearcher ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) shock ⟨0⟩)) ⟨0⟩) ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨1⟩) hillGiant ⟨1⟩
  let res := namedPermanent g0 "Innocuous Researcher"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gDone := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[res.id])) 40
  -- Both revealed nonlands (Grizzly Bears + Hill Giant) -> 2 Clues + each player drew 1 card!
  let parleyOk := countPermanentsMkc gDone ⟨0⟩ "Clue" == 2 &&
    (gDone.handObjects ⟨0⟩).size == 2 && (gDone.handObjects ⟨1⟩).size == 1
  -- End step untap lands -> accept -> cannot cast Shock afterward even with {R} available!
  let gEnd := passBoth (skipTo gDone .end 40)
  let gUntapped := withRedMana (Idle.settle (mustApply gEnd ⟨0⟩ .accept) 40) ⟨0⟩ 1
  let sh := handCardNamed gUntapped ⟨0⟩ "Shock"
  parleyOk && isErrMkc (gUntapped.apply ⟨0⟩ (.cast sh.id))

-- Obscuring Aether turns itself face down into a 2/2 creature with no morph cost (ruling 11976).
#guard
  let g0 := withGreenMana (addPermanent (mkcMain.addMana ⟨0⟩ .colorless 1)
    obscuringAether ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let aether := namedPermanent g0 "Obscuring Aether"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate aether.id 0)) ⟨0⟩ .pay) 40
  let fd := g1.object! aether.id
  fd.status.faceDown && g1.isCreature fd && g1.power fd == 2 && g1.toughness fd == 2 &&
    isErrMkc (g1.apply ⟨0⟩ (.activate fd.id 0))

-- Havoc Eater gets +1/+1 counters equal to total power of creatures goaded by its ETB.
#guard
  let g0 := withRedMana (addToHand (addPermanent (mkcMain.addMana ⟨0⟩ .colorless 5)
    hillGiant ⟨1⟩ ⟨1⟩) havocEater ⟨0⟩) ⟨0⟩ 2
  let eater := handCardNamed g0 ⟨0⟩ "Havoc Eater"
  let giant := namedPermanent g0 "Hill Giant"
  let gEtb := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast eater.id)) ⟨0⟩ .pay)
  let gDone := Idle.settle (mustApply gEtb ⟨0⟩ (.target (.permanent giant.id))) 40
  let eaterPerm := namedPermanent gDone "Havoc Eater"
  eaterPerm.status.counterCount .plusOnePlusOne == 3 &&
    !(gDone.effectiveGoadersOf (gDone.object! giant.id)).isEmpty

-- Smuggler's Share creates a Treasure when an opponent had 2+ lands enter under their control this turn.
#guard
  let g0 := addPermanent mkcMain smugglersShare ⟨1⟩ ⟨1⟩
  let g1 := addToHand (addToHand (addToHand (withGreenMana g0 ⟨0⟩ 1) forest ⟨0⟩) plains ⟨0⟩) testPutLandMkc ⟨0⟩
  let f := handCardNamed g1 ⟨0⟩ "Forest"
  let g2 := mustApply g1 ⟨0⟩ (.playLand f.id)
  let ramp := handCardNamed g2 ⟨0⟩ "Ramp Drop MKC Test"
  let g4 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast ramp.id)) ⟨0⟩ .pay) 40
  let gEnd := Idle.settle (skipTo g4 .end 40) 40
  hasPermanentMkc g4 ⟨0⟩ "Plains" && countPermanentsMkc gEnd ⟨1⟩ "Treasure" == 1

-- River of Tears produces {U} if a land was PUT onto battlefield rather than PLAYED (ruling 11990),
-- and produces {B} after playing a land (ruling 12029).
#guard
  let g0 := withGreenMana (addToHand (addToHand (addPermanent mkcMain riverOfTears ⟨0⟩ ⟨0⟩)
    forest ⟨0⟩) testPutLandMkc ⟨0⟩) ⟨0⟩ 1
  let ramp := handCardNamed g0 ⟨0⟩ "Ramp Drop MKC Test"
  let gPut := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ramp.id)) ⟨0⟩ .pay) 40
  let rot := namedPermanent gPut "River of Tears"
  let gTapPut := mustApply gPut ⟨0⟩ (.activate rot.id 0)
  -- Separate scenario: PLAY a land -> River of Tears produces {B}
  let gPlay0 := addToHand (addPermanent mkcMain riverOfTears ⟨0⟩ ⟨0⟩) forest ⟨0⟩
  let f2 := handCardNamed gPlay0 ⟨0⟩ "Forest"
  let gPlay1 := mustApply gPlay0 ⟨0⟩ (.playLand f2.id)
  let rot2 := namedPermanent gPlay1 "River of Tears"
  let gTapPlay := mustApply gPlay1 ⟨0⟩ (.activate rot2.id 0)
  hasPermanentMkc gPut ⟨0⟩ "Forest" &&
    (gTapPut.player ⟨0⟩).manaPool.blue == 1 && (gTapPut.player ⟨0⟩).manaPool.black == 0 &&
    (gTapPlay.player ⟨0⟩).manaPool.black == 1 && (gTapPlay.player ⟨0⟩).manaPool.blue == 0

-- Kaust, Eyes of the Glade draws when a creature turned face up this turn deals combat damage (ruling 12011).
#guard
  let g0 := readyBfMkc (addPermanent mkcMain kaustEyesOfTheGlade ⟨0⟩ ⟨0⟩)
  let (g1, bearFd) := g0.allocObject grizzlyBears ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { faceDown := true, summoningSick := false })
  let kaust := namedPermanent g1 "Kaust, Eyes of the Glade"
  let gAtk := skipToPending g1 .declareAttackers 40
  let gAttacked := mustApply gAtk ⟨0⟩ (.declareAttackers #[bearFd.id])
  -- Activate Kaust {T} to turn attacking face-down creature face up BEFORE combat damage
  let gTurned := Idle.settle (mustApply (mustApply gAttacked ⟨0⟩ (.activate kaust.id 0)) ⟨0⟩ (.target (.permanent bearFd.id))) 40
  let gPost := Idle.settle (skipTo gTurned .postcombatMain 40) 40
  !(gPost.object! bearFd.id).status.faceDown && (gPost.handObjects ⟨0⟩).size == 1

-- Frontier Warmonger grants menace when an opponent's creature attacks another opponent (ruling 11882).
#guard
  let g0 := readyBfMkc (addPermanent (addPermanent mkcThreePlayerMain
    frontierWarmonger ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let gP1Atk := skipToPending (skipTo (skipTo g0 .end 40) .precombatMain 60) .declareAttackers 60
  let bear := namedPermanent gP1Atk "Grizzly Bears"
  let gDecl := Idle.settle (mustApply gP1Atk ⟨1⟩ (.declareAttackers #[bear.id] (defender := some ⟨2⟩))) 40
  gDecl.hasSimpleKeyword (gDecl.object! bear.id) .menace

-- Connive // Concoct: Concoct can return a creature card just surveilled into the graveyard (ruling 12010),
-- and Connive's control change lasts indefinitely past cleanup (ruling 11879).
#guard
  let g0 := clearLibMkc (withBlueMana (withBlackMana (addToHand (addToGraveyard (mkcMain.addMana ⟨0⟩ .colorless 3)
    grizzlyBears ⟨0⟩) conniveConcoct ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩
  let g0 := addToLibraryTop g0 hillGiant ⟨0⟩
  let split := handCardNamed g0 ⟨0⟩ "Connive"
  let gCast := passBoth (mustApply (mustApply g0 ⟨0⟩ (.castSplitRight split.id)) ⟨0⟩ .pay)
  let looked := gCast.scryLookedIds ⟨0⟩ 1
  let giantId := looked[0]!
  let gAfterSurv := mustApply gCast ⟨0⟩ (.surveil #[] #[giantId])
  let giantGy := namedGraveyardCard gAfterSurv ⟨0⟩ "Hill Giant"
  let gDone := Idle.settle (mustApply gAfterSurv ⟨0⟩ (.choosePermanents #[giantGy.id])) 40
  -- Also verify Connive's control change lasts past cleanup into next turn (ruling 11879)
  let gC0 := withBlueMana (addToHand (addPermanent (mkcMain.addMana ⟨0⟩ .colorless 2)
    grizzlyBears ⟨1⟩ ⟨1⟩) conniveConcoct ⟨0⟩) ⟨0⟩ 2
  let cSp := handCardNamed gC0 ⟨0⟩ "Connive"
  let oppBear := namedPermanent gC0 "Grizzly Bears"
  let gC1 := Idle.settle (mustApply (proposeTargeted gC0 ⟨0⟩ cSp.id (.permanent oppBear.id)) ⟨0⟩ .pay) 40
  let gCNext := skipTo gC1 .upkeep 60
  hasPermanentMkc gDone ⟨0⟩ "Hill Giant" && hasPermanentMkc gCNext ⟨0⟩ "Grizzly Bears"

-- Dusk // Dawn: combined mana value is 9 off the stack (ruling 12041) and Aftermath exiles Dawn on resolution (ruling 11856).
#guard
  let g0 := addToHand (addToGraveyard (withWhiteMana (mkcMain.addMana ⟨0⟩ .colorless 3) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩) duskDawn ⟨0⟩
  let ddHand := handCardNamed g0 ⟨0⟩ "Dusk"
  let mv9 := ddHand.printed.manaValue == 9
  let g1 := addToGraveyard (withWhiteMana (mkcMain.addMana ⟨0⟩ .colorless 3) ⟨0⟩ 2) duskDawn ⟨0⟩
  let g1 := addToGraveyard g1 grizzlyBears ⟨0⟩
  let ddGy := namedGraveyardCard g1 ⟨0⟩ "Dusk"
  let gAfterDawn := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.castSplitRight ddGy.id)) ⟨0⟩ .pay) 40
  mv9 &&
    (gAfterDawn.handObjects ⟨0⟩).any (·.printed.name == "Grizzly Bears") &&
    (gAfterDawn.objects.any fun o => o.zone == .exile && o.printed.name == "Dusk")

end Mtg.Engine.MkcRulingTests.Part2
