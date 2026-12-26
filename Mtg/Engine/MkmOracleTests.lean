import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MurdersAtKarlovManor
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Murders at Karlov Manor (MKM) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Murders at Karlov Manor* (MKM) is recorded in
`uniqueOracleRulings` (304 unique comments across 206 ruled cards / 1,241 card-ruling pairs:
237 new MKM rulings `11436–11672` plus 67 shared with earlier sets). Full MKM catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer MKM rulings and mechanics across:
- **Disguise & Turn Face Up** (`11441`, `11475`, `11479`, `11495`, `11547`): *Aurelia's Vindicator*
  (`Disguise {X}{W}`, LTB return, and Ruling `11475` indefinite exile when leaving before
  turned-face-up resolves), *Fugitive Codebreaker* (`thisDisguise` cost reduction & empty-hand draw),
  *Bubble Smuggler* and *Crowd-Control Warden* (`asTurnedFaceUpWithCounters`, Ruling `11479`).
- **Cloak & Face-Down Interactions** (`11451`, `11462`, `11491`, `11498`, `11612`, `11631`, `11660`,
  `11663`): *Cryptic Coat*, *Expose the Culprit* mode 2 pile cloak, *Etrata, Deadly Fugitive*
  (noncreature / *Karlov Watchdog* exile + free cast), and *Yarus, Roar of the Old Gods*.
- **Collect Evidence (CR 701.59)** (`11456`, `11461`, `11469`, `11499`, `11505`, `11506`, `11597`,
  `11602`, `11619`, `11627`, `11641`, `11656`, `11657`): *Evidence Examiner*, *Surveillance Monitor*,
  *Analyze the Pollen* + *Conspiracy Unraveler* (`11499`), *Bite Down on Crime* (`{2}` reduction),
  *Crimestopper Sprite*, *Behind the Mask*, *Extract a Confession*, *Deadly Cover-Up*
  (`movedFromHandCount`), *Urgent Necropsy* (target-sum X & X = 0), *Incinerator of the Guilty*
  (collect evidence X & X = 0 + reflexive `thatPlayer`), *Cryptex* (CR 605 mana ability),
  *Lamplight Phoenix* (`11641` self-exile exclusion), and *Kylox's Voltstrider*.
- **Cases & Solving (CR 720)** (`11436`, `11442`, `11445`, `11464`, `11513`, `11599`, `11623`,
  `11661`): *Case of the Burning Masks* (`distinctDamageSources`), *Case of the Gorgon's Kiss*
  (nontoken cards in all graveyards), *Case of the Gateway Express*, and *Case of the Stashed Skeleton*.
- **Suspect & `cantBecomeSuspected`** (`11501`, `11621`): *Airtight Alibi*, *Absolving Lammasu*,
  and ability-loss retention.
- **Signature MKM Cards**: *A Killer Among Us* (`11438`, `11586`, `11620`), *Break Out*,
  *Archdruid's Charm*, *Intrude on the Mind* (`11648`, `11655`), *Living Conundrum* (`11557`),
  *Tin Street Gossip* (`11609`), *Teysa, Opulent Oligarch* (`11503`), *Niv-Mizzet, Guildpact*
  (`11437`), *Slime Against Humanity* (`11550`, `11593`, `11607`), *Outrageous Robbery* (`11587`),
  *Split Cards* (`11665–11672`: *Cease // Desist*, *Flotsam // Jetsam*, *Fuss // Bother*,
  *Hustle // Bustle* `mustAttackOrBlockIfAble`, *Push // Pull*), *Tenth District Hero* (`11598`, `11625`),
  *Judith, Carnage Connoisseur* (`11448`, `11468`, `11569`), *Delney, Streetwise Lookout*
  (`11443`, `11589`), *Doorkeeper Thrull* (`11480`), *No Witnesses* (`controlsMost`),
  *Kellan, Inquisitive Prodigy // Tail the Suspect* (`11515`, `11604`), *Officious Interrogation*
  (`11450`, `11576`), *Ill-Timed Explosion* (`11492`), and *Pompous Gadabout* (`11470`).
-/

namespace Mtg.Engine.MkmRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14853
#guard uniqueMkmOracleRulingCount == 304
#guard uniqueMkmOracleRulings.all (fun r => (mkmRuling r.id).id == r.id)
#guard uniqueMkmOracleRulings.all (fun r => r.sets.any (· == "mkm"))
#guard (uniqueMkmOracleRulings.filter (fun r => r.id ≥ 11436)).size == 237

/-! ### Complete verbatim check for all 237 new MKM rulings (11436–11672) -/

#guard (checkRulingComments #[
(11436, "\"Solved — [Triggered ability]\" means \"[Triggered ability]. This ability triggers"),
  (11437, "A \"color pair\" is exactly two colors. There are ten color pairs in Magic: white-"),
  (11438, "A Killer Among Us's last ability can target any attacking creature token, not ju"),
  (11439, "A creature can be dealt an amount of damage greater than its toughness. For exam"),
  (11440, "A creature has been dealt excess damage if one or more sources dealt more damage"),
  (11441, "A disguise ability lets you cast a card face down by paying {3} and announcing t"),
  (11442, "A permanent that deals damage multiple times without changing zones still counts"),
  (11443, "Abilities that apply \"when [this creature] is turned face up\" will trigger an ad"),
  (11444, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect]"),
  (11445, "Activated and triggered abilities are not themselves sources of damage. The sour"),
  (11446, "An Equipment without reconfigure that's also a creature can't be attached to any"),
  (11447, "An artifact creature, land creature, or enchantment creature returned this way w"),
  (11448, "An instant or sorcery spell with deathtouch must actually deal damage to a creat"),
  (11449, "Any enters-the-battlefield abilities of the copied permanent will trigger when t"),
  (11450, "Any target players that are no longer legal targets by the time Officious Interr"),
  (11451, "Any time you have priority, you can turn a cloaked permanent you control face-up"),
  (11452, "Anzrag's Rampage counts the number of artifacts that were put into graveyards fr"),
  (11453, "Anzrag, the Quake-Mole's first ability may trigger multiple times in the same tu"),
  (11454, "Attaching Concealed Weapon with its triggered ability isn't the same as using it"),
  (11455, "Because you never \"cast\" a land card, Assemble the Players doesn't allow you to "),
  (11456, "Behind the Mask will overwrite any previous effects that set a creature or Vehic"),
  (11457, "Blood Spatter Analysis is sacrificed for having five or more bloodstain counters"),
  (11458, "Blood Spatter Analysis's reflexive triggered ability triggers and returns a crea"),
  (11459, "Case File Auditor's first ability triggers whenever a \"to solve\" ability you con"),
  (11460, "Coerced to Kill overwrites all previous effects that set the creature's base pow"),
  (11461, "Cryptex's first ability is a mana ability. It doesn't use the stack and can't be"),
  (11462, "Cryptic Coat has no equip ability. Without assistance from other cards, there's "),
  (11463, "Delney, Streetwise Lookout's last ability doesn't copy the triggered ability; it"),
  (11464, "Each Case has two special keyword abilities: to solve and solved."),
  (11465, "Each Connecting the Dots you control has its own set of face-down exiled cards. "),
  (11466, "Effects that modify a creature's power and/or toughness, such as the effect of A"),
  (11467, "Eliminate the Impossible affects only creatures your opponents control at the ti"),
  (11468, "Even 1 damage dealt to a creature from a source with deathtouch is considered le"),
  (11469, "Evidence Examiner's last ability triggers whenever you collect evidence for any "),
  (11470, "Face-down creatures don't have names unless an effect says otherwise."),
  (11471, "For both triggered abilities, it doesn't matter what happens to the attacking cr"),
  (11472, "Forensic Gadgeteer's last ability affects only abilities of artifacts you contro"),
  (11473, "Homicide Investigator's ability triggers when it dies if it's not a token."),
  (11474, "If Assemble the Players leaves the battlefield and returns to the battlefield in"),
  (11475, "If Aurelia's Vindicator leaves the battlefield before its \"turned face up\" abili"),
  (11476, "If Behind the Mask causes a Vehicle to become an artifact creature, it doesn't c"),
  (11477, "If Connecting the Dots leaves the battlefield before you activate its last abili"),
  (11478, "If Convenient Target leaves the battlefield, the creature it was enchanting will"),
  (11479, "If Crowd-Control Warden enters the battlefield at the same time as one or more c"),
  (11480, "If Doorkeeper Thrull and another creature or an artifact enter the battlefield a"),
  (11481, "If Exit Specialist becomes blocked while it's face-down, turning it face up won'"),
  (11482, "If Hedge Whisperer leaves the battlefield before its activated ability resolves,"),
  (11483, "If Homicide Investigator dies at the same time as one or more other nontoken cre"),
  (11484, "If Krenko, Baron of Tin Street dies at the same time as one or more artifacts ar"),
  (11485, "If Makeshift Binding leaves the battlefield before its triggered ability resolve"),
  (11486, "If Person of Interest is no longer on the battlefield when its triggered ability"),
  (11487, "If Red Herring can't attack for any reason (such as being tapped), then it doesn"),
  (11488, "If Rune-Brand Juggler is suspected, you can sacrifice it to pay for its own last"),
  (11489, "If Sharp-Eyed Rookie's triggered ability triggers, the stat comparison will happ"),
  (11490, "If Vein Ripper dies at the same time as one or more other creatures, its last ab"),
  (11491, "If Yarus, Roar of the Old Gods dies at the same time as one or more face-down cr"),
  (11492, "If a card discarded this way has {X} in its mana cost, X is 0."),
  (11493, "If a creature card that was exiled is no longer in exile when Kaya, Spirits' Jus"),
  (11494, "If a creature enters the battlefield with +1/+1 counters on it, consider those c"),
  (11495, "If a creature targeted by the \"turned face up\" ability dies before that ability "),
  (11496, "If a creature that is turned face up leaves the battlefield before Pyrotechnic P"),
  (11497, "If a face-down creature dies but the permanent card it becomes in the graveyard "),
  (11498, "If a permanent card that would be returned to the battlefield face down by Yarus"),
  (11499, "If a spell has an additional cost that includes collecting evidence, such as tha"),
  (11500, "If a spell or ability allows you to cast Officious Interrogation without paying "),
  (11501, "If a suspected creature loses all abilities, it will lose menace and \"This creat"),
  (11502, "If an effect refers to a Food, it means any Food artifact, not just a Food artif"),
  (11503, "If an opponent lost life and subsequently lost the game, Teysa's second ability "),
  (11504, "If another effect causes one of the returned permanents to become a creature and"),
  (11505, "If either target is an illegal target as Bite Down on Crime tries to resolve, th"),
  (11506, "If evidence was collected and an opponent has multiple creatures tied for the gr"),
  (11507, "If multiple creature cards leave your graveyard at the same time, Chalk Outline'"),
  (11508, "If multiple creature cards leave your graveyard at the same time, Insidious Root"),
  (11509, "If multiple creature cards leave your graveyard at the same time, Rot Farm Morti"),
  (11510, "If multiple creature cards leave your graveyard at the same time, Soul Enervatio"),
  (11511, "If multiple creatures block Anzrag, the Quake-Mole, its first ability still trig"),
  (11512, "If multiple creatures enter the battlefield at the same time, Sharp-Eyed Rookie'"),
  (11513, "If multiple creatures you control deal combat damage, each one counts as a sourc"),
  (11514, "If some of the creatures are illegal targets as Glint Weaver's triggered ability"),
  (11515, "If the artifact you target with Kellan, Inquisitive Prodigy's triggered ability "),
  (11516, "If the chosen target is illegal when Lightning Helix tries to resolve, it won't "),
  (11517, "If the controller of Unyielding Gatekeeper's last ability controlled the target "),
  (11518, "If the copied permanent is copying something else, then the tokens enter the bat"),
  (11519, "If the equipped creature also has menace, it can't be blocked at all."),
  (11520, "If the exiled card doesn't have a mana cost, its mana value is 0."),
  (11521, "If the permanent that was turned face up is no longer on the battlefield when Su"),
  (11522, "If the target creature becomes an illegal target, Concealed Weapon remains on th"),
  (11523, "If the target creature is an illegal target as Makeshift Binding's ability tries"),
  (11524, "If the target creature is an illegal target as Vitu-Ghazi Inspector's triggered "),
  (11525, "If the target creature is tapped or is affected by a spell or ability that says "),
  (11526, "If the target noncreature artifact is a Vehicle, its power and toughness will be"),
  (11527, "If the target nonland permanent is an illegal target as Unauthorized Exit tries "),
  (11528, "If the target of Forum Familiar's last ability is illegal when the ability tries"),
  (11529, "If the target of Lazav, Wearer of Faces's first ability is illegal as the abilit"),
  (11530, "If the target of The Pride of Hull Clade's last ability deals combat damage to a"),
  (11531, "If the top card of your library has a disguise or morph ability, you can cast it"),
  (11532, "If this spell is copied and the effect that copies the spell allows a player to "),
  (11533, "If you activate Anzrag, the Quake-Mole's last ability, but each creature the def"),
  (11534, "If you activate Anzrag, the Quake-Mole's last ability, only one creature is requ"),
  (11535, "If you are casting a spell from your graveyard (for example, a spell with flashb"),
  (11536, "If you cast a spell \"without paying its mana cost\", you can't choose to cast it "),
  (11537, "If you cast a spell \"without paying its mana cost\", you can't choose to cast it "),
  (11538, "If you cast a spell for another cost \"rather than pay its mana cost\", you can't "),
  (11539, "If you cast a spell with the alternative collect evidence cost offered by Conspi"),
  (11540, "If you choose the second mode and the creature you don't control is not a legal "),
  (11541, "If you choose the second mode and your creature is not a legal target as Archdru"),
  (11542, "If you control multiple copies of A Killer Among Us, you may choose the same or "),
  (11543, "If you control no creatures as Repulsive Mutation is resolving, the amount of ma"),
  (11544, "If you controlled the target permanent earlier in the turn but not at the time U"),
  (11545, "If you find only one Forest card with Flourishing Bloom-Kin's last ability, you'"),
  (11546, "If you have no cards in hand as Case of the Crimson Pulse's first ability resolv"),
  (11547, "If you have no cards in hand when Fugitive Codebreaker's last ability resolves, "),
  (11548, "If you haven't drawn more than one card by the time a beginning of combat step b"),
  (11549, "If you leave the game, the exiled cards remain exiled face down indefinitely. No"),
  (11550, "If you own face-down cards in exile, they won't count toward the value of X, eve"),
  (11551, "If you somehow control two Delney, Streetwise Lookouts, abilities of creatures y"),
  (11552, "If you target a creature or planeswalker with ward, you may still pay the ward c"),
  (11553, "If you target a creature or planeswalker with ward, you may still pay the ward c"),
  (11554, "If you target a creature with ward, you may still pay the ward cost, but Out Col"),
  (11555, "If you target a creature with ward, you may still pay the ward cost, but Slice f"),
  (11556, "If you target a creature you control with Get a Leg Up, remember to count that c"),
  (11557, "If you're instructed to draw more than one card and you have fewer cards in your"),
  (11558, "If your life total is brought to 0 or less at the same time that Barbed Servitor"),
  (11559, "Illicit Masquerade's last ability affects all creatures you control with imposto"),
  (11560, "In a Two-Headed Giant game, Polygraph Orb's last ability causes both opponents t"),
  (11561, "In a multiplayer game, if an opponent leaves the game, all of the cards they own"),
  (11562, "In the rare case where Insidious Roots is a creature token, it will grant itself"),
  (11563, "In the unusual case where Due Diligence's second ability triggers and then Due D"),
  (11564, "In the unusual case where Public Thoroughfare is untapped as its triggered abili"),
  (11565, "Innocent Bystander's ability triggers only if it's dealt 3 or more damage all at"),
  (11566, "It doesn't matter what happens to the creatures in response. As long as you atta"),
  (11567, "It doesn't matter what happens to the creatures in response. As long as you atta"),
  (11568, "It doesn't matter what happens to the creatures in response. As long as you atta"),
  (11569, "Judith, Carnage Connoisseur's triggered ability resolves before the spell that c"),
  (11570, "Lumbering Laundry's first ability doesn't let you look at face-down spells you d"),
  (11571, "Marketwatch Phantom's ability checks the power of a creature only at the moment "),
  (11572, "Neighborhood Guardian's ability checks the power of a creature only at the momen"),
  (11573, "Neither of these abilities have durations. If one of them resolves, it will rema"),
  (11574, "None of the nonbasic lands are targets of Krenko's Buzzcrusher's triggered abili"),
  (11575, "Normally, combat damage is dealt all at the same time. In that case, Yarus, Roar"),
  (11576, "Officious Interrogation's mana value doesn't change no matter how many targets i"),
  (11577, "Once Exit Specialist has been blocked, increasing the blocking creature's power "),
  (11578, "Once Pompous Gadabout has been blocked by a creature, turning that creature face"),
  (11579, "Once a Detective has been blocked, attaching Burden of Proof to a creature block"),
  (11580, "Once a creature you control has become blocked, reducing its power to 2 or less "),
  (11581, "Once an ability of a creature you control has triggered, reducing its power to 2"),
  (11582, "Once it has resolved, Lumbering Laundry's first ability lets you look at face-do"),
  (11583, "Once you announce you're casting a spell, no player may take actions until the s"),
  (11584, "Once you determine the cost to cast The Pride of Hull Clade, you may activate ma"),
  (11585, "Only the controller of Dramatic Accusation may activate its ability."),
  (11586, "Only the player who secretly chose the creature type can reveal the creature typ"),
  (11587, "Players pay all costs and follow all normal timing rules for cards played from e"),
  (11588, "Proft's Eidetic Memory's last ability looks at how many cards you've drawn this "),
  (11589, "Replacement effects are unaffected by Delney, Streetwise Lookout's last ability."),
  (11590, "Replacement effects, such as a permanent entering the battlefield tapped or with"),
  (11591, "Sacrificing an artifact after Furtive Courier has been blocked won't cause it to"),
  (11592, "Similarly, an instant or sorcery spell with lifelink must actually deal damage i"),
  (11593, "Slime Against Humanity isn't put into your graveyard until after it finishes res"),
  (11594, "Snarling Gorehound's ability checks the power of a creature only at the moment i"),
  (11595, "Something that changes zones becomes a new object in that zone and will therefor"),
  (11596, "Starting with the next opponent in turn order (or, if you cast Extract a Confess"),
  (11597, "Surveillance Monitor's last ability triggers whenever you collect evidence for a"),
  (11598, "Tenth District Hero's second ability checks whether it's a Detective. It doesn't"),
  (11599, "The \"to solve\" ability of Case of the Gorgon's Kiss looks at what type the cards"),
  (11600, "The Pride of Hull Clade's cost reduction ability can't reduce the total cost to "),
  (11601, "The Pride of Hull Clade's mana value doesn't change no matter what the total tou"),
  (11602, "The collect evidence ability of Analyze the Pollen allows you to find a nonbasic"),
  (11603, "The effect of Case of the Locked Hothouse that allows you to play an additional "),
  (11604, "The effect of Tail the Suspect that allows you to play an additional land is cum"),
  (11605, "The effects from Tenth District Hero's abilities overwrite other effects that se"),
  (11606, "The first step of casting a spell is to move it to the stack. If this causes the"),
  (11607, "The last ability of Slime Against Humanity also lets you ignore the \"singleton\" "),
  (11608, "The last ability of Slime Against Humanity lets you ignore the \"four-of\" rule. I"),
  (11609, "The mana produced by Tin Street Gossip can't be used to cast a spell that instru"),
  (11610, "The meaning of \"solved\" differs based on what type of ability follows it. \"Solve"),
  (11611, "The number of creatures you control is checked only once, as Get a Leg Up resolv"),
  (11612, "The pile is shuffled to disguise from your opponents which cloaked creature is w"),
  (11613, "The spell or permanent's owner chooses whether to put it on the top or bottom of"),
  (11614, "The target token copies the printed values of the card in exile, with the noted "),
  (11615, "The tokens copy exactly what was printed on the original permanent and nothing e"),
  (11616, "The trigger event doesn't have to specify artifacts or creatures entering the ba"),
  (11617, "The value of X is checked only once, as Niv-Mizzet, Guildpact's triggered abilit"),
  (11618, "The value of X is determined only once, as Proft's Eidetic Memory's last ability"),
  (11619, "The value of X is locked in after you choose targets but before you pay costs fo"),
  (11620, "There are several ways to secretly choose one of the creature types, including w"),
  (11621, "There's no limit to the number of creatures that can be suspected simultaneously"),
  (11622, "To determine the number of differently named creature tokens you control, count "),
  (11623, "Tokens are not cards and, as such, do not count toward Case of the Gorgon's Kiss"),
  (11624, "Tunnel Tipster's first ability will trigger as long as a face-down creature ente"),
  (11625, "Typically, Tenth District Hero's abilities are activated in the order they appea"),
  (11626, "Unless a token is a copy of another permanent or was explicitly given a name by "),
  (11627, "Unlike many other effects of this kind, Deadly Cover-Up allows its controller to"),
  (11628, "Use the power of the sacrificed creatures as they last existed on the battlefiel"),
  (11629, "When a creature enters the battlefield under your control, check its power and t"),
  (11630, "When comparing the stats as Sharp-Eyed Rookie's ability resolves, it's possible "),
  (11631, "While Karlov Watchdog is on the battlefield, opponents can't attempt to turn fac"),
  (11632, "While resolving Polygraph Orb's last ability, your opponent chooses a card to be"),
  (11633, "Wispdrinker Vampire's activated ability affects only creatures you control at th"),
  (11634, "Wispdrinker Vampire's triggered ability checks the power of a creature only at t"),
  (11635, "You can activate Tenth District Hero's second ability regardless of what creatur"),
  (11636, "You can discard an instant card, a sorcery card, a creature card with flying, or"),
  (11637, "You can pay the cost of \"discard your hand\" even if your hand contains zero card"),
  (11638, "You can sacrifice any creature you control that dealt damage this turn to pay Tr"),
  (11639, "You can't cast Reasonable Doubt just to suspect a creature. There has to be a sp"),
  (11640, "You can't choose the second mode for Archdruid's Charm unless you and another pl"),
  (11641, "You can't exile Lamplight Phoenix from your graveyard to pay the collect evidenc"),
  (11642, "You cast the copy while Reenact the Crime is resolving and still on the stack. Y"),
  (11643, "You choose all targets for Kaya, Spirits' Justice's last ability."),
  (11644, "You choose how many targets Glint Weaver's triggered ability has and how the cou"),
  (11645, "You choose how many targets Officious Interrogation has and what those targets a"),
  (11646, "You choose whether or not to cast a spell from among the exiled cards as Kylox's"),
  (11647, "You choose which spells to cast (if any) as Kylox, Visionary Inventor's last abi"),
  (11648, "You decide which opponent chooses the pile while resolving Intrude on the Mind."),
  (11649, "You don't choose a target at the time Undercity Eliminator's ability triggers. R"),
  (11650, "You don't choose a target creature card to return from your graveyard to your ha"),
  (11651, "You don't choose a target for Cornered Crook's ability at the time it triggers. "),
  (11652, "You don't choose a target for Sample Collector's ability at the time it triggers"),
  (11653, "You don't have to choose a target for Absolving Lammasu's last ability. However,"),
  (11654, "You don't have to choose any targets for Out Cold. However, if you do, and all o"),
  (11655, "You may choose to put all of the cards into one pile and leave the other pile em"),
  (11656, "You may collect evidence 0, but you would be a lazy detective with no crispy cul"),
  (11657, "You may target a creature that is already tapped with Crimestopper Sprite's last"),
  (11658, "You may target an Equipment card that can't legally be attached to Magnetic Snuf"),
  (11659, "You may turn Concealed Weapon face up even if you don't control any creatures."),
  (11660, "You might be unable to turn a face-down creature face up because it's an instant"),
  (11661, "You need to control the sources that dealt damage only at the times when they de"),
  (11662, "You pay all costs and follow all normal timing rules for the card played from ex"),
  (11663, "You'll still cloak the top card of your library even if Cryptic Coat isn't on th"),
  (11664, "Your opponents can't look at cards they own that you cloaked."),
  (11665, "A split card's characteristics are a combination of its two halves while it is n"),
  (11666, "Each split card has two names. If an effect instructs you to choose a card name,"),
  (11667, "Each split card is a single card. For example, if you discard a split card, you'"),
  (11668, "If an effect allows you to cast a spell with certain characteristics, consider o"),
  (11669, "If the creature targeted by Hustle is tapped or is affected by a spell or abilit"),
  (11670, "Split cards have two card faces on a single card. The characteristics of the hal"),
  (11671, "To cast a split card, choose one of its halves to cast. There's no way to cast b"),
  (11672, "You choose whether to cast spells from opponents' graveyards as Jetsam resolves.")
]).isNone

-- All five MKM split cards are associated with their shared split-card, Hustle, Jetsam, Clue, and free-cast rulings.
#guard
  let splits := #["Cease // Desist", "Flotsam // Jetsam", "Fuss // Bother", "Hustle // Bustle", "Push // Pull"]
  let sharedSplitOk := #[11665, 11666, 11667, 11668, 11670, 11671].all fun rid =>
    splits.all (mkmRuling rid).cards.contains
  let hustleOk := (mkmRuling 11669).cards.contains "Hustle // Bustle"
  let jetsamOk := #[158, 196, 1655, 1656, 1657, 1658, 1659, 11672].all fun rid =>
    (mkmRuling rid).cards.contains "Flotsam // Jetsam" && (mkmRuling rid).sets.contains "mkm"
  sharedSplitOk && hustleOk && jetsamOk

end Mtg.Engine.MkmRulingTests.Part1

namespace Mtg.Engine.MkmRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def mkmMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfMkm (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentMkm (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermanentsMkm (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

private def isErrMkm {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearLibMkm (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def mkmThreePlayerMain : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def exileObjsMkm (g : Game) : Array GameObject :=
  g.objects.filter (·.zone == .exile)

private def libObjsMkm (g : Game) (p : PlayerId) : Array GameObject :=
  g.objects.filter (·.zone == Zone.library p)

private def gyObjsMkm (g : Game) (p : PlayerId) : Array GameObject :=
  g.objects.filter (·.zone == Zone.graveyard p)

private def testColorlessPipSpellMkm : CardDef :=
  fromOracle [
    "Void Dart MKM Test",
    "{C}",
    "Instant",
    "Void Dart MKM Test deals 2 damage to any target."
  ]

private def testDressDownMkm : CardDef :=
  fromOracle [
    "Dress Down MKM Test",
    "{1}{U}",
    "Enchantment",
    "Creatures lose all abilities."
  ]

private def testIndestructibleArtifactMkm : CardDef :=
  fromOracle [
    "Darksteel Relic MKM Test",
    "{0}",
    "Artifact",
    "Indestructible"
  ]

private def testTwoColorWUMkm : CardDef :=
  fromOracle [
    "Azorius Bear MKM Test",
    "{W}{U}",
    "Creature — Human",
    "2/2"
  ]

private def testTwoColorWUMkm2 : CardDef :=
  fromOracle [
    "Azorius Knight MKM Test",
    "{W}{U}",
    "Creature — Knight",
    "2/2"
  ]

private def testTwoColorRGMkm : CardDef :=
  fromOracle [
    "Gruul Bear MKM Test",
    "{R}{G}",
    "Creature — Goblin",
    "2/2"
  ]

private def testThreeColorMkm : CardDef :=
  fromOracle [
    "Bant Bear MKM Test",
    "{G}{W}{U}",
    "Creature — Elf",
    "2/2"
  ]

private def testXSpellMkm : CardDef :=
  fromOracle [
    "Blaze MKM Test",
    "{X}{R}",
    "Sorcery",
    "Blaze MKM Test deals X damage to any target."
  ]

private def testVanilla55Mkm : CardDef :=
  fromOracle [
    "Giant Ox MKM Test",
    "{3}{G}",
    "Creature — Ox",
    "5/5"
  ]

private def testVanilla44Mkm : CardDef :=
  fromOracle [
    "Hill Beast MKM Test",
    "{3}{G}",
    "Creature — Beast",
    "4/4"
  ]

private def testVanilla11Mkm : CardDef :=
  fromOracle [
    "Tiny Rat MKM Test",
    "{B}",
    "Creature — Rat",
    "1/1"
  ]

private def testSplitSecondMkm : CardDef :=
  fromOracle [
    "Sudden Shock MKM Test",
    "{1}{R}",
    "Instant",
    "Split second",
    "Sudden Shock MKM Test deals 2 damage to any target."
  ]

private def testStealEnchantMkm : CardDef :=
  fromOracle [
    "Steal Enchantment MKM Test",
    "{U}{U}",
    "Enchantment — Aura",
    "Enchant permanent",
    "You control enchanted permanent."
  ]

private def testPingerMkm : CardDef :=
  fromOracle [
    "Pinger MKM Test",
    "{R}",
    "Creature — Wizard",
    "1/1",
    "{T}: This creature deals 1 damage to any target."
  ]

private def testTokenMakerMkm : CardDef :=
  fromOracle [
    "Token Maker MKM Test",
    "{W}",
    "Sorcery",
    "Create three 1/1 white Soldier creature tokens."
  ]

private def testWipeMkm : CardDef :=
  fromOracle [
    "Wrath MKM Test",
    "{2}{W}{W}",
    "Sorcery",
    "Destroy all creatures."
  ]

/-! ### 1. Disguise {X}, `thisDisguise`, and `asTurnedFaceUpWithCounters` (11441, 11475, 11479, 11547) -/

#guard
  -- 11441 & 11475: Aurelia's Vindicator cast face down via Disguise ({3}), turned face up with X = 2
  -- exiles two target creatures; when Vindicator later leaves the battlefield, both return to owners' hands.
  -- Second half (Ruling 11475): destroying Vindicator in response to its turned-face-up trigger makes the
  -- LTB trigger resolve first (doing nothing) and then the turned-face-up trigger exiles its target indefinitely.
  let g0 := addPermanent (addPermanent (addToHand (mkmMain.addMana ⟨0⟩ .colorless 3) aureliasVindicator ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let vind := handCardNamed g0 ⟨0⟩ "Aurelia's Vindicator"
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast vind.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let g2 := Idle.settle g1 40
  let fd := ((g2.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!
  let g3 := withWhiteMana (g2.addMana ⟨0⟩ .colorless 5) ⟨0⟩ 1
  let g4 := mustApply (mustApply (mustApply g3 ⟨0⟩ (.activate fd.id 0)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  -- Turn-face-up trigger goes on stack asking for up to 2 targets
  let g5 := mustApply g4 ⟨0⟩ (.targets #[.permanent bear.id, .permanent giant.id])
  let gEx := Idle.settle g5 40
  let bothExiled := !hasPermanentMkm gEx ⟨1⟩ "Grizzly Bears" && !hasPermanentMkm gEx ⟨1⟩ "Hill Giant" &&
    ((exileObjsMkm gEx).filter fun o => o.printed.name == "Grizzly Bears" || o.printed.name == "Hill Giant").size == 2
  -- Kill Vindicator with Murder -> LTB returns both to opponent's hand
  let gKill := withBlackMana (addToHand (gEx.addMana ⟨0⟩ .colorless 1) murder ⟨0⟩) ⟨0⟩ 2
  let mur := handCardNamed gKill ⟨0⟩ "Murder"
  let gRet := Idle.settle (mustApply (mustApply (mustApply gKill ⟨0⟩ (.cast mur.id)) ⟨0⟩ (.target (.permanent fd.id))) ⟨0⟩ .pay) 40
  let bothReturned := (gRet.handObjects ⟨1⟩).any (·.printed.name == "Grizzly Bears") &&
    (gRet.handObjects ⟨1⟩).any (·.printed.name == "Hill Giant")
  -- Ruling 11475: Vindicator dies BEFORE turned-face-up resolves -> exiled creature stays exiled!
  let gR0 := addPermanent (addToHand (mkmMain.addMana ⟨0⟩ .colorless 3) aureliasVindicator ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let vindR := handCardNamed gR0 ⟨0⟩ "Aurelia's Vindicator"
  let bearR := namedPermanent gR0 "Grizzly Bears"
  let gR1 := Idle.settle (mustApply (mustApply (mustApply gR0 ⟨0⟩ (.cast vindR.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let fdR := ((gR1.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!
  let gR2 := withBlackMana (withWhiteMana (addToHand (gR1.addMana ⟨0⟩ .colorless 5) murder ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  let gR3 := mustApply (mustApply (mustApply gR2 ⟨0⟩ (.activate fdR.id 0)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay
  let gR4 := mustApply gR3 ⟨0⟩ (.target (.permanent bearR.id))
  let murR := handCardNamed gR4 ⟨0⟩ "Murder"
  let gR5 := mustApply (mustApply (mustApply gR4 ⟨0⟩ (.cast murR.id)) ⟨0⟩ (.target (.permanent fdR.id))) ⟨0⟩ .pay
  let gRDone := Idle.settle gR5 60
  let ruling11475Ok := !hasPermanentMkm gRDone ⟨1⟩ "Grizzly Bears" &&
    !(gRDone.handObjects ⟨1⟩).any (·.printed.name == "Grizzly Bears") &&
    (exileObjsMkm gRDone).any (·.printed.name == "Grizzly Bears")
  bothExiled && bothReturned && ruling11475Ok

#guard
  -- Fugitive Codebreaker (thisDisguise cost reduction) & Ruling 11547 (empty hand draws 3 cards):
  -- With 4 instants/sorceries in graveyard, Disguise {5}{R} costs only {1}{R}.
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard
    (addToHand (mkmMain.addMana ⟨0⟩ .colorless 3) fugitiveCodebreaker ⟨0⟩)
    lightningBolt ⟨0⟩) shock ⟨0⟩) lightningBolt ⟨0⟩) shock ⟨0⟩
  let fc := handCardNamed g0 ⟨0⟩ "Fugitive Codebreaker"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fc.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let fd := ((g1.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!
  let g2 := withRedMana (g1.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate fd.id 0)) ⟨0⟩ .pay) 40
  let fcUp := g3.object! fd.id
  !fcUp.status.faceDown && g3.name fcUp == "Fugitive Codebreaker" && (g3.handObjects ⟨0⟩).size == 3

#guard
  -- Bubble Smuggler & Crowd-Control Warden (asTurnedFaceUpWithCounters, Ruling 11479):
  -- Bubble Smuggler turned face up gets four +1/+1 counters (2/1 -> 6/5).
  -- Crowd-Control Warden turned face up with 2 other creatures gets two +1/+1 counters (4/4 -> 6/6).
  let g0 := addPermanent (addPermanent (addToHand (mkmMain.addMana ⟨0⟩ .colorless 6) bubbleSmuggler ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 crowdControlWarden ⟨0⟩
  let bs := handCardNamed g0 ⟨0⟩ "Bubble Smuggler"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bs.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let fdBs := ((g1.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!
  let cw := handCardNamed g1 ⟨0⟩ "Crowd-Control Warden"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast cw.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let fdCw := ((g2.permanentsOf ⟨0⟩).find? (fun o => o.status.faceDown && o.id != fdBs.id)).get!
  -- Turn Bubble Smuggler face up for {5}{U}
  let g3 := withBlueMana (g2.addMana ⟨0⟩ .colorless 5) ⟨0⟩ 1
  let g4 := mustApply (mustApply g3 ⟨0⟩ (.activate fdBs.id 0)) ⟨0⟩ .pay
  -- Turn Crowd-Control Warden face up for {3}{G/W}{G/W} (3 other creatures: Bears, Elves, Bubble Smuggler)
  let g5 := withGreenMana (g4.addMana ⟨0⟩ .colorless 3) ⟨0⟩ 2
  let g6 := mustApply (mustApply g5 ⟨0⟩ (.activate fdCw.id 0)) ⟨0⟩ .pay
  let bsUp := g6.object! fdBs.id
  let cwUp := g6.object! fdCw.id
  bsUp.status.counterCount .plusOnePlusOne == 4 && g6.power bsUp == 6 && g6.toughness bsUp == 5 &&
    cwUp.status.counterCount .plusOnePlusOne == 3 && g6.power cwUp == 7 && g6.toughness cwUp == 7

/-! ### 2. Cloak, Cryptic Coat, Expose the Culprit, Etrata, Karlov Watchdog, Yarus (11451, 11498, 11612, 11631, 11660, 11663) -/

#guard
  -- 11451 & 11663: Cryptic Coat ETB cloaks top card (Grizzly Bears) and attaches; turning cloaked creature
  -- face up via mana cost doesn't use the stack. Even if Coat is destroyed in response to ETB, it still cloaks!
  let g0 := addToLibraryTop (withBlueMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 2) crypticCoat ⟨0⟩) ⟨0⟩ 1) grizzlyBears ⟨0⟩
  let coat := handCardNamed g0 ⟨0⟩ "Cryptic Coat"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast coat.id)) ⟨0⟩ .pay) 40
  let fd := ((g1.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!
  let coatBf := namedPermanent g1 "Cryptic Coat"
  let attachedOk := coatBf.attachedTo == some fd.id && g1.power fd == 3 && g1.toughness fd == 2
  -- Turn cloaked Grizzly Bears face up for {1}{G}
  let g2 := withGreenMana (g1.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.activate fd.id 0)) ⟨0⟩ .pay
  let bearUp := g3.object! fd.id
  attachedOk && g3.stack.isEmpty && !bearUp.status.faceDown && g3.name bearUp == "Grizzly Bears" && g3.power bearUp == 3

#guard
  -- 11612: Expose the Culprit mode 2 exiles chosen face-up creatures with disguise in a face-down pile,
  -- shuffles that pile, and cloaks them.
  let g0 := addPermanent (addPermanent mkmMain bubbleSmuggler ⟨0⟩ ⟨0⟩) fugitiveCodebreaker ⟨0⟩ ⟨0⟩
  let id1 := (namedPermanent g0 "Bubble Smuggler").id
  let id2 := (namedPermanent g0 "Fugitive Codebreaker").id
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) exposeTheCulprit ⟨0⟩) ⟨0⟩ 1
  let exp := handCardNamed g0 ⟨0⟩ "Expose the Culprit"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast exp.id)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay
  let g2 := passBoth (passBoth g1) -- resolve Fugitive Codebreaker's prowess trigger, then Expose the Culprit
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[id1, id2])
  let gDone := Idle.settle g3 40
  let fds := (gDone.permanentsOf ⟨0⟩).filter (fun o => o.status.faceDown && o.status.faceDownWard)
  fds.size == 2 && !fds.any (fun o => o.id == id1 || o.id == id2)

#guard
  -- 11660 & 11631: Etrata, Deadly Fugitive grants face-down creatures you control "{2}{U}{B}: Turn this
  -- creature face up. If you can't, exile it, then you may cast it without paying its mana cost."
  -- 1) Cloaked instant (Lightning Bolt) can't turn face up -> exiles it and casts it free!
  -- 2) Under opponent's Karlov Watchdog during opponent's turn, cloaked Grizzly Bears can't turn face up ->
  --    Etrata's ability exiles and casts Bears free (at instant speed during resolution)!
  let g0 := readyBfMkm (addPermanent mkmMain etrataDeadlyFugitive ⟨0⟩ ⟨0⟩)
  let (g0, oBolt) := g0.allocObject lightningBolt ⟨0⟩ (.library ⟨0⟩) none
  let (g0, boltFdId) := g0.putOntoBattlefield oBolt.id ⟨0⟩ (enterMods := #[.cloak])
  let g0 := withBlackMana (withBlueMana (g0.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1) ⟨0⟩ 1
  let oppLife0 := (g0.player ⟨1⟩).life
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate boltFdId 0)) ⟨0⟩ .pay
  let g2 := passBoth g1
  -- Free-cast prompt for exiled Lightning Bolt -> cast it, target opponent
  let exBolt := ((exileObjsMkm g2).find? (·.printed.name == "Lightning Bolt")).get!
  let g3 := mustApply g2 ⟨0⟩ (.cast exBolt.id)
  let g4 := mustApply g3 ⟨0⟩ (.target (.player ⟨1⟩))
  let gDone := Idle.settle g4 40
  let boltCastOk := (gDone.player ⟨1⟩).life == oppLife0 - 3
  -- Under opponent's Karlov Watchdog during opponent's turn: activate granted {2}{U}{B} on cloaked Bears!
  let gOppTurn := skipTo (skipTo mkmMain .end 40) .precombatMain 60
  let gW0 := readyBfMkm (addPermanent (addPermanent gOppTurn etrataDeadlyFugitive ⟨0⟩ ⟨0⟩) karlovWatchdog ⟨1⟩ ⟨1⟩)
  let (gW0, oBear) := gW0.allocObject grizzlyBears ⟨0⟩ (.library ⟨0⟩) none
  let (gW0, bearFdId) := gW0.putOntoBattlefield oBear.id ⟨0⟩ (enterMods := #[.cloak])
  let gW0 := withBlackMana (withBlueMana (gW0.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1) ⟨0⟩ 1
  let gW0 := mustApply gW0 ⟨1⟩ .pass -- Nissa passes priority to Chandra on Nissa's turn
  let gW1 := mustApply (mustApply gW0 ⟨0⟩ (.activate bearFdId 1)) ⟨0⟩ .pay
  let gW2 := passBoth gW1
  let exBear := ((exileObjsMkm gW2).find? (·.printed.name == "Grizzly Bears")).get!
  let gW3 := mustApply gW2 ⟨0⟩ (.cast exBear.id)
  let gWDone := Idle.settle gW3 40
  boltCastOk && hasPermanentMkm gWDone ⟨0⟩ "Grizzly Bears" &&
    !(namedPermanent gWDone "Grizzly Bears").status.faceDown

#guard
  -- 11491 & 11498: Yarus, Roar of the Old Gods returns a dying face-down creature face down and turns it face up;
  -- under opponent's Karlov Watchdog during opponent's turn (cannot be turned face up), it stays face down as
  -- a 2/2 without ward {2} (11498).
  let g0 := addPermanent mkmMain yarusRoarOfTheOldGods ⟨0⟩ ⟨0⟩
  let (g0, oBear) := g0.allocObject grizzlyBears ⟨0⟩ (.library ⟨0⟩) none
  let (g0, bearFdId) := g0.putOntoBattlefield oBear.id ⟨0⟩ (enterMods := #[.cloak])
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) murder ⟨0⟩) ⟨0⟩ 2
  let mur := handCardNamed g0 ⟨0⟩ "Murder"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast mur.id)) ⟨0⟩ (.target (.permanent bearFdId))) ⟨0⟩ .pay) 40
  let normalOk := hasPermanentMkm g1 ⟨0⟩ "Grizzly Bears" && !(namedPermanent g1 "Grizzly Bears").status.faceDown
  -- With opponent's Karlov Watchdog during opponent's turn: Chandra Murders her own cloaked Bears ->
  -- Yarus returns it face down without ward {2}, and Watchdog prevents turning it face up!
  let gOppTurn := skipTo (skipTo mkmMain .end 40) .precombatMain 60
  let gW0 := addPermanent (addPermanent gOppTurn yarusRoarOfTheOldGods ⟨0⟩ ⟨0⟩) karlovWatchdog ⟨1⟩ ⟨1⟩
  let (gW0, oBearW) := gW0.allocObject grizzlyBears ⟨0⟩ (.library ⟨0⟩) none
  let (gW0, bearFdIdW) := gW0.putOntoBattlefield oBearW.id ⟨0⟩ (enterMods := #[.cloak])
  let gW0 := withBlackMana (addToHand (gW0.addMana ⟨0⟩ .colorless 1) murder ⟨0⟩) ⟨0⟩ 2
  let gW0 := mustApply gW0 ⟨1⟩ .pass -- Nissa passes priority to Chandra on Nissa's turn
  let murW := handCardNamed gW0 ⟨0⟩ "Murder"
  let gW1 := Idle.settle (mustApply (mustApply (mustApply gW0 ⟨0⟩ (.cast murW.id)) ⟨0⟩ (.target (.permanent bearFdIdW))) ⟨0⟩ .pay) 40
  let retFd? := (gW1.permanentsOf ⟨0⟩).find? (·.status.faceDown)
  let watchdogOk := match retFd? with
    | some fd => !fd.status.faceDownWard && gW1.power fd == 2 && gW1.toughness fd == 2 && gW1.name fd == ""
    | none => false
  normalOk && watchdogOk

/-! ### 3. Collect Evidence (CR 701.59): Triggers, Optional Costs, Conspiracy Unraveler, Urgent Necropsy, Incinerator, Cryptex, Lamplight Phoenix -/

#guard
  -- 11461, 11469 & 11597: Cryptex's collect evidence 3 ability is a CR 605 mana ability (works even with
  -- Split Second on the stack, produces mana immediately without using the stack) and triggers both
  -- Evidence Examiner (11469) and Surveillance Monitor (11597)!
  let g0 := readyBfMkm (addPermanent (addPermanent (addPermanent mkmMain cryptex ⟨0⟩ ⟨0⟩) evidenceExaminer ⟨0⟩ ⟨0⟩) surveillanceMonitor ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard g0 hillGiant ⟨0⟩ -- MV 4 >= 3
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) testSplitSecondMkm ⟨0⟩) ⟨0⟩ 1
  let ss := handCardNamed g0 ⟨0⟩ "Sudden Shock MKM Test"
  let cpx := namedPermanent g0 "Cryptex"
  let gyGiant := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  -- Put Split Second spell on stack first, then activate Cryptex's CR 605.1a mana ability
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ss.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility cpx.id 0 #[.colored .blue] #[gyGiant.id])
  let manaImmediate := (g2.player ⟨0⟩).manaPool.get (.colored .blue) ≥ 1 &&
    (g2.object! cpx.id).status.counterCount .unlock == 1
  let gDone := Idle.settle g2 40
  manaImmediate &&
    countPermanentsMkm gDone ⟨0⟩ "Clue" == 1 &&
    countPermanentsMkm gDone ⟨0⟩ "Thopter" == 1

#guard
  -- 11499 & 11602: Analyze the Pollen optional Collect Evidence 8 vs Conspiracy Unraveler static alt cost CE 10.
  -- Paying Analyze's own CE 8 finds a creature (Grizzly Bears); using Conspiracy Unraveler's CE 10 alt cost
  -- while declining Analyze's own CE 8 only allows a basic land (Forest), NOT a creature (Ruling 11499)!
  let g0 := clearLibMkm (withGreenMana (addToHand mkmMain analyzeThePollen ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard g0 crawWurm ⟨0⟩) hillGiant ⟨0⟩ -- MV 6 + 4 = 10
  let an := handCardNamed g0 ⟨0⟩ "Analyze the Pollen"
  let gy1 := namedGraveyardCard g0 ⟨0⟩ "Craw Wurm"
  let gy2 := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast an.id)) ⟨0⟩ (.chooseMode 0) -- accept optional CE 8
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[gy1.id, gy2.id])
  let g3 := passBoth g2
  let bearId := ((libObjsMkm g3 ⟨0⟩).find? (·.printed.name == "Grizzly Bears")).get!.id
  let gWithCe := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[bearId])) 40
  let withCeFoundBear := (gWithCe.handObjects ⟨0⟩).any (·.printed.name == "Grizzly Bears")
  -- Now under Conspiracy Unraveler: cast via CE 10 alt cost, decline Analyze's own CE 8
  let gU0 := clearLibMkm (addPermanent (addToHand mkmMain analyzeThePollen ⟨0⟩) conspiracyUnraveler ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gU0 := addToLibraryTop (addToLibraryTop gU0 forest ⟨0⟩) grizzlyBears ⟨0⟩
  let gU0 := addToGraveyard (addToGraveyard gU0 crawWurm ⟨0⟩) hillGiant ⟨0⟩ -- MV 10
  let anU := handCardNamed gU0 ⟨0⟩ "Analyze the Pollen"
  let uGy1 := namedGraveyardCard gU0 ⟨0⟩ "Craw Wurm"
  let uGy2 := namedGraveyardCard gU0 ⟨0⟩ "Hill Giant"
  let gU1 := mustApply (mustApply gU0 ⟨0⟩ (.cast anU.id)) ⟨0⟩ (.announceAlternativeCast true)
  let gU2 := mustApply gU1 ⟨0⟩ (.chooseMode 1) -- decline Analyze's own CE 8
  let gU3 := mustApply gU2 ⟨0⟩ (.choosePermanents #[uGy1.id, uGy2.id])
  let gU4 := passBoth gU3
  let bearIdU := ((libObjsMkm gU4 ⟨0⟩).find? (·.printed.name == "Grizzly Bears")).get!.id
  let forestIdU := ((libObjsMkm gU4 ⟨0⟩).find? (·.printed.name == "Forest")).get!.id
  let cantPickBear := isErrMkm (gU4.apply ⟨0⟩ (.choosePermanents #[bearIdU]))
  let gU5 := Idle.settle (mustApply gU4 ⟨0⟩ (.choosePermanents #[forestIdU])) 40
  withCeFoundBear && cantPickBear && (gU5.handObjects ⟨0⟩).any (·.printed.name == "Forest")

#guard
  -- 11505: Bite Down on Crime optional CE 6 reduces mana cost by {2} ({3}{G} -> {1}{G}) and deals damage.
  let g0 := addPermanent (addPermanent (withGreenMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 1) biteDownOnCrime ⟨0⟩) ⟨0⟩ 1) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard g0 crawWurm ⟨0⟩ -- MV 6
  let bdc := handCardNamed g0 ⟨0⟩ "Bite Down on Crime"
  let myBear := (g0.permanentsOf ⟨0⟩)[0]!
  let oppBear := (g0.permanentsOf ⟨1⟩)[0]!
  let gyWurm := namedGraveyardCard g0 ⟨0⟩ "Craw Wurm"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast bdc.id)) ⟨0⟩ (.chooseMode 0) -- accept CE 6 -> cost now {1}{G}
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.target (.permanent myBear.id))) ⟨0⟩ (.target (.permanent oppBear.id))
  let g3 := mustApply (mustApply g2 ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[gyWurm.id])
  let gDone := Idle.settle g3 40
  !hasPermanentMkm gDone ⟨1⟩ "Grizzly Bears" && gDone.power (gDone.object! myBear.id) == 4

#guard
  -- 11657, 11456 & 11506: Crimestopper Sprite (stun counter iff CE 6 paid), Behind the Mask (1/1 vs 4/3),
  -- and Extract a Confession (greatest power iff CE 6 paid).
  -- Crimestopper Sprite with CE 6: taps + stun counter
  let g0 := addPermanent (withBlueMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 2) crimestopperSprite ⟨0⟩) ⟨0⟩ 1) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard g0 crawWurm ⟨0⟩
  let cs := handCardNamed g0 ⟨0⟩ "Crimestopper Sprite"
  let oppBear := namedPermanent g0 "Grizzly Bears"
  let gyW := namedGraveyardCard g0 ⟨0⟩ "Craw Wurm"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cs.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[gyW.id])
  let g2 := passBoth g1
  let gDone1 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent oppBear.id))) 40
  let spriteOk := (gDone1.object! oppBear.id).status.tapped && (gDone1.object! oppBear.id).status.stun == 1
  -- Behind the Mask with CE 6 -> base P/T 1/1
  let gB0 := addPermanent (withBlueMana (addToHand mkmMain behindTheMask ⟨0⟩) ⟨0⟩ 1) testVanilla55Mkm ⟨1⟩ ⟨1⟩
  let gB0 := addToGraveyard gB0 crawWurm ⟨0⟩
  let btm := handCardNamed gB0 ⟨0⟩ "Behind the Mask"
  let ox := namedPermanent gB0 "Giant Ox MKM Test"
  let gyW2 := namedGraveyardCard gB0 ⟨0⟩ "Craw Wurm"
  let gB1 := Idle.settle (mustApply (mustApply (mustApply (mustApply (mustApply gB0 ⟨0⟩ (.cast btm.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.permanent ox.id))) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[gyW2.id])) 40
  let btmOk := gB1.power (gB1.object! ox.id) == 1 && gB1.toughness (gB1.object! ox.id) == 1
  -- Extract a Confession with CE 6 -> opponent must sacrifice 4/4 instead of 1/1
  let gE0 := addPermanent (addPermanent (withBlackMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 1) extractAConfession ⟨0⟩) ⟨0⟩ 1) testVanilla11Mkm ⟨1⟩ ⟨1⟩) testVanilla44Mkm ⟨1⟩ ⟨1⟩
  let gE0 := addToGraveyard gE0 crawWurm ⟨0⟩
  let ec := handCardNamed gE0 ⟨0⟩ "Extract a Confession"
  let gyW3 := namedGraveyardCard gE0 ⟨0⟩ "Craw Wurm"
  let gE1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gE0 ⟨0⟩ (.cast ec.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[gyW3.id])) 40
  let ecOk := !hasPermanentMkm gE1 ⟨1⟩ "Hill Beast MKM Test" && hasPermanentMkm gE1 ⟨1⟩ "Tiny Rat MKM Test"
  spriteOk && btmOk && ecOk

#guard
  -- 11627: Deadly Cover-Up with CE 6 exiles a card from opponent's graveyard + matching copy in hand,
  -- and opponent draws 1 card (movedFromHandCount == 1).
  let g0 := addPermanent (withBlackMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 3) deadlyCoverUp ⟨0⟩) ⟨0⟩ 2) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard (addToGraveyard (addToHand g0 lightningBolt ⟨1⟩) lightningBolt ⟨1⟩) crawWurm ⟨0⟩
  let dcu := handCardNamed g0 ⟨0⟩ "Deadly Cover-Up"
  let gyW := namedGraveyardCard g0 ⟨0⟩ "Craw Wurm"
  let oppGyBolt := namedGraveyardCard g0 ⟨1⟩ "Lightning Bolt"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dcu.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[gyW.id])
  let g2 := passBoth g1
  -- Choose card in opponent's graveyard to exile (Lightning Bolt)
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[oppGyBolt.id])
  -- Accept searching opponent's library/hand/graveyard for matching cards, then pick Lightning Bolt in hand
  let g4 := mustApply g3 ⟨0⟩ .accept
  let oppHandBolt := handCardNamed g4 ⟨1⟩ "Lightning Bolt"
  let gDone := Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents #[oppHandBolt.id])) 40
  !hasPermanentMkm gDone ⟨1⟩ "Grizzly Bears" &&
    !(gDone.handObjects ⟨1⟩).any (·.printed.name == "Lightning Bolt") &&
    (gDone.handObjects ⟨1⟩).size == 1

#guard
  -- 11619: Urgent Necropsy mandatory Collect Evidence X = total MV of targets.
  -- 1) Targeting artifact (Cryptex MV 2) + enchantment (Airtight Alibi MV 3) requires CE 5 and destroys both.
  -- 2) Targeting 0 permanents with empty graveyard collects evidence 0 and triggers Evidence Examiner (11619)!
  let g0 := addPermanent (addPermanent (withGreenMana (withBlackMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 2) urgentNecropsy ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) cryptex ⟨1⟩ ⟨1⟩) aKillerAmongUs ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard (addToGraveyard g0 crawWurm ⟨0⟩) grizzlyBears ⟨0⟩ -- MV 6 + 2 = 8 >= 2 + 5 = 7
  let un := handCardNamed g0 ⟨0⟩ "Urgent Necropsy"
  let cpx := namedPermanent g0 "Cryptex"
  let kau := namedPermanent g0 "A Killer Among Us"
  let gyW := namedGraveyardCard g0 ⟨0⟩ "Craw Wurm"
  let gyB := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.cast un.id)
  -- 4 slots (artifact, creature, enchantment, planeswalker): pick Cryptex, decline creature, pick Killer, decline planeswalker
  let g2 := mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.target (.permanent cpx.id))) ⟨0⟩ .decline) ⟨0⟩ (.target (.permanent kau.id))) ⟨0⟩ .decline
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[gyW.id, gyB.id])) 40
  let bothDestroyed := !hasPermanentMkm g3 ⟨1⟩ "Cryptex" && !hasPermanentMkm g3 ⟨1⟩ "A Killer Among Us"
  -- 0 targets with empty graveyard -> collects evidence 0 and triggers Evidence Examiner!
  let gZ0 := addPermanent (withGreenMana (withBlackMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 2) urgentNecropsy ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) evidenceExaminer ⟨0⟩ ⟨0⟩
  let unZ := handCardNamed gZ0 ⟨0⟩ "Urgent Necropsy"
  let gZ1 := mustApply gZ0 ⟨0⟩ (.cast unZ.id)
  let gZ2 := mustApply (mustApply (mustApply (mustApply gZ1 ⟨0⟩ .decline) ⟨0⟩ .decline) ⟨0⟩ .decline) ⟨0⟩ .decline
  let gZDone := Idle.settle (mustApply gZ2 ⟨0⟩ .pay) 40
  bothDestroyed && countPermanentsMkm gZDone ⟨0⟩ "Clue" == 1

#guard
  -- 11656: Incinerator of the Guilty combat damage -> optional collect evidence X -> reflexive trigger
  -- deals X damage to each creature and planeswalker THAT PLAYER controls. Also X = 0 triggers Evidence Examiner!
  let g0 := readyBfMkm (addPermanent (addPermanent (addPermanent (addPermanent mkmMain incineratorOfTheGuilty ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) evidenceExaminer ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard g0 hillGiant ⟨0⟩ -- MV 4
  let inc := namedPermanent g0 "Incinerator of the Guilty"
  let gyGiant := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  let gBoc := skipTo g0 .beginningOfCombat 40
  let gBocDecl := mustApply (passBoth gBoc) ⟨0⟩ .decline
  let gAtk := skipToPending gBocDecl .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[inc.id])
  let gBlk := skipToPending g1 .declareBlockers 40
  let g2 := mustApply gBlk ⟨1⟩ (.declareBlockers #[])
  let gTrig := passBoth (passBoth g2) -- combat damage -> Incinerator trigger resolves -> collectEvidenceX prompt
  -- Choose X = 3 -> exile Hill Giant (MV 4 >= 3) -> reflexive trigger deals 3 to opponent's Bears (kills it), NOT ours!
  let g3 := mustApply gTrig ⟨0⟩ (.chooseMode 3)
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[gyGiant.id])) 40
  let x3Ok := !hasPermanentMkm g4 ⟨1⟩ "Grizzly Bears" && hasPermanentMkm g4 ⟨0⟩ "Grizzly Bears" &&
    countPermanentsMkm g4 ⟨0⟩ "Clue" == 1
  -- Ruling 11656: X = 0 still collects evidence 0 (triggers Evidence Examiner) and deals 0 damage!
  let gZ0 := readyBfMkm (addPermanent (addPermanent (addPermanent mkmMain incineratorOfTheGuilty ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) evidenceExaminer ⟨0⟩ ⟨0⟩)
  let incZ := namedPermanent gZ0 "Incinerator of the Guilty"
  let gZBoc := skipTo gZ0 .beginningOfCombat 40
  let gZBocDecl := passBoth gZBoc -- empty graveyard -> Evidence Examiner can't collect 4 -> finishes cleanly
  let gZAtk := skipToPending gZBocDecl .declareAttackers 40
  let gZ1 := mustApply gZAtk ⟨0⟩ (.declareAttackers #[incZ.id])
  let gZBlk := skipToPending gZ1 .declareBlockers 40
  let gZ2 := mustApply gZBlk ⟨1⟩ (.declareBlockers #[])
  let gZTrig := passBoth (passBoth gZ2)
  let gZDone := Idle.settle (mustApply gZTrig ⟨0⟩ (.chooseMode 0)) 40
  x3Ok && hasPermanentMkm gZDone ⟨1⟩ "Grizzly Bears" && countPermanentsMkm gZDone ⟨0⟩ "Clue" == 1

#guard
  -- 11641: Lamplight Phoenix CANNOT exile itself from graveyard to pay collect evidence 4;
  -- with another MV >= 4 card in graveyard, exiling Phoenix + that card returns Phoenix tapped!
  let g0 := addPermanent (withBlackMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 1) murder ⟨0⟩) ⟨0⟩ 2) lamplightPhoenix ⟨0⟩ ⟨0⟩
  let phx := namedPermanent g0 "Lamplight Phoenix"
  let mur := handCardNamed g0 ⟨0⟩ "Murder"
  let gNoPay := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast mur.id)) ⟨0⟩ (.target (.permanent phx.id))) ⟨0⟩ .pay) 40
  let cantSelfPay := !hasPermanentMkm gNoPay ⟨0⟩ "Lamplight Phoenix" &&
    (gyObjsMkm gNoPay ⟨0⟩).any (·.printed.name == "Lamplight Phoenix")
  -- Now with Hill Giant (MV 4) in graveyard: accept, exile Giant for CE 4 -> Phoenix returns tapped!
  let g1 := addToGraveyard g0 hillGiant ⟨0⟩
  let phx1 := namedPermanent g1 "Lamplight Phoenix"
  let mur1 := handCardNamed g1 ⟨0⟩ "Murder"
  let gyGiant := namedGraveyardCard g1 ⟨0⟩ "Hill Giant"
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast mur1.id)) ⟨0⟩ (.target (.permanent phx1.id))) ⟨0⟩ .pay
  let g3 := passBoth g2 -- Murder resolves -> Phoenix dies -> trigger on stack
  let g4 := passBoth g3 -- Trigger resolves -> optional pay prompt
  let g5 := mustApply g4 ⟨0⟩ .accept
  let gDone := Idle.settle (mustApply g5 ⟨0⟩ (.choosePermanents #[gyGiant.id])) 40
  cantSelfPay && hasPermanentMkm gDone ⟨0⟩ "Lamplight Phoenix" && (namedPermanent gDone "Lamplight Phoenix").status.tapped

#guard
  -- Kylox's Voltstrider: Collect evidence 6 links exiled cards to Voltstrider and animates it;
  -- attacking triggers casting an instant/sorcery from among cards exiled with it, putting it on bottom of library!
  let g0 := clearLibMkm (readyBfMkm (addPermanent mkmMain kyloxsVoltstrider ⟨0⟩ ⟨0⟩)) ⟨0⟩
  let g0 := addToLibraryTop g0 forest ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard g0 crawWurm ⟨0⟩) lightningBolt ⟨0⟩ -- MV 6 + 1 = 7
  let kv := namedPermanent g0 "Kylox's Voltstrider"
  let gyW := namedGraveyardCard g0 ⟨0⟩ "Craw Wurm"
  let gyBolt := namedGraveyardCard g0 ⟨0⟩ "Lightning Bolt"
  let oppLife0 := (g0.player ⟨1⟩).life
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate kv.id 0)) ⟨0⟩ (.choosePermanents #[gyW.id, gyBolt.id])) 40
  let gAtk := skipToPending g1 .declareAttackers 40
  let g2 := withRedMana (mustApply gAtk ⟨0⟩ (.declareAttackers #[kv.id])) ⟨0⟩ 1
  let g3 := passBoth g2 -- attack trigger resolves -> prompts to cast exiled instant/sorcery
  let exBolt := ((exileObjsMkm g3).find? (·.printed.name == "Lightning Bolt")).get!
  let g4 := mustApply g3 ⟨0⟩ (.cast exBolt.id)
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let botIsBolt := match (g5.player ⟨0⟩).library[0]? with
    | some bid => (g5.findObject? bid).any (·.printed.name == "Lightning Bolt")
    | none => false
  (g5.player ⟨1⟩).life == oppLife0 - 3 &&
    !(gyObjsMkm g5 ⟨0⟩).any (·.printed.name == "Lightning Bolt") &&
    botIsBolt

/-! ### 4. Cases & Solving (CR 720): Burning Masks, Gorgon's Kiss, Gateway Express (11436, 11442, 11464, 11599, 11623, 11661) -/

#guard
  -- 11442 & 11661: Case of the Burning Masks.
  -- 1) Same source (Pinger) dealing damage 3 times does NOT solve it (only 1 distinct source).
  -- 2) 3 distinct sources controlled by you (Shock + Lightning Bolt + Pinger, even if Pinger dies before
  --    end step per Ruling 11661) solves it at your end step!
  let g0 := readyBfMkm (addPermanent (addPermanent mkmMain caseOfTheBurningMasks ⟨0⟩ ⟨0⟩) testPingerMkm ⟨0⟩ ⟨0⟩)
  let pinger := namedPermanent g0 "Pinger MKM Test"
  let gSame := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate pinger.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 30
  let gSame := { gSame with objects := gSame.objects.map fun o => if o.id == pinger.id then { o with status := { o.status with tapped := false } } else o }
  let gSame := Idle.settle (mustApply (mustApply gSame ⟨0⟩ (.activate pinger.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 30
  let gSame := { gSame with objects := gSame.objects.map fun o => if o.id == pinger.id then { o with status := { o.status with tapped := false } } else o }
  let gSame := Idle.settle (mustApply (mustApply gSame ⟨0⟩ (.activate pinger.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 30
  let gSameEnd := Idle.settle (skipTo gSame .end 40) 40
  let notSolvedSameSource := !(namedPermanent gSameEnd "Case of the Burning Masks").status.solved
  -- Now 3 distinct sources: Pinger + Shock + Lightning Bolt, then Murder Pinger before end step!
  let g3s := withBlackMana (withRedMana (addToHand (addToHand (addToHand (g0.addMana ⟨0⟩ .colorless 1) shock ⟨0⟩) lightningBolt ⟨0⟩) murder ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let sh := handCardNamed g3s ⟨0⟩ "Shock"
  let lb := handCardNamed g3s ⟨0⟩ "Lightning Bolt"
  let mu := handCardNamed g3s ⟨0⟩ "Murder"
  let p3 := namedPermanent g3s "Pinger MKM Test"
  let g3s := Idle.settle (mustApply (mustApply g3s ⟨0⟩ (.activate p3.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 30
  let g3s := Idle.settle (mustApply (mustApply (mustApply g3s ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let g3s := Idle.settle (mustApply (mustApply (mustApply g3s ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let g3s := Idle.settle (mustApply (mustApply (mustApply g3s ⟨0⟩ (.cast mu.id)) ⟨0⟩ (.target (.permanent p3.id))) ⟨0⟩ .pay) 30
  let g3sEnd := Idle.settle (skipTo g3s .end 40) 40
  notSolvedSameSource && (namedPermanent g3sEnd "Case of the Burning Masks").status.solved

#guard
  -- 11599 & 11623: Case of the Gorgon's Kiss.
  -- 1) 3 creature tokens dying do NOT solve it (tokens are not cards, 11623).
  -- 2) 3 nontoken creature cards put into graveyards from anywhere (across both players) solve it,
  --    turning it into a 4/4 Gargoyle creature with deathtouch and lifelink!
  let g0 := withWhiteMana (addToHand (addToHand (addPermanent (mkmMain.addMana ⟨0⟩ .colorless 2) caseOfTheGorgonsKiss ⟨0⟩ ⟨0⟩) testTokenMakerMkm ⟨0⟩) testWipeMkm ⟨0⟩) ⟨0⟩ 3
  let tm := handCardNamed g0 ⟨0⟩ "Token Maker MKM Test"
  let wr := handCardNamed g0 ⟨0⟩ "Wrath MKM Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast tm.id)) ⟨0⟩ .pay) 40
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast wr.id)) ⟨0⟩ .pay) 40
  let gTokEnd := Idle.settle (skipTo g2 .end 40) 40
  let tokensDontSolve := !(namedPermanent gTokEnd "Case of the Gorgon's Kiss").status.solved
  -- Now 3 nontoken creatures (2 ours + 1 opponent's) die to Wrath -> solves!
  let gC0 := addPermanent (addPermanent (addPermanent (withWhiteMana (addToHand (addPermanent (mkmMain.addMana ⟨0⟩ .colorless 2) caseOfTheGorgonsKiss ⟨0⟩ ⟨0⟩) testWipeMkm ⟨0⟩) ⟨0⟩ 2) grizzlyBears ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let wrC := handCardNamed gC0 ⟨0⟩ "Wrath MKM Test"
  let gC1 := Idle.settle (mustApply (mustApply gC0 ⟨0⟩ (.cast wrC.id)) ⟨0⟩ .pay) 40
  let gCEnd := Idle.settle (skipTo gC1 .end 40) 40
  let gorgon := namedPermanent gCEnd "Case of the Gorgon's Kiss"
  tokensDontSolve && gorgon.status.solved && gCEnd.isCreature gorgon &&
    gCEnd.power gorgon == 4 && gCEnd.toughness gorgon == 4 &&
    gCEnd.hasSimpleKeyword gorgon .deathtouch && gCEnd.hasSimpleKeyword gorgon .lifelink

/-! ### 5. Suspect & `cantBecomeSuspected` (11501, 11621) -/

#guard
  -- 11501 & Airtight Alibi: Suspecting gives menace + can't block; when Dress Down enters AFTER a creature
  -- becomes suspected, it loses menace (CR 613.7) while remaining suspected (11501).
  -- Airtight Alibi unsuspects on ETB and prevents becoming suspected!
  let g0 := addPermanent mkmMain grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.record (GameEvent.designation g0.turnNumber (g0.snapshot bear) .suspected true (.gameRule .staticAbility))
  let g2 := addPermanent g1 testDressDownMkm ⟨1⟩ ⟨1⟩
  let bearSus := g2.object! bear.id
  let keepsSusUnderDressDown := bearSus.status.suspected && !g2.hasSimpleKeyword bearSus .menace
  -- Airtight Alibi on suspected Grizzly Bears (no Dress Down): unsuspects it, then Absolving Lammasu's
  -- dies trigger targeting it cannot make it suspected!
  let gA0 := addPermanent (withGreenMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 2) airtightAlibi ⟨0⟩) ⟨0⟩ 1) grizzlyBears ⟨0⟩ ⟨0⟩
  let bearA := namedPermanent gA0 "Grizzly Bears"
  let gA0 := gA0.record (GameEvent.designation gA0.turnNumber (gA0.snapshot bearA) .suspected true (.gameRule .staticAbility))
  let aa := handCardNamed gA0 ⟨0⟩ "Airtight Alibi"
  let gA1 := Idle.settle (mustApply (mustApply (mustApply gA0 ⟨0⟩ (.cast aa.id)) ⟨0⟩ (.target (.permanent bearA.id))) ⟨0⟩ .pay) 40
  let unsuspOk := !(gA1.object! bearA.id).status.suspected && gA1.cantBecomeSuspected (gA1.object! bearA.id) &&
    (gA1.currentKeywords (gA1.object! bearA.id)).contains (.hexproof none)
  -- Advance to opponent's turn (so ETB hexproof-until-EOT wears off), then Absolving Lammasu dies and
  -- targets our Alibi'd Bears to suspect -> static `cantBecomeSuspected` prevents it from becoming suspected!
  let gA1Next := skipTo (skipTo gA1 .end 40) .precombatMain 60
  let gA2 := addPermanent (withBlackMana (addToHand (gA1Next.addMana ⟨1⟩ .colorless 1) murder ⟨1⟩) ⟨1⟩ 2) absolvingLammasu ⟨1⟩ ⟨1⟩
  let lam := namedPermanent gA2 "Absolving Lammasu"
  let murA := handCardNamed gA2 ⟨1⟩ "Murder"
  let gA3 := mustApply (mustApply (mustApply gA2 ⟨1⟩ (.cast murA.id)) ⟨1⟩ (.target (.permanent lam.id))) ⟨1⟩ .pay
  let gA4 := passBoth gA3 -- Murder resolves -> Lammasu dies trigger asks opponent ⟨1⟩ for target
  let gA5 := Idle.settle (mustApply gA4 ⟨1⟩ (.target (.permanent bearA.id))) 40
  keepsSusUnderDressDown && unsuspOk && !(gA5.object! bearA.id).status.suspected

/-! ### 6. Signature MKM Cards & Rulings -/

#guard
  -- 11438, 11586 & 11620: A Killer Among Us creates 3 tokens + secretly chooses a type (hidden from log).
  -- Opponent who steals control cannot activate the reveal ability (11586). Original chooser sacrificing it
  -- buffs matching attacking token (+3/+3 & deathtouch) and does nothing to a non-matching attacking token (11438).
  let g0 := withGreenMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 4) aKillerAmongUs ⟨0⟩) ⟨0⟩ 1
  let kau := handCardNamed g0 ⟨0⟩ "A Killer Among Us"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast kau.id)) ⟨0⟩ .pay
  let g2 := passBoth (passBoth g1) -- spell resolves -> ETB trigger resolves -> secret subtype choice [Human=0, Merfolk=1, Goblin=2]
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 2)) 40 -- secretly choose Goblin
  let kauBf := namedPermanent g3 "A Killer Among Us"
  let secretStored := kauBf.status.chosenCreatureType == some .goblin && kauBf.status.secretChooser == some ⟨0⟩
  let tokensCreated := hasPermanentMkm g3 ⟨0⟩ "Human" && hasPermanentMkm g3 ⟨0⟩ "Merfolk" && hasPermanentMkm g3 ⟨0⟩ "Goblin"
  -- Ruling 11586: opponent steals control with Steal Enchantment -> opponent cannot activate reveal ability!
  let gSteal := addAttachedAura g3 testStealEnchantMkm kauBf ⟨1⟩ ⟨1⟩
  let gSteal := gSteal.receivePriority ⟨1⟩
  let oppCannotReveal := isErrMkm (gSteal.apply ⟨1⟩ (.activate kauBf.id 0))
  -- Attack with Goblin and Human tokens; activate Killer targeting Goblin -> gets +3/+3 & deathtouch!
  let gAtk0 := readyBfMkm g3
  let gob := namedPermanent gAtk0 "Goblin"
  let hum := namedPermanent gAtk0 "Human"
  let gAtk := skipToPending gAtk0 .declareAttackers 40
  let gAtk1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[gob.id, hum.id])
  let gHit := Idle.settle (mustApply (mustApply gAtk1 ⟨0⟩ (.activate kauBf.id 0)) ⟨0⟩ (.target (.permanent gob.id))) 40
  let gobAfter := gHit.object! gob.id
  let matchOk := gobAfter.status.counterCount .plusOnePlusOne == 3 && gHit.hasSimpleKeyword gobAfter .deathtouch
  -- Ruling 11438: targeting non-matching attacking token (Human) -> 0 counters, no deathtouch!
  let gMiss := Idle.settle (mustApply (mustApply gAtk1 ⟨0⟩ (.activate kauBf.id 0)) ⟨0⟩ (.target (.permanent hum.id))) 40
  let humAfter := gMiss.object! hum.id
  let missOk := humAfter.status.counterCount .plusOnePlusOne == 0 && !gMiss.hasSimpleKeyword humAfter .deathtouch
  secretStored && tokensCreated && oppCannotReveal && matchOk && missOk

#guard
  -- Break Out: MV <= 2 creature may enter battlefield with haste until EOT (accept) OR go to hand (decline);
  -- MV > 2 creature goes straight to hand.
  let g0 := clearLibMkm (withGreenMana (withRedMana (addToHand mkmMain breakOut ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) grizzlyBears ⟨0⟩) forest ⟨0⟩
  let bo := handCardNamed g0 ⟨0⟩ "Break Out"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast bo.id)) ⟨0⟩ .pay)
  let bearId := ((libObjsMkm g1 ⟨0⟩).find? (·.printed.name == "Grizzly Bears")).get!.id
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bearId])
  -- Optional battlefield prompt: accept -> enters battlefield with haste!
  let gBf := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  let bfOk := hasPermanentMkm gBf ⟨0⟩ "Grizzly Bears" && gBf.hasSimpleKeyword (namedPermanent gBf "Grizzly Bears") .haste
  -- Decline -> goes to hand!
  let gHand := Idle.settle (mustApply g2 ⟨0⟩ .decline) 40
  let handOk := !hasPermanentMkm gHand ⟨0⟩ "Grizzly Bears" && (gHand.handObjects ⟨0⟩).any (·.printed.name == "Grizzly Bears")
  bfOk && handOk

#guard
  -- Archdruid's Charm mode 1: puts land onto battlefield tapped OR puts creature into hand.
  let g0 := clearLibMkm (withGreenMana (addToHand mkmMain archdruidsCharm ⟨0⟩) ⟨0⟩ 3) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) grizzlyBears ⟨0⟩
  let ac := handCardNamed g0 ⟨0⟩ "Archdruid's Charm"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ac.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay)
  let forestId := ((libObjsMkm g1 ⟨0⟩).find? (·.printed.name == "Forest")).get!.id
  let bearId := ((libObjsMkm g1 ⟨0⟩).find? (·.printed.name == "Grizzly Bears")).get!.id
  let gLand := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[forestId])) 40
  let gCrea := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[bearId])) 40
  hasPermanentMkm gLand ⟨0⟩ "Forest" && (namedPermanent gLand "Forest").status.tapped &&
    !hasPermanentMkm gCrea ⟨0⟩ "Grizzly Bears" && (gCrea.handObjects ⟨0⟩).any (·.printed.name == "Grizzly Bears")

#guard
  -- 11648 & 11655: Intrude on the Mind.
  -- 1) Empty pile allowed (0 cards in Pile 1, 5 in Pile 2); Thopter gets counters == movedToGraveyardCount (5 or 0).
  -- 2) In 3-player game, controller chooses which opponent chooses the pile (Ruling 11648)!
  let g0 := clearLibMkm (withBlueMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 3) intrudeOnTheMind ⟨0⟩) ⟨0⟩ 2) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩) plains ⟨0⟩
  let iom := handCardNamed g0 ⟨0⟩ "Intrude on the Mind"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast iom.id)) ⟨0⟩ .pay)
  -- Put 0 cards in Pile 1 (empty pile, Ruling 11655!) -> all 5 in Pile 2
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[])
  -- Opponent ⟨1⟩ accepts Pile 1 (0 cards to hand, 5 to graveyard -> 5/5 Thopter!)
  let gDone := Idle.settle (mustApply g2 ⟨1⟩ .accept) 40
  let thop := namedPermanent gDone "Thopter"
  let emptyPileOk := (gDone.handObjects ⟨0⟩).size == 0 && (gyObjsMkm gDone ⟨0⟩).size == 6 &&
    thop.status.counterCount .plusOnePlusOne == 5 && gDone.power thop == 5
  -- 3-player multiplayer opponent selection (Ruling 11648): choose opponent ⟨2⟩ (Carol)
  let gM0 := withBlueMana (addToHand (mkmThreePlayerMain.addMana ⟨0⟩ .colorless 3) intrudeOnTheMind ⟨0⟩) ⟨0⟩ 2
  let iomM := handCardNamed gM0 ⟨0⟩ "Intrude on the Mind"
  let gM1 := mustApply (mustApply gM0 ⟨0⟩ (.cast iomM.id)) ⟨0⟩ .pay
  let gM2 := mustApply (mustApply (mustApply gM1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  -- Choose 2 cards for Pile 1 -> then choose opponent Carol (mode 1 among [Bob=0, Carol=1])
  let top2 := ((gM2.player ⟨0⟩).library.extract ((gM2.player ⟨0⟩).library.size - 2) (gM2.player ⟨0⟩).library.size)
  let gM3 := mustApply gM2 ⟨0⟩ (.choosePermanents top2)
  let gM4 := mustApply gM3 ⟨0⟩ (.chooseMode 1) -- pick Carol ⟨2⟩
  let carolChooses := match gM4.pending with | .resolutionChoice ⟨2⟩ _ => true | _ => false
  let gMDone := Idle.settle (mustApply gM4 ⟨2⟩ .accept) 40
  emptyPileOk && carolChooses && (gMDone.handObjects ⟨0⟩).size == 2 &&
    (namedPermanent gMDone "Thopter").status.counterCount .plusOnePlusOne == 3

#guard
  -- 11557: Living Conundrum skips empty-library draw (doesn't lose!) and becomes 10/10 flying vigilance!
  let g0 := clearLibMkm (addPermanent mkmMain livingConundrum ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g1 := g0.draw ⟨0⟩ 1
  let lc := namedPermanent g1 "Living Conundrum"
  !g1.over && !(g1.player ⟨0⟩).lost && g1.power lc == 10 && g1.toughness lc == 10 &&
    g1.hasSimpleKeyword lc .flying && g1.hasSimpleKeyword lc .vigilance

#guard
  -- 11609: Tin Street Gossip mana can cast face-down spells and turn face-down creatures face up,
  -- but CANNOT cast a normal face-up Grizzly Bears!
  let g0 := readyBfMkm (addPermanent (addToHand (addToHand mkmMain grizzlyBears ⟨0⟩) bubbleSmuggler ⟨0⟩) tinStreetGossip ⟨0⟩ ⟨0⟩)
  let tsg := namedPermanent g0 "Tin Street Gossip"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana tsg.id (.colored .red))
  let bear := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let bs := handCardNamed g1 ⟨0⟩ "Bubble Smuggler"
  -- Restricted {R}{G} cannot pay for face-up Grizzly Bears -> casting reverses back to hand (CR 601.2 / 734.1)!
  let gBearProp := mustApply g1 ⟨0⟩ (.cast bear.id)
  let gBearRev := mustApply gBearProp ⟨0⟩ .pay
  let cantPayBear := gBearRev.stack.isEmpty && (gBearRev.handObjects ⟨0⟩).any (·.printed.name == "Grizzly Bears")
  -- Restricted {R}{G} + {1} colorless CAN cast Bubble Smuggler face down via Disguise ({3})!
  let g2 := g1.addMana ⟨0⟩ .colorless 1
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast bs.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  cantPayBear && (g3.permanentsOf ⟨0⟩).any (·.status.faceDown)

#guard
  -- 11503: Teysa, Opulent Oligarch counts an opponent who lost life this turn even if they left the game!
  let g0 := addPermanent mkmThreePlayerMain teysaOpulentOligarch ⟨0⟩ ⟨0⟩
  let g1 := g0.loseLife ⟨1⟩ 2
  let g2 := mustApply g1 ⟨1⟩ .concede
  let gEnd := Idle.settle (skipTo g2 .end 60) 60
  countPermanentsMkm gEnd ⟨0⟩ "Clue" == 1

#guard
  -- 11437: Niv-Mizzet, Guildpact counts distinct exact 2-color pairs (W/U counted once, R/G = 2,
  -- monocolor and 3-color ignored -> X = 2: draw 2, gain 2 life, deal 2 damage).
  let g0 := readyBfMkm (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent mkmMain
    nivMizzetGuildpact ⟨0⟩ ⟨0⟩) testTwoColorWUMkm ⟨0⟩ ⟨0⟩) testTwoColorWUMkm2 ⟨0⟩ ⟨0⟩)
    testTwoColorRGMkm ⟨0⟩ ⟨0⟩) testThreeColorMkm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let niv := namedPermanent g0 "Niv-Mizzet, Guildpact"
  let life0 := (g0.player ⟨0⟩).life
  let oppLife0 := (g0.player ⟨1⟩).life
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[niv.id])
  let gBlk := skipToPending g1 .declareBlockers 40
  let g2 := mustApply gBlk ⟨1⟩ (.declareBlockers #[])
  let gTrig := skipToPending g2 (.chooseTargets ⟨0⟩) 40
  let gDone := Idle.settle (mustApply gTrig ⟨0⟩ (.target (.player ⟨1⟩))) 40
  (gDone.handObjects ⟨0⟩).size == 2 &&
    (gDone.player ⟨0⟩).life == life0 + 2 &&
    (gDone.player ⟨1⟩).life == oppLife0 - 6 - 2

#guard
  -- 11550 & 11593 (CR 406.3a): Slime Against Humanity counts Oozes/Slimes in graveyard & face-up exile,
  -- excluding face-down exiled copies (11550) and the resolving spell itself (11593).
  -- Live characteristic queries on the face-down exiled card also return no characteristics (CR 406.3a)!
  let g0 := withGreenMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 2) slimeAgainstHumanity ⟨0⟩) ⟨0⟩ 1
  let g0 := addToGraveyard g0 slimeAgainstHumanity ⟨0⟩ -- counts (+1)
  let (g0, _) := g0.allocObject slimeAgainstHumanity ⟨0⟩ .exile none -- face-up exile counts (+1)
  let (g0, fdSlime) := g0.allocObject slimeAgainstHumanity ⟨0⟩ .exile none (status := { faceDown := true }) -- face-down ignored!
  let (g0, fuForest) := g0.allocObject forest ⟨0⟩ .exile none
  let (g0, fdForest) := g0.allocObject forest ⟨0⟩ .exile none (status := { faceDown := true })
  let fdMaskedOk :=
    g0.name fdSlime == "" &&
    g0.objectNames fdSlime == #[] &&
    g0.types fdSlime == #[] &&
    g0.subtypes fdSlime == #[] &&
    g0.colors fdSlime == ColorSet.empty &&
    g0.nonStackManaValue fdSlime == 0 &&
    g0.objectManaValue fdSlime == 0 &&
    g0.types fdForest == #[] &&
    -- CR 108.2 / 406.3: A live face-down exiled card is still a card (`viewIsCard` / `.isKind .card`),
    -- while lacking card types (`isKind .permanentCard` is false, unlike face-up exiled Forest).
    EvalExpr.evalObjectPred g0 { controller := ⟨0⟩ } (.live fdSlime) (.isKind .card) &&
    EvalExpr.evalObjectPred g0 { controller := ⟨0⟩ } (.live fdForest) (.isKind .card) &&
    EvalExpr.evalObjectPred g0 { controller := ⟨0⟩ } (.live fuForest) (.isKind .card) &&
    !EvalExpr.evalObjectPred g0 { controller := ⟨0⟩ } (.live fdForest) (.isKind .permanentCard) &&
    EvalExpr.evalObjectPred g0 { controller := ⟨0⟩ } (.live fuForest) (.isKind .permanentCard)
  let sah := handCardNamed g0 ⟨0⟩ "Slime Against Humanity"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sah.id)) ⟨0⟩ .pay) 40
  let ooze := namedPermanent gDone "Ooze"
  -- 2 + 2 = 4 counters (NOT 5 from face-down exile and NOT 5 from self on stack!)
  fdMaskedOk && ooze.status.counterCount .plusOnePlusOne == 4 && gDone.power ooze == 4 && gDone.toughness ooze == 4

#guard
  -- 11587: Outrageous Robbery grants `anyManaType`, allowing colored {R} to pay {C} on an exiled spell!
  let g0 := clearLibMkm (withBlackMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 1) outrageousRobbery ⟨0⟩) ⟨0⟩ 2) ⟨1⟩
  let g0 := addToLibraryTop g0 testColorlessPipSpellMkm ⟨1⟩
  let rob := handCardNamed g0 ⟨0⟩ "Outrageous Robbery"
  let oppLife0 := (g0.player ⟨1⟩).life
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rob.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let exDart := ((exileObjsMkm g1).find? (·.printed.name == "Void Dart MKM Test")).get!
  let g2 := withRedMana g1 ⟨0⟩ 1
  let gDone := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast exDart.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  (gDone.player ⟨1⟩).life == oppLife0 - 2

#guard
  -- Hustle // Bustle (Split card, mustAttackOrBlockIfAble):
  -- 1) Casting Hustle on Grizzly Bears forces it to attack in combat 1.
  -- 2) After attacking alongside Anzrag, the Quake-Mole and having Anzrag blocked, Anzrag untaps Bears
  --    and creates an extra combat; because Bears ALREADY attacked this turn, empty attackers is legal!
  -- 3) Similarly on the blocking branch: a Hustled defender that already blocked in combat 1 is not
  --    forced to block again in combat 2.
  let g0 := readyBfMkm (addPermanent (addPermanent (addPermanent
    (withRedMana (addToHand mkmMain hustleBustle ⟨0⟩) ⟨0⟩ 1)
    grizzlyBears ⟨0⟩ ⟨0⟩) anzragTheQuakeMole ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩)
  let hb := handCardNamed g0 ⟨0⟩ "Hustle"
  let bear := namedPermanent g0 "Grizzly Bears"
  let anzrag := namedPermanent g0 "Anzrag, the Quake-Mole"
  let oppWurm := namedPermanent g0 "Craw Wurm"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast hb.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let gAtk1 := skipToPending g1 .declareAttackers 40
  let empty1Rejected := isErrMkm (gAtk1.apply ⟨0⟩ (.declareAttackers #[]))
  let gBlk1 := skipToPending (mustApply gAtk1 ⟨0⟩ (.declareAttackers #[bear.id, anzrag.id])) .declareBlockers 40
  -- Opponent blocks Anzrag -> Anzrag trigger untaps Bears and creates an extra combat phase!
  let gAtk2 := skipToPending (Idle.settle (mustApply gBlk1 ⟨1⟩ (.declareBlockers #[(oppWurm.id, anzrag.id)])) 40) .declareAttackers 60
  let bear2 := gAtk2.object! bear.id
  let extraCombatNoAtkOk :=
    !bear2.status.tapped && gAtk2.declaredAsAttackerThisTurn bear.id &&
    (gAtk2.apply ⟨0⟩ (.declareAttackers #[])).isOk
  -- Blocking branch: Hustled defender blocked in combat 1 (while Anzrag triggered extra combat) -> not forced to block in combat 2!
  let gB0 := readyBfMkm (addPermanent (addPermanent (addPermanent
    (withRedMana (addToHand mkmMain hustleBustle ⟨0⟩) ⟨0⟩ 1)
    anzragTheQuakeMole ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testVanilla55Mkm ⟨1⟩ ⟨1⟩)
  let hbB := handCardNamed gB0 ⟨0⟩ "Hustle"
  let anzB := namedPermanent gB0 "Anzrag, the Quake-Mole"
  let bearB := namedPermanent gB0 "Grizzly Bears"
  let oxB := namedPermanent gB0 "Giant Ox MKM Test"
  let gB1 := Idle.settle (mustApply (mustApply (mustApply gB0 ⟨0⟩ (.cast hbB.id)) ⟨0⟩ (.target (.permanent oxB.id))) ⟨0⟩ .pay) 40
  let gBBlk1 := skipToPending (mustApply (skipToPending gB1 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[anzB.id])) .declareBlockers 40
  let emptyBlk1Rejected := isErrMkm (gBBlk1.apply ⟨1⟩ (.declareBlockers #[]))
  let gBAtk2 := skipToPending (Idle.settle (mustApply gBBlk1 ⟨1⟩ (.declareBlockers #[(oxB.id, anzB.id)])) 40) .declareAttackers 60
  let gBBlk2 := skipToPending (mustApply gBAtk2 ⟨0⟩ (.declareAttackers #[bearB.id])) .declareBlockers 40
  let extraCombatNoBlkOk :=
    gBBlk2.declaredAsBlockerThisTurn oxB.id &&
    (gBBlk2.apply ⟨1⟩ (.declareBlockers #[])).isOk
  -- Ruling 11669: A tapped creature targeted by Hustle is not forced to attack.
  let gT0 := readyBfMkm (addPermanent (withRedMana (addToHand mkmMain hustleBustle ⟨0⟩) ⟨0⟩ 1) grizzlyBears ⟨0⟩ ⟨0⟩)
  let bearT := namedPermanent gT0 "Grizzly Bears"
  let hbT := handCardNamed gT0 ⟨0⟩ "Hustle"
  let gT0 := { gT0 with objects := gT0.objects.map fun o => if o.id == bearT.id then { o with status := { o.status with tapped := true } } else o }
  let gT1 := Idle.settle (mustApply (mustApply (mustApply gT0 ⟨0⟩ (.cast hbT.id)) ⟨0⟩ (.target (.permanent bearT.id))) ⟨0⟩ .pay) 40
  let gTAtk := skipToPending gT1 .declareAttackers 40
  let tappedNoAtkOk := (gTAtk.apply ⟨0⟩ (.declareAttackers #[])).isOk
  empty1Rejected && extraCombatNoAtkOk && emptyBlk1Rejected && extraCombatNoBlkOk && tappedNoAtkOk

#guard
  -- Axebane Ferox: Ward—Collect evidence 4 (CR 701.59a / 702.21a).
  -- 1) Targeting Ferox opens `Pending.payWard` with Collect evidence 4.
  -- 2) Insufficient graveyard MV is rejected; exiling Craw Wurm (MV 6) via `choosePermanents` pays
  --    ward, emits `collectedEvidence`, and lets Murder destroy Ferox.
  -- 3) `Agent.choose` pays with `choosePermanents #[crawWurm]` when payable, and declines when not.
  let g0 := addPermanent (withBlackMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 1) murder ⟨0⟩) ⟨0⟩ 2) axebaneFerox ⟨1⟩ ⟨1⟩
  let gWithWurm := addToGraveyard g0 crawWurm ⟨0⟩
  let gWithBear := addToGraveyard g0 grizzlyBears ⟨0⟩
  let mur1 := handCardNamed gWithWurm ⟨0⟩ "Murder"
  let fer1 := namedPermanent gWithWurm "Axebane Ferox"
  let wurmGy := (gyObjsMkm gWithWurm ⟨0⟩)[0]!
  let gWard := passBoth (mustApply (mustApply (mustApply gWithWurm ⟨0⟩ (.cast mur1.id)) ⟨0⟩ (.target (.permanent fer1.id))) ⟨0⟩ .pay)
  let wardPendingOk := match gWard.pending with | .payWard ⟨0⟩ _ _ _ => true | _ => false
  let agentPaysOk := match Agent.choose gWard ⟨0⟩ with
    | some (.choosePermanents ids) => ids == #[wurmGy.id]
    | _ => false
  let gPaid := Idle.settle (mustApply gWard ⟨0⟩ (.choosePermanents #[wurmGy.id])) 40
  let paidOk :=
    !hasPermanentMkm gPaid ⟨1⟩ "Axebane Ferox" &&
    (exileObjsMkm gPaid).any (·.printed.name == "Craw Wurm") &&
    gPaid.events.any (fun e => match e.change with | .rules (.player (.collectedEvidence ⟨0⟩)) => true | _ => false)
  -- Insufficient MV (Grizzly Bears = MV 2 < 4): rejected by `choosePermanents`, and `Agent.choose` declines!
  let mur2 := handCardNamed gWithBear ⟨0⟩ "Murder"
  let fer2 := namedPermanent gWithBear "Axebane Ferox"
  let bearGy := (gyObjsMkm gWithBear ⟨0⟩)[0]!
  let gWardLow := passBoth (mustApply (mustApply (mustApply gWithBear ⟨0⟩ (.cast mur2.id)) ⟨0⟩ (.target (.permanent fer2.id))) ⟨0⟩ .pay)
  let lowRejected := isErrMkm (gWardLow.apply ⟨0⟩ (.choosePermanents #[bearGy.id]))
  let agentDeclinesLow := match Agent.choose gWardLow ⟨0⟩ with
    | some .decline => true
    | _ => false
  let gDeclined := Idle.settle (mustApply gWardLow ⟨0⟩ .decline) 40
  wardPendingOk && agentPaysOk && paidOk && lowRejected && agentDeclinesLow &&
    hasPermanentMkm gDeclined ⟨1⟩ "Axebane Ferox"

#guard
  -- 11598, 11605 & 11625: Tenth District Hero.
  -- Ability 1 -> 4/4 Human Detective with vigilance.
  -- Ability 2 -> legendary 5/5 Human Detective named "Mileva, the Stalwart" granting other creatures you control indestructible!
  let g0 := addPermanent (addPermanent mkmMain tenthDistrictHero ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard g0 crawWurm ⟨0⟩) crawWurm ⟨0⟩
  let g0 := withWhiteMana (g0.addMana ⟨0⟩ .colorless 5) ⟨0⟩ 3
  let hero := namedPermanent g0 "Tenth District Hero"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gy1 := (gyObjsMkm g0 ⟨0⟩)[0]!
  let gy2 := (gyObjsMkm g0 ⟨0⟩)[1]!
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate hero.id 0)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[gy1.id])) 40
  let h1 := g1.object! hero.id
  let step1Ok := g1.power h1 == 4 && g1.toughness h1 == 4 && g1.hasSimpleKeyword h1 .vigilance &&
    g1.hasSubtype h1 .human && g1.hasSubtype h1 .detective
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate hero.id 1)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[gy2.id])) 40
  let h2 := g2.object! hero.id
  let b2 := g2.object! bear.id
  step1Ok && g2.name h2 == "Mileva, the Stalwart" && g2.hasSupertype h2 .legendary &&
    g2.power h2 == 5 && g2.toughness h2 == 5 &&
    g2.hasSubtype h2 .human && g2.hasSubtype h2 .detective &&
    g2.hasSimpleKeyword b2 .indestructible && !g2.hasSimpleKeyword h2 .indestructible

#guard
  -- 11448, 11468 & 11569: Judith, Carnage Connoisseur grants deathtouch + lifelink to cast instant/sorcery.
  -- 1) Lightning Bolt destroys a 5/5 creature (deathtouch) and gains 3 life (lifelink).
  -- 2) Torch the Witness (X = 3) with deathtouch deals 2 excess damage to a 5/5 creature -> investigates twice (11468)!
  let g0 := addPermanent (addPermanent (withRedMana (addToHand mkmMain lightningBolt ⟨0⟩) ⟨0⟩ 1) judithCarnageConnoisseur ⟨0⟩ ⟨0⟩) testVanilla55Mkm ⟨1⟩ ⟨1⟩
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let ox := namedPermanent g0 "Giant Ox MKM Test"
  let life0 := (g0.player ⟨0⟩).life
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent ox.id))) ⟨0⟩ .pay
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0) -- Judith mode 0: deathtouch and lifelink
  let gDone1 := Idle.settle g2 40
  let boltOk := !hasPermanentMkm gDone1 ⟨1⟩ "Giant Ox MKM Test" && (gDone1.player ⟨0⟩).life == life0 + 3
  -- Torch the Witness X = 1 -> 2 damage to 5/5: with Judith's deathtouch, 1 is lethal so 1 is excess -> investigates (1 Clue)!
  -- Without Judith, 2 damage to 5/5 has 0 excess damage -> 0 Clues (Ruling 11468)!
  let gT0 := addPermanent (addPermanent (withRedMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 1) torchTheWitness ⟨0⟩) ⟨0⟩ 2) judithCarnageConnoisseur ⟨0⟩ ⟨0⟩) testVanilla55Mkm ⟨1⟩ ⟨1⟩
  let torch := handCardNamed gT0 ⟨0⟩ "Torch the Witness"
  let oxT := namedPermanent gT0 "Giant Ox MKM Test"
  let gT1 := mustApply (mustApply (mustApply (mustApply gT0 ⟨0⟩ (.cast torch.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ (.target (.permanent oxT.id))) ⟨0⟩ .pay
  let gT2 := mustApply gT1 ⟨0⟩ (.chooseMode 0)
  let gTDone := Idle.settle gT2 40
  let gNoJ0 := addPermanent (withRedMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 1) torchTheWitness ⟨0⟩) ⟨0⟩ 2) testVanilla55Mkm ⟨1⟩ ⟨1⟩
  let torchNoJ := handCardNamed gNoJ0 ⟨0⟩ "Torch the Witness"
  let oxNoJ := namedPermanent gNoJ0 "Giant Ox MKM Test"
  let gNoJDone := Idle.settle (mustApply (mustApply (mustApply (mustApply gNoJ0 ⟨0⟩ (.cast torchNoJ.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ (.target (.permanent oxNoJ.id))) ⟨0⟩ .pay) 40
  boltOk && !hasPermanentMkm gTDone ⟨1⟩ "Giant Ox MKM Test" && countPermanentsMkm gTDone ⟨0⟩ "Clue" == 1 &&
    (gTDone.player ⟨0⟩).life == life0 + 2 &&
    hasPermanentMkm gNoJDone ⟨1⟩ "Giant Ox MKM Test" && countPermanentsMkm gNoJDone ⟨0⟩ "Clue" == 0

#guard
  -- 11443 & 11480: Delney, Streetwise Lookout doubles ETB triggers of power <= 2 creatures (Novice Inspector -> 2 Clues);
  -- Doorkeeper Thrull suppresses creature/artifact ETB triggers (Novice Inspector -> 0 Clues)!
  let g0 := addPermanent (withWhiteMana (addToHand mkmMain noviceInspector ⟨0⟩) ⟨0⟩ 1) delneyStreetwiseLookout ⟨0⟩ ⟨0⟩
  let ni := handCardNamed g0 ⟨0⟩ "Novice Inspector"
  let gDel := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ni.id)) ⟨0⟩ .pay) 40
  let delOk := countPermanentsMkm gDel ⟨0⟩ "Clue" == 2
  let gT0 := addPermanent (withWhiteMana (addToHand mkmMain noviceInspector ⟨0⟩) ⟨0⟩ 1) doorkeeperThrull ⟨1⟩ ⟨1⟩
  let niT := handCardNamed gT0 ⟨0⟩ "Novice Inspector"
  let gThr := Idle.settle (mustApply (mustApply gT0 ⟨0⟩ (.cast niT.id)) ⟨0⟩ .pay) 40
  delOk && countPermanentsMkm gThr ⟨0⟩ "Clue" == 0

#guard
  -- No Witnesses (`controlsMost`): players tied for most creatures each investigate, then all creatures die!
  let g0 := addPermanent (addPermanent (withWhiteMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 2) noWitnesses ⟨0⟩) ⟨0⟩ 2) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let nw := handCardNamed g0 ⟨0⟩ "No Witnesses"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast nw.id)) ⟨0⟩ .pay) 40
  !hasPermanentMkm gDone ⟨0⟩ "Grizzly Bears" && !hasPermanentMkm gDone ⟨1⟩ "Hill Giant" &&
    countPermanentsMkm gDone ⟨0⟩ "Clue" == 1 && countPermanentsMkm gDone ⟨1⟩ "Clue" == 1

#guard
  -- 11515 & 11604: Kellan, Inquisitive Prodigy // Tail the Suspect (Adventure) & Pompous Gadabout (11470).
  -- 1) Tail the Suspect investigates + grants an extra land play this turn (11604).
  -- 2) Kellan attacks targeting own indestructible artifact -> still draws a card (11515).
  -- 3) Pompous Gadabout cannot be blocked by a nameless face-down creature (11470).
  let g0 := withBlueMana (withGreenMana (addToHand (addToHand (addToHand mkmMain kellanInquisitiveProdigy ⟨0⟩) forest ⟨0⟩) island ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let kel := handCardNamed g0 ⟨0⟩ "Kellan, Inquisitive Prodigy"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.castAdventure kel.id)) ⟨0⟩ .pay) 40
  let f1 := handCardNamed g1 ⟨0⟩ "Forest"
  let i1 := handCardNamed g1 ⟨0⟩ "Island"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.playLand f1.id)) ⟨0⟩ (.playLand i1.id)
  let advOk := countPermanentsMkm g2 ⟨0⟩ "Clue" == 1 && hasPermanentMkm g2 ⟨0⟩ "Forest" && hasPermanentMkm g2 ⟨0⟩ "Island"
  -- Kellan attack trigger on indestructible own artifact still draws!
  let gK0 := readyBfMkm (addPermanent (addPermanent mkmMain kellanInquisitiveProdigy ⟨0⟩ ⟨0⟩) testIndestructibleArtifactMkm ⟨0⟩ ⟨0⟩)
  let kBf := namedPermanent gK0 "Kellan, Inquisitive Prodigy"
  let rel := namedPermanent gK0 "Darksteel Relic MKM Test"
  let gKAtk := skipToPending gK0 .declareAttackers 40
  let gK1 := mustApply gKAtk ⟨0⟩ (.declareAttackers #[kBf.id])
  let gKDone := Idle.settle (mustApply gK1 ⟨0⟩ (.target (.permanent rel.id))) 40
  let kellanDrawOk := hasPermanentMkm gKDone ⟨0⟩ "Darksteel Relic MKM Test" && (gKDone.handObjects ⟨0⟩).size == 1
  -- Pompous Gadabout cannot be blocked by face-down creature (11470)
  let gP0 := readyBfMkm (addPermanent mkmMain pompousGadabout ⟨0⟩ ⟨0⟩)
  let (gP0, oFd) := gP0.allocObject grizzlyBears ⟨1⟩ (.library ⟨1⟩) none
  let (gP0, fdBlkId) := gP0.putOntoBattlefield oFd.id ⟨1⟩ (enterMods := #[.cloak])
  let gad := namedPermanent gP0 "Pompous Gadabout"
  let gPAtk := skipToPending gP0 .declareAttackers 40
  let gP1 := mustApply gPAtk ⟨0⟩ (.declareAttackers #[gad.id])
  let gPBlk := skipToPending gP1 .declareBlockers 40
  let fdBlockedErr := isErrMkm (gPBlk.apply ⟨1⟩ (.declareBlockers #[(fdBlkId, gad.id)]))
  advOk && kellanDrawOk && fdBlockedErr

#guard
  -- 11450, 11492 & 11576: Officious Interrogation (multi-player `PlayerExpr.allTargets`) & Ill-Timed Explosion (X = 0).
  let g0 := addPermanent (addPermanent (addPermanent mkmThreePlayerMain grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) llanowarElves ⟨2⟩ ⟨2⟩
  let g0 := withBlueMana (withWhiteMana (addToHand g0 officiousInterrogation ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let oi := handCardNamed g0 ⟨0⟩ "Officious Interrogation"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast oi.id)) ⟨0⟩ (.targets #[.player ⟨1⟩, .player ⟨2⟩])) ⟨0⟩ .pay
  let gOiDone := Idle.settle g1 60
  let oiOk := countPermanentsMkm gOiDone ⟨0⟩ "Clue" == 3
  -- Ill-Timed Explosion (11492): discard X-spell (MV 1) + Hill Giant (MV 4) -> deals 4 damage to all creatures!
  let gI0 := addPermanent (addPermanent (withRedMana (withBlueMana (addToHand (mkmMain.addMana ⟨0⟩ .colorless 2) illTimedExplosion ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) grizzlyBears ⟨1⟩ ⟨1⟩) testVanilla55Mkm ⟨1⟩ ⟨1⟩
  let gI0 := clearLibMkm gI0 ⟨0⟩
  let gI0 := addToLibraryTop (addToLibraryTop gI0 testXSpellMkm ⟨0⟩) hillGiant ⟨0⟩
  let ite := handCardNamed gI0 ⟨0⟩ "Ill-Timed Explosion"
  let gI1 := passBoth (mustApply (mustApply gI0 ⟨0⟩ (.cast ite.id)) ⟨0⟩ .pay)
  let hIds := (gI1.handObjects ⟨0⟩).map (·.id)
  let gIDone := Idle.settle (mustApply gI1 ⟨0⟩ (.choosePermanents hIds)) 40
  oiOk && !hasPermanentMkm gIDone ⟨1⟩ "Grizzly Bears" && hasPermanentMkm gIDone ⟨1⟩ "Giant Ox MKM Test"

end Mtg.Engine.MkmRulingTests.Part2
