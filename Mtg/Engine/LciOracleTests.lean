import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LostCavernsOfIxalan
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# The Lost Caverns of Ixalan (LCI) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *The Lost Caverns of Ixalan* (LCI) is recorded in
`uniqueOracleRulings` (353 unique comments across 201 ruled cards / 916 card-ruling pairs:
247 new LCI rulings `12552–12798` plus 106 shared with earlier sets). Full LCI catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer LCI rulings and mechanics across:
- **Ojer Gods & Temple Lands**: *Ojer Axonil, Deepest Might // Temple of Power* (red noncombat
  damage floor scaling with power, combat/creature exclusion, CR 616.1 opponent replacement
  ordering with additive damage modifiers, death-transform and ≥4 noncombat red damage check;
  rulings 12588, 12602, 12713, 12726), *Ojer Taq, Deepest Foundation* (triples creature tokens
  only, leaving noncreature Treasure/Map tokens untouched), and *Ojer Pakpatiq, Deepest Epoch*
  (grants rebound only to instant spells cast from hand).
- **Craft** (CR 702.167): *The Enigma Jewel // Locus of Enlightenment* (ability-only mana
  restriction, crafting with 4+ nonlands with activated abilities, independent once-each-turn
  copied abilities across duplicate exiled cards, copying non-mana activated abilities; rulings
  12712, 12727, 12728), *Throne of the Grim Captain // The Grim Captain* (four distinct creature
  type slots — a single Changeling cannot satisfy multiple slots; ruling 12715), and *Market
  Gnome* (triggered when exiled from battlefield while activating craft — resolving above the
  craft ability — and when exiled via mana ability during craft activation; rulings 12678, 12679).
- **Graveyard/Exile Casts & Finality Counters**: *Tarrian's Journal // The Tomb of Aclazotz*
  (graveyard creature cast is a Vampire on the stack and battlefield with a finality counter;
  two activations grant two casts; rulings 12666, 12731) and *Intrepid Paleontologist* (casting
  an exiled Dinosaur enters with a finality counter and exiles on death).
- **Explore, Descend & Discover**: *Twists and Turns* (scry 1 before exploring; two copies scry
  1 twice; ruling 12655), *Nicanzil, Current Conductor* (land vs. nonland explore triggers;
  ruling 12615), *Merfolk Cave-Diver* (triggers on explore including empty library), *Jadelight
  Spelunker* (explores X times), *Curator of Sun's Creation* (once-per-turn same-value discover
  re-trigger), *Matzalantli, the Great Door // The Core* (4+ distinct permanent types check),
  *Molten Collapse* (descend dual-mode choice), and *Starving Revenant* (surveil `putOnTopCount`).
- **Signature LCI Cards**: *Tishana's Tidebinder* (counters ability and removes source abilities
  while on battlefield; rulings 12606, 12636), *The Millennium Calendar* (CR 502.3 batched untap
  counters, doubling, 1,000-counter state trigger; ruling 12605), *Unstable Glyphbridge*
  (per-player power ≤ 2 keep + destroy rest), *Fabrication Foundry* (exact total MV X exile
  validation), *Magmatic Galleon* (excess noncombat damage Treasure trigger), *Contested Game
  Ball* (2HG attacking-player choice; ruling 12669), *Bringer of the Last Gift*, and *Spelunking*
  (lands enter untapped + Cave life gain).
-/

namespace Mtg.Engine.LciRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14365
#guard uniqueLciOracleRulingCount == 353
#guard uniqueLciOracleRulings.all (fun r => (lciRuling r.id).id == r.id)
#guard uniqueLciOracleRulings.all (fun r => r.sets.any (· == "lci"))
#guard (uniqueLciOracleRulings.filter (fun r => r.id ≥ 12552)).size == 247

/-! ### Complete verbatim check for all 247 new LCI rulings (12552–12798) -/

#guard (checkRulingComments #[
  (12552, "A \"Dinosaur source\" is any object with the creature type Dinosaur. This means yo"),
  (12553, "A creature attacks alone if it's the only creature declared as an attacker durin"),
  (12554, "A permanent card is an artifact, battle, creature, enchantment, land, or planesw"),
  (12555, "Abilities that begin with \"At the beginning of your end step, if you descended t"),
  (12556, "Activating Cavern Stomper's last ability after it has been blocked by one or mor"),
  (12557, "After drawing cards for Braided Quipu's ability, if you have two or fewer cards "),
  (12558, "Although the Gnome tokens enter the battlefield as attacking creatures, they wer"),
  (12559, "Although the creature card you put onto the battlefield is an attacking creature"),
  (12560, "Amalia Benavides Aguirre's power is checked only once, as the triggered ability "),
  (12561, "Amalia Benavides Aguirre's power must be exactly 20 during the resolution of its"),
  (12562, "An artifact creature you control counts only once towards the Gnome Soldier's po"),
  (12563, "An opponent with zero cards in hand can't choose to discard a card. Similarly, a"),
  (12564, "Anim Pakal, Thousandth Moon doesn't have to be one of the non-Gnome creatures yo"),
  (12565, "Any enters-the-battlefield abilities of the copied permanent will trigger when t"),
  (12566, "As the enters-the-battlefield ability resolves, first the player whose turn it i"),
  (12567, "Barracks of the Thousand's triggered ability will resolve before the spell that "),
  (12568, "Because the target permanent isn't entering the battlefield when it becomes a co"),
  (12569, "Because you choose the target of Soulcoil Viper's ability before you pay the cos"),
  (12570, "Bedrock Tortoise's ability doesn't actually change any creature's power. It chan"),
  (12571, "Belligerent Yearling's ability overwrites any previous effects that set its powe"),
  (12572, "Bloodletter of Aclazotz's last ability doesn't change the amount of damage dealt"),
  (12573, "Braided Net's activated ability can target another nonland permanent that's alre"),
  (12574, "Bringer of the Last Gift's last ability triggers if you cast it from any zone. I"),
  (12575, "Cards with the ability word \"fathomless descent\" have abilities that care how ma"),
  (12576, "Contested Game Ball's triggered ability triggers only once whenever you're dealt"),
  (12577, "Craft abilities are activated abilities. You can spend mana from The Enigma Jewe"),
  (12578, "Creatures opponents control will be exiled if they would die for any reason that"),
  (12579, "Dauntless Dismantler's last ability destroys only artifacts whose mana values ar"),
  (12580, "Deepfathom Echo copies exactly what is printed on the chosen creature (unless th"),
  (12581, "Digsite Conservator's triggered ability will trigger if it dies for any reason, "),
  (12582, "Effects that modify a creature's power and/or toughness, such as the ones create"),
  (12583, "Effects that modify the power of Belligerent Yearling without setting it to a sp"),
  (12584, "Everything that is specified by the effect creating the original token or tokens"),
  (12585, "Except in some unusual cases, the cards you put on top of your library while sur"),
  (12586, "For Starving Revenant's enters-the-battlefield ability, you put cards into your "),
  (12587, "For each player, including yourself, you must choose a creature with power 2 or "),
  (12588, "For the purpose of Temple of Power's last ability, you need to have controlled t"),
  (12589, "Geological Appraiser's triggered ability triggers if you cast it from any zone. "),
  (12590, "Grasping Shadows keeps its dread counters as it transforms into Shadows' Lair."),
  (12591, "If Anim Pakal is no longer on the battlefield when the triggered ability resolve"),
  (12592, "If Caparocti Sunborn is untapped as its ability is resolving (for example, if it"),
  (12593, "If Deconstruction Hammer somehow ends up attached to a creature controlled by a "),
  (12594, "If Deep-Cavern Bat leaves the battlefield before its last ability resolves, you'"),
  (12595, "If Deepfathom Echo becomes a copy of a creature that is copying something else, "),
  (12596, "If Dusk Rose Reliquary leaves the battlefield before its last ability resolves, "),
  (12597, "If Explorer's Cache isn't on the battlefield as its activated ability resolves, "),
  (12598, "If Glowcap Lantern isn't attached to a creature you control, you can't look at t"),
  (12599, "If Jadelight Spelunker enters the battlefield without being cast, or if it was c"),
  (12600, "If Kitesail Larcenist leaves the battlefield before its enters-the-battlefield a"),
  (12601, "If Malcolm, Alluring Scoundrel isn't on the battlefield as its triggered ability"),
  (12602, "If Ojer Axonil's second ability and additional replacement effects would modify "),
  (12603, "If Sandswirl Wanderglyph leaves the battlefield on a turn in which an opponent a"),
  (12604, "If Spelunking would enter the battlefield at the same time a land you control wo"),
  (12605, "If The Millenium Calendar's last ability is countered or otherwise removed from "),
  (12606, "If Tishana's Tidebinder leaves the battlefield before its triggered ability reso"),
  (12607, "If Treasure Map leaves the battlefield before its ability resolves, you can't pu"),
  (12608, "If X is 1, you'll look at the top card of your library and put it into your hand"),
  (12609, "If a card that isn't a double-faced card is a copy of Aclazotz, Deepest Betrayal"),
  (12610, "If a card that isn't a double-faced card is a copy of Ojer Axonil, Deepest Might"),
  (12611, "If a card that isn't a double-faced card is a copy of Ojer Kaslem, Deepest Growt"),
  (12612, "If a card that isn't a double-faced card is a copy of Ojer Pakpatiq, Deepest Epo"),
  (12613, "If a card that isn't a double-faced card is a copy of Ojer Taq, Deepest Foundati"),
  (12614, "If a creature leaves the battlefield before an effect instructs it to explore, i"),
  (12615, "If a creature leaves the battlefield before an effect instructs it to explore, i"),
  (12616, "If a double-faced card is exiled this way, it will return with its front face up"),
  (12617, "If a land has an ability that says it enters the battlefield tapped, you choose "),
  (12618, "If a permanent spell cast using mana produced by Tecutlan, the Searing Rift has "),
  (12619, "If a player controls only one creature as the ability resolves, they must sacrif"),
  (12620, "If a third landmark counter is put on Treasure Map by something other than the r"),
  (12621, "If a token is exiled this way, it ceases to exist and won't return to the battle"),
  (12622, "If all targets for the chosen modes become illegal before Wail of the Forgotten "),
  (12623, "If an activated ability of an exiled card used to craft Locus of Enlightenment r"),
  (12624, "If an artifact an opponent controls enters the battlefield at the same time that"),
  (12625, "If an effect states that Thousand Moons Infantry doesn't untap during your untap"),
  (12626, "If another effect causes one of the returned permanents to become a creature and"),
  (12627, "If any of the exiled cards has a characteristic-defining ability that defines it"),
  (12628, "If more than one nontoken Merfolk you control becomes tapped at the same time (f"),
  (12629, "If multiple creatures with lifelink you control deal combat damage at the same t"),
  (12630, "If no cards are exiled with Pit of Offerings, its last ability can't add mana."),
  (12631, "If point counters are put on Contested Game Ball some way other than its last ab"),
  (12632, "If some of the creatures are illegal targets as the first ability of Jade Seedst"),
  (12633, "If some of the targets, but not all, are illegal as the ability resolves, the il"),
  (12634, "If the ability that's copied has an X whose value was determined as it was cast,"),
  (12635, "If the ability that's copied is modal (that is, it says \"Choose one —\" or the li"),
  (12636, "If the affected permanent gains an ability after Tishana's Tidebinder's effect b"),
  (12637, "If the artifact was already a creature, its base power and toughness will become"),
  (12638, "If the copied creature is a token, Deepfathom Echo copies the original character"),
  (12639, "If the copied permanent is a token, the new token that's created copies the orig"),
  (12640, "If the copied permanent is copying something else, then the token enters the bat"),
  (12641, "If the copied spell has {X} in its mana cost, X is still 0 for the purposes of d"),
  (12642, "If the creature Zoetic Glyph would enchant is an illegal target as Zoetic Glyph "),
  (12643, "If the equipped creature isn't on the battlefield as the reflexive triggered abi"),
  (12644, "If the same mode is chosen more than once, you choose their relative order as yo"),
  (12645, "If the target artifact or creature has X in its mana cost, that X is 0 when dete"),
  (12646, "If the target creature you control entered the battlefield this turn and is stil"),
  (12647, "If the target of Ancestors' Aid is illegal as the spell tries to resolve, it won"),
  (12648, "If the target spell has {X} in its mana cost, use the value chosen for X when ca"),
  (12649, "If the top card of your library has an Adventure, you can cast the Adventure spe"),
  (12650, "If you are tied for most life and Preacher of the Schism attacks another player "),
  (12651, "If you cast a card \"without paying its mana cost\", you can't choose to cast it f"),
  (12652, "If you cast a spell using Malcolm, Alluring Scoundrel's last ability, you do so "),
  (12653, "If you control a creature that is both a Fungus and a Saproling, it counts only "),
  (12654, "If you control a creature that will be removed from the battlefield \"at the begi"),
  (12655, "If you control two copies of Twists and Turns and a creature you control would e"),
  (12656, "If you controlled a Dinosaur when you declared Burning Sun Cavalry as an attacke"),
  (12657, "If you controlled at least two artifacts when you declared Brazen Blademaster as"),
  (12658, "If you didn't gain life during the turn before the end step begins, Resplendent "),
  (12659, "If you don't have at least two cards in your library, you can't choose to mill t"),
  (12660, "If you don't put the card you reveal due to Kellan's triggered ability into your"),
  (12661, "If you exile a land card and a nonland card, you'll create a Dinosaur token, the"),
  (12662, "If you exile two land cards, you'll create only one Dinosaur token. Similarly, i"),
  (12663, "If you gain control of a creature \"until end of turn,\" or if a noncreature perma"),
  (12664, "If you have fewer cards in your library than the amount of damage Gishath deals,"),
  (12665, "If you sacrifice Vito at the same time you sacrifice other permanents, Vito's ab"),
  (12666, "If you somehow activate The Tome of Aclazotz's ability more than once during a t"),
  (12667, "If you somehow control two or more Breeches, Eager Pillager, track which modes h"),
  (12668, "In Two-Headed Giant, for each attacking creature, the attacking team announces w"),
  (12669, "In a Two-Headed Giant game, each player on the attacking team is an attacking pl"),
  (12670, "In a Two-Headed Giant game, life gained by your teammate won't satisfy Resplende"),
  (12671, "In either case, it doesn't matter if those cards are still in that player's grav"),
  (12672, "In some unusual cases, multiple cards may be exiled to craft Jadeheart Attendant"),
  (12673, "Intrepid Paleontologist must be under your control in order to start casting a D"),
  (12674, "Journey On counts the number of opponents who control at least one artifact, not"),
  (12675, "Like all spells that require targets, Squirming Emergence will check to make sur"),
  (12676, "Locus of Enlightenment has only the activated abilities of the exiled cards used"),
  (12677, "Lodestone Needle's enters-the-battlefield ability can target an artifact or crea"),
  (12678, "Market Gnome's last ability will go onto the stack above the craft ability that "),
  (12679, "Most of the time, Market Gnome's last ability will trigger because it was exiled"),
  (12680, "Multiple cards have abilities that begin with \"At the beginning of your end step"),
  (12681, "Nicanzil's first ability won't resolve until after you're done exploring. You ma"),
  (12682, "Nicanzil, Current Conductor's triggered abilities care about the characteristics"),
  (12683, "No activated abilities of the target nonland permanent can be activated for as l"),
  (12684, "Non-copy effects that have already applied to Deepfathom Echo will continue to a"),
  (12685, "Non-copy effects that have already applied to the target permanent will continue"),
  (12686, "Notably, the second mode doesn't require any targets. You choose the Cave you co"),
  (12687, "Once Braided Quipu is back in your library, Braided Net will be the face that's "),
  (12688, "Once Deepfathom Echo becomes a copy of another creature, it no longer has its tr"),
  (12689, "Once Goblin Tomb Raider has been declared as an attacker, causing it to lose has"),
  (12690, "Once Preacher of the Schism's middle ability triggers, it doesn't matter what ha"),
  (12691, "Once Sandswirl Wanderglyph's middle ability resolves, that opponent won't be abl"),
  (12692, "Once The Ancient One has legally attacked or blocked, removing permanent cards f"),
  (12693, "Once The Belligerent's triggered ability resolves, you can look at the top card "),
  (12694, "Once an artifact enters the battlefield under your control, Shipwreck Sentry can"),
  (12695, "Once the ability of Grasping Shadows has triggered, creatures entering the battl"),
  (12696, "Once you determine the cost to cast The Skullspore Nexus, you may activate abili"),
  (12697, "Palani's Hatcher's last ability counts any creature you control with the creatur"),
  (12698, "Poetic Ingenuity's last ability resolves before the spell that caused it to trig"),
  (12699, "Preacher of the Schism's middle ability triggers only if it attacks a player. It"),
  (12700, "Reducing a creature's power after it has blocked Cavern Stomper will not remove "),
  (12701, "Relic's Roar overwrites all previous effects that set the creature's base power "),
  (12702, "Resplendent Angel's triggered ability checks if you gained 5 or more life total "),
  (12703, "Roar of the Fifth People's second chapter ability doesn't have a duration. It wi"),
  (12704, "Sandswirl Wanderglyph's abilities won't stop opponents from attacking battles yo"),
  (12705, "Similarly, once Preacher of the Schism's last ability triggers, it doesn't matte"),
  (12706, "Some cards refer to a player who has \"descended this turn.\" This means that a pe"),
  (12707, "Some cards refer to the number of times a player descended this turn. Those card"),
  (12708, "Some creatures have base power and toughness 0/0 and an ability that gives them "),
  (12709, "Stalactites are the ones that hang from the ceilings of caves. You might be thin"),
  (12710, "Tecutlan, the Searing Rift's triggered ability will resolve before the spell tha"),
  (12711, "Tendril of the Mycotyrant's ability doesn't have a duration. The land remains a "),
  (12712, "The \"only once each turn\" restriction applies to each ability individually, even"),
  (12713, "The 4 or more noncombat damage may be dealt by multiple red sources you controll"),
  (12714, "The Core's activated ability is a mana ability. It doesn't use the stack and can"),
  (12715, "The Dinosaur, Merfolk, Pirate, and Vampire exiled to pay Throne of the Grim Capt"),
  (12716, "The Gnome Soldier's ability will count the Gnome Soldier itself, so it will be a"),
  (12717, "The Millenium Calendar's first ability triggers during the untap step. However, "),
  (12718, "The ability granted by Glowcap Lantern lets you look at the top card of your lib"),
  (12719, "The ability of Master's Manufactory can be activated no matter what happened to "),
  (12720, "The ability that defines Souls of the Lost's power and toughness works in all zo"),
  (12721, "The ability that defines The Mycotyrant's power and toughness works in all zones"),
  (12722, "The ability will trigger no matter what happened to the artifact after it entere"),
  (12723, "The amount of damage Triumphant Chomp deals is determined as it resolves. If you"),
  (12724, "The artifact or creature retains its abilities and colors, if any."),
  (12725, "The artifact retains any types, subtypes, or supertypes it has. Notably, an Equi"),
  (12726, "The comparison between the amount of noncombat damage being dealt and Ojer Axoni"),
  (12727, "The copy is created on the stack, so it's not \"activated.\" Abilities that trigge"),
  (12728, "The copy of the activated ability created by Locus of Enlightenment's triggered "),
  (12729, "The copy will have the same targets as the ability it's copying unless you choos"),
  (12730, "The creature cards you return to your hand don't have to be any of the cards you"),
  (12731, "The creature spell you cast will be a Vampire in addition to its other types whi"),
  (12732, "The enters-the-battlefield ability can target an artifact or creature that's alr"),
  (12733, "The exiled card will return to the battlefield at the beginning of the next end "),
  (12734, "The first step of casting a spell is to move it to the stack. If this causes the"),
  (12735, "The five colors are white, blue, black, red, and green, and as such, Sunbird Eff"),
  (12736, "The five colors are white, blue, black, red, and green. The last ability of Pit "),
  (12737, "The instruction for Amalia Benavides Aguirre to explore and the effect that occu"),
  (12738, "The last ability of Growing Rites of Itlimoc doesn't trigger if you don't contro"),
  (12739, "The last ability of Temple of the Dead will resolve even if you have two or more"),
  (12740, "The permanent's owner chooses whether to put it on the top or bottom of their li"),
  (12741, "The power and toughness of the Gnome Soldier token will change as the number of "),
  (12742, "The source of the damage is the equipped creature, not Sunfire Torch."),
  (12743, "The spell can't be countered if the mana produced by Cavern of Souls is spent to"),
  (12744, "The target nonland permanent card still counts toward the number of permanent ca"),
  (12745, "The target permanent copies what is printed on the original card, plus any choic"),
  (12746, "The targets of Kitesail Larcenist's enters-the-battlefield ability will lose any"),
  (12747, "The token copies exactly what was printed on the original permanent, with the li"),
  (12748, "The triggered ability of The Myriad Pools will resolve before the spell that cau"),
  (12749, "The value of X for Geode Grotto's last ability is determined only as it resolves"),
  (12750, "The value of X is checked only once, as Terror Tide resolves."),
  (12751, "The value of X will change as the number of permanent cards in your graveyard ch"),
  (12752, "Thousand Moons Infantry still untaps during your untap step as normal."),
  (12753, "Thousand Moons Infantry untaps at the same time as the active player's permanent"),
  (12754, "Tishana's Tidebinder's triggered ability checks to see if the source of the abil"),
  (12755, "To double a creature's power, that creature gets +X/+0, where X is that creature"),
  (12756, "Transforming Matzalantli doesn't cause it to leave the battlefield. It also does"),
  (12757, "Unstable Glyphbridge's first ability triggers if you cast it from any zone. It d"),
  (12758, "Use Stalactite Stalker's power as it last existed on the battlefield to determin"),
  (12759, "Use the equipped creature's power as the reflexive triggered ability granted by "),
  (12760, "Use the power of the nontoken creatures that died as they last existed on the ba"),
  (12761, "Vito's triggered ability has no effect each time beyond the third it resolves in"),
  (12762, "While resolving In the Presence of Ages, you could put no cards, a creature card"),
  (12763, "While resolving Ojer Kaslem, Deepest Growth's middle ability, you could put no c"),
  (12764, "While the -2/-2 applies only to creatures that are on the battlefield as Malicio"),
  (12765, "While you control Ojer Axonil, Deepest Might, if an effect such as that of Chand"),
  (12766, "You \"discover\" when you finish the process of revealing cards, exiling an approp"),
  (12767, "You can cast Daring Discovery with no targets and just discover 4. However, if y"),
  (12768, "You can discard your hand even if you hand has zero cards in it."),
  (12769, "You can tap any four untapped artifacts, creatures, and/or lands you control, in"),
  (12770, "You can tap any three untapped artifacts and/or creatures you control, including"),
  (12771, "You can tap any two untapped artifacts and/or creatures you control, including A"),
  (12772, "You can tap any two untapped artifacts and/or creatures you control, including G"),
  (12773, "You can tap any two untapped artifacts and/or creatures you control, including c"),
  (12774, "You can tap any two untapped artifacts and/or creatures you control, including c"),
  (12775, "You choose how many cards to discard as the first ability of Brass's Tunnel-Grin"),
  (12776, "You choose how many targets the first ability of Jade Seedstones has and how the"),
  (12777, "You choose which player, planeswalker, or battle the Gnome tokens are attacking."),
  (12778, "You choose which player, planeswalker, or battle the creature you put onto the b"),
  (12779, "You create only one Angel token, no matter how many times you gained 5 or more l"),
  (12780, "You decide to pay 1 life as the last ability is resolving. If you decide to pay "),
  (12781, "You don't choose a target for Glorifier of Suffering's ability at the time it tr"),
  (12782, "You don't choose a target for Inti, Seneschal of the Sun's first ability at the "),
  (12783, "You don't choose a target for The Ancient One's activated ability at the time yo"),
  (12784, "You don't choose a target for Thousand Moons Crackshot's triggered ability at th"),
  (12785, "You don't choose a target for the triggered ability granted by Dire Blunderbuss "),
  (12786, "You don't choose a target for the triggered ability granted by Sunfire Torch at "),
  (12787, "You don't choose targets for Itzquinth, Firstborn of Gishath's triggered ability"),
  (12788, "You don't choose which creature spell you're casting while activating or resolvi"),
  (12789, "You don't need to have gained 5 life all at once to satisfy Resplendent Angel's "),
  (12790, "You may not play land cards discarded with Malcolm, Alluring Scoundrel's last ab"),
  (12791, "You may sacrifice Abyssal Gorestalker to its own ability. If it is the only crea"),
  (12792, "You must choose an existing creature type, such as Human or Warrior. Card types "),
  (12793, "You must follow all normal timing rules for a card you play with Quintorius Kand"),
  (12794, "You must pay all costs and follow all timing rules for spells cast and lands pla"),
  (12795, "You must still follow any timing restrictions and permissions for creature spell"),
  (12796, "You must still pay all costs and follow any timing restrictions and permissions "),
  (12797, "You pay all costs and follow all normal timing rules for cards played due to the"),
  (12798, "You pay all costs and follow all normal timing rules for cards played this way. ")
]) == none

/-! ### Key LCI card ruling coverage sanity checks -/

#guard (uniqueLciOracleRulings.filter (fun r => r.cards.contains "Ojer Axonil, Deepest Might // Temple of Power")).size ≥ 5
#guard (uniqueLciOracleRulings.filter (fun r => r.cards.contains "The Enigma Jewel // Locus of Enlightenment")).size ≥ 5
#guard (uniqueLciOracleRulings.filter (fun r => r.cards.contains "Throne of the Grim Captain // The Grim Captain")).size ≥ 3
#guard (uniqueLciOracleRulings.filter (fun r => r.cards.contains "Tarrian's Journal // The Tomb of Aclazotz")).size ≥ 5
#guard (uniqueLciOracleRulings.filter (fun r => r.cards.contains "Tishana's Tidebinder")).size ≥ 3
#guard (uniqueLciOracleRulings.filter (fun r => r.cards.contains "The Millennium Calendar")).size ≥ 2
#guard (uniqueLciOracleRulings.filter (fun r => r.cards.contains "Market Gnome")).size ≥ 2

end Mtg.Engine.LciRulingTests.Part1


/-! ### Part 2: Live `Game` checks exercising official LCI Oracle rulings & signature mechanics -/

namespace Mtg.Engine.LciRulingTests.Part2

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests

private def lciMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfLci (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def clearLibLci (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def hasPermanentLci (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def isErrLci {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def skipUntilResChoiceLci (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over then g
    else match g.pending with
      | .resolutionChoice .. => g
      | _ => skipUntilResChoiceLci (applyIdle g) n

private def testChangelingLci : CardDef :=
  fromOracle [
    "Shapeshifter LCI",
    "{1}{U}",
    "Creature — Shapeshifter",
    "2/2",
    "Changeling"
  ]

private def testDinoLci : CardDef :=
  fromOracle [
    "Ridge Dino LCI",
    "{2}{G}",
    "Creature — Dinosaur",
    "3/3"
  ]

private def testMerfolkLci : CardDef :=
  fromOracle [
    "Tide Scout LCI",
    "{1}{U}",
    "Creature — Merfolk",
    "2/1"
  ]

private def testPirateLci : CardDef :=
  fromOracle [
    "Cove Raider LCI",
    "{1}{R}",
    "Creature — Human Pirate",
    "2/1"
  ]

private def testPlusOneRedDmgLci : CardDef :=
  fromOracle [
    "Red Amp LCI",
    "{2}{R}",
    "Enchantment",
    "If a red source you control would deal damage to an opponent or a permanent an opponent controls, it deals that much damage plus 1 instead."
  ]

private def testRedBuffLci : CardDef :=
  fromOracle [
    "War Banner LCI",
    "{1}{R}",
    "Enchantment",
    "Creatures you control get +2/+0."
  ]

private def testMakeSoldierLci : CardDef :=
  fromOracle [
    "Call Recruit LCI",
    "{W}",
    "Sorcery",
    "Create a 1/1 white Soldier creature token."
  ]

private def testMakeTreasureLci : CardDef :=
  fromOracle [
    "Strike Gold LCI",
    "{R}",
    "Sorcery",
    "Create a Treasure token."
  ]

private def testInstantDrawLci : CardDef :=
  fromOracle [
    "Quick Peek LCI",
    "{U}",
    "Instant",
    "Draw a card."
  ]

private def testSorceryDrawLci : CardDef :=
  fromOracle [
    "Slow Study LCI",
    "{U}",
    "Sorcery",
    "Draw a card."
  ]

private def testPingArtifactLci : CardDef :=
  fromOracle [
    "Spark Rod LCI",
    "{1}",
    "Artifact",
    "{1}: This artifact deals 1 damage to any target."
  ]

private def testGainLifeArtifactLci : CardDef :=
  fromOracle [
    "Life Chalice LCI",
    "{2}",
    "Artifact",
    "{1}: You gain 2 life."
  ]

private def testDrawArtifactLci : CardDef :=
  fromOracle [
    "Tome Box LCI",
    "{3}",
    "Artifact",
    "{1}: Draw a card."
  ]

private def testSmallArtifact1Lci : CardDef :=
  fromOracle [
    "Tiny Gear LCI",
    "{1}",
    "Artifact"
  ]

private def testSmallArtifact2Lci : CardDef :=
  fromOracle [
    "Medium Gear LCI",
    "{2}",
    "Artifact"
  ]

private def testBigArtifact3Lci : CardDef :=
  fromOracle [
    "Large Gear LCI",
    "{3}",
    "Artifact"
  ]

private def testVanilla55Lci : CardDef :=
  fromOracle [
    "Giant Beast LCI",
    "{4}{G}",
    "Creature — Beast",
    "5/5"
  ]

private def testDiscoverSpellLci : CardDef :=
  fromOracle [
    "Cavern Delve LCI",
    "{2}{R}",
    "Sorcery",
    "Discover 3."
  ]

private def testExploreSpellLci : CardDef :=
  fromOracle [
    "Scout Path LCI",
    "{G}",
    "Sorcery",
    "Target creature you control explores."
  ]

private def testCaveLandLci : CardDef :=
  fromOracle [
    "Echoing Grotto LCI",
    "Land — Cave",
    "This land enters tapped.",
    "{T}: Add {C}."
  ]

private def testManaSacAltarLci : CardDef :=
  fromOracle [
    "Exile Altar LCI",
    "{2}",
    "Artifact",
    "Exile a creature you control: Add {C}{C}."
  ]

private def testUntapSourceLci : CardDef :=
  fromOracle [
    "Clock Key LCI",
    "{1}",
    "Artifact",
    "{T}: Untap target permanent."
  ]

private def testEscapeCreatureLci : CardDef :=
  fromOracle [
    "Cinder Hound LCI",
    "{1}{R}",
    "Creature — Dog",
    "2/2",
    "Escape—{2}{R}, Exile two other cards from your graveyard."
  ]

private def testMorphCreatureLci : CardDef :=
  fromOracle [
    "Veiled Stalker LCI",
    "{2}{U}",
    "Creature — Illusion",
    "2/2",
    "Morph {1}{U}"
  ]

private def testDeathWatcherLci : CardDef :=
  fromOracle [
    "Tomb Mourners LCI",
    "{1}{B}",
    "Creature — Vampire",
    "1/1",
    "Whenever this creature or another creature dies, each opponent loses 1 life."
  ]

private def testEtbWatcherLci : CardDef :=
  fromOracle [
    "Sanctum Greeter LCI",
    "{W}",
    "Creature — Human Cleric",
    "1/1",
    "Whenever another creature enters, you gain 1 life."
  ]

private def testCopyAbilityLci : CardDef :=
  fromOracle [
    "Echo Pulse LCI",
    "{U}",
    "Instant",
    "Copy target activated or triggered ability you control. You may choose new targets for the copy."
  ]

/-! ### 1. Ojer Axonil, Deepest Might // Temple of Power (rulings 12588, 12602, 12713, 12726) -/

#guard
  -- Red noncombat damage < power (Shock = 2 vs 4/4 Ojer Axonil) becomes 4; buff to 6/4 makes it 6;
  -- damage to a creature is NOT replaced (stays 2).
  let g0 :=
    withRedMana
      (addToHand
        (addToHand
          (addPermanent
            (addPermanent lciMain ojerAxonilDeepestMight ⟨0⟩ ⟨0⟩)
            grizzlyBears ⟨1⟩ ⟨1⟩)
          shock ⟨0⟩)
        shock ⟨0⟩)
      ⟨0⟩ 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let sh1 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh1.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let lifeAfter4 := (g1.player ⟨1⟩).life
  -- Buff Ojer Axonil (+2/+0 -> 6/4) and cast second Shock at opponent -> deals 6!
  let g1b := addPermanent g1 testRedBuffLci ⟨0⟩ ⟨0⟩
  let sh2 := handCardNamed g1b ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g1b ⟨0⟩ sh2.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let lifeAfter6 := (g2.player ⟨1⟩).life
  -- Damage to opponent's creature is NOT replaced (2 damage kills 2/2 Bears, doesn't change opponent life)
  let g3 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1
  let sh3 := handCardNamed g3 ⟨0⟩ "Shock"
  let g3Done := Idle.settle (mustApply (proposeTargeted g3 ⟨0⟩ sh3.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  lifeAfter4 == (g0.player ⟨1⟩).life - 4 &&
    lifeAfter6 == lifeAfter4 - 6 &&
    !hasPermanentLci g3Done ⟨1⟩ "Grizzly Bears" &&
    (g3Done.player ⟨1⟩).life == (g0.player ⟨1⟩).life

#guard
  -- CR 616.1 ordering (rulings 12602, 12726): with Ojer Axonil (4/4) + Red Amp (+1 damage),
  -- opponent chooses ordering when Shock deals 2:
  -- applying Red Amp first (2 -> 3) then Ojer Axonil (3 -> 4) yields 4 damage;
  -- applying Ojer Axonil first (2 -> 4) then Red Amp (4 -> 5) yields 5 damage!
  let g0 :=
    withRedMana
      (addToHand
        (addPermanent
          (addPermanent lciMain ojerAxonilDeepestMight ⟨0⟩ ⟨0⟩)
          testPlusOneRedDmgLci ⟨0⟩ ⟨0⟩)
        shock ⟨0⟩)
      ⟨0⟩ 1
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gRepl := passBoth (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay)
  match gRepl.pending with
  | .chooseReplacement chooser cands =>
    let ampId? := cands.find? (fun c => c.kind == .addNoncombatDamage)
    let minId? := cands.find? (fun c => c.kind == .setMinDamage)
    match ampId?, minId? with
    | some ai, some mi =>
      let gAmpFirst := Idle.settle (mustApply gRepl chooser (.chooseReplacement ai)) 40
      let gMinFirst := Idle.settle (mustApply gRepl chooser (.chooseReplacement mi)) 40
      chooser == ⟨1⟩ &&
        (gAmpFirst.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 4 &&
        (gMinFirst.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 5
    | _, _ => false
  | _ => false

#guard
  -- Ojer Axonil death-transform into tapped Temple of Power, and Temple of Power transform
  -- requires ≥4 red noncombat damage dealt this turn (rulings 12588, 12713).
  let g0 :=
    withRedMana
      (addToHand
        (addToHand
          (addPermanent (lciMain.addMana ⟨0⟩ .colorless 4) ojerAxonilDeepestMight ⟨0⟩ ⟨0⟩)
          shock ⟨0⟩)
        shock ⟨0⟩)
      ⟨0⟩ 6
  let ojer := namedPermanent g0 "Ojer Axonil, Deepest Might"
  let sh1 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh1.id (.permanent ojer.id)) ⟨0⟩ .pay) 40
  let sh2 := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sh2.id (.permanent ojer.id)) ⟨0⟩ .pay) 40
  let temple := namedPermanent g2 "Temple of Power"
  let isTappedTemple := temple.status.tapped && g2.name temple == "Temple of Power"
  let g2Untapped := g2.untapPermanent temple
  let templeU := namedPermanent g2Untapped "Temple of Power"
  let tIdx? := (g2Untapped.activatedAbilitiesOf templeU).findIdx? (fun ab => !ab.isManaAbility)
  -- Meanwhile on a fresh turn with NO red noncombat damage dealt, transform ability is rejected!
  let gFresh :=
    withRedMana (addPermanent (lciMain.addMana ⟨0⟩ .colorless 2) ojerAxonilDeepestMight ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let oFresh := namedPermanent gFresh "Ojer Axonil, Deepest Might"
  let gFreshT := gFresh.transformPermanent ⟨0⟩ (some oFresh.id)
  let templeFresh := namedPermanent gFreshT "Temple of Power"
  match tIdx? with
  | none => false
  | some ti =>
    let freshRejected := isErrLci (gFreshT.apply ⟨0⟩ (.activate templeFresh.id ti))
    let gBack := Idle.settle (mustApply (mustApply g2Untapped ⟨0⟩ (.activate templeU.id ti)) ⟨0⟩ .pay) 40
    isTappedTemple && freshRejected && hasPermanentLci gBack ⟨0⟩ "Ojer Axonil, Deepest Might"

/-! ### 2. Ojer Taq, Deepest Foundation: triples creature tokens only, NOT noncreature tokens -/

#guard
  let g0 :=
    withWhiteMana
      (withRedMana
        (addToHand
          (addToHand
            (addPermanent lciMain ojerTaqDeepestFoundation ⟨0⟩ ⟨0⟩)
            testMakeSoldierLci ⟨0⟩)
          testMakeTreasureLci ⟨0⟩)
        ⟨0⟩ 1)
      ⟨0⟩ 1
  let solSpell := handCardNamed g0 ⟨0⟩ "Call Recruit LCI"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast solSpell.id)) ⟨0⟩ .pay) 40
  let trSpell := handCardNamed g1 ⟨0⟩ "Strike Gold LCI"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast trSpell.id)) ⟨0⟩ .pay) 40
  let soldiers := (g2.permanentsOf ⟨0⟩).filter (fun o => g2.name o == "Soldier")
  let treasures := (g2.permanentsOf ⟨0⟩).filter (fun o => g2.name o == "Treasure")
  soldiers.size == 3 && treasures.size == 1

/-! ### 3. Ojer Pakpatiq, Deepest Epoch: grants rebound to instants from hand, NOT sorceries -/

#guard
  let g0 :=
    withBlueMana
      (addToHand
        (addToHand
          (addPermanent lciMain ojerPakpatiqDeepestEpoch ⟨0⟩ ⟨0⟩)
          testInstantDrawLci ⟨0⟩)
        testSorceryDrawLci ⟨0⟩)
      ⟨0⟩ 2
  let instCard := handCardNamed g0 ⟨0⟩ "Quick Peek LCI"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast instCard.id)) ⟨0⟩ .pay) 40
  let instExiledWithRebound := g1.objects.any fun o => o.zone == .exile && o.printed.name == "Quick Peek LCI"
  let sorcCard := handCardNamed g1 ⟨0⟩ "Slow Study LCI"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast sorcCard.id)) ⟨0⟩ .pay) 40
  let sorcInGy := g2.objects.any fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Slow Study LCI"
  instExiledWithRebound && sorcInGy

/-! ### 4. The Enigma Jewel // Locus of Enlightenment (rulings 12712, 12727, 12728) -/

#guard
  -- Front face: mana restricted to activating abilities (can't cast Tiny Gear, CAN activate Spark Rod).
  let g0 :=
    readyBfLci
      (addToHand
        (addPermanent
          (addPermanent lciMain theEnigmaJewel ⟨0⟩ ⟨0⟩)
          testPingArtifactLci ⟨0⟩ ⟨0⟩)
        testSmallArtifact1Lci ⟨0⟩)
  let jewel := namedPermanent g0 "The Enigma Jewel"
  let gUntapped := g0.untapPermanent jewel
  let jewelU := namedPermanent gUntapped "The Enigma Jewel"
  let gMana := mustApply gUntapped ⟨0⟩ (.activate jewelU.id 0)
  let gear := handCardNamed gMana ⟨0⟩ "Tiny Gear LCI"
  let gCastTry := mustApply (mustApply gMana ⟨0⟩ (.cast gear.id)) ⟨0⟩ .pay
  let castRejected := !hasPermanentLci gCastTry ⟨0⟩ "Tiny Gear LCI" && gCastTry.stack.isEmpty &&
    (gCastTry.player ⟨0⟩).hand.any (fun id => (gCastTry.findObject? id).any (fun o => o.printed.name == "Tiny Gear LCI"))
  let rod := namedPermanent gMana "Spark Rod LCI"
  let gPing := Idle.settle
    (mustApply (mustApply (mustApply gMana ⟨0⟩ (.activate rod.id 0))
      ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  castRejected && (gPing.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 1

#guard
  -- Craft with 4 nonlands with activated abilities (including 2 identical Spark Rod LCI!) ->
  -- Locus of Enlightenment gets independent once-each-turn instances (ruling 12712) AND
  -- copies non-mana activated ability onto the stack (rulings 12727, 12728): 1 activation deals 2 damage!
  let g0 :=
    withBlueMana
      (addToGraveyard
        (addToGraveyard
          (addToGraveyard
            (addToGraveyard
              (addPermanent (lciMain.addMana ⟨0⟩ .colorless 12) theEnigmaJewel ⟨0⟩ ⟨0⟩)
              testPingArtifactLci ⟨0⟩)
            testPingArtifactLci ⟨0⟩)
          testGainLifeArtifactLci ⟨0⟩)
        testDrawArtifactLci ⟨0⟩)
      ⟨0⟩ 1
  let jewel := namedPermanent g0 "The Enigma Jewel"
  let gyIds := (g0.player ⟨0⟩).graveyard
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate jewel.id 1)) ⟨0⟩ .pay
  let gCraft := Idle.settle (mustApply gAct ⟨0⟩ (.choosePermanents gyIds)) 40
  let locus := namedPermanent gCraft "Locus of Enlightenment"
  let copiedAbs := gCraft.activatedAbilitiesOf locus
  let pingIdxs := (List.range copiedAbs.size).filter fun i =>
    (copiedAbs[i]?).any (fun ab => ab.cost.manaCost.genericCount == 1 && !ab.isManaAbility &&
      ab.effect.targets.slots.size == 1)
  match pingIdxs with
  | i1 :: i2 :: _ =>
    let gHit1 := Idle.settle
      (mustApply (mustApply (mustApply gCraft ⟨0⟩ (.activate locus.id i1))
        ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
    let i1AgainRejected := isErrLci (gHit1.apply ⟨0⟩ (.activate locus.id i1))
    let gHit2 := Idle.settle
      (mustApply (mustApply (mustApply gHit1 ⟨0⟩ (.activate locus.id i2))
        ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
    copiedAbs.size == 4 &&
      (gHit1.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 2 &&
      i1AgainRejected &&
      (gHit2.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 4
  | _ => false

/-! ### 5. Throne of the Grim Captain: distinct Changeling slot validation (ruling 12715) -/

#guard
  -- Only 3 cards (Dino + Merfolk + Changeling): CANNOT craft because 1 Changeling can't satisfy both Pirate and Vampire!
  let gShort :=
    addToGraveyard
      (addToGraveyard
        (addToGraveyard
          (addPermanent (lciMain.addMana ⟨0⟩ .colorless 4) throneOfTheGrimCaptain ⟨0⟩ ⟨0⟩)
          testDinoLci ⟨0⟩)
        testMerfolkLci ⟨0⟩)
      testChangelingLci ⟨0⟩
  let throneShort := namedPermanent gShort "Throne of the Grim Captain"
  let shortRejected := isErrLci (gShort.apply ⟨0⟩ (.activate throneShort.id 1))
  -- 4 distinct cards (Dino + Merfolk + Pirate + Changeling): SUCCEEDS and transforms into The Grim Captain!
  let gFull := addToGraveyard gShort testPirateLci ⟨0⟩
  let throneFull := namedPermanent gFull "Throne of the Grim Captain"
  let gy4 := (gFull.player ⟨0⟩).graveyard
  let gAct := mustApply (mustApply gFull ⟨0⟩ (.activate throneFull.id 1)) ⟨0⟩ .pay
  let gDone := Idle.settle (mustApply gAct ⟨0⟩ (.choosePermanents gy4)) 40
  shortRejected && hasPermanentLci gDone ⟨0⟩ "The Grim Captain"

/-! ### 6. Market Gnome: craft-exile trigger resolves above craft (rulings 12678, 12679) -/

#guard
  -- Exiling Market Gnome from battlefield as craft material for Jade Seedstones triggers Market Gnome,
  -- placing its trigger ABOVE the craft ability on the stack (ruling 12678), gaining 1 life and drawing 1 card.
  let g0 :=
    withGreenMana
      (addPermanent
        (addPermanent (lciMain.addMana ⟨0⟩ .colorless 5) jadeSeedstones ⟨0⟩ ⟨0⟩)
        marketGnome ⟨0⟩ ⟨0⟩)
      ⟨0⟩ 2
  let seeds := namedPermanent g0 "Jade Seedstones"
  let gnome := namedPermanent g0 "Market Gnome"
  let life0 := (g0.player ⟨0⟩).life
  let hand0 := (g0.player ⟨0⟩).hand.size
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate seeds.id 0)) ⟨0⟩ .pay
  let gStacked := mustApply gAct ⟨0⟩ (.choosePermanents #[gnome.id])
  let topIsGnomeTrig := gStacked.stack.size == 2 &&
    (gStacked.stack.back?.bind fun se => gStacked.findObject? se.objectId).any (fun o => o.printed.name == "Market Gnome's ability")
  let gAfterGnome := passBoth gStacked
  let gainedBeforeCraft := (gAfterGnome.player ⟨0⟩).life == life0 + 1 &&
    (gAfterGnome.player ⟨0⟩).hand.size == hand0 + 1 &&
    !hasPermanentLci gAfterGnome ⟨0⟩ "Jadeheart Attendant"
  let gDone := Idle.settle gAfterGnome 40
  topIsGnomeTrig && gainedBeforeCraft &&
    hasPermanentLci gDone ⟨0⟩ "Jadeheart Attendant" &&
    (gDone.player ⟨0⟩).life == life0 + 2

#guard
  -- Ruling 12679: Exiling Market Gnome while activating a mana ability to pay craft costs ALSO triggers Market Gnome!
  let g0 :=
    withGreenMana
      (addToGraveyard
        (addPermanent
          (addPermanent
            (addPermanent (lciMain.addMana ⟨0⟩ .colorless 3) jadeSeedstones ⟨0⟩ ⟨0⟩)
            marketGnome ⟨0⟩ ⟨0⟩)
          testManaSacAltarLci ⟨0⟩ ⟨0⟩)
        grizzlyBears ⟨0⟩)
      ⟨0⟩ 2
  let seeds := namedPermanent g0 "Jade Seedstones"
  let gnome := namedPermanent g0 "Market Gnome"
  let altar := namedPermanent g0 "Exile Altar LCI"
  let bearsGy := (g0.player ⟨0⟩).graveyard[0]!
  let life0 := (g0.player ⟨0⟩).life
  let hand0 := (g0.player ⟨0⟩).hand.size
  let gProp := mustApply g0 ⟨0⟩ (.activate seeds.id 0)
  let gMana := mustApply gProp ⟨0⟩ (.activateManaAbility altar.id 0 #[.colorless, .colorless] #[gnome.id])
  let gPaid := mustApply gMana ⟨0⟩ .pay
  let gDone := Idle.settle (mustApply gPaid ⟨0⟩ (.choosePermanents #[bearsGy])) 40
  hasPermanentLci gDone ⟨0⟩ "Jadeheart Attendant" &&
    (gDone.player ⟨0⟩).hand.size == hand0 + 1 &&
    (gDone.player ⟨0⟩).life == life0 + 3

/-! ### 7. Tarrian's Journal // The Tomb of Aclazotz (rulings 12666, 12731) -/

#guard
  -- Activate The Tomb of Aclazotz twice (via Clock Key untap) -> cast two creatures from graveyard;
  -- first creature is a Vampire ON THE STACK and ON THE BATTLEFIELD with a finality counter (ruling 12731),
  -- and second activation grants a second cast (ruling 12666)!
  let g0 :=
    withGreenMana
      (addToGraveyard
        (addToGraveyard
          (addToGraveyard
            (readyBfLci
              (addPermanent
                (addPermanent (lciMain.addMana ⟨0⟩ .colorless 4) tarriansJournal ⟨0⟩ ⟨0⟩)
                testUntapSourceLci ⟨0⟩ ⟨0⟩))
            grizzlyBears ⟨0⟩)
          testDinoLci ⟨0⟩)
        testMerfolkLci ⟨0⟩)
      ⟨0⟩ 3
  let journal := namedPermanent g0 "Tarrian's Journal"
  let gTomb := g0.transformPermanent ⟨0⟩ (some journal.id)
  let tomb := namedPermanent gTomb "The Tomb of Aclazotz"
  let key := namedPermanent gTomb "Clock Key LCI"
  let gAct1 := Idle.settle (mustApply gTomb ⟨0⟩ (.activate tomb.id 1)) 40
  let gUntap := Idle.settle
    (mustApply (mustApply gAct1 ⟨0⟩ (.activate key.id 0)) ⟨0⟩ (.target (.permanent tomb.id))) 40
  let tombU := namedPermanent gUntap "The Tomb of Aclazotz"
  let gAct2 := Idle.settle (mustApply gUntap ⟨0⟩ (.activate tombU.id 1)) 40
  let gyBears := ((gAct2.player ⟨0⟩).graveyard.find? fun id =>
    (gAct2.findObject? id).any (fun o => o.printed.name == "Grizzly Bears")).get!
  let gCast1 := mustApply (mustApply gAct2 ⟨0⟩ (.cast gyBears)) ⟨0⟩ .pay
  let stackSpellVamp := (gCast1.stack.back?.bind fun se => gCast1.findObject? se.objectId).any fun o => gCast1.hasSubtype o .vampire
  let gRes1 := Idle.settle gCast1 40
  let bfBears := namedPermanent gRes1 "Grizzly Bears"
  let bfBearsOk := gRes1.hasSubtype bfBears .vampire && bfBears.status.counterCount .finality == 1
  let gyDino := ((gRes1.player ⟨0⟩).graveyard.find? fun id =>
    (gRes1.findObject? id).any (fun o => o.printed.name == "Ridge Dino LCI")).get!
  let gRes2 := Idle.settle (mustApply (mustApply gRes1 ⟨0⟩ (.cast gyDino)) ⟨0⟩ .pay) 40
  let bfDino := namedPermanent gRes2 "Ridge Dino LCI"
  let bfDinoOk := gRes2.hasSubtype bfDino .vampire && bfDino.status.counterCount .finality == 1
  -- Both activations are now consumed -> attempting a 3rd graveyard cast MUST fail (ruling 12666)!
  let gyMerfolk := ((gRes2.player ⟨0⟩).graveyard.find? fun id =>
    (gRes2.findObject? id).any (fun o => o.printed.name == "Tide Scout LCI")).get!
  let thirdCastRejected := isErrLci (gRes2.apply ⟨0⟩ (.cast gyMerfolk))
  let gKill := withRedMana (addToHand gRes2 shock ⟨0⟩) ⟨0⟩ 1
  let sh := handCardNamed gKill ⟨0⟩ "Shock"
  let gAfterKill := Idle.settle (mustApply (proposeTargeted gKill ⟨0⟩ sh.id (.permanent bfBears.id)) ⟨0⟩ .pay) 40
  let bearsExiled := gAfterKill.objects.any fun o => o.zone == .exile && o.printed.name == "Grizzly Bears"
  stackSpellVamp && bfBearsOk && bfDinoOk && thirdCastRejected && bearsExiled

#guard
  -- Tomb of Aclazotz + another payable graveyard cast option (Escape -> `.oneShotStatic`):
  -- choosing Tomb's one-shot permission grants Vampire (stack + bf) and finality counter, and consumes the one-shot permission!
  let g0 :=
    withRedMana
      (withGreenMana
        (addToGraveyard
          (addToGraveyard
            (addToGraveyard
              (addToGraveyard
                (readyBfLci (addPermanent (lciMain.addMana ⟨0⟩ .colorless 4) tarriansJournal ⟨0⟩ ⟨0⟩))
                testEscapeCreatureLci ⟨0⟩)
              grizzlyBears ⟨0⟩)
            forest ⟨0⟩)
          plains ⟨0⟩)
        ⟨0⟩ 1)
      ⟨0⟩ 1
  let journal := namedPermanent g0 "Tarrian's Journal"
  let gTomb := g0.transformPermanent ⟨0⟩ (some journal.id)
  let tomb := namedPermanent gTomb "The Tomb of Aclazotz"
  let gAct := Idle.settle (mustApply gTomb ⟨0⟩ (.activate tomb.id 1)) 40
  let gyHound := ((gAct.player ⟨0⟩).graveyard.find? fun id =>
    (gAct.findObject? id).any (fun o => o.printed.name == "Cinder Hound LCI")).get!
  let gProp := mustApply gAct ⟨0⟩ (.cast gyHound)
  let oneShotIdx? :=
    match gProp.pending with
    | .resolutionChoice _ (.chooseOption (.graveyardCastPermission opts)) =>
      opts.findIdx? (fun | GyCastOption.oneShotStatic .. => true | _ => false)
    | _ => none
  match oneShotIdx? with
  | none => false
  | some nIdx =>
    let gCast := mustApply (mustApply gProp ⟨0⟩ (.chooseMode nIdx)) ⟨0⟩ .pay
    let stackVamp := (gCast.stack.back?.bind fun se => gCast.findObject? se.objectId).any fun o =>
      gCast.hasSubtype o .vampire
    let gRes := Idle.settle gCast 40
    let bfHound := namedPermanent gRes "Cinder Hound LCI"
    let gyBears := ((gRes.player ⟨0⟩).graveyard.find? fun id =>
      (gRes.findObject? id).any (fun (o : GameObject) => o.printed.name == "Grizzly Bears")).get!
    let secondCastRejected := isErrLci (gRes.apply ⟨0⟩ (.cast gyBears))
    let replayOk := gTomb.replayEvents (gRes.events.extract gTomb.events.size gRes.events.size) == gRes
    stackVamp && gRes.hasSubtype bfHound .vampire &&
      bfHound.status.counterCount .finality == 1 && secondCastRejected && replayOk

#guard
  -- Tomb of Aclazotz + Muldrotha, the Gravetide: BOTH casting orders (Tomb then Muldrotha,
  -- and Muldrotha then Tomb) expose the graveyard permission choice and consume only the chosen grant!
  let g0 :=
    withGreenMana
      (addToGraveyard
        (addToGraveyard
          (addToGraveyard
            (readyBfLci
              (addPermanent
                (addPermanent (lciMain.addMana ⟨0⟩ .colorless 6) tarriansJournal ⟨0⟩ ⟨0⟩)
                muldrothaTheGravetide ⟨0⟩ ⟨0⟩))
            grizzlyBears ⟨0⟩)
          testDinoLci ⟨0⟩)
        testMerfolkLci ⟨0⟩)
      ⟨0⟩ 3
  let journal := namedPermanent g0 "Tarrian's Journal"
  let gTomb := g0.transformPermanent ⟨0⟩ (some journal.id)
  let tomb := namedPermanent gTomb "The Tomb of Aclazotz"
  let gAct := Idle.settle (mustApply gTomb ⟨0⟩ (.activate tomb.id 1)) 40
  let gyBears := ((gAct.player ⟨0⟩).graveyard.find? fun id =>
    (gAct.findObject? id).any (fun o => o.printed.name == "Grizzly Bears")).get!
  let gProp := mustApply gAct ⟨0⟩ (.cast gyBears)
  let idxs? :=
    match gProp.pending with
    | .resolutionChoice _ (.chooseOption (.graveyardCastPermission opts)) =>
      match opts.findIdx? (fun | GyCastOption.normalStatic => true | _ => false),
            opts.findIdx? (fun | GyCastOption.oneShotStatic .. => true | _ => false) with
      | some mIdx, some tIdx => some (mIdx, tIdx)
      | _, _ => none
    | _ => none
  match idxs? with
  | none => false
  | some (mIdx, tIdx) =>
    -- Order A: Tomb first, then Muldrotha
    let gA1Cast := mustApply (mustApply gProp ⟨0⟩ (.chooseMode tIdx)) ⟨0⟩ .pay
    let a1StackVamp := (gA1Cast.stack.back?.bind fun se => gA1Cast.findObject? se.objectId).any fun o =>
      gA1Cast.hasSubtype o .vampire
    let gA1 := Idle.settle gA1Cast 40
    let a1Bf := namedPermanent gA1 "Grizzly Bears"
    let gyDinoA := ((gA1.player ⟨0⟩).graveyard.find? fun id =>
      (gA1.findObject? id).any (fun o => o.printed.name == "Ridge Dino LCI")).get!
    let gA2Cast := mustApply (mustApply gA1 ⟨0⟩ (.cast gyDinoA)) ⟨0⟩ .pay
    let a2StackNotVamp := (gA2Cast.stack.back?.bind fun se => gA2Cast.findObject? se.objectId).all fun o =>
      !gA2Cast.hasSubtype o .vampire
    let gA2 := Idle.settle gA2Cast 40
    let a2Bf := namedPermanent gA2 "Ridge Dino LCI"
    let gyMerfA := ((gA2.player ⟨0⟩).graveyard.find? fun id =>
      (gA2.findObject? id).any (fun o => o.printed.name == "Tide Scout LCI")).get!
    let a3Rej := isErrLci (gA2.apply ⟨0⟩ (.cast gyMerfA))
    let aReplay := gTomb.replayEvents (gA2.events.extract gTomb.events.size gA2.events.size) == gA2
    let orderAOk := a1StackVamp && gA1.hasSubtype a1Bf .vampire && a1Bf.status.counterCount .finality == 1 &&
      a2StackNotVamp && !gA2.hasSubtype a2Bf .vampire && a2Bf.status.counterCount .finality == 0 &&
      a3Rej && aReplay
    -- Order B: Muldrotha first, then Tomb
    let gB1Cast := mustApply (mustApply gProp ⟨0⟩ (.chooseMode mIdx)) ⟨0⟩ .pay
    let b1StackNotVamp := (gB1Cast.stack.back?.bind fun se => gB1Cast.findObject? se.objectId).all fun o =>
      !gB1Cast.hasSubtype o .vampire
    let gB1 := Idle.settle gB1Cast 40
    let b1Bf := namedPermanent gB1 "Grizzly Bears"
    let gyDinoB := ((gB1.player ⟨0⟩).graveyard.find? fun id =>
      (gB1.findObject? id).any (fun o => o.printed.name == "Ridge Dino LCI")).get!
    let gB2Cast := mustApply (mustApply gB1 ⟨0⟩ (.cast gyDinoB)) ⟨0⟩ .pay
    let b2StackVamp := (gB2Cast.stack.back?.bind fun se => gB2Cast.findObject? se.objectId).any fun o =>
      gB2Cast.hasSubtype o .vampire
    let gB2 := Idle.settle gB2Cast 40
    let b2Bf := namedPermanent gB2 "Ridge Dino LCI"
    let gyMerfB := ((gB2.player ⟨0⟩).graveyard.find? fun id =>
      (gB2.findObject? id).any (fun o => o.printed.name == "Tide Scout LCI")).get!
    let b3Rej := isErrLci (gB2.apply ⟨0⟩ (.cast gyMerfB))
    let bReplay := gTomb.replayEvents (gB2.events.extract gTomb.events.size gB2.events.size) == gB2
    let orderBOk := b1StackNotVamp && !gB1.hasSubtype b1Bf .vampire && b1Bf.status.counterCount .finality == 0 &&
      b2StackVamp && gB2.hasSubtype b2Bf .vampire && b2Bf.status.counterCount .finality == 1 &&
      b3Rej && bReplay
    orderAOk && orderBOk

#guard
  -- Tomb of Aclazotz + Muldrotha with Alternative Cost (Mulldrifter Evoke) & Face-Down Cast (Morph):
  -- both permission choices preserve the chosen grant across Evoke and Morph and leave the other unused!
  let gEv0 :=
    withBlueMana
      (withGreenMana
        (addToGraveyard
          (addToGraveyard
            (readyBfLci
              (addPermanent
                (addPermanent (lciMain.addMana ⟨0⟩ .colorless 5) tarriansJournal ⟨0⟩ ⟨0⟩)
                muldrothaTheGravetide ⟨0⟩ ⟨0⟩))
            mulldrifter ⟨0⟩)
          grizzlyBears ⟨0⟩)
        ⟨0⟩ 1)
      ⟨0⟩ 1
  let jEv := namedPermanent gEv0 "Tarrian's Journal"
  let gEvTomb := gEv0.transformPermanent ⟨0⟩ (some jEv.id)
  let tEv := namedPermanent gEvTomb "The Tomb of Aclazotz"
  let gEvAct := Idle.settle (mustApply gEvTomb ⟨0⟩ (.activate tEv.id 1)) 40
  let gyMull := ((gEvAct.player ⟨0⟩).graveyard.find? fun id =>
    (gEvAct.findObject? id).any (fun o => o.printed.name == "Mulldrifter")).get!
  let gEvProp := mustApply gEvAct ⟨0⟩ (.cast gyMull)
  let evIdxs? :=
    match gEvProp.pending with
    | .resolutionChoice _ (.chooseOption (.graveyardCastPermission opts)) =>
      match opts.findIdx? (fun | GyCastOption.normalStatic => true | _ => false),
            opts.findIdx? (fun | GyCastOption.oneShotStatic .. => true | _ => false) with
      | some mIdx, some tIdx => some (mIdx, tIdx)
      | _, _ => none
    | _ => none
  let evokeOk :=
    match evIdxs? with
    | none => false
    | some (mIdx, tIdx) =>
      -- Evoke via Tomb -> Vampire on stack, exiled by finality on evoke sacrifice, Muldrotha still open for Grizzly Bears
      let gT := mustApply (mustApply (mustApply gEvProp ⟨0⟩ (.chooseMode tIdx)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
      let tStackVamp := (gT.stack.back?.bind fun se => gT.findObject? se.objectId).any fun o => gT.hasSubtype o .vampire
      let gTRes := Idle.settle gT 60
      let mullExiled := gTRes.objects.any fun o => o.zone == .exile && o.printed.name == "Mulldrifter"
      let gyB1 := ((gTRes.player ⟨0⟩).graveyard.find? fun id =>
        (gTRes.findObject? id).any (fun o => o.printed.name == "Grizzly Bears")).get!
      let gT2 := Idle.settle (mustApply (mustApply gTRes ⟨0⟩ (.cast gyB1)) ⟨0⟩ .pay) 40
      let bfB1 := namedPermanent gT2 "Grizzly Bears"
      let tombEvokeOk := tStackVamp && mullExiled && !gT2.hasSubtype bfB1 .vampire && bfB1.status.counterCount .finality == 0 &&
        (gEvTomb.replayEvents (gT2.events.extract gEvTomb.events.size gT2.events.size) == gT2)
      -- Evoke via Muldrotha -> NOT Vampire on stack, returns to graveyard on evoke sacrifice, Tomb still open for Grizzly Bears
      let gM := mustApply (mustApply (mustApply gEvProp ⟨0⟩ (.chooseMode mIdx)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
      let mStackNotVamp := (gM.stack.back?.bind fun se => gM.findObject? se.objectId).all fun o => !gM.hasSubtype o .vampire
      let gMRes := Idle.settle gM 60
      let mullInGy := (gMRes.player ⟨0⟩).graveyard.any fun id =>
        (gMRes.findObject? id).any (fun o => o.printed.name == "Mulldrifter")
      let gyB2 := ((gMRes.player ⟨0⟩).graveyard.find? fun id =>
        (gMRes.findObject? id).any (fun o => o.printed.name == "Grizzly Bears")).get!
      let gM2 := Idle.settle (mustApply (mustApply gMRes ⟨0⟩ (.cast gyB2)) ⟨0⟩ .pay) 40
      let bfB2 := namedPermanent gM2 "Grizzly Bears"
      let muldEvokeOk := mStackNotVamp && mullInGy && gM2.hasSubtype bfB2 .vampire && bfB2.status.counterCount .finality == 1 &&
        (gEvTomb.replayEvents (gM2.events.extract gEvTomb.events.size gM2.events.size) == gM2)
      tombEvokeOk && muldEvokeOk
  -- Face-down Morph with Muldrotha + Tomb (both permission choices)
  let gMp0 :=
    withGreenMana
      (addToGraveyard
        (addToGraveyard
          (readyBfLci
            (addPermanent
              (addPermanent (lciMain.addMana ⟨0⟩ .colorless 5) tarriansJournal ⟨0⟩ ⟨0⟩)
              muldrothaTheGravetide ⟨0⟩ ⟨0⟩))
          testMorphCreatureLci ⟨0⟩)
        grizzlyBears ⟨0⟩)
      ⟨0⟩ 1
  let jMp := namedPermanent gMp0 "Tarrian's Journal"
  let gMpTomb := gMp0.transformPermanent ⟨0⟩ (some jMp.id)
  let tMp := namedPermanent gMpTomb "The Tomb of Aclazotz"
  let gMpAct := Idle.settle (mustApply gMpTomb ⟨0⟩ (.activate tMp.id 1)) 40
  let gyMorph := ((gMpAct.player ⟨0⟩).graveyard.find? fun id =>
    (gMpAct.findObject? id).any (fun o => o.printed.name == "Veiled Stalker LCI")).get!
  let gMpProp := mustApply gMpAct ⟨0⟩ (.cast gyMorph)
  let mpIdxs? :=
    match gMpProp.pending with
    | .resolutionChoice _ (.chooseOption (.graveyardCastPermission opts)) =>
      match opts.findIdx? (fun | GyCastOption.normalStatic => true | _ => false),
            opts.findIdx? (fun | GyCastOption.oneShotStatic .. => true | _ => false) with
      | some mIdx, some tIdx => some (mIdx, tIdx)
      | _, _ => none
    | _ => none
  let morphOk :=
    match mpIdxs? with
    | none => false
    | some (mIdx, tIdx) =>
      -- Morph via Tomb -> face-down Vampire + finality, Muldrotha still open for Grizzly Bears
      let gT := mustApply (mustApply (mustApply gMpProp ⟨0⟩ (.chooseMode tIdx)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
      let tFdVamp := (gT.stack.back?.bind fun se => gT.findObject? se.objectId).any fun o => o.status.faceDown && gT.hasSubtype o .vampire
      let gTRes := Idle.settle gT 40
      let fdT? := (gTRes.permanentsOf ⟨0⟩).find? (·.status.faceDown)
      let gyB1 := ((gTRes.player ⟨0⟩).graveyard.find? fun id =>
        (gTRes.findObject? id).any (fun o => o.printed.name == "Grizzly Bears")).get!
      let gT2 := Idle.settle (mustApply (mustApply gTRes ⟨0⟩ (.cast gyB1)) ⟨0⟩ .pay) 40
      let bfB1 := namedPermanent gT2 "Grizzly Bears"
      let tombMorphOk := tFdVamp && fdT?.any (fun fd => gTRes.hasSubtype fd .vampire && fd.status.counterCount .finality == 1) &&
        !gT2.hasSubtype bfB1 .vampire && bfB1.status.counterCount .finality == 0 &&
        (gMpTomb.replayEvents (gT2.events.extract gMpTomb.events.size gT2.events.size) == gT2)
      -- Morph via Muldrotha -> face-down NOT Vampire + 0 finality, Tomb still open for Grizzly Bears
      let gM := mustApply (mustApply (mustApply gMpProp ⟨0⟩ (.chooseMode mIdx)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
      let mFdNotVamp := (gM.stack.back?.bind fun se => gM.findObject? se.objectId).any fun o => o.status.faceDown && !gM.hasSubtype o .vampire
      let gMRes := Idle.settle gM 40
      let fdM? := (gMRes.permanentsOf ⟨0⟩).find? (·.status.faceDown)
      let gyB2 := ((gMRes.player ⟨0⟩).graveyard.find? fun id =>
        (gMRes.findObject? id).any (fun o => o.printed.name == "Grizzly Bears")).get!
      let gM2 := Idle.settle (mustApply (mustApply gMRes ⟨0⟩ (.cast gyB2)) ⟨0⟩ .pay) 40
      let bfB2 := namedPermanent gM2 "Grizzly Bears"
      let muldMorphOk := mFdNotVamp && fdM?.any (fun fd => !gMRes.hasSubtype fd .vampire && fd.status.counterCount .finality == 0) &&
        gM2.hasSubtype bfB2 .vampire && bfB2.status.counterCount .finality == 1 &&
        (gMpTomb.replayEvents (gM2.events.extract gMpTomb.events.size gM2.events.size) == gM2)
      tombMorphOk && muldMorphOk
  evokeOk && morphOk

#guard
  -- Tomb of Aclazotz + face-down Morph cast from graveyard (`applyMorphToProposed`):
  -- casting face down for 3 still grants Vampire (stack + bf) and finality counter, and consumes the one-shot permission!
  let g0 :=
    withGreenMana
      (addToGraveyard
        (addToGraveyard
          (readyBfLci (addPermanent (lciMain.addMana ⟨0⟩ .colorless 5) tarriansJournal ⟨0⟩ ⟨0⟩))
          testMorphCreatureLci ⟨0⟩)
        grizzlyBears ⟨0⟩)
      ⟨0⟩ 1
  let journal := namedPermanent g0 "Tarrian's Journal"
  let gTomb := g0.transformPermanent ⟨0⟩ (some journal.id)
  let tomb := namedPermanent gTomb "The Tomb of Aclazotz"
  let gAct := Idle.settle (mustApply gTomb ⟨0⟩ (.activate tomb.id 1)) 40
  let gyStalker := ((gAct.player ⟨0⟩).graveyard.find? fun id =>
    (gAct.findObject? id).any (fun o => o.printed.name == "Veiled Stalker LCI")).get!
  let gProp := mustApply gAct ⟨0⟩ (.cast gyStalker)
  let gMorph := mustApply (mustApply gProp ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let stackFdVamp := (gMorph.stack.back?.bind fun se => gMorph.findObject? se.objectId).any fun o =>
    o.status.faceDown && gMorph.hasSubtype o .vampire
  let gRes := Idle.settle gMorph 40
  let fdPerm? := (gRes.permanentsOf ⟨0⟩).find? (·.status.faceDown)
  let gyBears := ((gRes.player ⟨0⟩).graveyard.find? fun id =>
    (gRes.findObject? id).any (fun o => o.printed.name == "Grizzly Bears")).get!
  let secondCastRejected := isErrLci (gRes.apply ⟨0⟩ (.cast gyBears))
  let replayOk := gTomb.replayEvents (gRes.events.extract gTomb.events.size gRes.events.size) == gRes
  match fdPerm? with
  | none => false
  | some fd =>
    stackFdVamp && gRes.hasSubtype fd .vampire &&
      fd.status.counterCount .finality == 1 && secondCastRejected && replayOk

/-! ### 8. Intrepid Paleontologist: cast exiled Dinosaur enters with finality counter -/

#guard
  let g0 :=
    withGreenMana
      (addToGraveyard
        (readyBfLci (addPermanent (lciMain.addMana ⟨0⟩ .colorless 4) intrepidPaleontologist ⟨0⟩ ⟨0⟩))
        testDinoLci ⟨0⟩)
      ⟨0⟩ 1
  let paleo := namedPermanent g0 "Intrepid Paleontologist"
  let dinoGy := (g0.player ⟨0⟩).graveyard[0]!
  let gExiled := Idle.settle
    (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate paleo.id 1))
      ⟨0⟩ (.target (.card dinoGy))) ⟨0⟩ .pay) 40
  let exiledDino := (gExiled.objects.find? fun o => o.zone == .exile && o.printed.name == "Ridge Dino LCI").get!
  let gCast := Idle.settle (mustApply (mustApply gExiled ⟨0⟩ (.cast exiledDino.id)) ⟨0⟩ .pay) 40
  let bfDino := namedPermanent gCast "Ridge Dino LCI"
  bfDino.status.counterCount .finality == 1

/-! ### 9. Twists and Turns (ruling 12655), Nicanzil (ruling 12615), Merfolk Cave-Diver, Jadelight Spelunker -/

#guard
  -- Two Twists and Turns: scry 1 TWICE before exploring (ruling 12655)!
  let g0 :=
    withGreenMana
      (addToLibraryTop
        (addToLibraryTop
          (addToHand
            (addPermanent
              (addPermanent
                (addPermanent (clearLibLci lciMain ⟨0⟩) twistsAndTurns ⟨0⟩ ⟨0⟩)
                twistsAndTurns ⟨0⟩ ⟨0⟩)
              grizzlyBears ⟨0⟩ ⟨0⟩)
            testExploreSpellLci ⟨0⟩)
          forest ⟨0⟩)
        shock ⟨0⟩)
      ⟨0⟩ 1
  let bears := namedPermanent g0 "Grizzly Bears"
  let expSpell := handCardNamed g0 ⟨0⟩ "Scout Path LCI"
  let gS1 := passBoth (mustApply (proposeTargeted g0 ⟨0⟩ expSpell.id (.permanent bears.id)) ⟨0⟩ .pay)
  let isScry1 := match gS1.pending with | .scry ⟨0⟩ 1 _ => true | _ => false
  let top1 := (gS1.player ⟨0⟩).library.back!
  let gS2 := mustApply gS1 ⟨0⟩ (.scry #[] #[top1])
  let isScry2 := match gS2.pending with | .scry ⟨0⟩ 1 _ => true | _ => false
  let top2 := (gS2.player ⟨0⟩).library.back!
  let gDone := Idle.settle (mustApply gS2 ⟨0⟩ (.scry #[top2] #[])) 40
  isScry1 && isScry2 && (gDone.player ⟨0⟩).hand.any fun id =>
    (gDone.findObject? id).any (fun o => o.printed.name == "Forest")

#guard
  -- Nicanzil, Current Conductor (ruling 12615) + Merfolk Cave-Diver + Jadelight Spelunker (X=2):
  -- Explore land (Forest) -> Nicanzil puts a land from hand tapped; explore nonland (Shock) -> +1/+1 counter on Nicanzil;
  -- Merfolk Cave-Diver triggers TWICE (+2/+0 and unblockable)!
  let g0 :=
    withGreenMana
      (addToLibraryTop
        (addToLibraryTop
          (addToHand
            (addToHand
              (addPermanent
                (addPermanent (clearLibLci (lciMain.addMana ⟨0⟩ .colorless 2) ⟨0⟩) nicanzilCurrentConductor ⟨0⟩ ⟨0⟩)
                merfolkCaveDiver ⟨0⟩ ⟨0⟩)
              jadelightSpelunker ⟨0⟩)
            plains ⟨0⟩)
          shock ⟨0⟩)
        forest ⟨0⟩)
      ⟨0⟩ 1
  let spelunker := handCardNamed g0 ⟨0⟩ "Jadelight Spelunker"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast spelunker.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  -- Step until Nicanzil's land-explore choice ("may put a land card from your hand onto the battlefield tapped")
  let rec driveExplore (cur : Game) : Nat → Game
    | 0 => cur
    | n + 1 =>
      if cur.stack.isEmpty && cur.pending == .none then cur
      else match cur.pending with
        | .resolutionChoice p (.chooseObjects spec) =>
          match spec.candidates.find? (fun id => (cur.findObject? id).any (fun o => o.printed.name == "Plains")) with
          | some pid => driveExplore (mustApply cur p (.choosePermanents #[pid])) n
          | none => driveExplore (applyIdle cur) n
        | _ => driveExplore (applyIdle cur) n
  let gDone := driveExplore gCast 80
  let nic := namedPermanent gDone "Nicanzil, Current Conductor"
  let diver := namedPermanent gDone "Merfolk Cave-Diver"
  let sp := namedPermanent gDone "Jadelight Spelunker"
  let plBf := namedPermanent gDone "Plains"
  sp.status.counterCount .plusOnePlusOne == 1 &&
    nic.status.counterCount .plusOnePlusOne == 1 &&
    plBf.status.tapped &&
    gDone.power diver == 4

/-! ### 10. Tishana's Tidebinder: counters ability & strips source abilities while on battlefield (rulings 12606, 12636) -/

#guard
  let g0 :=
    withBlueMana
      (addToHand
        (readyBfLci
          (addPermanent (lciMain.addMana ⟨0⟩ .colorless 3) testPingArtifactLci ⟨1⟩ ⟨1⟩))
        tishanasTidebinder ⟨0⟩)
      ⟨0⟩ 1
  let g0 := g0.addMana ⟨1⟩ .colorless 1
  let rod := namedPermanent g0 "Spark Rod LCI"
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let gAct := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.activate rod.id 0))
    ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let gP0Resp := mustApply gAct ⟨1⟩ .pass
  let tb := handCardNamed gP0Resp ⟨0⟩ "Tishana's Tidebinder"
  let gFlash := mustApply (mustApply gP0Resp ⟨0⟩ (.cast tb.id)) ⟨0⟩ .pay
  let gEtb := passBoth gFlash
  let rodAbId := gEtb.stack[0]!.objectId
  let gDone := Idle.settle (mustApply gEtb ⟨0⟩ (.target (.card rodAbId))) 40
  let rodAfter := namedPermanent gDone "Spark Rod LCI"
  let tidebinder := namedPermanent gDone "Tishana's Tidebinder"
  let stripped := (gDone.player ⟨0⟩).life == (g0.player ⟨0⟩).life &&
    (gDone.activatedAbilitiesOf rodAfter).isEmpty
  let gKillTb := withRedMana (addToHand gDone shock ⟨0⟩) ⟨0⟩ 1
  let sh := handCardNamed gKillTb ⟨0⟩ "Shock"
  let gAfterKill := Idle.settle (mustApply (proposeTargeted gKillTb ⟨0⟩ sh.id (.permanent tidebinder.id)) ⟨0⟩ .pay) 40
  let rodRestored := namedPermanent gAfterKill "Spark Rod LCI"
  stripped && !(gAfterKill.activatedAbilitiesOf rodRestored).isEmpty

#guard
  -- Tishana's Tidebinder countering a COPY of an activated ability (Locus of Enlightenment)
  -- AND countering a COPY OF A COPY (Echo Pulse copying Locus's copy): both trace back transitively
  -- through `stackObjectCopied` events (CR 707.10b) and strip the original artifact's abilities!
  let g0 :=
    withBlueMana
      (withBlueMana
        (addToHand
          (addToHand
            (readyBfLci
              (addPermanent
                (addPermanent (lciMain.addMana ⟨0⟩ .colorless 3) testPingArtifactLci ⟨1⟩ ⟨1⟩)
                theEnigmaJewel ⟨1⟩ ⟨1⟩))
            tishanasTidebinder ⟨0⟩)
          testCopyAbilityLci ⟨1⟩)
        ⟨0⟩ 1)
      ⟨1⟩ 1
  let g0 := g0.addMana ⟨1⟩ .colorless 1
  let jewel := namedPermanent g0 "The Enigma Jewel"
  let gLocus := g0.transformPermanent ⟨1⟩ (some jewel.id)
  let rod := namedPermanent gLocus "Spark Rod LCI"
  let life0 := (gLocus.player ⟨0⟩).life
  let gP1 := mustApply gLocus ⟨0⟩ .pass
  -- P1 activates Spark Rod -> Locus of Enlightenment triggers and copies it onto the stack!
  let gAct := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.activate rod.id 0))
    ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let origAbId := gAct.stack[0]!.objectId
  -- Resolve Locus's copy trigger (keep default target P0 for copy1)
  let gCopy1Prompt := passBoth gAct
  let gCopy1 :=
    match gCopy1Prompt.pending with
    | .none => gCopy1Prompt
    | .resolutionChoice p _ => mustApply gCopy1Prompt p .decline
    | _ => applyIdle gCopy1Prompt
  let copy1Id := gCopy1.stack.back!.objectId
  -- Case 1: Tidebinder counters `copy1` directly -> Spark Rod loses abilities (and only original deals 1 dmg)
  let gC1P0 := if gCopy1.priority == ⟨0⟩ then gCopy1 else mustApply gCopy1 ⟨1⟩ .pass
  let tb1 := handCardNamed gC1P0 ⟨0⟩ "Tishana's Tidebinder"
  let gC1Etb := passBoth (mustApply (mustApply gC1P0 ⟨0⟩ (.cast tb1.id)) ⟨0⟩ .pay)
  let gC1Done := Idle.settle (mustApply gC1Etb ⟨0⟩ (.target (.card copy1Id))) 40
  let rodC1 := namedPermanent gC1Done "Spark Rod LCI"
  let tbC1 := namedPermanent gC1Done "Tishana's Tidebinder"
  let c1Stripped := copy1Id != origAbId &&
    (gC1Done.player ⟨0⟩).life == life0 - 1 &&
    (gC1Done.activatedAbilitiesOf rodC1).isEmpty
  let gC1Kill := withRedMana (addToHand gC1Done shock ⟨0⟩) ⟨0⟩ 1
  let sh1 := handCardNamed gC1Kill ⟨0⟩ "Shock"
  let gC1Rest := Idle.settle (mustApply (proposeTargeted gC1Kill ⟨0⟩ sh1.id (.permanent tbC1.id)) ⟨0⟩ .pay) 40
  let c1Restored := !(gC1Rest.activatedAbilitiesOf (namedPermanent gC1Rest "Spark Rod LCI")).isEmpty
  let c1Replay := gLocus.replayEvents (gC1Done.events.extract gLocus.events.size gC1Done.events.size) == gC1Done
  -- Case 2: P1 copies `copy1` with Echo Pulse -> `copy2` (copy of a copy); Tidebinder counters `copy2`!
  let gC2P1 := if gCopy1.priority == ⟨1⟩ then gCopy1 else mustApply gCopy1 ⟨0⟩ .pass
  let echo := handCardNamed gC2P1 ⟨1⟩ "Echo Pulse LCI"
  let gEchoCast := mustApply (mustApply (mustApply gC2P1 ⟨1⟩ (.cast echo.id))
    ⟨1⟩ (.target (.card copy1Id))) ⟨1⟩ .pay
  let gCopy2Prompt := passBoth gEchoCast
  let gCopy2 :=
    match gCopy2Prompt.pending with
    | .none => gCopy2Prompt
    | .resolutionChoice p _ => mustApply gCopy2Prompt p .decline
    | _ => applyIdle gCopy2Prompt
  let copy2Id := gCopy2.stack.back!.objectId
  let gC2P0 := if gCopy2.priority == ⟨0⟩ then gCopy2 else mustApply gCopy2 ⟨1⟩ .pass
  let tb2 := handCardNamed gC2P0 ⟨0⟩ "Tishana's Tidebinder"
  let gC2Etb := passBoth (mustApply (mustApply gC2P0 ⟨0⟩ (.cast tb2.id)) ⟨0⟩ .pay)
  let gC2Done := Idle.settle (mustApply gC2Etb ⟨0⟩ (.target (.card copy2Id))) 40
  let rodC2 := namedPermanent gC2Done "Spark Rod LCI"
  let c2Stripped := copy2Id != copy1Id && copy2Id != origAbId &&
    (gC2Done.player ⟨0⟩).life == life0 - 2 &&
    (gC2Done.activatedAbilitiesOf rodC2).isEmpty &&
    (gLocus.replayEvents (gC2Done.events.extract gLocus.events.size gC2Done.events.size) == gC2Done)
  c1Stripped && c1Restored && c1Replay && c2Stripped

/-! ### 11. The Millennium Calendar (CR 502.3 batched untap + 1,000-counter state trigger, ruling 12605) -/

#guard
  -- 3 tapped permanents untap together during untap step -> 3 time counters added in 1 trigger!
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent lciMain theMillenniumCalendar ⟨0⟩ ⟨0⟩)
          plains ⟨0⟩ ⟨0⟩)
        island ⟨0⟩ ⟨0⟩)
      swamp ⟨0⟩ ⟨0⟩
  let gTapped := g0.objects.foldl (fun acc o =>
    if o.isOnBattlefield && acc.controlledBy o ⟨0⟩ && acc.name o != "The Millennium Calendar" then
      acc.record (GameEvent.tapped acc.turnNumber (acc.snapshot o) true (cause := .gameRule .continuousEffect))
    else acc) g0
  let gNext := skipTo (skipTo (skipTo (skipTo gTapped .end 40) .precombatMain 80) .end 40) .precombatMain 80
  let cal := namedPermanent gNext "The Millennium Calendar"
  let untapCountersOk := cal.status.counterCount .time == 3
  let gDoubled := Idle.settle (mustApply (mustApply (gNext.addMana ⟨0⟩ .colorless 2) ⟨0⟩ (.activate cal.id 0)) ⟨0⟩ .pay) 40
  let cal2 := namedPermanent gDoubled "The Millennium Calendar"
  let doubledOk := cal2.status.counterCount .time == 6
  let g500 := (g0.addMana ⟨0⟩ .colorless 2).putCountersCore (namedPermanent g0 "The Millennium Calendar").id .time 500
  let cal500 := namedPermanent g500 "The Millennium Calendar"
  let gWin := Idle.settle (mustApply (mustApply g500 ⟨0⟩ (.activate cal500.id 0)) ⟨0⟩ .pay) 40
  untapCountersOk && doubledOk && (gWin.player ⟨1⟩).life ≤ 0 && gWin.over

/-! ### 12. Unstable Glyphbridge: keep 1 power ≤ 2 per player, destroy rest (including 5/5) -/

#guard
  let g0 :=
    withWhiteMana
      (addToHand
        (addPermanent
          (addPermanent
            (addPermanent (lciMain.addMana ⟨0⟩ .colorless 3) grizzlyBears ⟨0⟩ ⟨0⟩)
            testVanilla55Lci ⟨1⟩ ⟨1⟩)
          testMerfolkLci ⟨1⟩ ⟨1⟩)
        unstableGlyphbridge ⟨0⟩)
      ⟨0⟩ 2
  let bridge := handCardNamed g0 ⟨0⟩ "Unstable Glyphbridge"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bridge.id)) ⟨0⟩ .pay) 40
  hasPermanentLci gDone ⟨0⟩ "Grizzly Bears" &&
    hasPermanentLci gDone ⟨1⟩ "Tide Scout LCI" &&
    !hasPermanentLci gDone ⟨1⟩ "Giant Beast LCI"

#guard
  -- Unstable Glyphbridge CR 800.4a controller departure mid-choice:
  -- In a 3-player game, P0 casts Unstable Glyphbridge while P1 has two power <= 2 creatures and
  -- P2 has one power <= 2 creature + one 5/5. When P0 is prompted for P1 and concedes instead,
  -- the effect still completes: P1's creatures are destroyed, P2 keeps their sole power <= 2 creature
  -- and loses their 5/5, and departed P0 is never re-prompted.
  let g3 := skipTo miniThreePlayer .precombatMain 60
  let g0 :=
    withWhiteMana
      (addToHand
        (addPermanent
          (addPermanent
            (addPermanent
              (addPermanent (g3.addMana ⟨0⟩ .colorless 3) grizzlyBears ⟨1⟩ ⟨1⟩)
              testMerfolkLci ⟨1⟩ ⟨1⟩)
            testPirateLci ⟨2⟩ ⟨2⟩)
          testVanilla55Lci ⟨2⟩ ⟨2⟩)
        unstableGlyphbridge ⟨0⟩)
      ⟨0⟩ 2
  let bridge := handCardNamed g0 ⟨0⟩ "Unstable Glyphbridge"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast bridge.id)) ⟨0⟩ .pay
  let gPrompt := skipUntilResChoiceLci gCast 30
  let promptOk := match gPrompt.pending with
    | .resolutionChoice q (.chooseObjects _) => q == ⟨0⟩
    | _ => false
  let gAfter := Idle.settle (mustApply gPrompt ⟨0⟩ .concede) 40
  let replayOk := gPrompt.replayEvents (gAfter.events.extract gPrompt.events.size gAfter.events.size) == gAfter
  promptOk && gAfter.pending == .none &&
    (gAfter.permanentsOf ⟨1⟩).isEmpty &&
    hasPermanentLci gAfter ⟨2⟩ "Cove Raider LCI" &&
    !hasPermanentLci gAfter ⟨2⟩ "Giant Beast LCI" &&
    replayOk

#guard
  -- Sandswirl Wanderglyph planeswalker controller at attacker-declaration time (3-player):
  -- Case A: P1 attacks P2's Jace; P0 (Wanderglyph controller) gains control of Jace AFTER
  -- declaration -> P1 did NOT attack a planeswalker P0 controlled, so P1 CAN still cast spells!
  -- Case B: P1 attacks P0's Jace; P2 gains control of Jace AFTER declaration -> P1 DID attack
  -- a planeswalker P0 controlled, so P1 CANNOT cast spells!
  let g3 := skipTo miniThreePlayer .precombatMain 60
  -- Advance to P1's precombat main
  let gTurn1 := skipTo (skipTo g3 .end 40) .precombatMain 80
  let setupCase (pwCtrl : PlayerId) : Game :=
    let base :=
      addToHand
        (readyBfLci
          (addPermanent
            (addPermanent
              (addPermanent gTurn1 unstableGlyphbridge ⟨0⟩ ⟨0⟩)
              grizzlyBears ⟨1⟩ ⟨1⟩)
            jaceBeleren pwCtrl pwCtrl))
        shock ⟨1⟩
    let br := namedPermanent base "Unstable Glyphbridge"
    let jace := namedPermanent base "Jace Beleren"
    (base.putCountersCore jace.id .loyalty 5).transformPermanent ⟨0⟩ (some br.id)
  -- Case A: P2 owns & controls Jace at declaration, then P0 gains control in postcombat main
  let gA0 := setupCase ⟨2⟩
  let gADecl := skipToPending gA0 .declareAttackers 40
  let bearsA := namedPermanent gADecl "Grizzly Bears"
  let jaceA := namedPermanent gADecl "Jace Beleren"
  let gAAtk := mustApply gADecl ⟨1⟩ (.declareAttackers #[bearsA.id] (planeswalkers := #[some jaceA.id]))
  let gAPost := skipTo gAAtk .postcombatMain 80
  let gAGain := gAPost.createEffect (.layered (.objects #[jaceA.id]) (.control ⟨0⟩) .untilEndOfTurn)
  let gAGainMana := withRedMana gAGain ⟨1⟩ 1
  let shA := handCardNamed gAGainMana ⟨1⟩ "Shock"
  let caseAOk := gAGain.controlledBy (namedPermanent gAGain "Jace Beleren") ⟨0⟩ &&
    !gAGain.opponentsCantCastOnActiveTurn ⟨1⟩ &&
    (gAGainMana.apply ⟨1⟩ (.cast shA.id)).isOk &&
    (gA0.replayEvents (gAGain.events.extract gA0.events.size gAGain.events.size) == gAGain)
  -- Case B: P0 owns & controls Jace at declaration, then P2 gains control in postcombat main
  let gB0 := setupCase ⟨0⟩
  let gBDecl := skipToPending gB0 .declareAttackers 40
  let bearsB := namedPermanent gBDecl "Grizzly Bears"
  let jaceB := namedPermanent gBDecl "Jace Beleren"
  let gBAtk := mustApply gBDecl ⟨1⟩ (.declareAttackers #[bearsB.id] (planeswalkers := #[some jaceB.id]))
  let gBPost := skipTo gBAtk .postcombatMain 80
  let gBLoss := gBPost.createEffect (.layered (.objects #[jaceB.id]) (.control ⟨2⟩) .untilEndOfTurn)
  let gBLossMana := withRedMana gBLoss ⟨1⟩ 1
  let shB := handCardNamed gBLossMana ⟨1⟩ "Shock"
  let caseBOk := gBLoss.controlledBy (namedPermanent gBLoss "Jace Beleren") ⟨2⟩ &&
    gBLoss.opponentsCantCastOnActiveTurn ⟨1⟩ &&
    isErrLci (gBLossMana.apply ⟨1⟩ (.cast shB.id)) &&
    (gB0.replayEvents (gBLoss.events.extract gB0.events.size gBLoss.events.size) == gBLoss)
  caseAOk && caseBOk

/-! ### 13. Fabrication Foundry: exact total mana value X exile validation -/

#guard
  let g0 :=
    withWhiteMana
      (addToGraveyard
        (readyBfLci
          (addPermanent
            (addPermanent
              (addPermanent (lciMain.addMana ⟨0⟩ .colorless 2) fabricationFoundry ⟨0⟩ ⟨0⟩)
              testSmallArtifact1Lci ⟨0⟩ ⟨0⟩)
            testSmallArtifact2Lci ⟨0⟩ ⟨0⟩))
        testBigArtifact3Lci ⟨0⟩)
      ⟨0⟩ 1
  let foundry := namedPermanent g0 "Fabrication Foundry"
  let tiny := namedPermanent g0 "Tiny Gear LCI"
  let med := namedPermanent g0 "Medium Gear LCI"
  let bigGy := (g0.player ⟨0⟩).graveyard[0]!
  let gAct := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate foundry.id 1))
    ⟨0⟩ (.chooseX 3)) ⟨0⟩ (.target (.card bigGy))) ⟨0⟩ .pay
  let badSumRejected := isErrLci (gAct.apply ⟨0⟩ (.choosePermanents #[tiny.id]))
  let gDone := Idle.settle (mustApply gAct ⟨0⟩ (.choosePermanents #[tiny.id, med.id])) 40
  badSumRejected && hasPermanentLci gDone ⟨0⟩ "Large Gear LCI"

#guard
  -- `searchExactMvSubsetsGo` emits each exact-MV subset once without duplicates while still
  -- exploring zero-MV extensions (e.g. `[2, 1, 0]` target 2 -> `#[#[A], #[A, C]]`).
  let cands1 : Array (ObjectId × Nat) := #[(⟨1⟩, 2), (⟨2⟩, 1), (⟨3⟩, 0)]
  let subs1 := Game.searchExactMvSubsetsGo cands1 2 true (fun _ => false) (fun p acc => acc.push p) 0 0 3 #[] #[]
  let cands2 : Array (ObjectId × Nat) := #[(⟨1⟩, 2), (⟨2⟩, 1)]
  let subs2 := Game.searchExactMvSubsetsGo cands2 2 true (fun _ => false) (fun p acc => acc.push p) 0 0 3 #[] #[]
  let cands3 : Array (ObjectId × Nat) := #[(⟨1⟩, 0), (⟨2⟩, 0)]
  let subs3 := Game.searchExactMvSubsetsGo cands3 0 true (fun _ => false) (fun p acc => acc.push p) 0 0 0 #[] #[]
  subs1 == #[#[⟨1⟩], #[⟨1⟩, ⟨3⟩]] &&
    subs2 == #[#[⟨1⟩]] &&
    subs3 == #[#[⟨2⟩], #[⟨1⟩], #[⟨1⟩, ⟨2⟩]]

/-! ### 14. Curator of Sun's Creation: discover triggers Curator once/turn for same value -/

#guard
  let g0 :=
    withRedMana
      (addToLibraryTop
        (addToLibraryTop
          (addToHand
            (addPermanent (clearLibLci (lciMain.addMana ⟨0⟩ .colorless 2) ⟨0⟩) curatorOfSunsCreation ⟨0⟩ ⟨0⟩)
            testDiscoverSpellLci ⟨0⟩)
          grizzlyBears ⟨0⟩)
        testSmallArtifact1Lci ⟨0⟩)
      ⟨0⟩ 1
  let delve := handCardNamed g0 ⟨0⟩ "Cavern Delve LCI"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast delve.id)) ⟨0⟩ .pay) 60
  hasPermanentLci gDone ⟨0⟩ "Tiny Gear LCI" && hasPermanentLci gDone ⟨0⟩ "Grizzly Bears"

/-! ### 15. Starving Revenant (surveil putOnTopCount) + Matzalantli (4 permanent types) + Molten Collapse (descend) -/

#guard
  -- Starving Revenant: surveil 2, keep both on top -> draws 2 cards and loses 6 life (3 per card)!
  let g0 :=
    withBlackMana
      (addToLibraryTop
        (addToLibraryTop
          (addToHand (clearLibLci (lciMain.addMana ⟨0⟩ .colorless 2) ⟨0⟩) starvingRevenant ⟨0⟩)
          forest ⟨0⟩)
        plains ⟨0⟩)
      ⟨0⟩ 2
  let rev := handCardNamed g0 ⟨0⟩ "Starving Revenant"
  let life0 := (g0.player ⟨0⟩).life
  let gSurveil := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rev.id)) ⟨0⟩ .pay))
  let libTop := (gSurveil.player ⟨0⟩).library
  let gDone := Idle.settle (mustApply gSurveil ⟨0⟩ (.surveil libTop #[])) 40
  (gDone.player ⟨0⟩).hand.size == 2 && (gDone.player ⟨0⟩).life == life0 - 6

#guard
  -- Matzalantli, the Great Door: 3 permanent types + 1 instant is NOT 4 permanent types; adding enchantment -> 4 -> transforms!
  let g3 :=
    addToGraveyard
      (addToGraveyard
        (addToGraveyard
          (addToGraveyard
            (readyBfLci (addPermanent (lciMain.addMana ⟨0⟩ .colorless 4) matzalantliTheGreatDoor ⟨0⟩ ⟨0⟩))
            testSmallArtifact1Lci ⟨0⟩)
          grizzlyBears ⟨0⟩)
        forest ⟨0⟩)
      shock ⟨0⟩
  let mat3 := namedPermanent g3 "Matzalantli, the Great Door"
  let only3Rejected := isErrLci (g3.apply ⟨0⟩ (.activate mat3.id 1))
  let g4 := addToGraveyard g3 twistsAndTurns ⟨0⟩
  let mat4 := namedPermanent g4 "Matzalantli, the Great Door"
  let gDone := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.activate mat4.id 1)) ⟨0⟩ .pay) 40
  only3Rejected && hasPermanentLci gDone ⟨0⟩ "The Core"

#guard
  -- Molten Collapse: without descending -> maxModes == 1; after descending -> maxModes == 2 (can destroy BOTH)!
  let g0 :=
    withBlackMana
      (withRedMana
        (addToHand
          (addPermanent
            (addPermanent lciMain grizzlyBears ⟨1⟩ ⟨1⟩)
            testSmallArtifact1Lci ⟨1⟩ ⟨1⟩)
          moltenCollapse ⟨0⟩)
        ⟨0⟩ 1)
      ⟨0⟩ 1
  let noDescMax1 := g0.maxModesFor ⟨0⟩ moltenCollapse == 1
  -- Put a permanent card (Forest) from hand into graveyard this turn -> descended!
  let gDesc := addToHand g0 forest ⟨0⟩
  let fId := handCardNamed gDesc ⟨0⟩ "Forest"
  let (gDesc, _) := gDesc.move fId.id (.graveyard ⟨0⟩) none (verb := some .discard) (actor := some ⟨0⟩)
  let descMax2 := gDesc.maxModesFor ⟨0⟩ moltenCollapse == 2
  noDescMax1 && descMax2

/-! ### 16. Magmatic Galleon (excess noncombat damage) + Spelunking (untapped lands + Cave 4 life) -/

#guard
  let g0 :=
    withRedMana
      (addToHand
        (addPermanent (lciMain.addMana ⟨0⟩ .colorless 3) grizzlyBears ⟨1⟩ ⟨1⟩)
        magmaticGalleon ⟨0⟩)
      ⟨0⟩ 2
  let bears := namedPermanent g0 "Grizzly Bears"
  let gal := handCardNamed g0 ⟨0⟩ "Magmatic Galleon"
  let gEtb := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast gal.id)) ⟨0⟩ .pay)
  let gDone := Idle.settle (mustApply gEtb ⟨0⟩ (.target (.permanent bears.id))) 40
  !hasPermanentLci gDone ⟨1⟩ "Grizzly Bears" && hasPermanentLci gDone ⟨0⟩ "Treasure"

#guard
  -- Spelunking: ETB draws a card + puts tapped Cave from hand onto battlefield UNTAPPED and gains 4 life!
  let g0 :=
    withGreenMana
      (addToHand
        (addToHand (lciMain.addMana ⟨0⟩ .colorless 2) spelunking ⟨0⟩)
        testCaveLandLci ⟨0⟩)
      ⟨0⟩ 1
  let life0 := (g0.player ⟨0⟩).life
  let sp := handCardNamed g0 ⟨0⟩ "Spelunking"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay
  -- First passBoth resolves Spelunking onto battlefield; second passBoth resolves its ETB trigger!
  let gEtb := passBoth (passBoth gCast)
  let caveHand := handCardNamed gEtb ⟨0⟩ "Echoing Grotto LCI"
  let gDone := Idle.settle (mustApply gEtb ⟨0⟩ (.choosePermanents #[caveHand.id])) 40
  let caveBf := namedPermanent gDone "Echoing Grotto LCI"
  !caveBf.status.tapped && (gDone.player ⟨0⟩).life == life0 + 4

/-! ### 17. Bringer of the Last Gift: cast ETB sacrifices other creatures & returns prior graveyard creatures -/

#guard
  let g0 :=
    withBlackMana
      (addToGraveyard
        (addPermanent
          (addPermanent
            (addToHand (lciMain.addMana ⟨0⟩ .colorless 6) bringerOfTheLastGift ⟨0⟩)
            grizzlyBears ⟨0⟩ ⟨0⟩)
          testMerfolkLci ⟨1⟩ ⟨1⟩)
        testDinoLci ⟨0⟩)
      ⟨0⟩ 2
  let br := handCardNamed g0 ⟨0⟩ "Bringer of the Last Gift"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast br.id)) ⟨0⟩ .pay) 40
  hasPermanentLci gDone ⟨0⟩ "Bringer of the Last Gift" &&
    hasPermanentLci gDone ⟨0⟩ "Ridge Dino LCI" &&
    !hasPermanentLci gDone ⟨0⟩ "Grizzly Bears" &&
    !hasPermanentLci gDone ⟨1⟩ "Tide Scout LCI"

#guard
  -- Bringer of the Last Gift CR 101.4 simultaneous sacrifices & simultaneous returns:
  -- Tomb Mourners (P0) and Grizzly Bears (P1) are sacrificed in ONE batch so Tomb Mourners
  -- sees BOTH die (P1 loses 2 life); then Sanctum Greeter (P0 gy) and Ridge Dino (P1 gy)
  -- enter the battlefield in ONE batch so Sanctum Greeter sees Ridge Dino enter (P0 gains 1 life)!
  let g0 :=
    withBlackMana
      (addToGraveyard
        (addToGraveyard
          (addPermanent
            (addPermanent
              (addToHand (lciMain.addMana ⟨0⟩ .colorless 6) bringerOfTheLastGift ⟨0⟩)
              testDeathWatcherLci ⟨0⟩ ⟨0⟩)
            grizzlyBears ⟨1⟩ ⟨1⟩)
          testEtbWatcherLci ⟨0⟩)
        testDinoLci ⟨1⟩)
      ⟨0⟩ 2
  let life0 := (g0.player ⟨0⟩).life
  let life1 := (g0.player ⟨1⟩).life
  let br := handCardNamed g0 ⟨0⟩ "Bringer of the Last Gift"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast br.id)) ⟨0⟩ .pay) 60
  let replayOk := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size) == gDone
  hasPermanentLci gDone ⟨0⟩ "Bringer of the Last Gift" &&
    hasPermanentLci gDone ⟨0⟩ "Sanctum Greeter LCI" &&
    !hasPermanentLci gDone ⟨0⟩ "Tomb Mourners LCI" &&
    hasPermanentLci gDone ⟨1⟩ "Ridge Dino LCI" &&
    !hasPermanentLci gDone ⟨1⟩ "Grizzly Bears" &&
    (gDone.player ⟨1⟩).life == life1 - 2 &&
    (gDone.player ⟨0⟩).life == life0 + 1 &&
    replayOk

/-! ### 18. Contested Game Ball: 2HG combat damage gives controller choice of attacking player (ruling 12669) -/

#guard
  -- Two-Headed Giant (`miniTwoHeadedGiant`): Team 1 (⟨0⟩, ⟨1⟩) attacks Team 2 (⟨2⟩, ⟨3⟩),
  -- where ⟨2⟩ controls Contested Game Ball. When Team 2 takes combat damage, ⟨2⟩ chooses which
  -- attacking player (⟨0⟩ or ⟨1⟩) gains control!
  let g2hg := skipTo miniTwoHeadedGiant .precombatMain 60
  let g0 :=
    readyBfLci
      (addPermanent
        (addPermanent g2hg grizzlyBears ⟨0⟩ ⟨0⟩)
        contestedGameBall ⟨2⟩ ⟨2⟩)
  let gDecl := skipToPending g0 .declareAttackers 40
  let bId := (namedPermanent gDecl "Grizzly Bears").id
  let gAtk := mustApply gDecl ⟨0⟩ (.declareAttackers #[bId] (some ⟨2⟩))
  let gChoice := skipUntilResChoiceLci gAtk 60
  match gChoice.pending with
  | .resolutionChoice chooser (.chooseOption (.player cands _ _)) =>
    let idx1? := cands.findIdx? (· == ⟨1⟩)
    match idx1? with
    | some idx1 =>
      let gDone := Idle.settle (mustApply gChoice chooser (.chooseMode idx1)) 40
      chooser == ⟨2⟩ && hasPermanentLci gDone ⟨1⟩ "Contested Game Ball"
    | none => false
  | _ => false

end Mtg.Engine.LciRulingTests.Part2
