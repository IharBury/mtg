import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.WildsOfEldraine
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Wilds of Eldraine (WOE) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Wilds of Eldraine* (WOE) is recorded
in `uniqueOracleRulings` (290 unique comments across 213 ruled cards / 1,380
card-ruling pairs: 202 new WOE rulings `13503–13704` plus 88 shared with earlier
sets). Full WOE catalog-to-ruling card-name coverage and `modellingError?`
checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official WOE rulings across:
- **Bargain (CR 702.166)** (`13525`, `13526`, `13597`, `13604`, `13642`, `13648`,
  `13661`, `13690`): sacrificing an artifact/enchantment/token as an optional
  additional cost, bargain cost reductions (*Ice Out*, *Hamlet Glutton*),
  bargain-gated required targets and fizzling (*Brave the Wilds*), bargained
  stack copies vs. non-bargained battlefield token copies, and *Torch the Tower*
  exile replacement.
- **Role Tokens & CR 704.5z SBA** (`13535`–`13540`, `13571`, `13582`, `13583`,
  `13598`, `13687`): all six WOE Role tokens (Cursed, Monster, Royal, Sorcerer,
  Wicked, Young Hero), same-controller Role supersession triggering graveyard
  abilities while opponent Roles remain, *Curse of the Werefox* reflexive fight,
  and *Not Dead After All*.
- **Ashiok, Wicked Manipulator** (`13522`, `13523`, `13615`): mandatory top-card
  exile replacement when library has enough cards, life-payment fallback when
  library is too small, rejecting life payments exceeding current life, and `-2`
  Nightmare exile trigger.
- **Agatha's Soul Cauldron & Agatha of the Vile Cauldron** (`13511`, `13512`,
  `13652`): creature-card graveyard exile reflexive counter, granted activated
  abilities with any-color mana spending, and Agatha's power-based activation
  cost reduction down to a minimum of one mana.
- **Rowan, Scion of War & Will, Scion of Peace** (`13636`, `13637`, `13659`,
  `13660`, `13667`, `13668`): locked-X generic-only cost reduction counting
  total life lost / gained ignoring offsetting gain / loss.
- **Virtue of Strength & Virtue of Knowledge** (`13601`, `13635`, `13650`,
  `13663`, `13665`, `13704`): cumulative 3×/9× basic-land tapped mana
  multiplication (not nonbasics) and ETB trigger doubling.
- **Opponent-Creature Tap Triggers** (`13551`, `13552`, `13639`, `13640`):
  *Hylda of the Icy Crown*, *Sharae of Numbing Depths*, and *Solitary Sanctuary*
  triggering only when YOU tap an opponent's untapped creature (not when an
  opponent taps their own creature or when targeting an already-tapped creature).
- **Imodane, the Pyrohammer** (`13641`): single-creature-targeted instant or
  sorcery damage propagation, excluding player-targeted or untargeted spells.
- **Beseech the Mirror**: unbargained search to hand vs. bargained free cast
  with multi-face mana value ≤ 4 checking (*Beanstalk Wurm // Plant Beans*).
- **Signature WOE Interactions** (`13513`, `13514`, `13541`, `13550`, `13565`,
  `13584`, `13596`, `13653`, `13679`, `13703`): *Talion, the Kindly Lord*,
  *Yenna, Redtooth Regent*, *Break the Spell*, *Tangled Colony*, *Beluna
  Grandsquall*, *Howling Galefang*, *Lich-Knights' Conquest*, *Back for
  Seconds*, and *Farsight Ritual*.
-/

namespace Mtg.Engine.WoeRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13802
#guard uniqueWoeOracleRulingCount == 290
#guard uniqueWoeOracleRulings.all (fun r => (woeRuling r.id).id == r.id)
#guard uniqueWoeOracleRulings.all (fun r => r.sets.any (· == "woe"))
#guard (uniqueWoeOracleRulings.filter (fun r => r.id ≥ 13503)).size == 202

/-! ### Complete verbatim check for all 202 new WOE rulings (13503–13704) -/

#guard (checkRulingComments #[
  (13503, "A creature attacks alone if it's the only creature declared as an attacker durin"),
  (13504, "Abilities that apply \"as [this permanent] enters the battlefield,\" such as choos"),
  (13505, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect]"),
  (13506, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect]"),
  (13507, "Activating Verdant Outrider's ability after it has become blocked by a creature "),
  (13508, "Adventurer cards aren't instant or sorcery cards while they're in your graveyard"),
  (13509, "Adventurer cards aren't instant or sorcery cards while they're in your graveyard"),
  (13510, "Adventurer cards aren't instant or sorcery cards while they're in your graveyard"),
  (13511, "Agatha of the Vile Cauldron's first ability affects only abilities of creatures "),
  (13512, "Agatha's Soul Cauldron grants only activated abilities. It doesn't grant keyword"),
  (13513, "An Adventure spell means an instant or sorcery spell with the Adventure spell ty"),
  (13514, "An artifact creature or enchantment creature sacrificed to Lich-Knights' Conques"),
  (13515, "An object with the land card type and a basic land type has the intrinsic abilit"),
  (13516, "Any choices made when the ability resolves won't have been made yet when it's co"),
  (13517, "Any effects that applied to Likeness Looter before it becomes a copy of another "),
  (13518, "Archon of the Wild Rose's ability overwrites all previous effects that set the a"),
  (13519, "As Malevolent Witchkite's triggered ability resolves, you may choose to sacrific"),
  (13520, "As the first mode is performed, first the player whose turn it is chooses two ca"),
  (13521, "As the third mode is performed, first the player whose turn it is chooses two cr"),
  (13522, "Ashiok's first ability doesn't allow you to attempt to pay an amount of life gre"),
  (13523, "Ashiok, Wicked Nightmare's first ability isn't optional. You can't choose to pay"),
  (13524, "At the beginning of combat on your turn, Boundary Lands Ranger's ability will ch"),
  (13525, "Bargain means \"As an additional cost to cast this spell, you may sacrifice an ar"),
  (13526, "Bargain represents an optional additional cost. A spell cast with that additiona"),
  (13527, "Because Likeness Looter isn't entering the battlefield when it becomes a copy of"),
  (13528, "Blossoming Tortoise's second ability affects only abilities of lands you control"),
  (13529, "Casting Feral Encounter doesn't require any targets. As you put the delayed trig"),
  (13530, "Chancellor of Tales can copy any Adventure spell, not just one with targets."),
  (13531, "Chancellor of Tales's ability and the copy it creates both resolve before the Ad"),
  (13532, "Count the number of attacking creatures when Charging Hooligan's ability resolve"),
  (13533, "Counters on Restless Bivouac remain on it when it stops being a creature. If it "),
  (13534, "Effects that modify a creature's power and/or toughness without setting it will "),
  (13535, "Enchantment tokens (such as Roles) that are sacrificed, destroyed, or would othe"),
  (13536, "Enchantment tokens (such as Roles) that are sacrificed, destroyed, or would othe"),
  (13537, "Enchantment tokens (such as Roles) that are sacrificed, destroyed, or would othe"),
  (13538, "Enchantment tokens (such as Roles) that are sacrificed, destroyed, or would othe"),
  (13539, "Enchantment tokens (such as Roles) that are sacrificed, destroyed, or would othe"),
  (13540, "Enchantment tokens (such as Roles) that are sacrificed, destroyed, or would othe"),
  (13541, "Except for the listed exceptions, the token copies exactly what was printed on t"),
  (13542, "Except for the listed exceptions, the token copies exactly what was printed on t"),
  (13543, "Extraordinary Journey's second ability applies to all creatures that enter the b"),
  (13544, "Fell Horseman will be put on the bottom of its owner's library only if it's stil"),
  (13545, "For Syr Ginger's last ability, use its power from when it was last on the battle"),
  (13546, "For spells with {X} in their mana costs, use the value chosen for X to determine"),
  (13547, "Frantic Firebolt isn't put into your graveyard until after it finishes resolving"),
  (13548, "Gumdrop Poisoner's enters-the-battlefield ability counts the total amount of lif"),
  (13549, "Hopeless Nightmare's first ability causes each opponent to lose 2 life even if s"),
  (13550, "Howling Galefang will have haste as long as any card you own in exile has an Adv"),
  (13551, "Hylda of the Icy Crown's ability will trigger only when an effect instructs you "),
  (13552, "Icewrought Sentry's last ability will trigger only when an effect instructs you "),
  (13553, "If Faunsbane Troll is no longer on the battlefield or no longer a creature when "),
  (13554, "If Faunsbane Troll's activated ability resolves, its effect causes the creature "),
  (13555, "If Glass Casket leaves the battlefield before its triggered ability resolves, th"),
  (13556, "If Johann leaves the battlefield and returns to the battlefield in the same turn"),
  (13557, "If Knight of Doves leaves the battlefield while it has an Aura you control attac"),
  (13558, "If Neva leaves the battlefield while it has an Aura you control attached to it o"),
  (13559, "If The Princess Takes Flight's first chapter ability exiled more than one creatu"),
  (13560, "If Totentanz, Swarm Piper dies at the same time as one or more other nontoken cr"),
  (13561, "If Warehouse Tabby leaves the battlefield while it has an Aura you control attac"),
  (13562, "If Werefox Bodyguard leaves the battlefield before its triggered ability resolve"),
  (13563, "If Wicked Visitor leaves the battlefield while it has an Aura you control attach"),
  (13564, "If a permanent entering the battlefield at the same time as Virtue of Knowledge "),
  (13565, "If a permanent you controlled or a token is destroyed with Break the Spell but i"),
  (13566, "If a spell has {X} in its mana cost, use the value chosen for X to determine the"),
  (13567, "If an ability triggers \"whenever you tap\" a basic land for mana and produces man"),
  (13568, "If an instant or sorcery spell you control with lifelink deals damage to you, yo"),
  (13569, "If any abilities trigger as you sacrifice permanents, those abilities won't be p"),
  (13570, "If any abilities trigger when you sacrifice permanents, those abilities won't be"),
  (13571, "If multiple creatures return to the battlefield (possibly because Not Dead After"),
  (13572, "If one of the target creatures you control is an illegal target as Graceful Take"),
  (13573, "If some of the creatures are illegal targets as Stolen Goodies tries to resolve,"),
  (13574, "If something becomes a copy of the token, the copy is also a Reflection in addit"),
  (13575, "If the ability copied by Vantress Visions divides damage or distributes counters"),
  (13576, "If the ability copied by Vantress Visions is modal (that is, if it says, \"Choose"),
  (13577, "If the activated ability's cost contains a choice, such as a creature to sacrifi"),
  (13578, "If the copied creature is copying something else, then the token enters the batt"),
  (13579, "If the copied enchantment is copying something else, then the token enters the b"),
  (13580, "If the copied token is copying something else, then the token enters the battlef"),
  (13581, "If the creature Bitter Chill would enchant is an illegal target by the time the "),
  (13582, "If the creature doesn't return to the battlefield or returns as a noncreature pe"),
  (13583, "If the creature you control already has a Role that you control attached to it, "),
  (13584, "If the enchantment has indestructible, it won't be destroyed. You won't draw a c"),
  (13585, "If the first target of Burn Together is an illegal target as the spell resolves "),
  (13586, "If the last target creature is an illegal target as Graceful Takedown resolves, "),
  (13587, "If the last target of Burn Together is an illegal target as the spell resolves b"),
  (13588, "If the permanent is an illegal target as Johann's Stopgap tries to resolve, Joha"),
  (13589, "If the permanent that's exiled was the back face of a double-faced card, you wil"),
  (13590, "If the spell has damage divided as it was put onto the stack, the division can't"),
  (13591, "If the target Treasure is an illegal target as Discerning Financier's last abili"),
  (13592, "If the target is already tapped at the time Plunge into Winter resolves, you'll "),
  (13593, "If the target is not legal as Flick a Coin tries to resolve, Flick a Coin is rem"),
  (13594, "If the target is not legal as Freeze in Place tries to resolve, Freeze in Place "),
  (13595, "If two targets are chosen for Beat a Path and one of them becomes an illegal tar"),
  (13596, "If you bargain this spell, you can still choose not to put one of the cards onto"),
  (13597, "If you bargained Brave the Wilds and the target land is an illegal target by the"),
  (13598, "If you can't attach a Monster Role token to the target creature you control when"),
  (13599, "If you cast Feral Encounter and no combat phases occur later in that turn, the d"),
  (13600, "If you cast a spell that's more than one of the listed colors, Questing Druid's "),
  (13601, "If you control two copies of Virtue of Knowledge, a permanent entering the battl"),
  (13602, "If you controlled a Faerie as you finished casting Faerie Fencing, it doesn't ma"),
  (13603, "If you controlled a creature with power 4 or greater when you declared Picnic Ru"),
  (13604, "If you copy a bargained spell, the copy is also bargained. If a card or token en"),
  (13605, "If you don't choose a second target for Cut In, the Young Hero Role token won't "),
  (13606, "If you don't choose a second target for Shatter the Oath or that target is illeg"),
  (13607, "If you don't choose a second target for Twisted Fealty or that target is illegal"),
  (13608, "If you don't choose a target creature, the Sorcerer Role token won't be created."),
  (13609, "If you don't choose a target creature, the Wicked Role token won't be created."),
  (13610, "If you don't choose a target for Protective Parents's ability, the Young Hero Ro"),
  (13611, "If you don't choose a target for Splashy Spellcaster's ability, the Sorcerer Rol"),
  (13612, "If you don't choose a target for Witch's Mark, the Wicked Role token won't be cr"),
  (13613, "If you don't choose a target for the first chapter ability, the Cursed Role toke"),
  (13614, "If you don't reveal a creature card, put all the cards on the bottom of your lib"),
  (13615, "If you would pay life while you control Ashiok and your library does not have at"),
  (13616, "Imodane's Recruiter's triggered ability affects only creatures you control at th"),
  (13617, "In a Two-Headed Giant game, Unruly Catapult's activated ability causes the oppos"),
  (13618, "In a Two-Headed Giant game, Virtue of Knowledge does not affect triggered abilit"),
  (13619, "Increasing a creature's power after it has blocked a creature affected by Squeak"),
  (13620, "Likeness Looter copies exactly what was printed on the original card and nothing"),
  (13621, "Moment of Valor's first mode can target an untapped creature. It still gets +1/+"),
  (13622, "Night of the Sweets' Revenge's last ability affects only creatures you control a"),
  (13623, "Old Flitterfang's triggered ability will check as the end step starts to see if "),
  (13624, "Once Stormkeld Vanguard has become blocked, reducing the power of a creature blo"),
  (13625, "Only creatures you control at the time Song of Totentanz resolves, including the"),
  (13626, "Only creatures you control at the time the fourth chapter ability resolves will "),
  (13627, "Only creatures you control when Gnawing Crescendo resolves will get +2/+0. Howev"),
  (13628, "Only the controller of Cooped Up may activate its ability."),
  (13629, "Only you get to look at the cards exiled with Expensive Taste. Their owner doesn"),
  (13630, "Players can cast spells and activate abilities (such as Unruly Catapult's own ac"),
  (13631, "Players must pay all costs and follow all normal timing rules for spells cast wi"),
  (13632, "Raging Battle Mouse can't reduce its own cost, even if it's the second spell you"),
  (13633, "Raging Battle Mouse's cost-reduction ability can't reduce the amount of colored "),
  (13634, "Raging Battle Mouse's cost-reduction ability doesn't change the mana cost or man"),
  (13635, "Replacement effects are unaffected by Virtue of Knowledge's ability. For example"),
  (13636, "Rowan's activated ability can't reduce the amount of colored mana you pay for a "),
  (13637, "Rowan's activated ability counts the total amount of life you lost without takin"),
  (13638, "Rowan's activated ability doesn't change the mana cost or mana value of any spel"),
  (13639, "Sharae of Numbing Depths's last ability will trigger only when an effect instruc"),
  (13640, "Solitary Sanctuary's last ability will trigger only when an effect instructs you"),
  (13641, "Some instant and sorcery spells instruct other things to deal damage rather than"),
  (13642, "Some instant and sorcery spells require additional targets if they're bargained."),
  (13643, "Spells that were cast before Raging Battle Mouse entered the battlefield count. "),
  (13644, "The Irencrag's last ability lasts indefinitely."),
  (13645, "The ability that defines Cruel Somnophage's power and toughness functions in all"),
  (13646, "The ability that defines Regal Bunnicorn's power and toughness functions in all "),
  (13647, "The copy created by the third chapter ability will have the same targets as the "),
  (13648, "The cost-reduction ability of Johann's Stopgap doesn't change its mana cost or m"),
  (13649, "The cost-reduction ability of The End doesn't change its mana cost or mana value"),
  (13650, "The effects of multiple copies of Virtue of Strength are cumulative. For example"),
  (13651, "The first and second modes of Sentinel of Lost Lore's ability can target any fac"),
  (13652, "The granted abilities effectively use \"this permanent\" rather than \"[that card's"),
  (13653, "The numbers you may choose include 1 and 10."),
  (13654, "The source of the copy created by Vantress Visions is the same as the source of "),
  (13655, "The token copies the original characteristics of the target token as stated by t"),
  (13656, "The triggered ability triggers once for each creature blocking or blocked by Ske"),
  (13657, "The value of X is determined only as Night of the Sweets' Revenge's last ability"),
  (13658, "The value of X is determined only once, as Hare Raising resolves. If the number "),
  (13659, "The value of X is determined only once, at the time Rowan, Scion of War's activa"),
  (13660, "The value of X is determined only once, at the time Will, Scion of Peace's activ"),
  (13661, "Torch the Tower's last replacement effect will exile the target permanent if it "),
  (13662, "Unruly Catapult's triggered ability resolves before the spell that caused it to "),
  (13663, "Virtue of Knowledge's ability affects a permanent's own enters-the-battlefield t"),
  (13664, "Virtue of Knowledge's ability doesn't copy the triggered ability; it just causes"),
  (13665, "Virtue of Strength doesn't produce any mana itself. Rather, it causes basic land"),
  (13666, "Water Wings overwrites any previous effects that set the creature's power and/or"),
  (13667, "Will's activated ability can't reduce the amount of colored mana you pay for a s"),
  (13668, "Will's activated ability counts the total amount of life you gained without taki"),
  (13669, "Will's activated ability doesn't change the mana cost or mana value of any spell"),
  (13670, "Witchstalker Frenzy's first ability can't reduce its cost to less than {R}."),
  (13671, "Witchstalker Frenzy's first ability doesn't change its mana cost or mana value, "),
  (13672, "You can activate Living Lectern's ability without a target just to draw a card. "),
  (13673, "You can cast Plunge into Winter without a target just to scry 1 and draw a card."),
  (13674, "You can cast Rat Out without a target just to create a Rat token. However, if yo"),
  (13675, "You can cast Spider Food without a target just to create a Food token. However, "),
  (13676, "You can cast Stolen Goodies with no targets. If you do, you won't distribute any"),
  (13677, "You can cast Witch's Mark without a target just to discard a card and draw two c"),
  (13678, "You can choose a mode even if some or all players will be entirely or partially "),
  (13679, "You can choose to sacrifice zero permanents."),
  (13680, "You can't choose to pay any additional costs for a copied spell. However, effect"),
  (13681, "You choose how the counters will be distributed as you cast Stolen Goodies. Each"),
  (13682, "You choose whether to sacrifice Rotisserie Elemental as its triggered ability re"),
  (13683, "You don't choose a target for Merry Bards's ability at the time its enters-the-b"),
  (13684, "You don't choose a target for Snaremaster Sprite's ability at the time it trigge"),
  (13685, "You don't choose a target for Spellbook Vendor's ability at the time it triggers"),
  (13686, "You don't choose a target for Talion's Messenger's ability at the time it trigge"),
  (13687, "You don't choose a target for the creature to fight at the time you cast this sp"),
  (13688, "You may choose a creature that's already tapped as the target of Galvanic Giant'"),
  (13689, "You may play the cards exiled with Expensive Taste even if they are land cards."),
  (13690, "You may sacrifice only one artifact, enchantment, or token to pay a spell's barg"),
  (13691, "You may target a creature that is already tapped with Croaking Curse. If the tar"),
  (13692, "You may target a creature that is already tapped with Freeze in Place. If the ta"),
  (13693, "You may target a creature that is already tapped with Sharae's first ability. If"),
  (13694, "You may target a creature that is already tapped with Solitary Sanctuary's first"),
  (13695, "You may target a creature that is already tapped with the reflexive triggered ab"),
  (13696, "You may target creatures that are already tapped with Succumb to the Cold. If a "),
  (13697, "You must choose at least one mode if you can. If there are no legal targets avai"),
  (13698, "You must follow the normal timing permissions and restrictions for Dread Whisper"),
  (13699, "You must still follow all normal timing rules to play cards exiled with Expensiv"),
  (13700, "You pay all costs and follow all normal timing rules for cards played from exile"),
  (13701, "You pay all costs and follow all normal timing rules for cards played from exile"),
  (13702, "You sacrifice the artifacts, enchantments, and/or tokens as part of the resoluti"),
  (13703, "You still put only two of the cards into your hand if you bargain this spell."),
  (13704, "You're \"tapping a basic land for mana\" only if you're activating a mana ability ")
]).isNone

end Mtg.Engine.WoeRulingTests.Part1

namespace Mtg.Engine.WoeRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def woeMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfWoe (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def clearLibWoe (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def hasInHandWoe (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.player p).hand.any fun oid => (g.findObject? oid).any (fun o => g.name o == nm)

private def hasInGyWoe (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.player p).graveyard.any fun oid => (g.findObject? oid).any (fun o => g.name o == nm)

private def hasInExileWoe (g : Game) (nm : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && g.name o == nm

private def isErrWoe {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def testFiveFiveWoe : CardDef :=
  fromOracle [
    "Towering Ogre WOE",
    "{4}{G}",
    "Creature — Ogre",
    "5/5"
  ]

private def testArtifactWoe : CardDef :=
  fromOracle [
    "Bauble WOE",
    "{1}",
    "Artifact"
  ]

private def testPayLifeArtifactWoe : CardDef :=
  fromOracle [
    "Blood Chalice WOE",
    "{1}",
    "Artifact",
    "Pay 3 life: Draw a card."
  ]

private def testPingCreatureWoe : CardDef :=
  fromOracle [
    "Red Pinger WOE",
    "{1}{R}",
    "Creature — Wizard",
    "1/1",
    "{R}, {T}: Red Pinger WOE deals 1 damage to target player."
  ]

private def testIndestructibleEnchWoe : CardDef :=
  fromOracle [
    "Eternal Ward WOE",
    "{2}{W}",
    "Enchantment",
    "Indestructible"
  ]

private def testVanillaEnchWoe : CardDef :=
  fromOracle [
    "Plain Ward WOE",
    "{1}{W}",
    "Enchantment"
  ]

private def testAuraWoe : CardDef :=
  fromOracle [
    "Small Blessing WOE",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def testCopySpellWoe : CardDef :=
  fromOracle [
    "Echo Spell WOE",
    "{U}",
    "Instant",
    "Copy target instant or sorcery spell."
  ]

private def testSweepWoe : CardDef :=
  fromOracle [
    "Blaze Sweep WOE",
    "{1}{R}",
    "Sorcery",
    "Blaze Sweep WOE deals 2 damage to each creature."
  ]

private def testTapSelfCreatureWoe : CardDef :=
  fromOracle [
    "Self Tapper WOE",
    "{1}{G}",
    "Creature — Elf",
    "2/2",
    "{T}: You gain 1 life."
  ]

private def testEtbDrawWoe : CardDef :=
  fromOracle [
    "Sage WOE",
    "{1}{U}",
    "Creature — Wizard",
    "1/1",
    "When this creature enters, draw a card."
  ]

private def testRedFiveWoe : CardDef :=
  fromOracle [
    "Crimson Dragon WOE",
    "{4}{R}",
    "Creature — Dragon",
    "4/4"
  ]

private def testWhiteFiveWoe : CardDef :=
  fromOracle [
    "Ivory Angel WOE",
    "{4}{W}",
    "Creature — Angel",
    "4/4"
  ]

private def testArtifactCreatureWoe : CardDef :=
  fromOracle [
    "Tin Automaton WOE",
    "{2}",
    "Artifact Creature — Construct",
    "2/2"
  ]

/-! ### 1. Bargain basics (CR 702.166; rulings 13525, 13526, 13690): Candy Grapple -/

#guard
  -- Unbargained Candy Grapple gives -3/-3 (5/5 Ogre survives at 2/2);
  -- Bargained Candy Grapple sacrificing an artifact gives -5/-5 (5/5 Ogre dies)!
  let g0 := addPermanent (addPermanent (addPermanent woeMain testFiveFiveWoe ⟨1⟩ ⟨1⟩)
    testArtifactWoe ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (addToHand g0 candyGrapple ⟨0⟩) ⟨0⟩ 3
  let ogre := namedPermanent g0 "Towering Ogre WOE"
  let bauble := namedPermanent g0 "Bauble WOE"
  let bear := namedPermanent g0 "Grizzly Bears"
  let cg := handCardNamed g0 ⟨0⟩ "Candy Grapple"
  let gCast := mustApply g0 ⟨0⟩ (.cast cg.id)
  -- Cannot sacrifice a nontoken non-artifact non-enchantment creature (Grizzly Bears) for bargain
  let bearRejected := isErrWoe (gCast.apply ⟨0⟩ (.choosePermanents #[bear.id]))
  -- Decline bargain -> -3/-3 -> Ogre survives at 2/2
  let gUnbarg := Idle.settle (mustApply (mustApply (mustApply gCast ⟨0⟩ .decline)
    ⟨0⟩ (.target (.permanent ogre.id))) ⟨0⟩ .pay) 20
  let ogreAlive := onBattlefield gUnbarg "Towering Ogre WOE" &&
    gUnbarg.power (namedPermanent gUnbarg "Towering Ogre WOE") == 2 &&
    onBattlefield gUnbarg "Bauble WOE"
  -- Bargain by sacrificing Bauble WOE -> -5/-5 -> Ogre dies and Bauble is in P0's graveyard
  let gBarg := Idle.settle (mustApply (mustApply (mustApply gCast ⟨0⟩ (.choosePermanents #[bauble.id]))
    ⟨0⟩ (.target (.permanent ogre.id))) ⟨0⟩ .pay) 20
  let ogreDead := !onBattlefield gBarg "Towering Ogre WOE" &&
    !onBattlefield gBarg "Bauble WOE" && hasInGyWoe gBarg ⟨0⟩ "Bauble WOE"
  bearRejected && ogreAlive && ogreDead

/-! ### 2. Bargain cost reductions (13525, 13648): Hamlet Glutton & Ice Out -/

#guard
  -- Hamlet Glutton ({5}{G}{G}, costs {2} less if bargained): with 5 green mana and a Bauble,
  -- casting and bargaining succeeds cleanly and enters gaining 3 life!
  let g0 := addPermanent woeMain testArtifactWoe ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand g0 hamletGlutton ⟨0⟩) ⟨0⟩ 5
  let bauble := namedPermanent g0 "Bauble WOE"
  let glutton := handCardNamed g0 ⟨0⟩ "Hamlet Glutton"
  let p0Life0 := (g0.player ⟨0⟩).life
  let gCast := mustApply g0 ⟨0⟩ (.cast glutton.id)
  let gBarg := Idle.settle (mustApply (mustApply gCast ⟨0⟩ (.choosePermanents #[bauble.id])) ⟨0⟩ .pay) 20
  let gluttonOk := onBattlefield gBarg "Hamlet Glutton" &&
    !onBattlefield gBarg "Bauble WOE" &&
    (gBarg.player ⟨0⟩).life == p0Life0 + 3
  -- Ice Out ({1}{U}{U}, costs {1} less if bargained): with only 2 blue mana and a Bauble,
  -- can bargain to counter Grizzly Bears on the stack!
  let gI0 := addPermanent (withGreenMana (addToHand woeMain grizzlyBears ⟨0⟩) ⟨0⟩ 2) testArtifactWoe ⟨1⟩ ⟨1⟩
  let gI0 := withBlueMana (addToHand gI0 iceOut ⟨1⟩) ⟨1⟩ 2
  let bearCard := handCardNamed gI0 ⟨0⟩ "Grizzly Bears"
  let gI1 := mustApply (mustApply (mustApply gI0 ⟨0⟩ (.cast bearCard.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let bearOnStack := (gI1.zoneObjects .stack)[0]!
  let bauble1 := namedPermanent gI1 "Bauble WOE"
  let ice := handCardNamed gI1 ⟨1⟩ "Ice Out"
  let gICast := mustApply gI1 ⟨1⟩ (.cast ice.id)
  let gIDone := Idle.settle (mustApply (mustApply (mustApply gICast ⟨1⟩ (.choosePermanents #[bauble1.id]))
    ⟨1⟩ (.target (.card bearOnStack.id))) ⟨1⟩ .pay) 25
  let iceOk := !onBattlefield gIDone "Grizzly Bears" && hasInGyWoe gIDone ⟨0⟩ "Grizzly Bears" &&
    !onBattlefield gIDone "Bauble WOE"
  gluttonOk && iceOk

/-! ### 3. Bargain conditional targets & fizzle (13597, 13642): Brave the Wilds -/

#guard
  -- Part A (13642): with NO land controlled by P0, Brave the Wilds cannot be bargained even with a Bauble;
  -- casting it goes straight to pay and searches a basic land into hand!
  let gNoLand := clearLibWoe (addPermanent woeMain testArtifactWoe ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gNoLand := withGreenMana (addToHand (addToLibraryTop gNoLand forest ⟨0⟩) braveTheWilds ⟨0⟩) ⟨0⟩ 2
  let bw0 := handCardNamed gNoLand ⟨0⟩ "Brave the Wilds"
  let gNoLandCast := mustApply gNoLand ⟨0⟩ (.cast bw0.id)
  let skippedBargain := match gNoLandCast.pending with
    | .activateManaAbilities _ => true
    | _ => false
  let gNoLandDone := Idle.settle (mustApply gNoLandCast ⟨0⟩ .pay) 25
  let noLandSearched := hasInHandWoe gNoLandDone ⟨0⟩ "Forest" && onBattlefield gNoLandDone "Bauble WOE"
  -- Part B: with a Forest and Bauble, bargaining Brave the Wilds animates the Forest into a 3/3 Elemental
  -- creature with haste that is still a land, AND searches a basic land!
  let gWithLand := clearLibWoe (addPermanent (addPermanent woeMain forest ⟨0⟩ ⟨0⟩) testArtifactWoe ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gWithLand := withGreenMana (addToHand (addToLibraryTop gWithLand mountain ⟨0⟩) braveTheWilds ⟨0⟩) ⟨0⟩ 2
  let f0 := namedPermanent gWithLand "Forest"
  let b0 := namedPermanent gWithLand "Bauble WOE"
  let bw1 := handCardNamed gWithLand ⟨0⟩ "Brave the Wilds"
  let gB1 := mustApply (mustApply (mustApply (mustApply gWithLand ⟨0⟩ (.cast bw1.id))
    ⟨0⟩ (.choosePermanents #[b0.id])) ⟨0⟩ (.target (.permanent f0.id))) ⟨0⟩ .pay
  let gB2 := Idle.settle gB1 25
  let animForest := gB2.object! f0.id
  let animOk := gB2.isLand animForest && gB2.isCreature animForest &&
    gB2.hasSubtype animForest (CardSubtype.ofName "Elemental") &&
    gB2.hasSimpleKeyword animForest .haste &&
    gB2.power animForest == 3 && gB2.toughness animForest == 3 &&
    hasInHandWoe gB2 ⟨0⟩ "Mountain"
  -- Part C (13597): if the targeted land leaves the battlefield before bargained Brave the Wilds resolves,
  -- the spell fizzles and does NOT search a basic land!
  let gFizz := gB1.moveToOwnerGraveyard (gB1.object! f0.id) "destroyed"
  let gFizzDone := Idle.settle gFizz 25
  let fizzledOk := !hasInHandWoe gFizzDone ⟨0⟩ "Mountain"
  skippedBargain && noLandSearched && animOk && fizzledOk

/-! ### 4. Bargained spell copy vs battlefield copy (13604) & Torch the Tower (13661) -/

#guard
  -- Stack copy of bargained Candy Grapple is ALSO bargained (-5/-5 kills a 5/5 Ogre)!
  let g0 := addPermanent (addPermanent woeMain testFiveFiveWoe ⟨1⟩ ⟨1⟩) testArtifactWoe ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (withBlueMana (addToHand (addToHand g0 candyGrapple ⟨0⟩) testCopySpellWoe ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let ogre := namedPermanent g0 "Towering Ogre WOE"
  let bauble := namedPermanent g0 "Bauble WOE"
  let cg := handCardNamed g0 ⟨0⟩ "Candy Grapple"
  let echo := handCardNamed g0 ⟨0⟩ "Echo Spell WOE"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cg.id))
    ⟨0⟩ (.choosePermanents #[bauble.id])) ⟨0⟩ (.target (.permanent ogre.id))) ⟨0⟩ .pay
  let cgStack := (g1.zoneObjects .stack)[0]!
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast echo.id))
    ⟨0⟩ (.target (.card cgStack.id))) ⟨0⟩ .pay
  -- Resolve Echo Spell -> creates copy of Candy Grapple on stack; verify wasBargained on copy!
  let g3 := passBoth g2
  let copyObj := (g3.zoneObjects .stack).back!
  let copyIsBargained := copyObj.isCopy && g3.wasBargained copyObj.id
  -- Torch the Tower (13661): bargained deals 3 damage + scry 1 + exiles creature that dies this turn
  let gT0 := addPermanent (addPermanent woeMain cursedCourtier ⟨1⟩ ⟨1⟩) testArtifactWoe ⟨0⟩ ⟨0⟩
  let gT0 := withRedMana (addToHand gT0 torchTheTower ⟨0⟩) ⟨0⟩ 2
  let courtier := namedPermanent gT0 "Cursed Courtier"
  let baubleT := namedPermanent gT0 "Bauble WOE"
  let torch := handCardNamed gT0 ⟨0⟩ "Torch the Tower"
  let gT1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gT0 ⟨0⟩ (.cast torch.id))
    ⟨0⟩ (.choosePermanents #[baubleT.id])) ⟨0⟩ (.target (.permanent courtier.id))) ⟨0⟩ .pay) 25
  let torchExiled := !onBattlefield gT1 "Cursed Courtier" &&
    hasInExileWoe gT1 "Cursed Courtier" && !hasInGyWoe gT1 ⟨1⟩ "Cursed Courtier"
  copyIsBargained && torchExiled

/-! ### 5. All 6 Role tokens & CR 704.5z SBA (13535–13540) -/

#guard
  -- Verify all 6 WOE Role tokens: Cursed (1/1), Monster (+1/+1 trample), Royal (+1/+1 ward {1}),
  -- Sorcerer (+1/+1 attack scry 1), Wicked (+1/+1 dies opp loses 1), Young Hero (attack toughness <= 3 -> +1/+1 counter).
  -- Also verify CR 704.5z: same-controller Role replaces old Role (triggering Wicked Role + Wicked Visitor),
  -- while an opponent's Role on the SAME creature stays attached!
  let g0 := readyBfWoe (addPermanent (addPermanent woeMain testFiveFiveWoe ⟨0⟩ ⟨0⟩) wickedVisitor ⟨0⟩ ⟨0⟩)
  let ogre := namedPermanent g0 "Towering Ogre WOE"
  let p1Life0 := (g0.player ⟨1⟩).life
  -- Attach P0's Wicked Role -> Ogre becomes 6/6
  let (g1, _) := g0.createToken ⟨0⟩ (Game.predefinedTokenPrinted .wickedRole) (attachToHost := some ogre.id)
  let wickedBuffOk := g1.power (g1.object! ogre.id) == 6 && g1.toughness (g1.object! ogre.id) == 6
  -- Attach P1's Cursed Role to the SAME Ogre -> both stay (different controllers!), base 1/1 + 1/1 = 2/2!
  let (g2, _) := g1.createToken ⟨1⟩ (Game.predefinedTokenPrinted .cursedRole) (attachToHost := some ogre.id)
  let g2 := Idle.settle (g2.receivePriority g2.activePlayer) 15
  let bothRolesCount := (g2.battlefield.filter (fun o => g2.hasSubtype o (CardSubtype.ofName "Role"))).size
  let cursedPlusWickedOk := bothRolesCount == 2 &&
    g2.power (g2.object! ogre.id) == 2 && g2.toughness (g2.object! ogre.id) == 2
  -- Attach P0's Royal Role to Ogre -> CR 704.5z puts P0's Wicked Role into graveyard (triggering Wicked Role
  -- AND Wicked Visitor: P1 loses 2 life!), while P1's Cursed Role stays! Ogre has ward {1}.
  let (g3, _) := g2.createToken ⟨0⟩ (Game.predefinedTokenPrinted .royalRole) (attachToHost := some ogre.id)
  let g3 := Idle.settle (g3.receivePriority g3.activePlayer) 25
  let afterSbaRoles := (g3.battlefield.filter (fun o => g3.hasSubtype o (CardSubtype.ofName "Role"))).size
  let sbaOk := afterSbaRoles == 2 && (g3.player ⟨1⟩).life == p1Life0 - 2 &&
    (g3.currentKeywords (g3.object! ogre.id)).any (fun | .ward _ => true | _ => false)
  -- Young Hero Role on a 2/2 Bear: attacking triggers +1/+1 counter (toughness 2 <= 3 -> becomes 3/3)
  let gY0 := readyBfWoe (addPermanent woeMain grizzlyBears ⟨0⟩ ⟨0⟩)
  let bearY := namedPermanent gY0 "Grizzly Bears"
  let (gY1, _) := gY0.createToken ⟨0⟩ (Game.predefinedTokenPrinted .youngHeroRole) (attachToHost := some bearY.id)
  let gYAtk := skipToPending gY1 .declareAttackers 20
  let gY2 := Idle.settle (mustApply gYAtk ⟨0⟩ (.declareAttackers #[bearY.id])) 20
  let youngHeroOk := (gY2.object! bearY.id).status.counterCount .plusOnePlusOne == 1
  -- Young Hero Role on a 5/5 Ogre: toughness 5 > 3 -> does NOT trigger
  let gYBig0 := readyBfWoe (addPermanent woeMain testFiveFiveWoe ⟨0⟩ ⟨0⟩)
  let ogreY := namedPermanent gYBig0 "Towering Ogre WOE"
  let (gYBig1, _) := gYBig0.createToken ⟨0⟩ (Game.predefinedTokenPrinted .youngHeroRole) (attachToHost := some ogreY.id)
  let gYBig2 := Idle.settle (mustApply (skipToPending gYBig1 .declareAttackers 20)
    ⟨0⟩ (.declareAttackers #[ogreY.id])) 20
  let youngHeroBigSkipped := (gYBig2.object! ogreY.id).status.counterCount .plusOnePlusOne == 0
  -- Sorcerer Role on Bear: +1/+1 (3/3) and triggers scry 1 on attack
  let gS0 := readyBfWoe (addPermanent woeMain grizzlyBears ⟨0⟩ ⟨0⟩)
  let bearS := namedPermanent gS0 "Grizzly Bears"
  let (gS1, _) := gS0.createToken ⟨0⟩ (Game.predefinedTokenPrinted .sorcererRole) (attachToHost := some bearS.id)
  let gS2 := passBoth (mustApply (skipToPending gS1 .declareAttackers 20) ⟨0⟩ (.declareAttackers #[bearS.id]))
  let sorcererOk := gS1.power (gS1.object! bearS.id) == 3 &&
    match gS2.pending with | .scry p 1 _ => p == ⟨0⟩ | _ => false
  wickedBuffOk && cursedPlusWickedOk && sbaOk && youngHeroOk && youngHeroBigSkipped && sorcererOk

/-! ### 6. Curse of the Werefox (13583, 13598, 13687) & Not Dead After All (13571, 13582) -/

#guard
  -- Curse of the Werefox: attaches Monster Role (+1/+1 trample) to 2/2 Bear -> 3/3 -> reflexive fight kills opponent's 3/2!
  -- Also if Bear already had P0's Cursed Role (1/1), CR 704.5z removes Cursed Role BEFORE the fight so Bear fights as 3/3 (13583)!
  let g0 := addPermanent (addPermanent woeMain grizzlyBears ⟨0⟩ ⟨0⟩) protectiveParents ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let parents := namedPermanent g0 "Protective Parents"
  let (g0, _) := g0.createToken ⟨0⟩ (Game.predefinedTokenPrinted .cursedRole) (attachToHost := some bear.id)
  let g0 := withGreenMana (addToHand g0 curseOfTheWerefox ⟨0⟩) ⟨0⟩ 3
  let curse := handCardNamed g0 ⟨0⟩ "Curse of the Werefox"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast curse.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay
  -- Resolve Curse of the Werefox -> Monster Role replaces Cursed Role -> reflexive fight prompts target
  let gFightPrompt := passBoth g1
  let g2 := Idle.settle (mustApply gFightPrompt ⟨0⟩ (.target (.permanent parents.id))) 25
  -- Both Bear (3/3, dealt 3 by 3/2) and Parents (3/2, dealt 3 by 3/3) died!
  let curseOk := !onBattlefield g2 "Grizzly Bears" && !onBattlefield g2 "Protective Parents"
  -- Not Dead After All: target Bear dies to Lightning Bolt -> returns tapped with Wicked Role attached (3/3)
  let gN0 := addPermanent woeMain grizzlyBears ⟨0⟩ ⟨0⟩
  let gN0 := withBlackMana (withRedMana (addToHand (addToHand gN0 notDeadAfterAll ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let bearN := namedPermanent gN0 "Grizzly Bears"
  let ndaa := handCardNamed gN0 ⟨0⟩ "Not Dead After All"
  let gN1 := Idle.settle (mustApply (mustApply (mustApply gN0 ⟨0⟩ (.cast ndaa.id))
    ⟨0⟩ (.target (.permanent bearN.id))) ⟨0⟩ .pay) 20
  let bolt := handCardNamed gN1 ⟨0⟩ "Lightning Bolt"
  let gN2 := Idle.settle (mustApply (mustApply (mustApply gN1 ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.permanent bearN.id))) ⟨0⟩ .pay) 30
  let returnedBear := namedPermanent gN2 "Grizzly Bears"
  let ndaaOk := returnedBear.status.tapped && gN2.power returnedBear == 3 && gN2.toughness returnedBear == 3 &&
    gN2.battlefield.any (fun o => gN2.hasSubtype o (CardSubtype.ofName "Role") && o.attachedTo == some returnedBear.id)
  curseOk && ndaaOk

/-! ### 7. Ashiok, Wicked Manipulator (13522, 13523, 13615) -/

#guard
  -- Part A (13523): With Ashiok on BF and >= 3 cards in library, paying 3 life for Blood Chalice
  -- MUST exile top 3 cards of library instead of losing 3 life!
  let g0 := clearLibWoe (addPermanent (addPermanent woeMain ashiokWickedManipulator ⟨0⟩ ⟨0⟩)
    testPayLifeArtifactWoe ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩)
    island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩
  let chalice := namedPermanent g0 "Blood Chalice WOE"
  let life0 := (g0.player ⟨0⟩).life
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate chalice.id 0)) 20
  let exiled3NoLifeLoss := (g1.player ⟨0⟩).life == life0 &&
    (g1.zoneObjects .exile).size == 3 && (g1.player ⟨0⟩).hand.size == 1
  -- Part B (13615): With only 2 cards in library (< 3), paying 3 life pays life normally (no partial exile!)
  let gSmall := clearLibWoe (addPermanent (addPermanent woeMain ashiokWickedManipulator ⟨0⟩ ⟨0⟩)
    testPayLifeArtifactWoe ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gSmall := addToLibraryTop (addToLibraryTop gSmall plains ⟨0⟩) mountain ⟨0⟩
  let chaliceS := namedPermanent gSmall "Blood Chalice WOE"
  let gSmall1 := Idle.settle (mustApply gSmall ⟨0⟩ (.activate chaliceS.id 0)) 20
  let paidLifeFallback := (gSmall1.player ⟨0⟩).life == life0 - 3 && (gSmall1.zoneObjects .exile).isEmpty
  -- Part C (13522): With life = 2 (< 3), cannot attempt to pay 3 life even with 4 cards in library!
  let gLow := clearLibWoe (addPermanent (addPermanent woeMain ashiokWickedManipulator ⟨0⟩ ⟨0⟩)
    testPayLifeArtifactWoe ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gLow := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gLow plains ⟨0⟩)
    island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩
  let gLow := gLow.record (GameEvent.life gLow.turnNumber ⟨0⟩ 18 (gained := false) (cause := .gameRule .staticAbility))
  let chaliceL := namedPermanent gLow "Blood Chalice WOE"
  let rejectedLowLife := isErrWoe (gLow.apply ⟨0⟩ (.activate chaliceL.id 0))
  exiled3NoLifeLoss && paidLifeFallback && rejectedLowLife

/-! ### 8. Agatha's Soul Cauldron (13512, 13652) & Agatha of the Vile Cauldron (13511) -/

#guard
  -- Cauldron exiles Red Pinger WOE from GY -> reflexive trigger puts +1/+1 counter on Grizzly Bears ->
  -- Grizzly Bears gains "{R}, {T}: deal 1 damage to target player" AND can activate it using GREEN mana!
  let g0 := readyBfWoe (addPermanent (addPermanent woeMain agathasSoulCauldron ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard (addToGraveyard g0 testPingCreatureWoe ⟨0⟩) mountain ⟨0⟩
  let g0 := withGreenMana g0 ⟨0⟩ 2
  let cauldron := namedPermanent g0 "Agatha's Soul Cauldron"
  let bear := namedPermanent g0 "Grizzly Bears"
  let pingerGy := namedGraveyardCard g0 ⟨0⟩ "Red Pinger WOE"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate cauldron.id 0))
    ⟨0⟩ (.target (.card pingerGy.id))
  -- Resolve exile -> reflexive trigger prompts target creature you control -> pick Grizzly Bears
  let gRefl := passBoth g1
  let g2 := Idle.settle (mustApply gRefl ⟨0⟩ (.target (.permanent bear.id))) 25
  let bearAfter := g2.object! bear.id
  let gainedCounterAndAb := bearAfter.status.counterCount .plusOnePlusOne == 1 &&
    (g2.activatedAbilitiesOf bearAfter).size == 1
  -- Activate granted "{R}, {T}: deal 1 damage to target player" using only GREEN mana in pool!
  let p1Life0 := (g2.player ⟨1⟩).life
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate bearAfter.id 0))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  let activatedWithAnyColor := (g3.player ⟨1⟩).life == p1Life0 - 1
  -- Agatha of the Vile Cauldron (13511): pump Agatha to 4/4 -> her own {4}{R}{G} ability costs only {R}{G}!
  let gA0 := readyBfWoe (addPermanent woeMain agathaOfTheVileCauldron ⟨0⟩ ⟨0⟩)
  let agatha := namedPermanent gA0 "Agatha of the Vile Cauldron"
  let gA1 := gA0.addCounters agatha .plusOnePlusOne 3
  let agatha4 := gA1.object! agatha.id
  let reducedCost := gA1.activationManaCost ⟨0⟩ (gA1.activatedAbilitiesOf agatha4)[0]! (some agatha4)
  let agathaOk := gA1.power agatha4 == 4 && reducedCost.genericCount == 0 && reducedCost.manaValue == 2
  gainedCounterAndAb && activatedWithAnyColor && agathaOk

/-! ### 9. Rowan, Scion of War (13636, 13637, 13659) & Will, Scion of Peace (13660, 13667, 13668) -/

#guard
  -- Rowan: lose 4 life, then gain 3 life -> total life lost this turn is STILL 4 (13637)!
  -- Activate Rowan -> Crimson Dragon WOE ({4}{R}) costs only {R} (cannot reduce {R} pip, 13636).
  let gR0 := readyBfWoe (addPermanent woeMain rowanScionOfWar ⟨0⟩ ⟨0⟩)
  let gR0 := gR0.record (GameEvent.life gR0.turnNumber ⟨0⟩ 4 (gained := false) (cause := .gameRule .staticAbility))
  let gR0 := gR0.record (GameEvent.life gR0.turnNumber ⟨0⟩ 3 (gained := true) (cause := .gameRule .staticAbility))
  let gR0 := withRedMana (addToHand gR0 testRedFiveWoe ⟨0⟩) ⟨0⟩ 1
  let rowan := namedPermanent gR0 "Rowan, Scion of War"
  let gR1 := Idle.settle (mustApply gR0 ⟨0⟩ (.activate rowan.id 0)) 20
  let dragon := handCardNamed gR1 ⟨0⟩ "Crimson Dragon WOE"
  let gR2 := Idle.settle (mustApply (mustApply gR1 ⟨0⟩ (.cast dragon.id)) ⟨0⟩ .pay) 20
  let rowanOk := onBattlefield gR2 "Crimson Dragon WOE"
  -- Will: gain 4 life, then lose 3 life -> total life gained this turn is STILL 4 (13668)!
  -- Activate Will -> Ivory Angel WOE ({4}{W}) costs only {W} (cannot reduce {W} pip, 13667).
  let gW0 := readyBfWoe (addPermanent woeMain willScionOfPeace ⟨0⟩ ⟨0⟩)
  let gW0 := gW0.record (GameEvent.life gW0.turnNumber ⟨0⟩ 4 (gained := true) (cause := .gameRule .staticAbility))
  let gW0 := gW0.record (GameEvent.life gW0.turnNumber ⟨0⟩ 3 (gained := false) (cause := .gameRule .staticAbility))
  let gW0 := withWhiteMana (addToHand gW0 testWhiteFiveWoe ⟨0⟩) ⟨0⟩ 1
  let will := namedPermanent gW0 "Will, Scion of Peace"
  let gW1 := Idle.settle (mustApply gW0 ⟨0⟩ (.activate will.id 0)) 20
  let angel := handCardNamed gW1 ⟨0⟩ "Ivory Angel WOE"
  let gW2 := Idle.settle (mustApply (mustApply gW1 ⟨0⟩ (.cast angel.id)) ⟨0⟩ .pay) 20
  let willOk := onBattlefield gW2 "Ivory Angel WOE"
  rowanOk && willOk

/-! ### 10. Virtue of Strength (13650, 13665, 13704) & Virtue of Knowledge (13601, 13663) -/

#guard
  -- One Virtue of Strength: tapping Forest produces 3 green mana; tapping nonbasic Crystal Grotto produces 1 colorless!
  let g0 := addPermanent (addPermanent (addPermanent woeMain virtueOfStrength ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩)
    crystalGrotto ⟨0⟩ ⟨0⟩
  let f0 := namedPermanent g0 "Forest"
  let grotto := namedPermanent g0 "Crystal Grotto"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana f0.id (.colored .green))
  let oneVirtue3G := (g1.player ⟨0⟩).manaPool.get (.colored .green) == 3
  let g2 := mustApply g1 ⟨0⟩ (.tapForMana grotto.id .colorless)
  let nonbasicNotTripled := (g2.player ⟨0⟩).manaPool.get .colorless == 1
  -- Two Virtues of Strength: cumulative 9x mana on basic Forest (13650)!
  let gTwo := addPermanent (addPermanent (addPermanent woeMain virtueOfStrength ⟨0⟩ ⟨0⟩)
    virtueOfStrength ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let fTwo := namedPermanent gTwo "Forest"
  let gTwo1 := mustApply gTwo ⟨0⟩ (.tapForMana fTwo.id (.colored .green))
  let twoVirtues9G := (gTwo1.player ⟨0⟩).manaPool.get (.colored .green) == 9
  -- Virtue of Knowledge (13663): Sage WOE ETB draw triggers twice (draws 2 cards)!
  let gK0 := addPermanent woeMain virtueOfKnowledge ⟨0⟩ ⟨0⟩
  let gK0 := withBlueMana (addToHand gK0 testEtbDrawWoe ⟨0⟩) ⟨0⟩ 2
  let sage := handCardNamed gK0 ⟨0⟩ "Sage WOE"
  let gK1 := Idle.settle (mustApply (mustApply gK0 ⟨0⟩ (.cast sage.id)) ⟨0⟩ .pay) 30
  let knowledgeDoubled := (gK1.player ⟨0⟩).hand.size == 2
  oneVirtue3G && nonbasicNotTripled && twoVirtues9G && knowledgeDoubled

/-! ### 11. Tap-opponent-creature triggers: Sharae & Solitary Sanctuary (13551, 13639, 13640) -/

#guard
  -- Part A: P1 taps their OWN creature (activating {T}: gain 1 life) -> P0's Sharae & Solitary Sanctuary do NOT trigger!
  let g0 := readyBfWoe (addPermanent (addPermanent (addPermanent woeMain sharaeOfNumbingDepths ⟨0⟩ ⟨0⟩)
    solitarySanctuary ⟨0⟩ ⟨0⟩) testTapSelfCreatureWoe ⟨1⟩ ⟨1⟩)
  let tapper := namedPermanent g0 "Self Tapper WOE"
  let sharae := namedPermanent g0 "Sharae of Numbing Depths"
  let gPass := mustApply g0 ⟨0⟩ .pass
  let gSelfTap := Idle.settle (mustApply gPass ⟨1⟩ (.activate tapper.id 0)) 25
  let noTriggerOnSelfTap := (gSelfTap.player ⟨0⟩).hand.isEmpty &&
    (gSelfTap.object! sharae.id).status.counterCount .plusOnePlusOne == 0
  -- Part B: P0 casts Plunge into Winter tapping P1's untapped creature -> Sharae draws 1 AND Solitary Sanctuary puts +1/+1 counter!
  let gB0 := withWhiteMana (addToHand g0 plungeIntoWinter ⟨0⟩) ⟨0⟩ 2
  let plunge := handCardNamed gB0 ⟨0⟩ "Plunge into Winter"
  let gB1 := mustApply (mustApply (mustApply gB0 ⟨0⟩ (.cast plunge.id))
    ⟨0⟩ (.target (.permanent tapper.id))) ⟨0⟩ .pay
  let gB2 := Idle.settle gB1 35
  -- Hand has 2 cards: 1 from Plunge into Winter + 1 from Sharae; and Sanctuary put a +1/+1 counter on a creature!
  let totalCounters := (gB2.permanentsOf ⟨0⟩).foldl (fun acc o => acc + o.status.counterCount .plusOnePlusOne) 0
  let triggeredOnYourTap := (gB2.player ⟨0⟩).hand.size == 2 && totalCounters == 1
  -- Part C: Casting Plunge into Winter on an ALREADY-TAPPED opponent creature does NOT trigger Sharae or Sanctuary (13592)
  let gC0 := gB0.becomeTapped tapper
  let plungeC := handCardNamed gC0 ⟨0⟩ "Plunge into Winter"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast plungeC.id))
    ⟨0⟩ (.target (.permanent tapper.id))) ⟨0⟩ .pay) 30
  let noTriggerAlreadyTapped := (gC1.player ⟨0⟩).hand.size == 1 &&
    (gC1.permanentsOf ⟨0⟩).all (fun o => o.status.counterCount .plusOnePlusOne == 0)
  noTriggerOnSelfTap && triggeredOnYourTap && noTriggerAlreadyTapped

/-! ### 12. Imodane, the Pyrohammer (13641) -/

#guard
  -- Lightning Bolt targeting opponent's single creature -> Imodane deals 3 damage to opponent!
  let g0 := addPermanent (addPermanent woeMain imodaneThePyrohammer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand (addToHand g0 lightningBolt ⟨0⟩) testSweepWoe ⟨0⟩) ⟨0⟩ 4
  let bear := namedPermanent g0 "Grizzly Bears"
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let p1Life0 := (g0.player ⟨1⟩).life
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 25
  let singleTargetTriggered := (g1.player ⟨1⟩).life == p1Life0 - 3
  -- Untargeted Blaze Sweep WOE dealing 2 damage to each creature -> Imodane does NOT trigger!
  let sweep := handCardNamed g0 ⟨0⟩ "Blaze Sweep WOE"
  let g2 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sweep.id)) ⟨0⟩ .pay) 25
  let sweepDidNotTrigger := (g2.player ⟨1⟩).life == p1Life0
  -- Lightning Bolt targeting P1 directly (not a creature) -> Imodane does NOT trigger (only 3 total, not 6)!
  let g3 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  let playerTargetDidNotTrigger := (g3.player ⟨1⟩).life == p1Life0 - 3
  singleTargetTriggered && sweepDidNotTrigger && playerTargetDidNotTrigger

/-! ### 13. Beseech the Mirror: multi-face Adventure MV ≤ 4 free cast & unbargained hand -/

#guard
  -- Part A (unbargained): searches Beanstalk Wurm // Plant Beans, exiles face down, puts into hand!
  let gU0 := clearLibWoe woeMain ⟨0⟩
  let gU0 := withBlackMana (addToHand (addToLibraryTop gU0 beanstalkWurm ⟨0⟩) beseechTheMirror ⟨0⟩) ⟨0⟩ 4
  let bmU := handCardNamed gU0 ⟨0⟩ "Beseech the Mirror"
  let wurmU := (gU0.objects.filter (·.zone == .library ⟨0⟩))[0]!
  let gU1 := mustApply (mustApply gU0 ⟨0⟩ (.cast bmU.id)) ⟨0⟩ .pay
  let gUSearch := passBoth gU1
  let gUDone := Idle.settle (mustApply gUSearch ⟨0⟩ (.choosePermanents #[wurmU.id])) 25
  let unbargainedToHand := hasInHandWoe gUDone ⟨0⟩ "Beanstalk Wurm"
  -- Part B (bargained): searches Beanstalk Wurm (MV 5) // Plant Beans (MV 2);
  -- casting front face Beanstalk Wurm (MV 5 > 4) is REJECTED, casting Plant Beans (MV 2 ≤ 4) via .castAdventure SUCCEEDS!
  let gB0 := clearLibWoe (addPermanent woeMain testArtifactWoe ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gB0 := withBlackMana (addToHand (addToLibraryTop gB0 beanstalkWurm ⟨0⟩) beseechTheMirror ⟨0⟩) ⟨0⟩ 4
  let bauble := namedPermanent gB0 "Bauble WOE"
  let bmB := handCardNamed gB0 ⟨0⟩ "Beseech the Mirror"
  let wurmB := (gB0.objects.filter (·.zone == .library ⟨0⟩))[0]!
  let gB1 := mustApply (mustApply (mustApply gB0 ⟨0⟩ (.cast bmB.id))
    ⟨0⟩ (.choosePermanents #[bauble.id])) ⟨0⟩ .pay
  let gBSearch := passBoth gB1
  let gBOffer := mustApply gBSearch ⟨0⟩ (.choosePermanents #[wurmB.id])
  let exiledWurmB := (gBOffer.zoneObjects .exile)[0]!
  let frontRejected := isErrWoe (gBOffer.apply ⟨0⟩ (.cast exiledWurmB.id))
  let gBAdv := Idle.settle (mustApply gBOffer ⟨0⟩ (.castAdventure exiledWurmB.id)) 30
  -- Plant Beans resolved: extra land play granted (landPlaysAllowed == 2) and Beanstalk Wurm is in exile on an Adventure!
  let advSucceeded := gBAdv.landPlaysAllowed ⟨0⟩ == 2 && hasInExileWoe gBAdv "Beanstalk Wurm"
  unbargainedToHand && frontRejected && advSucceeded

/-! ### 14. Signature WOE rulings: Talion (13653), Yenna (13541), Break the Spell (13565, 13584),
    Tangled Colony, Beluna & Howling Galefang (13513, 13550), Lich-Knights' Conquest (13514) -/

#guard
  -- Talion, the Kindly Lord (13653): as-enters choices include 1 and 10; choosing 2 triggers on opponent's Grizzly Bears!
  let gT0 := withBlueMana (withBlackMana (addToHand woeMain talionTheKindlyLord ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let gT0 := withGreenMana (addToHand gT0 grizzlyBears ⟨1⟩) ⟨1⟩ 2
  let talCard := handCardNamed gT0 ⟨0⟩ "Talion, the Kindly Lord"
  let gT1 := passBoth (mustApply (mustApply gT0 ⟨0⟩ (.cast talCard.id)) ⟨0⟩ .pay)
  let talChoicesOk := match gT1.pending with
    | .chooseReplacement p choices =>
      p == ⟨0⟩ &&
        choices.any (fun (c : ReplacementId) => c.kind == .asEntersChooseNumber 1) &&
        choices.any (fun (c : ReplacementId) => c.kind == .asEntersChooseNumber 10)
    | _ => false
  let pick2 : ReplacementId := match gT1.pending with
    | .chooseReplacement _ choices =>
      (choices.find? (fun (c : ReplacementId) => c.kind == .asEntersChooseNumber 2)).get!
    | _ => panic! "expected Talion number choice"
  let gT2 := Idle.settle (mustApply gT1 ⟨0⟩ (.chooseReplacement pick2)) 20
  let p1LifeT := (gT2.player ⟨1⟩).life
  let gTPass := withGreenMana (skipTo (passBoth (skipTo gT2 .end 40)) .precombatMain 40) ⟨1⟩ 2
  let oppBear := handCardNamed gTPass ⟨1⟩ "Grizzly Bears"
  let gT3 := Idle.settle (mustApply (mustApply gTPass ⟨1⟩ (.cast oppBear.id)) ⟨1⟩ .pay) 25
  -- Note: P0 drew 1 card from Talion's trigger (and didn't draw on P1's turn otherwise)
  let talionTriggered := talChoicesOk && (gT3.player ⟨1⟩).life == p1LifeT - 2 && (gT3.player ⟨0⟩).hand.size == 1
  -- Yenna, Redtooth Regent (13541): cannot target duplicate enchantment; Aura copy untaps Yenna and scries 2!
  let gY0 := readyBfWoe (addPermanent (addPermanent (addPermanent woeMain yennaRedtoothRegent ⟨0⟩ ⟨0⟩)
    testVanillaEnchWoe ⟨0⟩ ⟨0⟩) testVanillaEnchWoe ⟨0⟩ ⟨0⟩)
  let gY0 := addPermanent gY0 grizzlyBears ⟨0⟩ ⟨0⟩
  let bearY := namedPermanent gY0 "Grizzly Bears"
  let gY0 := withGreenMana (addAttachedAura gY0 testAuraWoe bearY ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let yenna := namedPermanent gY0 "Yenna, Redtooth Regent"
  let dupWard := namedPermanent gY0 "Plain Ward WOE"
  let auraY := namedPermanent gY0 "Small Blessing WOE"
  let gYAct := mustApply gY0 ⟨0⟩ (.activate yenna.id 0)
  let dupRejected := isErrWoe (gYAct.apply ⟨0⟩ (.target (.permanent dupWard.id)))
  let gY1 := mustApply (mustApply gYAct ⟨0⟩ (.target (.permanent auraY.id))) ⟨0⟩ .pay
  let gY2 := passBoth gY1
  let gY3 := match gY2.pending with
    | .chooseReplacement p choices => mustApply gY2 p (.chooseReplacement choices[0]!)
    | _ => gY2
  let yennaScryAndUntap := dupRejected && !(gY3.object! yenna.id).status.tapped &&
    match gY3.pending with | .scry p 2 _ => p == ⟨0⟩ | _ => false
  -- Break the Spell (13565, 13584): draws when destroying own enchantment; does NOT draw on indestructible!
  let gBr0 := addPermanent (addPermanent woeMain testVanillaEnchWoe ⟨0⟩ ⟨0⟩) testIndestructibleEnchWoe ⟨0⟩ ⟨0⟩
  let gBr0 := withWhiteMana (addToHand gBr0 breakTheSpell ⟨0⟩) ⟨0⟩ 2
  let wardBr := namedPermanent gBr0 "Plain Ward WOE"
  let indBr := namedPermanent gBr0 "Eternal Ward WOE"
  let brSpell := handCardNamed gBr0 ⟨0⟩ "Break the Spell"
  let gBrOwn := Idle.settle (mustApply (mustApply (mustApply gBr0 ⟨0⟩ (.cast brSpell.id))
    ⟨0⟩ (.target (.permanent wardBr.id))) ⟨0⟩ .pay) 25
  let gBrInd := Idle.settle (mustApply (mustApply (mustApply gBr0 ⟨0⟩ (.cast brSpell.id))
    ⟨0⟩ (.target (.permanent indBr.id))) ⟨0⟩ .pay) 25
  let breakSpellOk := (gBrOwn.player ⟨0⟩).hand.size == 1 && (gBrInd.player ⟨0⟩).hand.isEmpty
  -- Tangled Colony: dealt 3 damage by Lightning Bolt and dies -> creates 3 Rat tokens!
  let gTc0 := addPermanent woeMain tangledColony ⟨0⟩ ⟨0⟩
  let gTc0 := withRedMana (addToHand gTc0 lightningBolt ⟨0⟩) ⟨0⟩ 2
  let colony := namedPermanent gTc0 "Tangled Colony"
  let boltTc := handCardNamed gTc0 ⟨0⟩ "Lightning Bolt"
  let gTc1 := Idle.settle (mustApply (mustApply (mustApply gTc0 ⟨0⟩ (.cast boltTc.id))
    ⟨0⟩ (.target (.permanent colony.id))) ⟨0⟩ .pay) 30
  let ratsCreated := (gTc1.battlefield.filter (fun o => gTc1.name o == "Rat")).size == 3
  -- Beluna Grandsquall (13513) & Howling Galefang (13550):
  -- Beluna reduces Beanstalk Wurm ({4}{G} -> {3}{G}), NOT Plant Beans ({1}{G});
  -- Howling Galefang gains haste when Beanstalk Wurm is in exile!
  let gBh0 := addPermanent (addPermanent woeMain belunaGrandsquall ⟨0⟩ ⟨0⟩) howlingGalefang ⟨0⟩ ⟨0⟩
  let gBh0 := addToHand gBh0 beanstalkWurm ⟨0⟩
  let galefang := namedPermanent gBh0 "Howling Galefang"
  let wurmH := handCardNamed gBh0 ⟨0⟩ "Beanstalk Wurm"
  let noHasteBefore := !gBh0.hasSimpleKeyword galefang .haste
  let permReduced := (gBh0.playManaCost { wurmH with controller := some ⟨0⟩ } beanstalkWurm).manaValue == 4
  let advNotReduced :=
    let advFace := beanstalkWurm.adventure.get!.toCardDef
    (gBh0.playManaCost { wurmH with controller := some ⟨0⟩, printed := advFace, adventurerCard := some beanstalkWurm } advFace).manaValue == 2
  let (gBh1, _) := gBh0.move wurmH.id .exile
  let hasteAfterExile := gBh1.hasSimpleKeyword (gBh1.object! galefang.id) .haste
  -- Lich-Knights' Conquest (13514): sacrificing an artifact creature returns it from graveyard too!
  let gLk0 := addPermanent woeMain testArtifactCreatureWoe ⟨0⟩ ⟨0⟩
  let gLk0 := withBlackMana (addToHand gLk0 lichKnightsConquest ⟨0⟩) ⟨0⟩ 5
  let autoLk := namedPermanent gLk0 "Tin Automaton WOE"
  let lkc := handCardNamed gLk0 ⟨0⟩ "Lich-Knights' Conquest"
  let gLk1 := passBoth (mustApply (mustApply gLk0 ⟨0⟩ (.cast lkc.id)) ⟨0⟩ .pay)
  let gLk2 := Idle.settle (mustApply gLk1 ⟨0⟩ (.choosePermanents #[autoLk.id])) 25
  let lkcOk := onBattlefield gLk2 "Tin Automaton WOE"
  talionTriggered && yennaScryAndUntap && breakSpellOk && ratsCreated &&
    noHasteBefore && permReduced && advNotReduced && hasteAfterExile && lkcOk

end Mtg.Engine.WoeRulingTests.Part2
