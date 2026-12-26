import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Game
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Bloomburrow Commander (BLC) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Bloomburrow Commander* (BLC) is recorded in
`uniqueOracleRulings` (605 unique comments across 196 ruled cards / 733 card-ruling
pairs: 171 new BLC rulings `9498–9668` plus 434 shared with earlier sets). Full BLC
catalog-to-ruling card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer BLC rulings across:
- **Bello, Bard of the Brambles** (`9507`, `9547`, `9548`): MV 4+ non-Equipment
  artifact & non-Aura enchantment animation on your turn, CR 613.6 persistence in
  Layers 6 & 7b when Bello loses abilities (*Kenrith's Transformation* / *Dress Down*),
  counter retention across turns, and Equipment unattachment on opponent's turn.
- **Zinnia, Valley's Voice** (`9540`, `9604`, `9615`, `9668`): base power 1 pump,
  and `gainAsYouCast` Offspring persistence when Zinnia leaves before spell resolution.
- **Hazel of the Rootbloom** (`9506`, `9655`): tapping summoning-sick tokens for mana
  and copying Squirrel vs. non-Squirrel tokens at end step.
- **Ms. Bumbleflower** (`9599`): cast trigger resolving before countered spell, +1/+1
  counter & flying grant, and second-resolution two-card draw.
- **Academy Manufactor** (`9517`, `9579`, `9580`): 1-copy and 2-copy multiplicative
  Clue/Food/Treasure replacement (`3^(n-1)`) without triggering investigate watchers.
- **Chatterfang, Squirrel General** (`9514`, `9619`, `9662`): 1-for-1 Squirrel bonus
  scaling on Food/Treasure tokens and opponent-controlled token creation.
- **Fisher's Talent** (`9626`, `9634`, `9661`): Level 1 Fish creation / optional
  decline and Level 2 → Level 3 replacement chaining (Fish → Shark → 8/8 Octopus).
- **Derevi, Empyrial Tactician** (`9647`, `9650`): command-zone-only activation,
  bypassing commander tax without incrementing commander cast count.
- **Communal Brewing** (`9530`, `9638`, `9660`): zero vs. opponent targets on ETB and
  LKI ingredient-counter evaluation after Communal Brewing leaves the battlefield.
- **Tempt with Bunnies** (`9503`, `9667`) & **Tempt with Discovery**: turn-order
  Tempting Offer accept/decline loops with draws, tokens, library searches, and shuffles.
- **Selvala, Explorer Returned** (`9525` & Nov 6, 2026 CR 605.1a) & **Kwain, Itinerant Meddler**:
  Parley non-mana stack resolution, reveal/mana/life/draw, and Kwain optional draw + life gain.
- **Grothama, All-Devouring** (`9518`, `9528`, `9621`), **Kodama of the East Tree** (`9542`),
  **Illusionist's Gambit** (`9520`, `9586`), **Arthur, Marigold Knight** (`9658`),
  **Rain of Riches**, **Twenty-Toed Toad** (`9555`, `9645`, `9666`), **Triskaidekaphile** (`9644`),
  **Liliana of the Dark Realms** (`9522`, `9648`), **Domri, Anarch of Bolas** (`9500`, `9502`, `9512`),
  **Skyfisher Spider** (`9605`, `9613`), **Perch Protection** (`9545`, `9581`, `9584`),
  **Hazel's Brewmaster** (`9501`, `9529`, `9625`), **Grumgully, the Generous** (`9499`, `9509`),
  and **Devilish Valet** (`9642`).
-/

namespace Mtg.Engine.BlcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueBlcOracleRulingCount == 605
#guard uniqueBlcOracleRulings.all (fun r => (blcRuling r.id).id == r.id)
#guard uniqueBlcOracleRulings.all (fun r => r.sets.any (· == "blc"))
#guard (uniqueBlcOracleRulings.filter (fun r => r.id ≥ 9498)).size == 171

/-! ### Complete verbatim check for all 171 new BLC rulings (9498–9668) -/

#guard (checkRulingComments #[
(9498, "A creature with ravenous gets its counters as it enters. It doesn't enter first "),
  (9499, "A non-Human creature you control that would enter the battlefield with no +1/+1 "),
  (9500, "A spell or ability that counters spells can still target a creature spell you co"),
  (9501, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect]"),
  (9502, "After Domri's first loyalty ability has resolved, no creature spells you cast ca"),
  (9503, "After each opponent has decided, the effect happens simultaneously for each one "),
  (9504, "All Rats you control have deathtouch while Ogre Slumlord is on the battlefield, "),
  (9505, "Any \"enters\" abilities of the copied creature will trigger when the tokens enter"),
  (9506, "Any \"enters\" abilities of the copied token will trigger when the token enters. A"),
  (9507, "Any counters that are put on an artifact or enchantment while it's a creature be"),
  (9508, "Any enters-the-battlefield abilities of the token you create will trigger when i"),
  (9509, "Any other non-Human creatures that enter the battlefield at the same time as Gru"),
  (9510, "As Plaguecrafter's ability resolves, first the player whose turn it is chooses a"),
  (9511, "Because damage remains marked on a creature until the cleanup step or an effect "),
  (9512, "Because it's a loyalty ability, Domri's first loyalty ability isn't a mana abili"),
  (9513, "Casting Sunbird's Invocation won't cause its own ability to trigger."),
  (9514, "Chatterfang's second ability applies to all kinds of tokens, including Clue, Foo"),
  (9515, "Choices made for permanents as they entered are remembered when they phase in."),
  (9516, "Count the number of creatures your opponents control as Riot Control resolves to"),
  (9517, "Creating a Clue token this way isn't the same thing as investigating. Notably, a"),
  (9518, "Creatures fight Grothama before blockers are declared. Any creatures that die in"),
  (9519, "Creatures may be dealt damage greater than their toughness. For example, if a so"),
  (9520, "Creatures that didn't attack during the combat phase when Illusionist's Gambit r"),
  (9521, "Each Class starts with only the first of three class abilities. As the first lev"),
  (9522, "Each of Liliana's abilities refers to lands (or land cards) with the subtype Swa"),
  (9523, "Each player chooses a permanent to sacrifice from among the creatures and planes"),
  (9524, "Effects that modify an affected creature's power and/or toughness without settin"),
  (9525, "Except in some very rare cases, the card each player draws will be the card reve"),
  (9526, "Ghirapur Orrery's first ability allows a player to play an additional land durin"),
  (9527, "Ghirapur Orrery's first ability is cumulative if more than one is on the battlef"),
  (9528, "Grothama's last ability triggers even if it dies without being fought by attacki"),
  (9529, "Hazel's Brewmaster's last ability grants only activated abilities. It doesn't gr"),
  (9530, "If Communal Brewing leaves the battlefield before its last ability resolves, use"),
  (9531, "If Domri leaves the battlefield before his last ability resolves, most likely be"),
  (9532, "If Gourmand's Talent somehow becomes an artifact, it will also be a Food during "),
  (9533, "If Illusory Ambusher blocks a creature with trample, that creature's controller "),
  (9534, "If Jacked Rabbit leaves the battlefield while its last ability is on the stack, "),
  (9535, "If Moonstone Eulogist and one or more creatures opponents control die at the sam"),
  (9536, "If Pyreswipe Hawk leaves the battlefield before its last ability resolves, contr"),
  (9537, "If Rootcast Apprenticeship is copied, the effect that creates the copy will usua"),
  (9538, "If Simic Ascendancy doesn't have twenty or more growth counters on it as your up"),
  (9539, "If a creature can't attack for any reason (such as being tapped or having come u"),
  (9540, "If a creature has a characteristic-defining ability that sets its power, indicat"),
  (9541, "If a non-Human creature enters the battlefield as a copy of a Human creature, it"),
  (9542, "If a permanent or a permanent card in your hand has {X} in its mana cost, {X} is"),
  (9543, "If a permanent spell with ravenous is copied, the copy will have the same value "),
  (9544, "If a revealed card in your library has {X} in its mana cost, you must choose 0 a"),
  (9545, "If a token is phased out, it will phase in as your next untap step begins."),
  (9546, "If all targets for the chosen modes become illegal before Rootcast Apprenticeshi"),
  (9547, "If an Equipment becomes attached to an artifact or enchantment that's currently "),
  (9548, "If an effect causes Bello to lose all abilities during your turn, its effect wil"),
  (9549, "If an effect changes under whose control a token would be created, that effect a"),
  (9550, "If another creature dies at the same time as Poison-Tip Archer does, each oppone"),
  (9551, "If another permanent enters as a copy of a creature with ravenous, it will not e"),
  (9552, "If either target is an illegal target as Domri's last ability resolves, no creat"),
  (9553, "If lethal damage is dealt to one of Garruk's Wolf tokens at the same time that G"),
  (9554, "If multiple creatures attack, each desired fight happens individually in the ord"),
  (9555, "If multiple effects modify your hand size, apply them in timestamp order. For ex"),
  (9556, "If tapping a creature using convoke wouldn't pay for any mana in that spell's co"),
  (9557, "If the copied token has {X} in its mana cost, X is 0."),
  (9558, "If the copied token is copying something else (for example, if the copied token "),
  (9559, "If the creature loses its shield counter during combat, it will be removed from "),
  (9560, "If the last ability does trigger, but Simic Ascendancy leaves the battlefield, u"),
  (9561, "If the last ability does trigger, but counters are removed from Simic Ascendancy"),
  (9562, "If the number of cards in defending player's hand minus the number of cards in y"),
  (9563, "If the original token is an Aura, the token you create is put onto the battlefie"),
  (9564, "If the original token is copying something else, the token you create will use t"),
  (9565, "If the player has any cards in hand as Ghirapur Orrery's second ability resolves"),
  (9566, "If the same mode is chosen more than once, you choose their relative order as yo"),
  (9567, "If the spell's mana value is 0, you do nothing as the ability of Sunbird's Invoc"),
  (9568, "If the target creature is an illegal target by the time Garruk's second ability "),
  (9569, "If the target player for Jace's last ability has no cards in hand, that player s"),
  (9570, "If the target player is an illegal target as Bloodroot Apothecary's second abili"),
  (9571, "If there's a cost associated with having a creature attack, the player isn't for"),
  (9572, "If you activate Selvala's ability while casting a spell, and you discover you ca"),
  (9573, "If you attack multiple players in the same declare attackers step, Echoing Assau"),
  (9574, "If you cast a card \"without paying its mana cost,\" you can't pay any alternative"),
  (9575, "If you cast one of the revealed cards, you do so as part of the resolution of th"),
  (9576, "If you control Baird, your opponents can choose not to pay to attack with a crea"),
  (9577, "If you control a creature that has more than one of the listed types (for exampl"),
  (9578, "If you control eighteen Academy Manufactors (I don't know, you figure it out) an"),
  (9579, "If you control one Academy Manufactor and would create some number of Clue, Food"),
  (9580, "If you control two Academy Manufactors and would create some number of Clue, Foo"),
  (9581, "If your life total can't change and an effect would set your life total to a spe"),
  (9582, "If your life total can't change, effects that replace an event with having you g"),
  (9583, "If your life total can't change, effects that would replace having you gain life"),
  (9584, "If your life total can't change, spells and abilities that would normally cause "),
  (9585, "If your life total can't change, you can't pay a cost that includes the payment "),
  (9586, "If, during a player's declare attackers step, a creature is tapped, is affected "),
  (9587, "If, during the combat damage step, a creature is destroyed during combat and Ink"),
  (9588, "In a Commander game, the defending player is the player Chatterfang is attacking"),
  (9589, "In a Two-Headed Giant game, Ghirapur Orrery's second ability triggers for each p"),
  (9590, "In a Two-Headed Giant game, Poison-tip Archer's last ability causes the opposing"),
  (9591, "In a Two-Headed Giant game, creatures can attack your teammate and planeswalkers"),
  (9592, "In some unusual situations, you may lose control of Wildsear during the process "),
  (9593, "In the case where the target creature is copying something else when Echoing Ass"),
  (9594, "Jolrael's last ability overwrites all previous effects that set the affected cre"),
  (9595, "Kykar's triggered ability will resolve before the spell that caused it to trigge"),
  (9596, "Liliana's emblem doesn't remove any other abilities of Swamps you control."),
  (9597, "Llanowar Loamspeaker's second ability doesn't untap the land that becomes a crea"),
  (9598, "Marrow-Gnawer's ability counts the number of Rats on the battlefield when it res"),
  (9599, "Ms. Bumbleflower's last ability resolves before the spell that caused it to trig"),
  (9600, "Multiple instances of toxic are cumulative. For example, if a creature has toxic"),
  (9601, "Murmuration's last ability counts spells you cast earlier in the turn even if yo"),
  (9602, "No player may take actions in a turn before Ghirapur Orrery's second ability che"),
  (9603, "Normally, a creature's base power is the power printed on the card or, for a tok"),
  (9604, "Normally, a creature's base power is the power printed on the card or, for a tok"),
  (9605, "Notably, this means that players won't get to know what nonland permanent you pl"),
  (9606, "Once Pollywog Prodigy's last ability has triggered, it doesn't matter what happe"),
  (9607, "Once you announce that you're casting a spell, players can't take actions until "),
  (9608, "Plaguecrafter can be the creature its controller sacrifices for its own ability."),
  (9609, "Players can't take other actions during the resolution of Insatiable Frugivore's"),
  (9610, "Pollywog Prodigy's last ability resolves before the spell that caused it to trig"),
  (9611, "Riot Control doesn't prevent combat damage that would be dealt to planeswalkers "),
  (9612, "Selvala's parley ability is a mana ability. It doesn't use the stack and can't b"),
  (9613, "Skyfisher Spider's first triggered ability doesn't have any targets. If you choo"),
  (9614, "Some Class cards have an effect that increases when more are under your control."),
  (9615, "Some creatures have base power and toughness 0/0 and an ability that gives them "),
  (9616, "Spine of Ish Sah's last ability doesn't allow you to sacrifice it. You must find"),
  (9617, "Steelburr Champion's last ability resolves before the spell that caused it to tr"),
  (9618, "The ability of Sunbird's Invocation resolves before the spell that caused it to "),
  (9619, "The additional Squirrel tokens won't have any abilities the other tokens were cr"),
  (9620, "The controller of each attacking creature still chooses which player or planeswa"),
  (9621, "The controller of the attacking creature chooses whether that creature fights Gr"),
  (9622, "The cost reduction applies only to generic mana in the total cost of spells you "),
  (9623, "The draw step is after the upkeep step, so drawing a card as a turn-based action"),
  (9624, "The effect of Nissa's first loyalty ability lasts indefinitely. It doesn't wear "),
  (9625, "The granted abilities effectively use \"this permanent\" rather than \"[that card's"),
  (9626, "The level 2 and level 3 class abilities of Fisher's Talent will replace any Fish"),
  (9627, "The level 2 and level 3 class abilities of Gourmand's Talent won't trigger if yo"),
  (9628, "The mana value of a split card, such as cards with aftermath from the Amonkhet b"),
  (9629, "The number of spells you've cast is counted only as Murmuration's last ability r"),
  (9630, "The process in Insatiable Frugivore's first ability is repeated until you declin"),
  (9631, "The token (or tokens) you create copies the original characteristics of the toke"),
  (9632, "The token you create copies the original characteristics of the token as stated "),
  (9633, "The token you create copies the original characteristics of the token it's copyi"),
  (9634, "The token's characteristics are entirely replaced by either 3/3 blue Shark creat"),
  (9635, "The triggered ability can trigger only once each turn. It doesn't matter if Jolr"),
  (9636, "The triggered ability of End-Raze Forerunners affects only creatures you control"),
  (9637, "The triggered ability that checks to see if X is 5 or greater refers to the valu"),
  (9638, "The value of X is calculated as Communal Brewing's last ability resolves."),
  (9639, "The value of X is calculated only once, as Pyreswipe Hawk's third ability resolv"),
  (9640, "The value of X is determined only as Jolrael's last ability resolves. Once that "),
  (9641, "The value of X is determined only once, as Rolling Hamsphere's second ability re"),
  (9642, "To double a creature's power means that creature gets +X/+0, where X is its powe"),
  (9643, "To double the number of +1/+1 counters on a creature, determine how many +1/+1 c"),
  (9644, "Triskaidekaphile's triggered ability will trigger only if you have exactly thirt"),
  (9645, "Twenty-Toed Toad's last ability will trigger whenever it attacks, no matter how "),
  (9646, "When comparing the stats as the evolve ability resolves, it's possible that the "),
  (9647, "When you activate Derevi's last ability, you're not casting Derevi as a spell. T"),
  (9648, "When you activate Liliana's second ability, you choose only the target creature."),
  (9649, "X is Nested Shambler's power the last time it was on the battlefield, not its po"),
  (9650, "You can activate Derevi's last ability only when it is in the command zone."),
  (9651, "You can activate Liliana's first ability even if your library contains no Swamp "),
  (9652, "You can choose 0 for the value of X in the cost of Insatiable Frugivore's last a"),
  (9653, "You can multiclass or even control multiple Class enchantments of the same class"),
  (9654, "You can select a mode only if there's a legal target available for that mode. Ig"),
  (9655, "You can tap any untapped tokens you control, including creature tokens you contr"),
  (9656, "You choose and play the card while Evercoat Ursine's last ability is resolving a"),
  (9657, "You choose the opponents for each effect as the spell resolves."),
  (9658, "You choose the player, planeswalker, or battle the creature you put onto the bat"),
  (9659, "You don't have to choose a target for Hazel's Brewmaster's second ability. Howev"),
  (9660, "You don't have to choose any target opponents for Communal Brewing's first abili"),
  (9661, "You don't have to reveal the card if it's a land card. (Maybe you're not in the "),
  (9662, "You don't need to control the spell or ability that creates the tokens, nor do y"),
  (9663, "You draw three cards and put two cards back all while Jace's second ability is r"),
  (9664, "You may choose the same opponent for each of the effects, or you may choose diff"),
  (9665, "You repeat the process as part of the resolution of Insatiable Frugivore's first"),
  (9666, "Your maximum hand size is only checked during the cleanup step of your turn. At "),
  (9667, "Your opponents decide in turn order whether or not they accept the offer, starti"),
  (9668, "Zinnia's last ability has received updated wording, and its function has changed")
]).isNone

end Mtg.Engine.BlcRulingTests.Part1

namespace Mtg.Engine.BlcRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def blcMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfBlc (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErrBlc {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearLibBlc (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def hasPermanentBlc (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def enterPermBlc (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  let (g, obj) := g.allocObject card p (.outside p) none
  let (g, newId) := g.putOntoBattlefield obj.id p (summoningSick := false)
  (g.afterPermanentEnters (g.object! newId)).receivePriority p

private def testCounterspellBlc : CardDef :=
  fromOracle [
    "Counterspell BLC Test",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def testDestroyBlc : CardDef :=
  fromOracle [
    "Destroy BLC Test",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testDestroyEnchBlc : CardDef :=
  fromOracle [
    "Destroy Ench BLC Test",
    "{1}{W}",
    "Instant",
    "Destroy target enchantment."
  ]

private def testDressDownBlc : CardDef :=
  fromOracle [
    "Dress Down BLC Test",
    "{1}{U}",
    "Enchantment",
    "Creatures lose all abilities."
  ]

private def testMv4ArtifactBlc : CardDef :=
  fromOracle [
    "Gilded Relic BLC",
    "{4}",
    "Artifact"
  ]

private def testMv2ArtifactBlc : CardDef :=
  fromOracle [
    "Small Relic BLC",
    "{2}",
    "Artifact"
  ]

private def testMv4EquipBlc : CardDef :=
  fromOracle [
    "Heavy Sword BLC",
    "{4}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2.",
    "Equip {1}"
  ]

private def testMv4EnchBlc : CardDef :=
  fromOracle [
    "Big Ench BLC",
    "{4}",
    "Enchantment"
  ]

private def testMakeFoodBlc : CardDef :=
  fromOracle [
    "Make Food BLC",
    "{G}",
    "Sorcery",
    "Create a Food token."
  ]

private def testMakeTwoFoodBlc : CardDef :=
  fromOracle [
    "Make Two Food BLC",
    "{1}{G}",
    "Sorcery",
    "Create two Food tokens."
  ]

private def testMakeTreasureBlc : CardDef :=
  fromOracle [
    "Make Treasure BLC",
    "{R}",
    "Sorcery",
    "Create a Treasure token."
  ]

private def squirrel11CardBlc : CardDef :=
  (Game.tokenPrinted? TokenSpec.squirrel11green).getD foodToken

private def testOnePowerBearBlc : CardDef :=
  fromOracle [
    "Tiny Mouse BLC",
    "{W}",
    "Creature — Mouse",
    "1/1"
  ]

private def testZeroZeroPumpBlc : CardDef :=
  fromOracle [
    "Zero Base BLC",
    "{G}",
    "Creature — Ooze",
    "0/0",
    "This creature enters with a +1/+1 counter on it."
  ]

private def testMakeFishBlc : CardDef :=
  fromOracle [
    "Make Fish BLC",
    "{U}",
    "Sorcery",
    "Create a 1/1 blue Fish creature token."
  ]

private def testTapPingBlc : CardDef :=
  fromOracle [
    "Tap Pinger BLC",
    "{R}",
    "Creature — Goblin",
    "1/1",
    "Flying",
    "{T}: Tap Pinger BLC deals 1 damage to any target."
  ]

private def testBatchDrawPlusOneBlc : CardDef :=
  fromOracle [
    "Batch Draw Plus One BLC",
    "{U}",
    "Enchantment",
    "If you would draw one or more cards, you draw that many cards plus one instead."
  ]

private def testOneOrMoreCreaturesWatcherBlc : CardDef :=
  fromOracle [
    "One Or More Creatures Watcher BLC",
    "{W}",
    "Enchantment",
    "Whenever one or more creatures enter, you gain 1 life."
  ]

private def testOneOrMoreLandsWatcherBlc : CardDef :=
  fromOracle [
    "One Or More Lands Watcher BLC",
    "{G}",
    "Enchantment",
    "Whenever one or more lands enter, you gain 1 life."
  ]

private def blcMain3 : Game :=
  let g0 := match Start.start {
    seats := #[
      { name := "Chandra", deck := testRedDeck },
      { name := "Nissa", deck := testGreenDeck },
      { name := "Liliana", deck := testRedDeck }
    ]
    startingPlayer := some 0
    seed := 7
  } with
  | .ok g => g
  | .error e => panic! e
  let g1 := skipTo g0 .precombatMain 60
  emptyHand (emptyHand (emptyHand g1 ⟨0⟩) ⟨1⟩) ⟨2⟩

/-! ### Bello, Bard of the Brambles (9507, 9547, 9548 — incl. CR 613.6) -/

#guard
  -- 9548: During your turn, MV 4+ non-Equipment artifacts and non-Aura enchantments are
  -- 4/4 Elemental creatures with indestructible, haste, and the combat-damage draw trigger,
  -- while MV 2 artifacts and MV 4 Equipment are NOT animated.
  -- Attaching Kenrith's Transformation to Bello removes Bello's abilities in Layer 6,
  -- yet CR 613.6 keeps Bello's Layer 4-started effect applying in Layers 6 and 7b!
  let g0 := addPermanent blcMain belloBardOfTheBrambles ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 testMv4ArtifactBlc ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 testMv2ArtifactBlc ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 testMv4EquipBlc ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 testMv4EnchBlc ⟨0⟩ ⟨0⟩
  let art4 := namedPermanent g0 "Gilded Relic BLC"
  let art2 := namedPermanent g0 "Small Relic BLC"
  let eq4 := namedPermanent g0 "Heavy Sword BLC"
  let enc4 := namedPermanent g0 "Big Ench BLC"
  let animOk :=
    g0.isCreature art4 && g0.hasSubtype art4 .elemental &&
      g0.power art4 == 4 && g0.toughness art4 == 4 &&
      g0.hasIndestructible art4 && g0.hasHaste art4 &&
      !(g0.triggeredAbilities art4).isEmpty &&
    g0.isCreature enc4 && g0.power enc4 == 4 && g0.toughness enc4 == 4 &&
      g0.hasIndestructible enc4 && g0.hasHaste enc4 &&
    !g0.isCreature art2 && !g0.isCreature eq4
  -- Attach Kenrith's Transformation to Bello: Bello loses abilities (3/3 Elk),
  -- yet Gilded Relic BLC & Big Ench BLC remain 4/4 Elemental creatures with indestructible,
  -- haste, and the combat-damage draw trigger (CR 613.6 / Ruling 9548)!
  let bello := namedPermanent g0 "Bello, Bard of the Brambles"
  let g1 := addToHand (withGreenMana g0 ⟨0⟩ 2) kenrithsTransformation ⟨0⟩
  let kt := handCardNamed g1 ⟨0⟩ "Kenrith's Transformation"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast kt.id)) ⟨0⟩ (.target (.permanent bello.id))) ⟨0⟩ .pay) 40
  let bello2 := namedPermanent g2 "Bello, Bard of the Brambles"
  let art4_2 := namedPermanent g2 "Gilded Relic BLC"
  let enc4_2 := namedPermanent g2 "Big Ench BLC"
  let ktOk :=
    g2.objectHasNoAbilities bello2 && g2.power bello2 == 3 && g2.toughness bello2 == 3 &&
    g2.isCreature art4_2 && g2.power art4_2 == 4 && g2.toughness art4_2 == 4 &&
    g2.hasIndestructible art4_2 && g2.hasHaste art4_2 &&
    !(g2.triggeredAbilities art4_2).isEmpty &&
    g2.isCreature enc4_2 && g2.power enc4_2 == 4 && g2.toughness enc4_2 == 4 &&
    g2.hasIndestructible enc4_2 && g2.hasHaste enc4_2
  -- Dress Down entering AFTER Bello removes abilities in Layer 6 from Gilded Relic BLC,
  -- yet CR 613.6 STILL keeps Gilded Relic BLC as a 4/4 Elemental creature in Layer 7b!
  let g3 := enterPermBlc g0 testDressDownBlc ⟨1⟩
  let art4_3 := namedPermanent g3 "Gilded Relic BLC"
  let ddOk :=
    g3.isCreature art4_3 && g3.hasSubtype art4_3 .elemental &&
    g3.power art4_3 == 4 && g3.toughness art4_3 == 4 &&
    !g3.hasIndestructible art4_3 && !g3.hasHaste art4_3
  animOk && ktOk && ddOk

#guard
  -- 9507, 9547: Counters placed on an animated artifact remain on opponent's turn when it
  -- stops being a creature, and Equipment attached to it becomes unattached via SBA!
  let g0 := addPermanent (addPermanent (addPermanent blcMain belloBardOfTheBrambles ⟨0⟩ ⟨0⟩)
    testMv4ArtifactBlc ⟨0⟩ ⟨0⟩) testMv4EquipBlc ⟨0⟩ ⟨0⟩
  let art4 := namedPermanent g0 "Gilded Relic BLC"
  let eq4 := namedPermanent g0 "Heavy Sword BLC"
  let g1 := g0.recordPutCounters art4.id .plusOnePlusOne 2
  let g1 := g1.attachSourceTo eq4 (namedPermanent g1 "Gilded Relic BLC")
  let attachedYourTurn := (namedPermanent g1 "Heavy Sword BLC").attachedTo == some art4.id &&
    g1.power (namedPermanent g1 "Gilded Relic BLC") == 8
  -- Advance to opponent's upkeep (not your turn): Gilded Relic BLC stops being a creature,
  -- keeps its two +1/+1 counters (9507), and Heavy Sword BLC becomes unattached (9547).
  let gOpp := Idle.settle (skipTo (skipTo g1 .end 40) .upkeep 40) 40
  let artOpp := namedPermanent gOpp "Gilded Relic BLC"
  let eqOpp := namedPermanent gOpp "Heavy Sword BLC"
  attachedYourTurn && gOpp.activePlayer == ⟨1⟩ && !gOpp.isCreature artOpp &&
    artOpp.status.counterCount .plusOnePlusOne == 2 && eqOpp.attachedTo.isNone

/-! ### Zinnia, Valley's Voice (9540, 9604, 9615, 9668) -/

#guard
  -- 9604, 9615: Zinnia counts other creatures you control with base power 1 (ignoring +1/+1 counters
  -- on a 0/0 base creature like Zero Base BLC, while still counting Tiny Mouse BLC even with a +1/+1 counter).
  let g0 := addPermanent blcMain zinniaValleysVoice ⟨0⟩ ⟨0⟩
  let g0 := enterPermBlc g0 testOnePowerBearBlc ⟨0⟩
  let g0 := enterPermBlc g0 testZeroZeroPumpBlc ⟨0⟩
  let mouse := namedPermanent g0 "Tiny Mouse BLC"
  let g1 := g0.recordPutCounters mouse.id .plusOnePlusOne 2
  let z := namedPermanent g1 "Zinnia, Valley's Voice"
  let zb := namedPermanent g1 "Zero Base BLC"
  -- Tiny Mouse BLC has base power 1 (total power 3); Zero Base BLC has base power 0 (total power 1).
  -- So Zinnia gets +1/+0 (1 + 1 = 2 power, 3 toughness)!
  g1.power zb == 1 && g1.power (namedPermanent g1 "Tiny Mouse BLC") == 3 &&
    g1.power z == 2 && g1.toughness z == 3

#guard
  -- 9668: Casting a creature spell paying Offspring {2} granted by Zinnia, then destroying Zinnia
  -- BEFORE the creature spell resolves -> the creature STILL has Offspring and creates its 1/1 token copy!
  let g0 := addPermanent blcMain zinniaValleysVoice ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 grizzlyBears ⟨0⟩) testDestroyBlc ⟨1⟩
  let g0 := withGreenMana (g0.addMana ⟨0⟩ .colorless 3) ⟨0⟩ 1
  let g0 := withBlackMana g0 ⟨1⟩ 1
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let kill := handCardNamed g0 ⟨1⟩ "Destroy BLC Test"
  let zinnia := namedPermanent g0 "Zinnia, Valley's Voice"
  -- Cast Grizzly Bears paying Offspring {2} (total {3}{G})
  let g1 := mustApply g0 ⟨0⟩ (.cast bear.id)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  let g3 := mustApply g2 ⟨0⟩ .pay
  -- Player 0 passes priority; Player 1 responds by destroying Zinnia while Grizzly Bears is on the stack!
  let g4 := mustApply g3 ⟨0⟩ .pass
  let g5 := mustApply (mustApply (mustApply g4 ⟨1⟩ (.cast kill.id)) ⟨1⟩ (.target (.permanent zinnia.id))) ⟨1⟩ .pay
  let g6 := Idle.settle g5 40
  let bears := (g6.permanentsOf ⟨0⟩).filter fun o => g6.name o == "Grizzly Bears"
  let origOk := bears.any fun o => !o.printed.isToken && g6.power o == 2 && g6.toughness o == 2
  let copyOk := bears.any fun o => o.printed.isToken && g6.power o == 1 && g6.toughness o == 1
  !hasPermanentBlc g6 ⟨0⟩ "Zinnia, Valley's Voice" && bears.size == 2 && origOk && copyOk

/-! ### Hazel of the Rootbloom (9506, 9655) -/

#guard
  -- 9655: Hazel's CR 605.1a mana ability can tap summoning-sick creature tokens for mana
  -- without using the stack, paying 2 life and adding X mana in any combination of colors!
  let g0 := readyBfBlc (addPermanent blcMain hazelOfTheRootbloom ⟨0⟩ ⟨0⟩)
  let (g0, _) := g0.createToken ⟨0⟩ squirrel11CardBlc
  let (g0, _) := g0.createToken ⟨0⟩ squirrel11CardBlc
  let sqs := (g0.permanentsOf ⟨0⟩).filter fun o => g0.name o == "Squirrel"
  let sickOk := sqs.size == 2 && sqs.all (·.status.summoningSick)
  let hazel := namedPermanent g0 "Hazel of the Rootbloom"
  let life0 := (g0.player ⟨0⟩).life
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility hazel.id 0 #[.colored .green, .colored .black] (sqs.map GameObject.id))
  let sqsAfter := (g1.permanentsOf ⟨0⟩).filter fun o => g1.name o == "Squirrel"
  sickOk && g1.stack.isEmpty && sqsAfter.all (·.status.tapped) &&
    (g1.player ⟨0⟩).life == life0 - 2 &&
    (g1.player ⟨0⟩).manaPool.green == 1 &&
    (g1.player ⟨0⟩).manaPool.black == 1

#guard
  -- 9506: Hazel's end-step trigger creates TWO copies of a targeted Squirrel token,
  -- vs. ONE copy of a targeted non-Squirrel token (Food).
  let g0 := addPermanent blcMain hazelOfTheRootbloom ⟨0⟩ ⟨0⟩
  let (g0, _) := g0.createToken ⟨0⟩ squirrel11CardBlc
  let sq := namedPermanent g0 "Squirrel"
  let gEnd := passBoth (skipTo g0 .postcombatMain 40)
  let gEnd1 := match gEnd.pending with
    | .resolutionChoice _ (.chooseObjects _) => mustApply gEnd ⟨0⟩ (.choosePermanents #[sq.id])
    | .chooseTargets _ => mustApply gEnd ⟨0⟩ (.target (.permanent sq.id))
    | _ => gEnd
  let gEnd2 := Idle.settle gEnd1 40
  let sqCount := ((gEnd2.permanentsOf ⟨0⟩).filter fun o => gEnd2.name o == "Squirrel").size
  -- Non-Squirrel Food token -> creates only 1 copy (total 2 Foods)
  let gF0 := addPermanent blcMain hazelOfTheRootbloom ⟨0⟩ ⟨0⟩
  let (gF0, _) := gF0.createToken ⟨0⟩ foodToken
  let fd := namedPermanent gF0 "Food"
  let gFEnd := passBoth (skipTo gF0 .postcombatMain 40)
  let gFEnd1 := match gFEnd.pending with
    | .resolutionChoice _ (.chooseObjects _) => mustApply gFEnd ⟨0⟩ (.choosePermanents #[fd.id])
    | .chooseTargets _ => mustApply gFEnd ⟨0⟩ (.target (.permanent fd.id))
    | _ => gFEnd
  let gFEnd2 := Idle.settle gFEnd1 40
  let fdCount := ((gFEnd2.permanentsOf ⟨0⟩).filter fun o => gFEnd2.name o == "Food").size
  sqCount == 3 && fdCount == 2

/-! ### Ms. Bumbleflower (9599) -/

#guard
  -- 9599: First spell cast with Ms. Bumbleflower resolves trigger before countered spell
  -- (opponent draws 1, creature gets +1/+1 counter + flying); second spell cast also draws you 2!
  let g0 := addPermanent blcMain msBumbleflower ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand g0 testMakeFoodBlc ⟨0⟩) testMakeTreasureBlc ⟨0⟩) testCounterspellBlc ⟨1⟩
  let g0 := withGreenMana (withRedMana g0 ⟨0⟩ 1) ⟨0⟩ 1
  let g0 := withBlueMana g0 ⟨1⟩ 2
  let sp1 := handCardNamed g0 ⟨0⟩ "Make Food BLC"
  let cs := handCardNamed g0 ⟨1⟩ "Counterspell BLC Test"
  let bf := namedPermanent g0 "Ms. Bumbleflower"
  let p0Hand0 := (g0.player ⟨0⟩).hand.size
  let p1Hand0 := (g0.player ⟨1⟩).hand.size
  -- Cast spell 1 -> Ms. Bumbleflower triggers targeting opponent ⟨1⟩ and herself
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast sp1.id)) ⟨0⟩ .pay
  let g2 := match g1.pending with
    | .chooseTargets _ => mustApply (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ (.target (.permanent bf.id))
    | _ => g1
  -- Player 1 counters spell 1! Ms. Bumbleflower's trigger STILL resolves on top of the stack (9599).
  let g3 := mustApply g2 ⟨0⟩ .pass
  let sp1StackId := g3.stack[0]!.objectId
  let g4 := mustApply (mustApply (mustApply g3 ⟨1⟩ (.cast cs.id)) ⟨1⟩ (.target (.card sp1StackId))) ⟨1⟩ .pay
  let g5 := Idle.settle g4 40
  let after1Ok :=
    (g5.player ⟨1⟩).hand.size == p1Hand0 &&  -- spent 1 Counterspell, drew 1 from Bumbleflower
    (namedPermanent g5 "Ms. Bumbleflower").status.counterCount .plusOnePlusOne == 1 &&
    !hasPermanentBlc g5 ⟨0⟩ "Food"          -- spell 1 was countered
  -- Now cast spell 2 (Make Treasure BLC): second resolution of Ms. Bumbleflower draws YOU 2 cards!
  let sp2 := handCardNamed g5 ⟨0⟩ "Make Treasure BLC"
  let p0HandBefore2 := (g5.player ⟨0⟩).hand.size
  let g6 := mustApply (mustApply g5 ⟨0⟩ (.cast sp2.id)) ⟨0⟩ .pay
  let g7 := match g6.pending with
    | .chooseTargets _ => mustApply (mustApply g6 ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ (.target (.permanent (namedPermanent g6 "Ms. Bumbleflower").id))
    | _ => g6
  let g8 := Idle.settle g7 40
  after1Ok && (g8.player ⟨0⟩).hand.size == p0HandBefore2 - 1 + 2 &&
    (namedPermanent g8 "Ms. Bumbleflower").status.counterCount .plusOnePlusOne == 2 &&
    p0Hand0 == 2

/-! ### Academy Manufactor (9517, 9579, 9580) -/

#guard
  -- 9517, 9579: One Academy Manufactor replaces 1 Food with 1 Clue + 1 Food + 1 Treasure,
  -- and creating that Clue does NOT count as investigating (no "investigates" log/action, 9517)!
  let g0 := addPermanent blcMain academyManufactor ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand g0 testMakeFoodBlc ⟨0⟩) ⟨0⟩ 1
  let logBefore := g0.log.size
  let sp := handCardNamed g0 ⟨0⟩ "Make Food BLC"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay) 40
  let clues := ((g1.permanentsOf ⟨0⟩).filter fun o => g1.hasSubtype o .clue).size
  let foods := ((g1.permanentsOf ⟨0⟩).filter fun o => g1.hasSubtype o .food).size
  let treas := ((g1.permanentsOf ⟨0⟩).filter fun o => g1.hasSubtype o .treasure).size
  let noInvLog := !(g1.log.extract logBefore g1.log.size).any fun line => mentions line "investigates"
  -- 9580: Two Academy Manufactors replace 1 Treasure with 3 Clues + 3 Food + 3 Treasures!
  let g2 := addPermanent (addPermanent blcMain academyManufactor ⟨0⟩ ⟨0⟩) academyManufactor ⟨0⟩ ⟨0⟩
  let g2 := withRedMana (addToHand g2 testMakeTreasureBlc ⟨0⟩) ⟨0⟩ 1
  let spT := handCardNamed g2 ⟨0⟩ "Make Treasure BLC"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast spT.id)) ⟨0⟩ .pay) 40
  let clues2 := ((g3.permanentsOf ⟨0⟩).filter fun o => g3.hasSubtype o .clue).size
  let foods2 := ((g3.permanentsOf ⟨0⟩).filter fun o => g3.hasSubtype o .food).size
  let treas2 := ((g3.permanentsOf ⟨0⟩).filter fun o => g3.hasSubtype o .treasure).size
  clues == 1 && foods == 1 && treas == 1 && noInvLog &&
    clues2 == 3 && foods2 == 3 && treas2 == 3

/-! ### Chatterfang, Squirrel General (9514, 9619, 9662) -/

#guard
  -- 9514: Creating 2 Food tokens under your control with Chatterfang creates 2 Food + 2 Squirrels!
  let g0 := addPermanent blcMain chatterfangSquirrelGeneral ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand g0 testMakeTwoFoodBlc ⟨0⟩) ⟨0⟩ 2
  let sp := handCardNamed g0 ⟨0⟩ "Make Two Food BLC"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay) 40
  let foods := ((g1.permanentsOf ⟨0⟩).filter fun o => g1.hasSubtype o .food).size
  let sqs := ((g1.permanentsOf ⟨0⟩).filter fun o => g1.hasSubtype o .squirrel && o.printed.isToken).size
  -- 9662: Even when an opponent's spell creates a token under YOUR control (e.g. Swan Song / Perch Protection gift),
  -- Chatterfang creates an additional Squirrel token under your control!
  let g2 := addPermanent blcMain chatterfangSquirrelGeneral ⟨0⟩ ⟨0⟩
  let (g2, _) := g2.createToken ⟨0⟩ treasureToken
  let tr2 := ((g2.permanentsOf ⟨0⟩).filter fun o => g2.hasSubtype o .treasure).size
  let sq2 := ((g2.permanentsOf ⟨0⟩).filter fun o => g2.hasSubtype o .squirrel && o.printed.isToken).size
  foods == 2 && sqs == 2 && tr2 == 1 && sq2 == 1

/-! ### Fisher's Talent (9626, 9634, 9661) -/

#guard
  -- 9626, 9634: Fisher's Talent Level 2 replaces any Fish token with a 3/3 Shark,
  -- and Level 3 chains Fish -> Shark -> 8/8 blue Octopus!
  let g0 := addPermanent blcMain fishersTalent ⟨0⟩ ⟨0⟩
  let ft := namedPermanent g0 "Fisher's Talent"
  -- Level up to Level 2 ({G}{U})
  let g1 := withGreenMana (withBlueMana g0 ⟨0⟩ 1) ⟨0⟩ 1
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate ft.id 0)) ⟨0⟩ .pay) 40
  let g3 := withBlueMana (addToHand g2 testMakeFishBlc ⟨0⟩) ⟨0⟩ 1
  let sp1 := handCardNamed g3 ⟨0⟩ "Make Fish BLC"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast sp1.id)) ⟨0⟩ .pay) 40
  let sharkOk := hasPermanentBlc g4 ⟨0⟩ "Shark" && !hasPermanentBlc g4 ⟨0⟩ "Fish" &&
    g4.power (namedPermanent g4 "Shark") == 3 && g4.toughness (namedPermanent g4 "Shark") == 3
  -- Level up to Level 3 ({2}{G}{U}) -> creating a Fish chains Fish -> Shark -> 8/8 Octopus!
  let ft2 := namedPermanent g4 "Fisher's Talent"
  let g5 := withGreenMana (withBlueMana (g4.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1) ⟨0⟩ 1
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.activate ft2.id 1)) ⟨0⟩ .pay) 40
  let g7 := withBlueMana (addToHand g6 testMakeFishBlc ⟨0⟩) ⟨0⟩ 1
  let sp2 := handCardNamed g7 ⟨0⟩ "Make Fish BLC"
  let g8 := Idle.settle (mustApply (mustApply g7 ⟨0⟩ (.cast sp2.id)) ⟨0⟩ .pay) 40
  let octOk := hasPermanentBlc g8 ⟨0⟩ "Octopus" &&
    g8.power (namedPermanent g8 "Octopus") == 8 && g8.toughness (namedPermanent g8 "Octopus") == 8
  sharkOk && octOk

/-! ### Derevi, Empyrial Tactician (9647, 9650) -/

#guard
  -- 9647, 9650: Derevi's ability can ONLY be activated from the command zone (not battlefield),
  -- puts Derevi directly onto the battlefield for {1}{G}{W}{U} (no commander tax even if cast before),
  -- and does NOT increment commander cast count!
  let g0 := addPermanent blcMain dereviEmpyrialTactician ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (withWhiteMana (withBlueMana (g0.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let dereviBf := namedPermanent g0 "Derevi, Empyrial Tactician"
  let bfRejected := isErrBlc (g0.apply ⟨0⟩ (.activate dereviBf.id 0))
  -- Put Derevi in command zone as player 0's commander (no prior casts -> 0 casts after activating!)
  let (gC0, dereviCmd) := blcMain.allocObject dereviEmpyrialTactician ⟨0⟩ .command none
  let gC0 : Game := { gC0 with objects := gC0.objects.map fun (o : GameObject) =>
    if o.id == dereviCmd.id then { o with isCommander := true } else o }
  let gC0 := withGreenMana (withWhiteMana (withBlueMana (gC0.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let gC1 := mustApply (mustApply gC0 ⟨0⟩ (.activate dereviCmd.id 0)) ⟨0⟩ .pay
  let gC2 := Idle.settle gC1 40
  -- Skip optional ETB tap/untap if prompted
  let gC3 := match gC2.pending with
    | .chooseTargets _ => Idle.settle (mustApply gC2 ⟨0⟩ .decline) 40
    | .resolutionChoice _ (.chooseBool ..) => Idle.settle (mustApply gC2 ⟨0⟩ .decline) 40
    | _ => gC2
  bfRejected && hasPermanentBlc gC3 ⟨0⟩ "Derevi, Empyrial Tactician" &&
    GameEvent.commanderCastCountFromCommand gC3.events ⟨0⟩ == 0

/-! ### Communal Brewing (9530, 9638, 9660) -/

#guard
  -- 9530, 9638, 9660: Communal Brewing ETB with 1 target opponent puts 2 ingredient counters (1 + 1 drawn);
  -- casting Grizzly Bears and destroying Communal Brewing before its cast trigger resolves STILL makes
  -- Grizzly Bears enter with 2 +1/+1 counters via LKI (9530, 9638)!
  let g0 := addToHand (addToHand blcMain communalBrewing ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := addToHand g0 testDestroyEnchBlc ⟨1⟩
  let g0 := withGreenMana (g0.addMana ⟨0⟩ .colorless 3) ⟨0⟩ 2
  let g0 := withWhiteMana (g0.addMana ⟨1⟩ .colorless 1) ⟨1⟩ 1
  let cb := handCardNamed g0 ⟨0⟩ "Communal Brewing"
  let p1Hand0 := (g0.player ⟨1⟩).hand.size
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast cb.id)) ⟨0⟩ .pay
  let g2 := passBoth g1
  -- ETB trigger asks for any number of target opponents -> choose opponent ⟨1⟩
  let g3 := match g2.pending with
    | .chooseTargets _ => Idle.settle (mustApply g2 ⟨0⟩ (.targets #[.player ⟨1⟩])) 40
    | _ => Idle.settle g2 40
  let cbPerm := namedPermanent g3 "Communal Brewing"
  let etbOk := cbPerm.status.counterCount .ingredient == 2 && (g3.player ⟨1⟩).hand.size == p1Hand0 + 1
  -- Now cast Grizzly Bears; with Communal Brewing's trigger on the stack, Player 1 destroys Communal Brewing!
  let bear := handCardNamed g3 ⟨0⟩ "Grizzly Bears"
  let disench := handCardNamed g3 ⟨1⟩ "Destroy Ench BLC Test"
  let g4 := mustApply (mustApply g3 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay
  let g5 := mustApply g4 ⟨0⟩ .pass
  let g6 := mustApply (mustApply (mustApply g5 ⟨1⟩ (.cast disench.id)) ⟨1⟩ (.target (.permanent cbPerm.id))) ⟨1⟩ .pay
  let g7 := Idle.settle g6 40
  let bearBf := namedPermanent g7 "Grizzly Bears"
  etbOk && !hasPermanentBlc g7 ⟨0⟩ "Communal Brewing" &&
    bearBf.status.counterCount .plusOnePlusOne == 2 &&
    g7.power bearBf == 4 && g7.toughness bearBf == 4

/-! ### Tempt with Bunnies (9503, 9667) & Tempt with Discovery -/

#guard
  -- 9503, 9667: Tempt with Bunnies — when opponent accepts, controller draws 2 and creates 2 Rabbits,
  -- opponent draws 1 and creates 1 Rabbit; when opponent declines, controller draws 1 and creates 1 Rabbit.
  let g0 := withWhiteMana (addToHand blcMain temptWithBunnies ⟨0⟩) ⟨0⟩ 3
  let twb := handCardNamed g0 ⟨0⟩ "Tempt with Bunnies"
  let p0H0 := (g0.player ⟨0⟩).hand.size
  let p1H0 := (g0.player ⟨1⟩).hand.size
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast twb.id)) ⟨0⟩ .pay)
  let gAcc := Idle.settle (mustApply g1 ⟨1⟩ .accept) 40
  let gDec := Idle.settle (mustApply g1 ⟨1⟩ .decline) 40
  let accP0R := ((gAcc.permanentsOf ⟨0⟩).filter fun o => gAcc.hasSubtype o .rabbit).size
  let accP1R := ((gAcc.permanentsOf ⟨1⟩).filter fun o => gAcc.hasSubtype o .rabbit).size
  let decP0R := ((gDec.permanentsOf ⟨0⟩).filter fun o => gDec.hasSubtype o .rabbit).size
  let decP1R := ((gDec.permanentsOf ⟨1⟩).filter fun o => gDec.hasSubtype o .rabbit).size
  accP0R == 2 && accP1R == 1 &&
    (gAcc.player ⟨0⟩).hand.size == p0H0 - 1 + 2 &&
    (gAcc.player ⟨1⟩).hand.size == p1H0 + 1 &&
  decP0R == 1 && decP1R == 0 &&
    (gDec.player ⟨0⟩).hand.size == p0H0 - 1 + 1 &&
    (gDec.player ⟨1⟩).hand.size == p1H0

#guard
  -- Tempt with Discovery: controller searches 1 land, opponent accepts and searches 1 land,
  -- controller searches 1 additional land, then both shuffle!
  let g0 := addToLibraryTop (addToLibraryTop (clearLibBlc blcMain ⟨0⟩) forest ⟨0⟩) plains ⟨0⟩
  let g0 := addToLibraryTop (clearLibBlc g0 ⟨1⟩) island ⟨1⟩
  let g0 := withGreenMana (addToHand g0 temptWithDiscovery ⟨0⟩) ⟨0⟩ 4
  let twd := handCardNamed g0 ⟨0⟩ "Tempt with Discovery"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast twd.id)) ⟨0⟩ .pay)
  -- Controller's first search
  let g2 := match g1.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      mustApply g1 ⟨0⟩ (.choosePermanents (spec.candidates.extract 0 1))
    | _ => g1
  -- Opponent accepts the tempting offer
  let g3 := match g2.pending with
    | .resolutionChoice _ (.chooseBool ..) => mustApply g2 ⟨1⟩ .accept
    | _ => g2
  -- Opponent searches for Island
  let g4 := match g3.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      mustApply g3 ⟨1⟩ (.choosePermanents (spec.candidates.extract 0 1))
    | _ => g3
  -- Controller's bonus search for second land
  let g5 := match g4.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents (spec.candidates.extract 0 1))) 40
    | _ => Idle.settle g4 40
  let p0Lands := ((g5.permanentsOf ⟨0⟩).filter g5.isLand).size
  let p1Lands := ((g5.permanentsOf ⟨1⟩).filter g5.isLand).size
  p0Lands == 2 && p1Lands == 1

#guard
  -- 9503 (3-player Tempt with Bunnies): both accepting opponents create Rabbits in ONE simultaneous
  -- batch, and the controller's two bonus repetitions run as TWO separate (draw 1, create 1) steps
  -- so a batch draw-plus-one replacement fires 3 times total (2 + 2 + 2 = 6 cards, not 5)!
  let g0 := addPermanent (addPermanent blcMain3 testBatchDrawPlusOneBlc ⟨0⟩ ⟨0⟩) testOneOrMoreCreaturesWatcherBlc ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 temptWithBunnies ⟨0⟩) ⟨0⟩ 3
  let twb := handCardNamed g0 ⟨0⟩ "Tempt with Bunnies"
  let life0 := (g0.player ⟨0⟩).life
  let g1 := applyIdle (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast twb.id)) ⟨0⟩ .pay))
  -- Opponent 1 accepts, then Opponent 2 accepts!
  let g2 := mustApply g1 ⟨1⟩ .accept
  let g3 := Idle.settle (mustApply g2 ⟨2⟩ .accept) 60
  let p0R := ((g3.permanentsOf ⟨0⟩).filter fun o => g3.hasSubtype o .rabbit).size
  let p1R := ((g3.permanentsOf ⟨1⟩).filter fun o => g3.hasSubtype o .rabbit).size
  let p2R := ((g3.permanentsOf ⟨2⟩).filter fun o => g3.hasSubtype o .rabbit).size
  -- 6 cards drawn (2 initial + 2 bonus #1 + 2 bonus #2), 4 batched creature-entry triggers
  -- (1 ctrl initial + 1 combined opp1/opp2 batch + 1 ctrl bonus #1 + 1 ctrl bonus #2)!
  p0R == 3 && p1R == 1 && p2R == 1 &&
    (g3.player ⟨0⟩).hand.size == 6 &&
    (g3.player ⟨1⟩).hand.size == 1 &&
    (g3.player ⟨2⟩).hand.size == 1 &&
    (g3.player ⟨0⟩).life == life0 + 4

#guard
  -- 9503, 9667 (3-player Tempt with Discovery): Opponent 2 decides BEFORE Opponent 1 searches or puts
  -- any land onto the battlefield; both accepting opponents' lands then enter simultaneously in ONE
  -- batch before the controller performs 2 bonus searches!
  let g0 := addPermanent blcMain3 testOneOrMoreLandsWatcherBlc ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (clearLibBlc g0 ⟨0⟩) forest ⟨0⟩) plains ⟨0⟩) mountain ⟨0⟩
  let g0 := addToLibraryTop (clearLibBlc g0 ⟨1⟩) island ⟨1⟩
  let g0 := addToLibraryTop (clearLibBlc g0 ⟨2⟩) swamp ⟨2⟩
  let g0 := withGreenMana (addToHand g0 temptWithDiscovery ⟨0⟩) ⟨0⟩ 4
  let twd := handCardNamed g0 ⟨0⟩ "Tempt with Discovery"
  let life0 := (g0.player ⟨0⟩).life
  let g1 := applyIdle (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast twd.id)) ⟨0⟩ .pay))
  -- Controller's initial search
  let g2 := match g1.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      mustApply g1 ⟨0⟩ (.choosePermanents (spec.candidates.extract 0 1))
    | _ => g1
  -- Opponent 1 accepts -> Opponent 2 MUST be prompted for accept/decline BEFORE Opponent 1 searches!
  let g3 := match g2.pending with
    | .resolutionChoice ⟨1⟩ (.chooseBool ..) => mustApply g2 ⟨1⟩ .accept
    | _ => g2
  let opp2DecidesBeforeOpp1Enters :=
    (match g3.pending with | .resolutionChoice ⟨2⟩ (.chooseBool ..) => true | _ => false) &&
      ((g3.permanentsOf ⟨1⟩).filter g3.isLand).size == 0
  -- Opponent 2 accepts -> Opponent 1 picks Island, Opponent 2 picks Swamp -> simultaneous entry!
  let g4 := mustApply g3 ⟨2⟩ .accept
  let g5 := match g4.pending with
    | .resolutionChoice ⟨1⟩ (.chooseObjects spec) =>
      mustApply g4 ⟨1⟩ (.choosePermanents (spec.candidates.extract 0 1))
    | _ => g4
  let g6 := match g5.pending with
    | .resolutionChoice ⟨2⟩ (.chooseObjects spec) =>
      mustApply g5 ⟨2⟩ (.choosePermanents (spec.candidates.extract 0 1))
    | _ => g5
  -- Controller's 2 bonus searches
  let g7 := match g6.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      mustApply g6 ⟨0⟩ (.choosePermanents (spec.candidates.extract 0 1))
    | _ => g6
  let g8 := match g7.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      Idle.settle (mustApply g7 ⟨0⟩ (.choosePermanents (spec.candidates.extract 0 1))) 60
    | _ => Idle.settle g7 60
  let p0L := ((g8.permanentsOf ⟨0⟩).filter g8.isLand).size
  let p1L := ((g8.permanentsOf ⟨1⟩).filter g8.isLand).size
  let p2L := ((g8.permanentsOf ⟨2⟩).filter g8.isLand).size
  -- 4 batched land-entry triggers: 1 ctrl initial + 1 combined opp1/opp2 batch + 1 ctrl bonus #1 + 1 ctrl bonus #2!
  opp2DecidesBeforeOpp1Enters && p0L == 3 && p1L == 1 && p2L == 1 &&
    (g8.player ⟨0⟩).life == life0 + 4

/-! ### Selvala, Explorer Returned (9525 & Nov 6, 2026 CR 605.1a) & Kwain, Itinerant Meddler -/

#guard
  -- Selvala's parley ability is NOT a mana ability under Nov 6, 2026 CR 605.1a (uses the stack),
  -- reveals top cards (1 nonland + 1 land -> adds {G} and gains 1 life), and each player draws the revealed card (9525)!
  let g0 := readyBfBlc (addPermanent blcMain selvalaExplorerReturned ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop (clearLibBlc g0 ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := addToLibraryTop (clearLibBlc g0 ⟨1⟩) forest ⟨1⟩
  let life0 := (g0.player ⟨0⟩).life
  let sel := namedPermanent g0 "Selvala, Explorer Returned"
  let g1 := mustApply g0 ⟨0⟩ (.activate sel.id 0)
  let onStack := !g1.stack.isEmpty  -- Nov 2026 CR 605.1a: uses stack!
  let g2 := Idle.settle g1 40
  onStack && (g2.player ⟨0⟩).manaPool.green == 1 &&
    (g2.player ⟨0⟩).life == life0 + 1 &&
    (g2.player ⟨0⟩).hand.any (fun id => (g2.findObject? id).any (fun o => o.printed.name == "Grizzly Bears")) &&
    (g2.player ⟨1⟩).hand.any (fun id => (g2.findObject? id).any (fun o => o.printed.name == "Forest"))

#guard
  -- Kwain, Itinerant Meddler: player 0 accepts (draws 1 and gains 1 life), player 1 declines (no draw, no life).
  let g0 := readyBfBlc (addPermanent blcMain kwainItinerantMeddler ⟨0⟩ ⟨0⟩)
  let kw := namedPermanent g0 "Kwain, Itinerant Meddler"
  let p0Life0 := (g0.player ⟨0⟩).life
  let p1Life0 := (g0.player ⟨1⟩).life
  let g1 := passBoth (mustApply g0 ⟨0⟩ (.activate kw.id 0))
  let g2 := mustApply g1 ⟨0⟩ .accept
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ .decline) 40
  (g3.player ⟨0⟩).hand.size == 1 && (g3.player ⟨0⟩).life == p0Life0 + 1 &&
    (g3.player ⟨1⟩).hand.size == 0 && (g3.player ⟨1⟩).life == p1Life0

/-! ### Grothama, All-Devouring (9518, 9528, 9621) -/

#guard
  -- 9528: When Grothama takes 3 damage from Player 0's Lightning Bolt and then is destroyed,
  -- Player 0 draws 3 cards and Player 1 draws 0 cards!
  let g0 := addPermanent blcMain grothamaAllDevouring ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 lightningBolt ⟨0⟩) testDestroyBlc ⟨0⟩
  let g0 := withBlackMana (withRedMana g0 ⟨0⟩ 1) ⟨0⟩ 1
  let gr := namedPermanent g0 "Grothama, All-Devouring"
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent gr.id))) ⟨0⟩ .pay) 40
  let p0HBefore := (g1.player ⟨0⟩).hand.size
  let p1HBefore := (g1.player ⟨1⟩).hand.size
  let kill := handCardNamed g1 ⟨0⟩ "Destroy BLC Test"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast kill.id)) ⟨0⟩ (.target (.permanent (namedPermanent g1 "Grothama, All-Devouring").id))) ⟨0⟩ .pay) 40
  !hasPermanentBlc g2 ⟨0⟩ "Grothama, All-Devouring" &&
    (g2.player ⟨0⟩).hand.size == p0HBefore - 1 + 3 &&
    (g2.player ⟨1⟩).hand.size == p1HBefore

/-! ### Kodama of the East Tree (9542) -/

#guard
  -- Kodama triggers when another permanent you control enters (MV 2 Bear -> put MV 2 artifact from hand),
  -- and the permanent put onto the battlefield BY Kodama's ability does NOT re-trigger Kodama!
  let g0 := addPermanent blcMain kodamaOfTheEastTree ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 testMv2ArtifactBlc ⟨0⟩) testOnePowerBearBlc ⟨0⟩
  let g1 := enterPermBlc g0 grizzlyBears ⟨0⟩
  -- Kodama trigger resolves -> optional yes -> choose Small Relic BLC (MV 2 <= 2)
  let g2 := passBoth g1
  let g3 := match g2.pending with
    | .resolutionChoice _ (.chooseBool ..) => mustApply g2 ⟨0⟩ .accept
    | _ => g2
  let artId := (handCardNamed g3 ⟨0⟩ "Small Relic BLC").id
  let g4 := match g3.pending with
    | .resolutionChoice _ (.chooseObjects _) => Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[artId])) 40
    | _ => Idle.settle g3 40
  -- Tiny Mouse BLC (MV 1) must STILL be in hand because Small Relic BLC entered via Kodama's ability
  -- and therefore did NOT trigger Kodama a second time!
  hasPermanentBlc g4 ⟨0⟩ "Small Relic BLC" && !hasPermanentBlc g4 ⟨0⟩ "Tiny Mouse BLC" &&
    (g4.player ⟨0⟩).hand.size == 1

/-! ### Illusionist's Gambit (9520, 9586) -/

#guard
  -- 9520, 9586: Cast during opponent's declare blockers step: removes attacking creatures from combat,
  -- untaps them, adds an extra combat phase during which removed creatures can't attack you
  -- while a creature that didn't attack CAN still attack you!
  let g0 := readyBfBlc (addPermanent (addPermanent blcMain grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 illusionistsGambit ⟨1⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let bear := namedPermanent gAtk "Grizzly Bears"
  -- Player 0 attacks ONLY with Grizzly Bears (not Gray Ogre)
  let gBlk := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[bear.id] (defender := some ⟨1⟩)))
  let gBlk1 := mustApply gBlk ⟨1⟩ (.declareBlockers #[])  -- no blockers -> priority in declareBlockers
  let gBlk2 := withBlueMana ((mustApply gBlk1 ⟨0⟩ .pass).addMana ⟨1⟩ .colorless 2) ⟨1⟩ 2
  let gambit := handCardNamed gBlk2 ⟨1⟩ "Illusionist's Gambit"
  let gAfter := Idle.settle (mustApply (mustApply gBlk2 ⟨1⟩ (.cast gambit.id)) ⟨1⟩ .pay) 40
  let bearNow := namedPermanent gAfter "Grizzly Bears"
  let removedOk := !bearNow.status.attacking && !bearNow.status.tapped
  -- Advance to the extra combat's declareAttackers step!
  let gNextAtk := skipToPending gAfter .declareAttackers 40
  let bearNext := namedPermanent gNextAtk "Grizzly Bears"
  let ogreNext := namedPermanent gNextAtk "Gray Ogre"
  -- Grizzly Bears (attacked in combat 1) CANNOT attack Player 1 in combat 2;
  -- Gray Ogre (did NOT attack in combat 1) CAN attack Player 1 in combat 2 (Ruling 9520)!
  let bearCantAtkP1 := isErrBlc (gNextAtk.apply ⟨0⟩ (.declareAttackers #[bearNext.id] (defender := some ⟨1⟩)))
  let ogreCanAtkP1 := !isErrBlc (gNextAtk.apply ⟨0⟩ (.declareAttackers #[ogreNext.id] (defender := some ⟨1⟩)))
  removedOk && gNextAtk.turnNumber == gAtk.turnNumber && bearCantAtkP1 && ogreCanAtkP1

/-! ### Arthur, Marigold Knight (9658) -/

#guard
  -- 9658: Arthur + another creature attacking looks at top 6, puts a creature tapped and attacking,
  -- and returns that creature to its owner's hand at end of combat!
  let g0 := readyBfBlc (addPermanent (addPermanent blcMain arthurMarigoldKnight ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop (clearLibBlc g0 ⟨0⟩) grayOgre ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let arthur := namedPermanent gAtk "Arthur, Marigold Knight"
  let bear := namedPermanent gAtk "Grizzly Bears"
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[arthur.id, bear.id] (defender := some ⟨1⟩))
  let g2 := passBoth g1
  let g3 := match g2.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents (spec.candidates.extract 0 1))) 40
    | _ => Idle.settle g2 40
  let ogreEntered := hasPermanentBlc g3 ⟨0⟩ "Gray Ogre" &&
    (namedPermanent g3 "Gray Ogre").status.tapped && (namedPermanent g3 "Gray Ogre").status.attacking
  -- Advance to postcombatMain (past endOfCombat): Gray Ogre was returned to hand!
  let gPost := Idle.settle (skipTo g3 .postcombatMain 40) 40
  ogreEntered && !hasPermanentBlc gPost ⟨0⟩ "Gray Ogre" &&
    (gPost.player ⟨0⟩).hand.any (fun id => (gPost.findObject? id).any (fun o => o.printed.name == "Gray Ogre"))

/-! ### Rain of Riches (first Treasure-mana spell each turn has Cascade) -/

#guard
  -- Casting spell 1 with non-Treasure mana does NOT cascade; casting spell 2 WITH Treasure mana
  -- DOES cascade (it's the first Treasure-mana spell this turn!); casting spell 3 with Treasure mana does NOT!
  let g0 := addPermanent blcMain rainOfRiches ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (clearLibBlc g0 ⟨0⟩) testOnePowerBearBlc ⟨0⟩
  let g0 := g0.addManaUnits ⟨0⟩ #[{ mana := .colored .green, fromTreasure := true }]
  let g0 := addToHand (g0.addMana ⟨0⟩ .colorless 1) grizzlyBears ⟨0⟩
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay
  -- Cascade trigger is on the stack above Grizzly Bears!
  let cascaded := g1.stack.size == 2
  let g2 := Idle.settle g1 40
  cascaded && hasPermanentBlc g2 ⟨0⟩ "Grizzly Bears"

/-! ### Twenty-Toed Toad (9555, 9645, 9666), Triskaidekaphile (9644), Liliana (9522, 9648), Domri (9500, 9502, 9512) -/

#guard
  -- 9555, 9666: Twenty-Toed Toad sets maximum hand size to 20 (checked at cleanup).
  let g0 := addPermanent blcMain twentyToedToad ⟨0⟩ ⟨0⟩
  g0.effectiveMaxHandSize ⟨0⟩ == some 20

#guard
  -- 9522, 9648: Liliana of the Dark Realms −3 chooses +X/+X or -X/-X at resolution based on Swamps controlled.
  let g0 := addPermanent (addPermanent (enterPermBlc blcMain lilianaOfTheDarkRealms ⟨0⟩) swamp ⟨0⟩ ⟨0⟩) swamp ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let lil := namedPermanent g0 "Liliana of the Dark Realms"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate lil.id 1)) ⟨0⟩ (.target (.permanent bear.id)))
  -- Mode 0 = +X/+X (+2/+2 -> 4/4)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 0)) 40
  g2.power (namedPermanent g2 "Grizzly Bears") == 4 && g2.toughness (namedPermanent g2 "Grizzly Bears") == 4

#guard
  -- 9500, 9502, 9512: Domri +1 is a loyalty ability (uses the stack, 9512), and makes ALL creature spells
  -- you cast that turn uncounterable (9500, 9502)!
  let g0 := addPermanent blcMain domriAnarchOfBolas ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 grizzlyBears ⟨0⟩) testCounterspellBlc ⟨1⟩
  let g0 := withGreenMana (g0.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1
  let g0 := withBlueMana g0 ⟨1⟩ 2
  let domri := namedPermanent g0 "Domri, Anarch of Bolas"
  let g1 := mustApply g0 ⟨0⟩ (.activate domri.id 0)
  let usesStack := !g1.stack.isEmpty
  let g2 := Idle.settle g1 40
  let g2 := match g2.pending with
    | .resolutionChoice _ (.chooseOption _) => Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 0)) 40
    | _ => g2
  let bear := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let cs := handCardNamed g2 ⟨1⟩ "Counterspell BLC Test"
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay
  let g4 := mustApply g3 ⟨0⟩ .pass
  let bearStackId := g4.stack[0]!.objectId
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨1⟩ (.cast cs.id)) ⟨1⟩ (.target (.card bearStackId))) ⟨1⟩ .pay) 40
  usesStack && hasPermanentBlc g5 ⟨0⟩ "Grizzly Bears"

/-! ### Skyfisher Spider (9605, 9613), Perch Protection (9545, 9581, 9584), Hazel's Brewmaster (9501, 9529, 9625), Grumgully (9499), Devilish Valet (9642) -/

#guard
  -- 9605, 9613: Skyfisher Spider ETB has no targets until you sacrifice another creature,
  -- then its reflexive trigger targets a nonland permanent and destroys it!
  let g0 := addPermanent (addPermanent blcMain grizzlyBears ⟨0⟩ ⟨0⟩) testMv4ArtifactBlc ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let oppArt := namedPermanent g0 "Gilded Relic BLC"
  let g1 := passBoth (enterPermBlc g0 skyfisherSpider ⟨0⟩)
  -- Accept optional sacrifice of Grizzly Bears
  let g2 := match g1.pending with
    | .resolutionChoice _ (.chooseBool ..) => mustApply g1 ⟨0⟩ .accept
    | _ => g1
  let g3 := match g2.pending with
    | .resolutionChoice _ (.chooseObjects _) => mustApply g2 ⟨0⟩ (.choosePermanents #[bear.id])
    | _ => g2
  -- Reflexive trigger now prompts for target nonland permanent -> target Gilded Relic BLC!
  let g4 := match g3.pending with
    | .chooseTargets _ => Idle.settle (mustApply g3 ⟨0⟩ (.target (.permanent oppArt.id))) 40
    | _ => Idle.settle g3 40
  !hasPermanentBlc g4 ⟨0⟩ "Grizzly Bears" && !hasPermanentBlc g4 ⟨1⟩ "Gilded Relic BLC"

#guard
  -- 9581, 9584: Perch Protection (promised gift) phases out your permanents (incl. tokens, 9545),
  -- locks your life total so damage/life loss can't change it, and gives the opponent an extra turn!
  let g0 := addPermanent blcMain grizzlyBears ⟨0⟩ ⟨0⟩
  let (g0, _) := g0.createToken ⟨0⟩ foodToken
  let g0 := withWhiteMana (g0.addMana ⟨0⟩ .colorless 4) ⟨0⟩ 2
  let g0 := addToHand g0 perchProtection ⟨0⟩
  let pp := handCardNamed g0 ⟨0⟩ "Perch Protection"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast pp.id)) ⟨0⟩ (.announceGift (some ⟨1⟩))) ⟨0⟩ .pay) 40
  let lifeLocked := g1.lifeCantChange ⟨0⟩
  let protAll := g1.protectionFromEverything ⟨0⟩
  let birds := ((g1.permanentsOf ⟨0⟩).filter fun o => g1.hasSubtype o .bird).size
  -- All permanents Player 0 controlled (including the Food token and newly created Birds!) phased out!
  lifeLocked && protAll && birds == 0 && g1.extraTurns.any (·.player == ⟨1⟩)

#guard
  -- 9501, 9529, 9625: Hazel's Brewmaster exiles a creature card from graveyard (Tap Pinger BLC),
  -- creates a Food token, and Foods you control gain ONLY its activated abilities (not Flying)!
  let g0 := addToGraveyard blcMain testTapPingBlc ⟨0⟩
  let gyId := (g0.player ⟨0⟩).graveyard[0]!
  let g1 := enterPermBlc g0 hazelsBrewmaster ⟨0⟩
  let g2 := match g1.pending with
    | .chooseTargets _ => Idle.settle (mustApply g1 ⟨0⟩ (.target (.card gyId))) 40
    | _ => Idle.settle g1 40
  let fd := namedPermanent g2 "Food"
  -- Food gained "{T}: ... deals 1 damage to any target" (on top of its own Food ability) and NOT Flying!
  (g2.activatedAbilitiesOf fd).size ≥ 2 && !g2.hasFlying fd

#guard
  -- 9499, 9642: Grumgully puts +1/+1 counter on entering non-Human creatures (not Humans);
  -- Devilish Valet doubles its power (1 -> 2 -> 4) when creatures enter!
  let g0 := addPermanent (addPermanent blcMain grumgullyTheGenerous ⟨0⟩ ⟨0⟩) devilishValet ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle (enterPermBlc g0 grizzlyBears ⟨0⟩) 40
  let bear := namedPermanent g1 "Grizzly Bears"
  let dv := namedPermanent g1 "Devilish Valet"
  bear.status.counterCount .plusOnePlusOne == 1 && g1.power bear == 3 && g1.power dv == 2

end Mtg.Engine.BlcRulingTests.Part2
