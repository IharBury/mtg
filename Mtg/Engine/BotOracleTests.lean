import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TheBrothersWarTransformers
import Mtg.Engine.Catalog.TheBrothersWarCommander
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# The Brothers' War Transformers Cards (BOT) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *The Brothers' War Transformers Cards*
(BOT) is recorded in `uniqueOracleRulings` (49 unique comments across all 15
playable double-faced cards / 239 card-ruling pairs: 43 new BOT rulings
`16396–16438` plus 6 shared with earlier sets `936–940` and `6881`). Full BOT
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

- **`Part1` (table invariants & verbatim ruling text checks)**: verifies
  `uniqueOracleRulingCount`, `uniqueBotOracleRulingCount`, set tagging, and
  verbatim text via `checkRulingCommentsExact` for all 43 new BOT rulings
  (`16396–16438`).
- **`Part2` (live `Game` `#guard`s)**: executes live gameplay scenarios
  verifying all 15 BOT double-faced cards and all 49 official rulings:
  More Than Meets the Eye (CR 702.162a), Living Metal (CR 702.161a), Convert
  (CR 701.28), `Arcee`, `Blaster`, `Blitzwing`, `Cyclonus`, `Flamewar`,
  `Goldbug`, `Jetfire`, `Megatron`, `Optimus Prime`, `Prowl`, `Ratchet`,
  `Slicer`, `Soundwave`, `Starscream`, and `Ultra Magnus`.
-/

namespace Mtg.Engine.BotRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 16438
#guard uniqueBotOracleRulingCount == 49
#guard uniqueBotOracleRulings.all (fun r => (botRuling r.id).id == r.id)
#guard uniqueBotOracleRulings.all (fun r => r.sets.any (· == "bot"))
#guard (uniqueBotOracleRulings.filter (fun r => r.id ≥ 16396)).size == 43

/-! ### Complete verbatim check for all 43 new BOT rulings (16396–16438) -/

#guard (checkRulingCommentsExact #[
  (16396, "\"Living metal\" means \"As long as it's your turn, this permanent is an artifact creature in addition to its other types.\""),
  (16397, "\"More Than Meets the Eye [cost]\" means \"You may cast this card converted by paying [cost] rather than its mana cost.\" It functions in any zone from which the spell can be cast."),
  (16398, "After Blitzwing, Adaptive Assailant converts into Blitzwing, Cruel Tormentor, it's still an attacking creature in combat. It will still have any gained abilities, including the ability it gained at the beginning of combat. Notably, if it has somehow gained double strike, it will convert before dealing combat damage in the regular combat damage step."),
  (16399, "After Cyclonus, Cybertronian Fighter converts into Cyclonus, the Saboteur, it's still an attacking creature in combat, and will still have any gained abilities. Notably, if it has somehow gained double strike, it will convert before dealing combat damage in the regular combat damage step. This may cause it to convert again when it deals combat damage to a player a second time."),
  (16400, "An artifact creature card put onto the battlefield by Ultra Magnus, Tactician's last ability is an attacking creature, but since it wasn't declared as an attacker, it never \"attacked,\" and this will not cause abilities that trigger when a creature attacks to trigger."),
  (16401, "Any triggered ability of another card that triggers whenever a permanent transforms will also trigger whenever a permanent converts."),
  (16402, "Because it has a target, Jetfire, Ingenious Scientist's activated ability isn't a mana ability. It uses the stack and can be responded to."),
  (16403, "Bolster doesn't target; you choose the creature to put the counters on as the attack triggered ability resolves."),
  (16404, "Converting a permanent doesn't affect any Auras or Equipment that are attached to it. Similarly, any counters on the permanent will remain on that permanent after it converts. Any continuous effects from a resolved spell or ability will continue to affect it. Any spells or abilities on the stack that target a permanent continue to do so after that permanent converts."),
  (16405, "Converting into Blaster, Morale Booster from Blaster, Combat DJ does not cause it to get counters from its modular ability."),
  (16406, "Determining what excess damage would be dealt to a creature is similar to how combat damage from a creature with trample is handled. Start with the amount of damage being dealt to the creature and determine what is \"lethal.\" This is usually the creature's toughness minus the amount of damage that it already has marked on it, but ignoring any replacement or prevention effects that will modify this damage. Also ignore whether the creature has an ability such as indestructible that will result in it not being destroyed by this damage."),
  (16407, "For Soundwave, Superior Captain's abilities, if a spell you are casting has an {X} in its mana cost, use the value chosen for X to determine its total mana value."),
  (16408, "If Blaster, Combat DJ dies at the same time as one or more artifact creatures or Vehicles, the modular abilities it was granting to each of them will trigger."),
  (16409, "If Blaster, Combat DJ somehow enters the battlefield at the same time as one or more other artifact creatures or Vehicles, none of those creatures or Vehicles will have modular 1 due to Blaster's ability until after they have entered, so they will not enter with the additional +1/+1 counter."),
  (16410, "If Blaster, Morale Booster has fewer than X +1/+1 counters on it as its activated ability resolves, all of its +1/+1 counters are moved."),
  (16411, "If Goldbug, Humanity's Ally dies before combat damage is dealt to attacking Humans, the damage won't be prevented. For example, this can occur if Goldbug is blocked by a creature with first strike."),
  (16412, "If Megatron has deathtouch as the reflexive triggered ability resolves, 1 damage is lethal damage, and any amount beyond that is excess damage."),
  (16413, "If a creature with one or more +1/+1 counters on it gets enough -1/-1 counters put on it to cause it to die, it leaves the battlefield with all those counters on it. The modular ability will put a number of +1/+1 counters on the target artifact creature equal to the number of +1/+1 counters on this creature before it left the battlefield."),
  (16414, "If a spell you cast without paying its mana cost has an {X} in its mana cost, you must choose 0 as the value of X."),
  (16415, "If a static ability of another permanent applies only to noncreature permanents, that ability applies to a Vehicle with living metal only during your opponents' turns. For example, if you control Arcee, Acrobatic Coupe and March of the Machines, Arcee will be a 2/2 artifact creature during your turn and a 3/3 artifact creature (because its mana value is 3) during each opponent's turn."),
  (16416, "If the target creature is an illegal target by the time the reflexive triggered ability tries to resolve, the ability won't resolve. It won't deal damage to any player."),
  (16417, "If you copy a permanent spell cast this way, the copy has the characteristics of the card's back face, even though it isn't itself a double-faced card."),
  (16418, "If you don't cast the copy, it ceases to exist the next time state-based actions are checked. The exiled card stays exiled whether you cast the copy or not."),
  (16419, "Mana that you add with Jetfire, Ingenious Scientist's activated ability can be used on anything that isn't a nonartifact spell. This includes paying costs to activate abilities of both artifact and nonartifact permanents, paying ward costs, and so on."),
  (16420, "Multiple instances of gaining life that happen at the same time will cause Ratchet, Field Medic's last ability to trigger that many times. However, it can convert only once when that happens. Once it has converted due to that triggered ability, the rest of the abilities will resolve and do nothing."),
  (16421, "Once you've determined that there would be excess damage and how much damage is excess, Megatron simultaneously deals damage to the creature and to that creature's controller, then converts. The damage may be modified by replacement or prevention effects."),
  (16422, "Players must pay all costs and follow all normal timing rules to play cards they own that were exiled by Prowl, Stoic Strategist."),
  (16423, "Ratchet, Field Medic's last ability doesn't require a target. If you convert Ratchet as it resolves, a second ability triggers and you choose a target for it. Players may respond to this new triggered ability as normal."),
  (16424, "Similarly, an ability of another card that instructs you to \"transform\" one of these cards will cause you to convert it, even if that ability doesn't use the word \"convert.\""),
  (16425, "Soundwave, Sonic Spy's triggered ability can target only an instant or sorcery card with mana value exactly equal to the amount of damage dealt to the player by creature tokens you control."),
  (16426, "The convert keyword action functions the same way as the transform keyword action found on some other cards; to convert a permanent on the battlefield, turn it over so that its other face is up."),
  (16427, "The cost is an alternative cost, so it can't be combined with any other alternative costs. It can be combined with any applicable additional costs."),
  (16428, "The exiled cards' owners may play them for as long as they remain exiled, but the triggered ability that causes you to draw a card will trigger only if Prowl is still on the battlefield as Prowl, Stoic Strategist."),
  (16429, "The mana value of a converted permanent on the battlefield is equal to the mana value of the card's front face, no matter which face is up."),
  (16430, "The same is true if it converts before combat damage, so be careful with that second spell!"),
  (16431, "To bolster 2, put two +1/+1 counters on the creature with the least toughness among creatures you control. If more than one creature is tied for the least toughness, choose one of them."),
  (16432, "To determine the total cost of a spell, start with the mana cost or alternative cost (such as a More Than Meets the Eye cost) you're paying, add any cost increases, then apply any cost reductions. The mana value of a spell cast using More Than Meets the Eye is determined by the mana cost on the front face of the card, no matter what the total cost to cast the spell was."),
  (16433, "Ultra Magnus's controller chooses which player or planeswalker the artifact creature is attacking. It doesn't have to be the same player or planeswalker that Ultra Magnus is attacking."),
  (16434, "When you cast a spell using its More Than Meets the Eye ability, the card is put onto the stack with its back face up. The resulting spell has all characteristics of that face."),
  (16435, "When you goad a creature, that creature must attack each combat if able and must attack a player other than you if able. It stays goaded until your next turn."),
  (16436, "While it's a creature, the Vehicle has its printed power and toughness."),
  (16437, "You don't get to look at the cards exiled by Flamewar, Streetwise Operative's triggered ability."),
  (16438, "Zero is even.")
]).isNone

end Mtg.Engine.BotRulingTests.Part1

namespace Mtg.Engine.BotRulingTests.Part2

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests

private def botMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def botMain3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def stepToChoiceBot (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ | .chooseTargets _ | .chooseLegend _ _ _
    | .chooseAlternativeCast _ _ | .chooseX _ | .chooseMode _ | .payWard .. => g
    | _ => stepToChoiceBot (applyIdle g) n

private def advanceToNextTurnMainBot (g : Game) (p : PlayerId) : Nat → Game
  | 0 => g
  | n + 1 =>
    let g1 := skipTo (skipTo g .end 80) .upkeep 60
    let g2 := skipTo g1 .precombatMain 60
    if g2.activePlayer == p then g2 else advanceToNextTurnMainBot g2 p n

private def addConvertedPerm (g : Game) (card : CardDef) (owner ctrl : PlayerId) : Game :=
  let g1 := addPermanent g card owner ctrl
  let o := namedPermanent g1 card.name
  g1.transformPermanent ctrl (some o.id)

private def testNoCreatureSpells : CardDef :=
  fromOracle [
    "Test Creature Spell Ban",
    "{2}",
    "Artifact",
    "Your opponents can't cast creature spells."
  ]

private def testArtifactReducer : CardDef :=
  fromOracle [
    "Test Artifact Cost Reducer",
    "{2}",
    "Artifact",
    "Artifact spells you cast cost {1} less to cast."
  ]

private def testCreatureReducer : CardDef :=
  fromOracle [
    "Test Creature Cost Reducer",
    "{2}",
    "Artifact",
    "Creature spells you cast cost {1} less to cast."
  ]

private def testTransformSpell : CardDef :=
  fromOracle [
    "Test Transform Target",
    "{U}",
    "Instant",
    "Transform target permanent."
  ]

private def testTransformWatcher : CardDef :=
  fromOracle [
    "Test Transform Watcher",
    "{2}",
    "Artifact",
    "Whenever a permanent you control transforms, draw a card."
  ]

private def testMarchOfMachines : CardDef :=
  fromOracle [
    "Test March of the Machines",
    "{3}{U}",
    "Enchantment",
    "Each noncreature artifact is an artifact creature with power and toughness each equal to its mana value."
  ]

private def testHuman22 : CardDef :=
  fromOracle [
    "Test Human Knight",
    "{1}{W}",
    "Creature — Human Knight",
    "2/2"
  ]

private def testFirstStrike33 : CardDef :=
  fromOracle [
    "Test First Striker",
    "{2}{R}",
    "Creature — Soldier",
    "3/3",
    "First strike"
  ]

private def testMv5Artifact : CardDef :=
  fromOracle [
    "Test Relic Five",
    "{5}",
    "Artifact"
  ]

private def testMv0Artifact : CardDef :=
  fromOracle [
    "Test Zero Relic",
    "{0}",
    "Artifact"
  ]

private def testXDamageSpell : CardDef :=
  fromOracle [
    "Test X Burn",
    "{X}{R}",
    "Sorcery",
    "Test X Burn deals X damage to any target."
  ]

private def testMv2Instant : CardDef :=
  fromOracle [
    "Test Two Mana Draw",
    "{1}{U}",
    "Instant",
    "Draw a card."
  ]

private def testMv3Instant : CardDef :=
  fromOracle [
    "Test Three Mana Draw",
    "{2}{U}",
    "Instant",
    "Draw two cards."
  ]

private def testIndestructible22 : CardDef :=
  fromOracle [
    "Test Indestructible Bear",
    "{2}{W}",
    "Creature — Golem",
    "2/2",
    "Indestructible"
  ]

private def testPreventNext3 : CardDef :=
  fromOracle [
    "Test Prevent Three",
    "{W}",
    "Instant",
    "Prevent the next 3 damage that would be dealt to target creature this turn."
  ]

private def testDoubleTargetSpell : CardDef :=
  fromOracle [
    "Test Twin Buff",
    "{1}{W}",
    "Instant",
    "Up to two target creatures each get +1/+1 until end of turn."
  ]

private def testArtCreat22 : CardDef :=
  fromOracle [
    "Test Construct Two",
    "{2}",
    "Artifact Creature — Construct",
    "2/2"
  ]

private def testArtCreatAttackTrig : CardDef :=
  fromOracle [
    "Test Attack Bot",
    "{3}",
    "Artifact Creature — Construct",
    "3/3",
    "Whenever this creature attacks, draw a card."
  ]

private def testNonArtAbilityPerm : CardDef :=
  fromOracle [
    "Test Nonartifact Activator",
    "{1}{G}",
    "Enchantment",
    "{2}: Draw a card."
  ]

private def testWard2Creature : CardDef :=
  fromOracle [
    "Test Ward Two",
    "{2}{U}",
    "Creature — Wizard",
    "2/2",
    "Ward {2}"
  ]

private def testPutTwoMinusCounters : CardDef :=
  fromOracle [
    "Test Blight Bolt",
    "{1}{B}",
    "Instant",
    "Put two -1/-1 counters on target creature."
  ]

private def testDestroyAllCreatures : CardDef :=
  fromOracle [
    "Test Wrath Bot",
    "{2}{W}{W}",
    "Sorcery",
    "Destroy all creatures."
  ]

private def testGrantDoubleStrike : CardDef :=
  fromOracle [
    "Test Double Strike Aura",
    "{1}{R}",
    "Instant",
    "Target creature gains double strike until end of turn."
  ]

/-! ### 1. More Than Meets the Eye (CR 702.162a — rulings 6881, 16397, 16417, 16427, 16432, 16434) -/

#guard
  -- Cast Prowl converted from hand for {2}{W}: back face on stack (noncreature Vehicle), MV 4, enters converted
  let g0 := withWhiteMana (addToHand botMain prowlStoicStrategist ⟨0⟩) ⟨0⟩ 3
  let pCard := handCardNamed g0 ⟨0⟩ "Prowl, Stoic Strategist"
  let gAsk := mustApply g0 ⟨0⟩ (.cast pCard.id)
  let gChoose := mustApply gAsk ⟨0⟩ (.announceAlternativeCast true)
  let gOnStack := mustApply gChoose ⟨0⟩ .pay
  let stackSpell := (gOnStack.stack.back?.bind fun se => gOnStack.findObject? se.objectId).getD pCard
  let stackOk :=
    gOnStack.name stackSpell == "Prowl, Pursuit Vehicle" &&
    gOnStack.isArtifact stackSpell && !gOnStack.isCreature stackSpell &&
    gOnStack.hasSubtype stackSpell .vehicle &&
    gOnStack.objectManaValue stackSpell == 4 &&
    stackSpell.status.transformed
  let gResolved := Idle.settle gOnStack 20
  let bfProwl := namedPermanent gResolved "Prowl, Pursuit Vehicle"
  stackOk && bfProwl.status.transformed && gResolved.objectManaValue bfProwl == 4

#guard
  -- Non-creature back face bypasses creature-spell ban (mustCastConverted); artifact reducer applies, creature reducer does not
  let g0 := withWhiteMana
    (addToHand
      (addPermanent (addPermanent (addPermanent botMain testNoCreatureSpells ⟨1⟩ ⟨1⟩)
        testArtifactReducer ⟨0⟩ ⟨0⟩) testCreatureReducer ⟨0⟩ ⟨0⟩)
      prowlStoicStrategist ⟨0⟩) ⟨0⟩ 2
  let pCard := handCardNamed g0 ⟨0⟩ "Prowl, Stoic Strategist"
  let gAsk := mustApply g0 ⟨0⟩ (.cast pCard.id)
  -- Declining MTMTE is forbidden because creature spells can't be cast
  let declineRejected := !(gAsk.apply ⟨0⟩ (.announceAlternativeCast false)).isOk
  -- Paying MTMTE ({2}{W} reduced by {1} for artifact spell = {1}{W}, NOT reduced by creature reducer) succeeds with 2 white mana!
  let gChoose := mustApply gAsk ⟨0⟩ (.announceAlternativeCast true)
  let costOk := gChoose.proposedSpell.any fun prop => prop.cost == ManaCost.ofGenericAndColor 1 .white
  let gDone := Idle.settle (mustApply gChoose ⟨0⟩ .pay) 20
  declineRejected && costOk && onBattlefield gDone "Prowl, Pursuit Vehicle"

#guard
  -- Commander zone MTMTE cast adds commander tax on recast (rulings 16397, 16427, 16432)
  let (g0, cmdObj) := botMain.allocObject prowlStoicStrategist ⟨0⟩ .command none (isCommander := true)
  let g1 := withWhiteMana g0 ⟨0⟩ 3
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast cmdObj.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 20
  let prowlBf := namedPermanent g2 "Prowl, Pursuit Vehicle"
  -- Move Prowl back to command zone and cast converted a second time: {2}{W} + {2} commander tax = {4}{W}
  let (g3, cmdId2) := g2.move prowlBf.id .command none
  let g4 := withWhiteMana g3 ⟨0⟩ 5
  let gChoose2 := mustApply (mustApply g4 ⟨0⟩ (.cast cmdId2)) ⟨0⟩ (.announceAlternativeCast true)
  let taxCostOk := gChoose2.proposedSpell.any fun prop => prop.cost == { symbols := #[.generic 2, .colored .white, .generic 2] }
  let g5 := Idle.settle (mustApply gChoose2 ⟨0⟩ .pay) 20
  taxCostOk && onBattlefield g5 "Prowl, Pursuit Vehicle"

#guard
  -- Copying a permanent spell cast via MTMTE creates a copy with back-face characteristics (ruling 16417)
  let g0 := withWhiteMana
    (addToHand (addPermanent botMain lithoformEngine ⟨0⟩ ⟨0⟩) prowlStoicStrategist ⟨0⟩) ⟨0⟩ 7
  let pCard := handCardNamed g0 ⟨0⟩ "Prowl, Stoic Strategist"
  let eng := namedPermanent g0 "Lithoform Engine"
  let gOnStack := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast pCard.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let spellId := gOnStack.stack.back!.objectId
  -- Lithoform Engine's 3rd ability (idx 2): "{4}, {T}: Copy target permanent spell you control."
  let gCopyAct := mustApply (mustApply (mustApply gOnStack ⟨0⟩ (.activate eng.id 2)) ⟨0⟩ (.target (.card spellId))) ⟨0⟩ .pay
  -- Resolve Lithoform Engine's ability so the copy is on the stack above original
  let gCopied :=
    let gA := mustApply gCopyAct ⟨0⟩ .pass
    mustApply gA ⟨1⟩ .pass
  let topCopy? := gCopied.stack.back?.bind fun se => gCopied.findObject? se.objectId
  let copyStackOk := topCopy?.any fun o =>
    o.isCopy && gCopied.name o == "Prowl, Pursuit Vehicle" &&
    gCopied.isArtifact o && !gCopied.isCreature o && o.status.transformed
  -- Resolve both (legend rule triggers because both are legendary Prowl, Pursuit Vehicle!)
  let gLegend := stepToChoiceBot gCopied 30
  let legendTriggered := match gLegend.pending with | .chooseLegend _ _ _ => true | _ => false
  copyStackOk && legendTriggered

/-! ### 2. Living Metal & Convert interactions (rulings 16396, 16401, 16404, 16415, 16424, 16426, 16429, 16436) -/

#guard
  -- Ruling 16415: Arcee, Acrobatic Coupe + March of the Machines: 2/2 on your turn, 3/3 (MV 3) on opponent's turn
  let g0 := addPermanent (addConvertedPerm botMain arceeSharpshooter ⟨0⟩ ⟨0⟩) testMarchOfMachines ⟨0⟩ ⟨0⟩
  let arceeYourTurn := namedPermanent g0 "Arcee, Acrobatic Coupe"
  let yourTurnOk :=
    g0.isArtifact arceeYourTurn && g0.isCreature arceeYourTurn &&
    g0.power arceeYourTurn == 2 && g0.toughness arceeYourTurn == 2 &&
    g0.objectManaValue arceeYourTurn == 3
  let gOpp := advanceToNextTurnMainBot g0 ⟨1⟩ 3
  let arceeOppTurn := namedPermanent gOpp "Arcee, Acrobatic Coupe"
  let oppTurnOk :=
    gOpp.isArtifact arceeOppTurn && gOpp.isCreature arceeOppTurn &&
    gOpp.power arceeOppTurn == 3 && gOpp.toughness arceeOppTurn == 3 &&
    gOpp.objectManaValue arceeOppTurn == 3
  yourTurnOk && oppTurnOk

#guard
  -- Rulings 16401, 16404, 16424, 16426: "Transform target permanent" converts BOT card, preserves counters, triggers transform watcher
  let g0 := withBlueMana (addToHand (addPermanent (addPermanent botMain prowlStoicStrategist ⟨0⟩ ⟨0⟩)
    testTransformWatcher ⟨0⟩ ⟨0⟩) testTransformSpell ⟨0⟩) ⟨0⟩ 1
  let prowl0 := namedPermanent g0 "Prowl, Stoic Strategist"
  let g1 := g0.addPlusOnePlusOneTo prowl0 2
  let sp := handCardNamed g1 ⟨0⟩ "Test Transform Target"
  let gDone := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sp.id (.permanent prowl0.id)) ⟨0⟩ .pay) 30
  let prowlBack := namedPermanent gDone "Prowl, Pursuit Vehicle"
  prowlBack.status.transformed &&
    prowlBack.status.plusOnePlusOne == 2 &&
    (gDone.player ⟨0⟩).hand.size == 1

/-! ### 3. Arcee, Sharpshooter // Arcee, Acrobatic Coupe -/

#guard
  -- Back face counts distinct friendly creatures/Vehicles targeted; front face removes 1+ counters (X ≥ 1), deals X damage & converts
  let g0 := withWhiteMana (addToHand (addPermanent (addConvertedPerm botMain arceeSharpshooter ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) testDoubleTargetSpell ⟨0⟩) ⟨0⟩ 3
  let arcee0 := namedPermanent g0 "Arcee, Acrobatic Coupe"
  let bear := namedPermanent g0 "Grizzly Bears"
  let sp := handCardNamed g0 ⟨0⟩ "Test Twin Buff"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩
    (.targets #[.permanent arcee0.id, .permanent bear.id])) ⟨0⟩ .pay
  let gAfterBack := Idle.settle gCast 30
  let arceeFront := namedPermanent gAfterBack "Arcee, Sharpshooter"
  let gotTwoCounters := !arceeFront.status.transformed && arceeFront.status.plusOnePlusOne == 2
  -- Activate front face ability targeting opponent's Hill Giant: X = 0 rejected, X = 2 deals 2 damage and converts back!
  let gTarget := withWhiteMana (addPermanent gAfterBack hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ 1
  let giant := namedPermanent gTarget "Hill Giant"
  let arceeF := namedPermanent gTarget "Arcee, Sharpshooter"
  let gActX := mustApply gTarget ⟨0⟩ (.activate arceeF.id 0)
  let zeroRejected := !(gActX.apply ⟨0⟩ (.chooseX 0)).isOk
  let gActDone := Idle.settle (mustApply (mustApply (mustApply gActX ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 30
  let arceeBack2 := namedPermanent gActDone "Arcee, Acrobatic Coupe"
  let giantAfter := namedPermanent gActDone "Hill Giant"
  gotTwoCounters && zeroRejected && arceeBack2.status.transformed &&
    arceeBack2.status.plusOnePlusOne == 0 && giantAfter.status.damage == 2

/-! ### 4. Blaster, Combat DJ // Blaster, Morale Booster (rulings 16405, 16408, 16409, 16410, 16413) -/

#guard
  -- Rulings 16405, 16410: putting +1/+1 counter on Blaster converts it WITHOUT modular 3 counters;
  -- moving X > available counters moves all remaining counters, grants haste, and converts back
  let g0 := addPermanent (addPermanent botMain blasterCombatDj ⟨0⟩ ⟨0⟩) testArtCreat22 ⟨0⟩ ⟨0⟩
  let bl0 := namedPermanent g0 "Blaster, Combat DJ"
  -- Put 2 +1/+1 counters on Blaster -> triggers convert into Blaster, Morale Booster (still only 2 counters, NOT 5!)
  let g1 := Idle.settle ((g0.addPlusOnePlusOneTo bl0 2).receivePriority ⟨0⟩) 30
  let blBack := namedPermanent g1 "Blaster, Morale Booster"
  let noModular3OnConvert := blBack.status.transformed && blBack.status.plusOnePlusOne == 2
  -- Activate "{X}, {T}: Move X +1/+1 counters..." with X = 3 when Blaster only has 2 counters (ruling 16410)
  let g2 := withGreenMana g1 ⟨0⟩ 3
  let blB := namedPermanent g2 "Blaster, Morale Booster"
  let bot2 := namedPermanent g2 "Test Construct Two"
  let gAct := Idle.settle (mustApply (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate blB.id 0))
    ⟨0⟩ (.chooseX 3)) ⟨0⟩ (.target (.permanent bot2.id))) ⟨0⟩ .pay) 30
  let blFront2 := namedPermanent gAct "Blaster, Combat DJ"
  let botAfter := namedPermanent gAct "Test Construct Two"
  noModular3OnConvert && !blFront2.status.transformed &&
    blFront2.status.plusOnePlusOne == 0 &&
    botAfter.status.plusOnePlusOne == 2 && gAct.hasHaste botAfter

#guard
  -- Ruling 16413: dying to -1/-1 counters still moves pre-death +1/+1 counters via granted modular 1!
  let art11 : CardDef := fromOracle ["Test Tiny Bot", "{1}", "Artifact Creature — Servo", "1/1"]
  let gS0 := withBlackMana (addToHand (addPermanent (addPermanent botMain blasterCombatDj ⟨0⟩ ⟨0⟩)
    art11 ⟨0⟩ ⟨0⟩) testPutTwoMinusCounters ⟨0⟩) ⟨0⟩ 2
  let tiny := namedPermanent gS0 "Test Tiny Bot"
  let gS1 := gS0.addPlusOnePlusOneTo tiny 1
  let sp := handCardNamed gS1 ⟨0⟩ "Test Blight Bolt"
  let bl := namedPermanent gS1 "Blaster, Combat DJ"
  -- Blight Bolt puts two -1/-1 counters on 1/1 with one +1/+1 counter -> dies as 0/0 with 1 +1/+1 counter in LKI -> modular targets Blaster!
  let gMid := stepToChoiceBot (mustApply (proposeTargeted gS1 ⟨0⟩ sp.id (.permanent tiny.id)) ⟨0⟩ .pay) 30
  let gAcc := stepToChoiceBot (mustApply gMid ⟨0⟩ (.target (.permanent bl.id))) 30
  let gEnd := Idle.settle (mustApply gAcc ⟨0⟩ .accept) 40
  -- Blaster received the 1 +1/+1 counter and then converted into Blaster, Morale Booster!
  let blAfter := namedPermanent gEnd "Blaster, Morale Booster"
  blAfter.status.transformed && blAfter.status.plusOnePlusOne == 1

#guard
  -- Ruling 16408: Blaster + another artifact creature dying simultaneously triggers granted modular 1
  let indArt : CardDef := fromOracle ["Test Indest Art Bot", "{3}", "Artifact Creature — Golem", "2/2", "Indestructible"]
  let g1 := withWhiteMana (addToHand (addPermanent (addPermanent (addPermanent botMain blasterCombatDj ⟨0⟩ ⟨0⟩)
    testArtCreat22 ⟨0⟩ ⟨0⟩) indArt ⟨0⟩ ⟨0⟩) testDestroyAllCreatures ⟨0⟩) ⟨0⟩ 4
  let bot2 := namedPermanent g1 "Test Construct Two"
  let indG := namedPermanent g1 "Test Indest Art Bot"
  let g2 := g1.addPlusOnePlusOneTo bot2 1
  let wrath := handCardNamed g2 ⟨0⟩ "Test Wrath Bot"
  let gMid := stepToChoiceBot (mustApply (mustApply g2 ⟨0⟩ (.cast wrath.id)) ⟨0⟩ .pay) 30
  let gAcc := stepToChoiceBot (mustApply gMid ⟨0⟩ (.target (.permanent indG.id))) 30
  let gEnd := Idle.settle (mustApply gAcc ⟨0⟩ .accept) 30
  !onBattlefield gEnd "Blaster, Combat DJ" &&
    !onBattlefield gEnd "Test Construct Two" &&
    (namedPermanent gEnd "Test Indest Art Bot").status.plusOnePlusOne == 1

/-! ### 5. Blitzwing, Cruel Tormentor // Blitzwing, Adaptive Assailant (ruling 16398) -/

#guard
  -- Front face end step: opponent lost 0 life -> converts; opponent lost 3 life -> loses 3 more and stays front face
  let g0 := addPermanent botMain blitzwingCruelTormentor ⟨0⟩ ⟨0⟩
  let gConv := Idle.settle (skipTo g0 .end 40) 30
  let convertedOnZero := onBattlefield gConv "Blitzwing, Adaptive Assailant" && (gConv.player ⟨1⟩).life == 20
  -- Case 2: opponent lost 3 life this turn (Lightning Bolt) -> Blitzwing makes them lose 3 more (20 -> 17 -> 14) and stays front!
  let gB0 := withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1
  let bolt := handCardNamed gB0 ⟨0⟩ "Lightning Bolt"
  let gB1 := Idle.settle (mustApply (proposeTargeted gB0 ⟨0⟩ bolt.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let gHit := Idle.settle (skipTo gB1 .end 40) 30
  let doubledLifeLoss := onBattlefield gHit "Blitzwing, Cruel Tormentor" && (gHit.player ⟨1⟩).life == 14
  convertedOnZero && doubledLifeLoss

#guard
  -- Ruling 16398: Back face gains flying or indestructible at random at beginning of combat;
  -- with double strike, deals 3 first-strike damage, converts to 6/5 Cruel Tormentor (keeping gained keyword & double strike),
  -- and deals 6 regular combat damage (total 9 damage)!
  let g0 := withRedMana (addToHand (addConvertedPerm botMain blitzwingCruelTormentor ⟨0⟩ ⟨0⟩)
    testGrantDoubleStrike ⟨0⟩) ⟨0⟩ 2
  let bw0 := namedPermanent g0 "Blitzwing, Adaptive Assailant"
  let dsSp := handCardNamed g0 ⟨0⟩ "Test Double Strike Aura"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ dsSp.id (.permanent bw0.id)) ⟨0⟩ .pay) 20
  let gAtk := skipToPending g1 .declareAttackers 40
  let bw1 := namedPermanent gAtk "Blitzwing, Adaptive Assailant"
  let gainedKeyword := gAtk.hasFlying bw1 || gAtk.hasIndestructible bw1
  let gAfterCombat := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[bw1.id])) .postcombatMain 60
  let bw2 := namedPermanent gAfterCombat "Blitzwing, Cruel Tormentor"
  let keptKeyword := gAfterCombat.hasFlying bw2 || gAfterCombat.hasIndestructible bw2
  gainedKeyword && keptKeyword && !bw2.status.transformed && (gAfterCombat.player ⟨1⟩).life == 11

/-! ### 6. Cyclonus, the Saboteur // Cyclonus, Cybertronian Fighter (ruling 16399) -/

#guard
  -- Back face deals combat damage -> converts to Cyclonus, the Saboteur and creates an additional full beginning phase
  -- (untap, upkeep, draw) right after combat!
  let g0 := addConvertedPerm botMain cyclonusTheSaboteur ⟨0⟩ ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let cyc := namedPermanent gAtk "Cyclonus, Cybertronian Fighter"
  let handBefore := (gAtk.player ⟨0⟩).hand.size
  let gComb := mustApply gAtk ⟨0⟩ (.declareAttackers #[cyc.id])
  -- Step to upkeep after combat -> should be the extra beginning phase's upkeep (same turn!), Cyclonus untapped and converted!
  let gExtraUpkeep := skipTo gComb .upkeep 60
  let cycUpk := namedPermanent gExtraUpkeep "Cyclonus, the Saboteur"
  let gPostMain := skipTo gExtraUpkeep .postcombatMain 60
  gExtraUpkeep.turnNumber == gAtk.turnNumber &&
    gExtraUpkeep.activePlayer == ⟨0⟩ &&
    !cycUpk.status.transformed &&
    !cycUpk.status.tapped &&
    (gPostMain.player ⟨0⟩).hand.size == handBefore + 1

/-! ### 7. Flamewar, Brash Veteran // Flamewar, Streetwise Operative (ruling 16437) -/

#guard
  -- Front face sacrifices another artifact -> +1/+1 counter & converts; back face deals 3 combat damage ->
  -- exiles 3 cards face down with intel counters (owner cannot look at them, ruling 16437) & converts back;
  -- front face "{1}, Discard your hand" retrieves all exiled cards with intel counters!
  let g0 := addPermanent (addPermanent botMain flamewarBrashVeteran ⟨0⟩ ⟨0⟩) testMv0Artifact ⟨0⟩ ⟨0⟩
  let fw0 := namedPermanent g0 "Flamewar, Brash Veteran"
  let relic := namedPermanent g0 "Test Zero Relic"
  let gSac := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate fw0.id 0)) ⟨0⟩ (.choosePermanents #[relic.id])) 30
  let fwBack := namedPermanent gSac "Flamewar, Streetwise Operative"
  let convertedWithCounter := fwBack.status.transformed && fwBack.status.plusOnePlusOne == 1
  -- Attack as 3/2 (2/1 + 1/+1 counter) -> deals 3 damage -> exiles 3 cards face down with intel counters & converts back
  let gAtk := skipToPending gSac .declareAttackers 40
  let fwA := namedPermanent gAtk "Flamewar, Streetwise Operative"
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[fwA.id])) .postcombatMain 60
  let intelExiled := gPost.objects.filter fun o => o.zone == .exile && o.status.counterCount .intel > 0
  let hiddenFromOwner := intelExiled.size == 3 &&
    intelExiled.all (fun o =>
      o.status.faceDown && o.status.foretoldBy.isNone &&
      (gPost.activePlayPermissions o).isEmpty &&
      !gPost.events.any (fun ev => match ev.change with | .rules (.player (.lookedAt _ ids)) => ids.contains o.id | _ => false))
  -- Activate "{1}, Discard your hand" (works even with empty hand!) -> retrieves all 3 exiled cards into hand
  let gPay := withRedMana gPost ⟨0⟩ 1
  let fwFront2 := namedPermanent gPay "Flamewar, Brash Veteran"
  let gRet := Idle.settle (mustApply (mustApply gPay ⟨0⟩ (.activate fwFront2.id 1)) ⟨0⟩ .pay) 30
  convertedWithCounter && hiddenFromOwner &&
    !fwFront2.status.transformed && (gRet.player ⟨0⟩).hand.size == 3

/-! ### 8. Goldbug, Humanity's Ally // Goldbug, Scrappy Scout (rulings 16411, 16430) -/

#guard
  -- Ruling 16411: Goldbug prevents combat damage to attacking Humans; if Goldbug dies to a first-strike blocker,
  -- combat damage to the attacking Human is NOT prevented!
  let g0 := addPermanent (addPermanent (addPermanent botMain goldbugHumanitysAlly ⟨0⟩ ⟨0⟩)
    testHuman22 ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let gb := namedPermanent gAtk "Goldbug, Humanity's Ally"
  let hum := namedPermanent gAtk "Test Human Knight"
  let bear := namedPermanent gAtk "Grizzly Bears"
  let gBlk := skipToPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[gb.id, hum.id])) .declareBlockers 20
  let gPost := skipTo (mustApply gBlk ⟨1⟩ (.declareBlockers #[(bear.id, hum.id)])) .postcombatMain 60
  -- Attacking Human survived 2 combat damage from Grizzly Bears thanks to Goldbug!
  let survivedWithGoldbug := onBattlefield gPost "Test Human Knight" && (namedPermanent gPost "Test Human Knight").status.damage == 0
  -- Now add a 3/3 First Strike blocker to kill Goldbug before regular combat damage (ruling 16411)
  let gF0 := addPermanent g0 testFirstStrike33 ⟨1⟩ ⟨1⟩
  let gFAtk := skipToPending gF0 .declareAttackers 40
  let gbF := namedPermanent gFAtk "Goldbug, Humanity's Ally"
  let humF := namedPermanent gFAtk "Test Human Knight"
  let bearF := namedPermanent gFAtk "Grizzly Bears"
  let fsF := namedPermanent gFAtk "Test First Striker"
  let gFBlk := skipToPending (mustApply gFAtk ⟨0⟩ (.declareAttackers #[gbF.id, humF.id])) .declareBlockers 20
  let gFPost := skipTo (mustApply gFBlk ⟨1⟩ (.declareBlockers #[(fsF.id, gbF.id), (bearF.id, humF.id)])) .postcombatMain 60
  survivedWithGoldbug && !onBattlefield gFPost "Goldbug, Humanity's Ally" && !onBattlefield gFPost "Test Human Knight"

#guard
  -- Back face: Human spells can't be countered; attacking with Goldbug + Human draws a card and converts Goldbug!
  let counterspellDef : CardDef := fromOracle [
    "Test Counterspell Bot", "{U}{U}", "Instant", "Counter target spell."
  ]
  let g0 := withBlueMana (withWhiteMana
    (addToHand (addToHand (addConvertedPerm botMain goldbugHumanitysAlly ⟨0⟩ ⟨0⟩) testHuman22 ⟨0⟩)
      counterspellDef ⟨1⟩) ⟨0⟩ 2) ⟨1⟩ 2
  let humCard := handCardNamed g0 ⟨0⟩ "Test Human Knight"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast humCard.id)) ⟨0⟩ .pay
  let humSpellId := gCast.stack.back!.objectId
  let gP1 := mustApply gCast ⟨0⟩ .pass
  let csCard := handCardNamed gP1 ⟨1⟩ "Test Counterspell Bot"
  let gRes := Idle.settle (mustApply (proposeTargeted gP1 ⟨1⟩ csCard.id (.card humSpellId)) ⟨1⟩ .pay) 30
  let uncounterableOk := onBattlefield gRes "Test Human Knight"
  -- Next turn: attack with Goldbug + Human -> draw a card and convert Goldbug!
  let gNext := advanceToNextTurnMainBot gRes ⟨0⟩ 3
  let gAtk := skipToPending gNext .declareAttackers 40
  let handBefore := (gAtk.player ⟨0⟩).hand.size
  let gb := namedPermanent gAtk "Goldbug, Scrappy Scout"
  let hum := namedPermanent gAtk "Test Human Knight"
  let gAfter := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[gb.id, hum.id])) 30
  uncounterableOk &&
    onBattlefield gAfter "Goldbug, Humanity's Ally" &&
    (gAfter.player ⟨0⟩).hand.size == handBefore + 1

/-! ### 9. Jetfire, Ingenious Scientist // Jetfire, Air Guardian (rulings 16402, 16419) -/

#guard
  -- Rulings 16402 & 16419: Jetfire's ability is NOT a mana ability (uses stack), removes 1+ counters across multiple artifacts,
  -- adds restricted {C} (can't cast nonartifact spells, CAN pay for artifact spells, nonartifact abilities, and ward costs), & converts!
  let g0 := addPermanent (addPermanent (addPermanent botMain jetfireIngeniousScientist ⟨0⟩ ⟨0⟩)
    testArtCreat22 ⟨0⟩ ⟨0⟩) testNonArtAbilityPerm ⟨0⟩ ⟨0⟩
  let jf := namedPermanent g0 "Jetfire, Ingenious Scientist"
  let botA := namedPermanent g0 "Test Construct Two"
  let g1 := (g0.addPlusOnePlusOneTo jf 1).addPlusOnePlusOneTo botA 1
  -- Activate Jetfire removing X = 2 counters (1 from Jetfire, 1 from Construct) targeting P0
  let gAct0 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate jf.id 0)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.player ⟨0⟩))
  let gActPaid := mustApply gAct0 ⟨0⟩ (.choosePermanents #[jf.id, botA.id])
  let usesStack := !gActPaid.stack.isEmpty
  let gAdded := Idle.settle gActPaid 30
  let convertedOk := onBattlefield gAdded "Jetfire, Air Guardian" &&
    (gAdded.player ⟨0⟩).manaPool.cantNonartifact == 2
  -- Cannot spend Jetfire mana to cast nonartifact spell (Grizzly Bears with {G} + {1} restricted)
  let gTryNonArt := withGreenMana (addToHand gAdded grizzlyBears ⟨0⟩) ⟨0⟩ 1
  let bearCard := handCardNamed gTryNonArt ⟨0⟩ "Grizzly Bears"
  let gTryPay := mustApply (mustApply gTryNonArt ⟨0⟩ (.cast bearCard.id)) ⟨0⟩ .pay
  -- Proposal reverses because {C} can't be spent to cast nonartifact spells!
  let blockedNonArt := !onBattlefield gTryPay "Grizzly Bears" && gTryPay.stack.isEmpty
  -- CAN spend Jetfire mana to activate nonartifact permanent's "{2}: Draw a card" ability (ruling 16419)!
  let nonArtPerm := namedPermanent gAdded "Test Nonartifact Activator"
  let gAbDone := Idle.settle (mustApply (mustApply gAdded ⟨0⟩ (.activate nonArtPerm.id 0)) ⟨0⟩ .pay) 20
  let allowedAbility := (gAbDone.player ⟨0⟩).hand.size == 1
  -- CAN spend Jetfire mana to pay ward {2} on an opponent's creature (ruling 16419)!
  let gWard0 := withRedMana (addToHand (addPermanent gAdded testWard2Creature ⟨1⟩ ⟨1⟩) shock ⟨0⟩) ⟨0⟩ 1
  let wCrea := namedPermanent gWard0 "Test Ward Two"
  let shCard := handCardNamed gWard0 ⟨0⟩ "Shock"
  let gWardPrompt := stepToChoiceBot (mustApply (proposeTargeted gWard0 ⟨0⟩ shCard.id (.permanent wCrea.id)) ⟨0⟩ .pay) 20
  let gWardPaid := Idle.settle (mustApply gWardPrompt ⟨0⟩ .payGeneric) 20
  let allowedWard := !onBattlefield gWardPaid "Test Ward Two"
  usesStack && convertedOk && blockedNonArt && allowedAbility && allowedWard

/-! ### 10. Megatron, Tyrant // Megatron, Destructive Force (rulings 16406, 16412, 16416, 16421) -/

#guard
  -- Front face: opponents can't cast spells during combat; postcombat main optional convert adds {C} equal to life opponents lost
  let g0 := addPermanent botMain megatronTyrant ⟨0⟩ ⟨0⟩
  let gComb := withRedMana (addToHand (skipTo g0 .beginningOfCombat 40) lightningBolt ⟨1⟩) ⟨1⟩ 1
  let gP1Comb := mustApply gComb ⟨0⟩ .pass
  let oppBolt := handCardNamed gP1Comb ⟨1⟩ "Lightning Bolt"
  let oppBlockedInCombat := !(gP1Comb.apply ⟨1⟩ (.cast oppBolt.id)).isOk
  -- Deal 3 damage to P1, advance to postcombatMain, accept Megatron's convert trigger -> adds {C}{C}{C}!
  let gDmg := withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1
  let p0Bolt := handCardNamed gDmg ⟨0⟩ "Lightning Bolt"
  let gDmg1 := Idle.settle (mustApply (proposeTargeted gDmg ⟨0⟩ p0Bolt.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let gPmAsk := stepToChoiceBot (skipTo gDmg1 .postcombatMain 60) 20
  let gPmDone := Idle.settle (mustApply gPmAsk ⟨0⟩ .accept) 20
  oppBlockedInCombat &&
    onBattlefield gPmDone "Megatron, Destructive Force" &&
    (gPmDone.player ⟨0⟩).manaPool.colorless == 3

#guard
  -- Rulings 16406, 16412, 16421: Back face sacrifices MV 5 artifact against 2/2 Indestructible creature ->
  -- excess = 5 - 2 = 3 (ignoring indestructible!) -> deals 3 to controller & converts Megatron!
  let g0 := addPermanent (addPermanent (addConvertedPerm botMain megatronTyrant ⟨0⟩ ⟨0⟩)
    testMv5Artifact ⟨0⟩ ⟨0⟩) testIndestructible22 ⟨1⟩ ⟨1⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let meg := namedPermanent gAtk "Megatron, Destructive Force"
  let rel := namedPermanent gAtk "Test Relic Five"
  let ind := namedPermanent gAtk "Test Indestructible Bear"
  let gAsk := stepToChoiceBot (mustApply gAtk ⟨0⟩ (.declareAttackers #[meg.id])) 20
  let gRefl := stepToChoiceBot (mustApply gAsk ⟨0⟩ (.choosePermanents #[rel.id])) 20
  let gRes := Idle.settle (mustApply gRefl ⟨0⟩ (.target (.permanent ind.id))) 30
  let indExcessOk :=
    onBattlefield gRes "Megatron, Tyrant" &&
    onBattlefield gRes "Test Indestructible Bear" &&
    (gRes.player ⟨1⟩).life == 17
  -- Ruling 16412: With Deathtouch, 1 damage is lethal against a 4/4, so sacrificing MV 5 deals 4 excess to controller!
  let hill44 : CardDef := fromOracle ["Test Four Four", "{4}", "Creature — Beast", "4/4"]
  let gD0 := addPermanent (addPermanent (addConvertedPerm botMain megatronTyrant ⟨0⟩ ⟨0⟩)
    testMv5Artifact ⟨0⟩ ⟨0⟩) hill44 ⟨1⟩ ⟨1⟩
  let megD0 := namedPermanent gD0 "Megatron, Destructive Force"
  let gD1 := gD0.grantKeywordsUntilEot megD0 #[Keyword.deathtouch]
  let gDAtk := skipToPending gD1 .declareAttackers 40
  let megD := namedPermanent gDAtk "Megatron, Destructive Force"
  let relD := namedPermanent gDAtk "Test Relic Five"
  let beastD := namedPermanent gDAtk "Test Four Four"
  let gDAsk := stepToChoiceBot (mustApply gDAtk ⟨0⟩ (.declareAttackers #[megD.id])) 20
  let gDRefl := stepToChoiceBot (mustApply gDAsk ⟨0⟩ (.choosePermanents #[relD.id])) 20
  let gDRes := Idle.settle (mustApply gDRefl ⟨0⟩ (.target (.permanent beastD.id))) 30
  let deathtouchExcessOk :=
    onBattlefield gDRes "Megatron, Tyrant" &&
    !onBattlefield gDRes "Test Four Four" &&
    (gDRes.player ⟨1⟩).life == 16
  -- Rulings 16406 & 16421: Prevention shield on the 2/2 creature is ignored when computing excess (5 - 2 = 3),
  -- then prevents the 2 damage dealt to the creature while the 3 excess damage still hits controller and converts Megatron!
  let gP0 := withWhiteMana (addToHand (addPermanent (addPermanent (addConvertedPerm botMain megatronTyrant ⟨0⟩ ⟨0⟩)
    testMv5Artifact ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) testPreventNext3 ⟨1⟩) ⟨1⟩ 1
  let bearP0 := namedPermanent gP0 "Grizzly Bears"
  let prevSp := handCardNamed gP0 ⟨1⟩ "Test Prevent Three"
  let gP1 := mustApply gP0 ⟨0⟩ .pass
  let gP2 := Idle.settle (mustApply (proposeTargeted gP1 ⟨1⟩ prevSp.id (.permanent bearP0.id)) ⟨1⟩ .pay) 30
  let gPAtk := skipToPending gP2 .declareAttackers 40
  let megP := namedPermanent gPAtk "Megatron, Destructive Force"
  let relP := namedPermanent gPAtk "Test Relic Five"
  let bearP := namedPermanent gPAtk "Grizzly Bears"
  let gPAsk := stepToChoiceBot (mustApply gPAtk ⟨0⟩ (.declareAttackers #[megP.id])) 20
  let gPRefl := stepToChoiceBot (mustApply gPAsk ⟨0⟩ (.choosePermanents #[relP.id])) 20
  let gPRes := Idle.settle (mustApply gPRefl ⟨0⟩ (.target (.permanent bearP.id))) 30
  let preventExcessOk :=
    onBattlefield gPRes "Megatron, Tyrant" &&
    onBattlefield gPRes "Grizzly Bears" &&
    (namedPermanent gPRes "Grizzly Bears").status.damage == 0 &&
    (gPRes.player ⟨1⟩).life == 17
  indExcessOk && deathtouchExcessOk && preventExcessOk

#guard
  -- Ruling 16416: If target creature becomes illegal before Megatron's reflexive trigger resolves,
  -- it deals no damage to any player and does NOT convert Megatron!
  let g0 := withRedMana (addToHand (addPermanent (addPermanent (addConvertedPerm botMain megatronTyrant ⟨0⟩ ⟨0⟩)
    testMv5Artifact ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) lightningBolt ⟨0⟩) ⟨0⟩ 1
  let gAtk := skipToPending g0 .declareAttackers 40
  let meg := namedPermanent gAtk "Megatron, Destructive Force"
  let rel := namedPermanent gAtk "Test Relic Five"
  let bear := namedPermanent gAtk "Grizzly Bears"
  let gAsk := stepToChoiceBot (mustApply gAtk ⟨0⟩ (.declareAttackers #[meg.id])) 20
  let gRefl := stepToChoiceBot (mustApply gAsk ⟨0⟩ (.choosePermanents #[rel.id])) 20
  let gTargeted := withRedMana (mustApply gRefl ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ 1
  -- Kill Grizzly Bears with Lightning Bolt in response!
  let bolt := handCardNamed gTargeted ⟨0⟩ "Lightning Bolt"
  let gRes := Idle.settle (mustApply (proposeTargeted gTargeted ⟨0⟩ bolt.id (.permanent bear.id)) ⟨0⟩ .pay) 40
  onBattlefield gRes "Megatron, Destructive Force" && (gRes.player ⟨1⟩).life == 20

/-! ### 11. Optimus Prime, Hero // Optimus Prime, Autobot Leader (rulings 16403, 16431) -/

#guard
  -- Front face dies -> returns converted as Optimus Prime, Autobot Leader;
  -- Back face attack bolsters 2 on least-toughness creature (tie-break choice, 16403/16431), grants trample,
  -- and when that creature deals combat damage to a player, converts Optimus Prime back to Hero!
  let g0 := withWhiteMana (addToHand (addPermanent botMain optimusPrimeHero ⟨0⟩ ⟨0⟩) testDestroyAllCreatures ⟨0⟩) ⟨0⟩ 4
  let wrath := handCardNamed g0 ⟨0⟩ "Test Wrath Bot"
  let gDied := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast wrath.id)) ⟨0⟩ .pay) 30
  let returnedConverted := onBattlefield gDied "Optimus Prime, Autobot Leader"
  -- Add two tied 2/2s and advance to next turn to attack with one of them!
  let g1 := addPermanent (addPermanent gDied grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩
  let gNext := advanceToNextTurnMainBot g1 ⟨0⟩ 3
  let gAtk := skipToPending gNext .declareAttackers 40
  let bear := namedPermanent gAtk "Grizzly Bears"
  let gBolster := stepToChoiceBot (mustApply gAtk ⟨0⟩ (.declareAttackers #[bear.id])) 20
  -- Choose Grizzly Bears among the tied 2/2s for bolster 2 (ruling 16431)
  let gBolstered := Idle.settle (mustApply gBolster ⟨0⟩ (.choosePermanents #[bear.id])) 20
  let bearAfter := namedPermanent gBolstered "Grizzly Bears"
  let bolsterAndTrampleOk := bearAfter.status.plusOnePlusOne == 2 && gBolstered.hasTrample bearAfter
  let gPost := skipTo gBolstered .postcombatMain 60
  returnedConverted && bolsterAndTrampleOk &&
    onBattlefield gPost "Optimus Prime, Hero" &&
    (gPost.player ⟨1⟩).life == 16

/-! ### 12. Prowl, Stoic Strategist // Prowl, Pursuit Vehicle (rulings 16422, 16428) -/

#guard
  -- Rulings 16422 & 16428: Prowl exiles tapped creature; owner may play it (normal timing & cost) ->
  -- Prowl's controller draws & converts; if Prowl already left bf, owner can STILL play exiled card without Prowl drawing!
  let g0 := addPermanent (addPermanent botMain prowlStoicStrategist ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let g1 := setTapped g0 bear0.id true
  let gAtk := skipToPending g1 .declareAttackers 40
  let prowl := namedPermanent gAtk "Prowl, Stoic Strategist"
  let gExileAsk := stepToChoiceBot (mustApply gAtk ⟨0⟩ (.declareAttackers #[prowl.id])) 20
  let gExiled := Idle.settle (mustApply gExileAsk ⟨0⟩ (.target (.permanent bear0.id))) 30
  let exiledBear := (gExiled.objects.find? fun o => o.zone == .exile && o.printed.name == "Grizzly Bears").getD bear0
  -- During P0's combat, P1 cannot cast Grizzly Bears (normal sorcery timing, ruling 16422)
  let timingEnforced := !gExiled.canCast ⟨1⟩ exiledBear
  -- Advance to P1's main phase: P1 casts exiled Grizzly Bears -> P0 draws 1 card and Prowl converts!
  let gP1Main := withGreenMana (advanceToNextTurnMainBot gExiled ⟨1⟩ 3) ⟨1⟩ 2
  let p0HandBefore := (gP1Main.player ⟨0⟩).hand.size
  let exB := (gP1Main.objects.find? fun o => o.zone == .exile && o.printed.name == "Grizzly Bears").getD bear0
  let gPlayed := Idle.settle (mustApply (mustApply gP1Main ⟨1⟩ (.cast exB.id)) ⟨1⟩ .pay) 30
  let drewAndConverted :=
    onBattlefield gPlayed "Grizzly Bears" &&
    onBattlefield gPlayed "Prowl, Pursuit Vehicle" &&
    (gPlayed.player ⟨0⟩).hand.size == p0HandBefore + 1
  -- Ruling 16428: If Prowl leaves battlefield before P1 plays the exiled card, P1 can still cast it and P0 does NOT draw!
  let gP1NoProwl := advanceToNextTurnMainBot gExiled ⟨1⟩ 3
  let prowlGone := namedPermanent gP1NoProwl "Prowl, Stoic Strategist"
  let (gP1NoProwl, _) := gP1NoProwl.move prowlGone.id (.graveyard ⟨0⟩) none
  let gP1NoProwl := withGreenMana gP1NoProwl ⟨1⟩ 2
  let p0HandBefore2 := (gP1NoProwl.player ⟨0⟩).hand.size
  let exB2 := (gP1NoProwl.objects.find? fun o => o.zone == .exile && o.printed.name == "Grizzly Bears").getD bear0
  let gPlayed2 := Idle.settle (mustApply (mustApply gP1NoProwl ⟨1⟩ (.cast exB2.id)) ⟨1⟩ .pay) 30
  timingEnforced && drewAndConverted &&
    onBattlefield gPlayed2 "Grizzly Bears" &&
    (gPlayed2.player ⟨0⟩).hand.size == p0HandBefore2

/-! ### 13. Ratchet, Field Medic // Ratchet, Rescue Racer (rulings 16420, 16423) -/

#guard
  -- Rulings 16420 & 16423: Two simultaneous lifegain events (two creatures with lifelink dealing combat damage)
  -- trigger Ratchet twice; first trigger converts Ratchet & fires reflexive trigger returning MV ≤ total life gained
  -- artifact tapped; second trigger resolves and does NOT convert Ratchet back (CR 701.28f, ruling 16420)!
  let llBear : CardDef := fromOracle ["Test Lifelink Bear", "{1}{W}", "Creature — Bear", "2/2", "Lifelink"]
  let g0 := addToGraveyard (addPermanent (addPermanent botMain ratchetFieldMedic ⟨0⟩ ⟨0⟩) llBear ⟨0⟩ ⟨0⟩)
    testArtCreat22 ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let ratch := namedPermanent gAtk "Ratchet, Field Medic"
  let llb := namedPermanent gAtk "Test Lifelink Bear"
  -- Both Ratchet (2/4 lifelink) and Test Lifelink Bear (2/2 lifelink) deal combat damage simultaneously -> 2 lifegain events (4 total life)!
  let gAsk1 := stepToChoiceBot (mustApply gAtk ⟨0⟩ (.declareAttackers #[ratch.id, llb.id])) 40
  let gReflTgt := stepToChoiceBot (mustApply gAsk1 ⟨0⟩ .accept) 20
  let gyBot := ((gReflTgt.player ⟨0⟩).graveyard.filterMap gReflTgt.findObject?)[0]!
  let gAfter1 := stepToChoiceBot (mustApply gReflTgt ⟨0⟩ (.target (.card gyBot.id))) 30
  -- Second Ratchet trigger resolves: even if accepted, CR 701.28f prevents converting back and reflexive trigger does NOT fire!
  let gFinal := Idle.settle (if gAfter1.pending != .none then mustApply gAfter1 ⟨0⟩ .accept else gAfter1) 40
  let retBot := namedPermanent gFinal "Test Construct Two"
  onBattlefield gFinal "Ratchet, Rescue Racer" &&
    retBot.isOnBattlefield && retBot.status.tapped

/-! ### 14. Slicer, Hired Muscle // Slicer, High-Speed Antagonist (ruling 16435) -/

#guard
  -- Ruling 16435 (3-player): At P1's upkeep, P0 gives Slicer to P1 -> untapped, goaded (must attack P2, not P0!), can't be sacrificed!
  let g0 := addPermanent botMain3p slicerHiredMuscle ⟨0⟩ ⟨0⟩
  let sl0 := namedPermanent g0 "Slicer, Hired Muscle"
  let g0 := setTapped g0 sl0.id true
  let gUpk := stepToChoiceBot (skipTo (skipTo g0 .end 40) .upkeep 40) 20
  let gGiven := Idle.settle (mustApply gUpk ⟨0⟩ .accept) 30
  let sl1 := namedPermanent gGiven "Slicer, Hired Muscle"
  let givenOk := gGiven.controlledBy sl1 ⟨1⟩ && !sl1.status.tapped && gGiven.cantSacrificeObject ⟨1⟩ sl1
  -- In P1's declare attackers, Slicer is goaded by P0: cannot skip attacking and cannot attack P0, MUST attack P2!
  let gAtk := skipToPending gGiven .declareAttackers 40
  let slA := namedPermanent gAtk "Slicer, Hired Muscle"
  let skipRej := !(gAtk.apply ⟨1⟩ (.declareAttackers #[])).isOk
  let atkP0Rej := !(gAtk.apply ⟨1⟩ (.declareAttackers #[slA.id] (some ⟨0⟩))).isOk
  let atkP2Ok := (gAtk.apply ⟨1⟩ (.declareAttackers #[slA.id] (some ⟨2⟩))).isOk
  givenOk && skipRej && atkP0Rej && atkP2Ok

/-! ### 15. Soundwave, Sonic Spy // Soundwave, Superior Captain (rulings 16407, 16414, 16418, 16425, 16438) -/

#guard
  -- Rulings 16425 & 16418: Token dealing 2 combat damage can target MV 2 instant (not MV 3);
  -- casting copy free converts Soundwave; declining leaves exiled card in exile and Soundwave front face!
  let tok22 : CardDef :=
    { grizzlyBears with name := "Robot", types := #[.artifact, .creature], subtypes := #[.robot], isToken := true }
  let g0 := addToGraveyard (addToGraveyard (addPermanent (addPermanent botMain soundwaveSonicSpy ⟨0⟩ ⟨0⟩)
    tok22 ⟨0⟩ ⟨0⟩) testMv2Instant ⟨1⟩) testMv3Instant ⟨1⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let tok := namedPermanent gAtk "Robot"
  let gTgt := stepToChoiceBot (mustApply gAtk ⟨0⟩ (.declareAttackers #[tok.id])) 40
  let mv2Card := (gTgt.objects.find? fun o => o.zone == .graveyard ⟨1⟩ && o.printed.name == "Test Two Mana Draw").getD tok
  let mv3Card := (gTgt.objects.find? fun o => o.zone == .graveyard ⟨1⟩ && o.printed.name == "Test Three Mana Draw").getD tok
  let mv3Rejected := !(gTgt.apply ⟨0⟩ (.target (.card mv3Card.id))).isOk
  let gCastPrompt := stepToChoiceBot (mustApply gTgt ⟨0⟩ (.target (.card mv2Card.id))) 30
  -- Branch A: decline casting copy -> card stays exiled, Soundwave stays front face (ruling 16418)
  let gDecl := Idle.settle (mustApply gCastPrompt ⟨0⟩ .decline) 30
  let declOk := onBattlefield gDecl "Soundwave, Sonic Spy" &&
    gDecl.objects.any (fun o => o.zone == .exile && o.printed.name == "Test Two Mana Draw")
  -- Branch B: cast copy free -> Soundwave converts to Soundwave, Superior Captain!
  let copyId :=
    match gCastPrompt.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]?.getD mv2Card.id
    | _ => mv2Card.id
  let gAcc := Idle.settle (mustApply gCastPrompt ⟨0⟩ (.choosePermanents #[copyId])) 40
  let accOk := onBattlefield gAcc "Soundwave, Superior Captain"
  -- Ruling 16414: casting a copy of an {X} spell ("Test X Burn", MV 1 in gy) without paying its mana cost forces X = 0!
  let tok11 : CardDef :=
    { grizzlyBears with
      name := "MiniBot"
      types := #[.artifact, .creature]
      subtypes := #[.robot]
      power := some (.fixed 1)
      toughness := some (.fixed 1)
      isToken := true }
  let gX0 := addToGraveyard (addPermanent (addPermanent botMain soundwaveSonicSpy ⟨0⟩ ⟨0⟩) tok11 ⟨0⟩ ⟨0⟩)
    testXDamageSpell ⟨1⟩
  let gXAtk := skipToPending gX0 .declareAttackers 40
  let mBot := namedPermanent gXAtk "MiniBot"
  let gXTgt := stepToChoiceBot (mustApply gXAtk ⟨0⟩ (.declareAttackers #[mBot.id])) 40
  let xBurn := (gXTgt.objects.find? fun o => o.zone == .graveyard ⟨1⟩ && o.printed.name == "Test X Burn").getD mBot
  let gXPrompt := stepToChoiceBot (mustApply gXTgt ⟨0⟩ (.target (.card xBurn.id))) 30
  let xCopyId :=
    match gXPrompt.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]?.getD xBurn.id
    | _ => xBurn.id
  let gXTgt2 := stepToChoiceBot (mustApply gXPrompt ⟨0⟩ (.choosePermanents #[xCopyId])) 20
  let gXDone := Idle.settle (mustApply gXTgt2 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  -- X was forced to 0 (CR 107.3b, ruling 16414): P1 took 1 combat damage (19 life), 0 from Test X Burn, and Soundwave converted!
  let xZeroOk := onBattlefield gXDone "Soundwave, Superior Captain" && (gXDone.player ⟨1⟩).life == 19
  mv3Rejected && declOk && accOk && xZeroOk

#guard
  -- Rulings 16407 & 16438: Back face triggers on MV 0 (even -> Laserbeak!) and {X}{R} with X=2 (MV 3 = odd -> Ravage!)
  let g0 := addToHand (addConvertedPerm botMain soundwaveSonicSpy ⟨0⟩ ⟨0⟩) testMv0Artifact ⟨0⟩
  let zCard := handCardNamed g0 ⟨0⟩ "Test Zero Relic"
  let gEven := Idle.settle (mustApply g0 ⟨0⟩ (.cast zCard.id)) 40
  let laserbeakOk :=
    onBattlefield gEven "Soundwave, Sonic Spy" &&
    onBattlefield gEven "Laserbeak" &&
    gEven.hasFlying (namedPermanent gEven "Laserbeak") &&
    gEven.hasHexproof (namedPermanent gEven "Laserbeak")
  -- Now test {X}{R} with X = 2 (total MV 3 = odd) -> converts and creates Ravage!
  let g1 := withRedMana (addToHand (addConvertedPerm botMain soundwaveSonicSpy ⟨0⟩ ⟨0⟩) testXDamageSpell ⟨0⟩) ⟨0⟩ 3
  let xCard := handCardNamed g1 ⟨0⟩ "Test X Burn"
  let gOdd := Idle.settle (mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast xCard.id))
    ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let ravageOk :=
    onBattlefield gOdd "Soundwave, Sonic Spy" &&
    onBattlefield gOdd "Ravage" &&
    gOdd.hasMenace (namedPermanent gOdd "Ravage") &&
    gOdd.hasDeathtouch (namedPermanent gOdd "Ravage")
  laserbeakOk && ravageOk

/-! ### 16. Starscream, Power Hungry // Starscream, Seeker Leader (monarch rulings 936–940) -/

#guard
  -- Back face deals combat damage when no monarch -> defender becomes monarch;
  -- when P0 becomes monarch, Starscream converts to Power Hungry; drawing while monarch makes opponent lose 2 life!
  let g0 := addConvertedPerm botMain starscreamPowerHungry ⟨0⟩ ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let ss := namedPermanent gAtk "Starscream, Seeker Leader"
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[ss.id])) .postcombatMain 60
  let p1BecameMonarch := (gPost.player ⟨1⟩).isMonarch
  -- Next turn P0 hits P1 with Starscream again -> P0 steals monarchy -> Starscream converts to Power Hungry!
  let gNext := advanceToNextTurnMainBot gPost ⟨0⟩ 3
  let gAtk2 := skipToPending gNext .declareAttackers 40
  let ss2 := namedPermanent gAtk2 "Starscream, Seeker Leader"
  let gPost2 := skipTo (mustApply gAtk2 ⟨0⟩ (.declareAttackers #[ss2.id])) .postcombatMain 60
  let convertedOnMonarch := (gPost2.player ⟨0⟩).isMonarch && onBattlefield gPost2 "Starscream, Power Hungry"
  -- At P0's end step, monarch draw trigger fires -> triggers Starscream, Power Hungry -> P1 loses 2 life!
  let lifeBeforeEnd := (gPost2.player ⟨1⟩).life
  let gEndDone := Idle.settle (skipTo gPost2 .end 40) 40
  p1BecameMonarch && convertedOnMonarch && (gEndDone.player ⟨1⟩).life == lifeBeforeEnd - 2

/-! ### 17. Ultra Magnus, Tactician // Ultra Magnus, Armored Carrier (rulings 16400, 16433) -/

#guard
  -- Rulings 16400 & 16433 (3-player): Ultra Magnus puts an artifact creature tapped and attacking
  -- a DIFFERENT opponent (P2 while Ultra Magnus attacks P1) WITHOUT triggering "whenever this creature attacks",
  -- and converts Ultra Magnus at end of combat; Back face Formidable gives indestructible & converts when total power ≥ 8!
  let g0 := addToHand (addPermanent botMain3p ultraMagnusTactician ⟨0⟩ ⟨0⟩) testArtCreatAttackTrig ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let um := namedPermanent gAtk "Ultra Magnus, Tactician"
  let gOptAsk := stepToChoiceBot (mustApply gAtk ⟨0⟩ (.declareAttackers #[um.id] (some ⟨1⟩))) 20
  -- Only one artifact creature card in hand, so accepting goes directly to CR 508.4 entering-attacking target choice!
  let gAtkTgtAsk := stepToChoiceBot (mustApply gOptAsk ⟨0⟩ .accept) 20
  -- Choose P2 (index 1 among opponents [P1, P2]) as the entering attack target (CR 508.4, ruling 16433)
  let gEntered := Idle.settle (mustApply gAtkTgtAsk ⟨0⟩ (.chooseMode 1)) 30
  -- Test Attack Bot entered tapped & attacking P2, did NOT trigger its "draw a card" attack trigger (ruling 16400)!
  let enteredOk := onBattlefield gEntered "Test Attack Bot" &&
    (gEntered.player ⟨0⟩).hand.isEmpty &&
    (namedPermanent gEntered "Test Attack Bot").status.attackingTarget == some (.player ⟨2⟩)
  let gPost := skipTo gEntered .postcombatMain 60
  let combatAndConvertOk :=
    (gPost.player ⟨1⟩).life == 13 &&
    (gPost.player ⟨2⟩).life == 17 &&
    onBattlefield gPost "Ultra Magnus, Armored Carrier"
  -- Next turn: attack with Ultra Magnus (4/7) + Test Attack Bot (3/3) + Grizzly Bears (2/2) = total power 9 ≥ 8 ->
  -- Formidable grants indestructible AND converts Ultra Magnus back to Tactician!
  let gNext := addPermanent (advanceToNextTurnMainBot gPost ⟨0⟩ 4) grizzlyBears ⟨0⟩ ⟨0⟩
  let gAtk2 := skipToPending gNext .declareAttackers 40
  let umB := namedPermanent gAtk2 "Ultra Magnus, Armored Carrier"
  let ab2 := namedPermanent gAtk2 "Test Attack Bot"
  let bear2 := namedPermanent gAtk2 "Grizzly Bears"
  let gForm := Idle.settle (mustApply gAtk2 ⟨0⟩ (.declareAttackers #[umB.id, ab2.id, bear2.id] (some ⟨1⟩))) 30
  enteredOk && combatAndConvertOk &&
    onBattlefield gForm "Ultra Magnus, Tactician" &&
    gForm.hasIndestructible (namedPermanent gForm "Grizzly Bears")

end Mtg.Engine.BotRulingTests.Part2
