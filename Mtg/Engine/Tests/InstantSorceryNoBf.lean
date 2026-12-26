import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.Duskmourn
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# CR 110.4, CR 304.4, CR 307.4, & CR 400.4a Instant/Sorcery Battlefield-Exclusion Tests

End-to-end gameplay tests verifying complete support for **CR 304.4** (*Instants can't
enter the battlefield*), **CR 307.4** (*Sorceries can't enter the battlefield*),
**CR 110.4 (110.4a–c)** (*Permanent types, permanent cards, non-permanent exclusion, and
typeless-permanent persistence*), **CR 400.4a**, and companion boundaries **CR 111.5**,
**CR 701.40g / 701.58g**, **CR 701.27e / 701.28e**, **CR 701.27j / 701.28h / 712.11b**,
and **CR 103.6**:

1. **Single-faced instants and sorceries from every non-stack zone**:
   - *Lightning Bolt* (instant) and a single-faced sorcery instructed to enter `.battlefield`
     face up from `.hand`, `.library`, `.graveyard`, `.exile`, and `.command` remain in their
     previous zone with identical `ObjectId`, zero `ZoneEvent.moved` events, and zero ETB or
     zone-leave triggers.
2. **Kindred, multi-type, split, Room, Adventure, Omen, Prepare, MDFC, & TDFC cards**:
   - Kindred Instant, Kindred Sorcery, Artifact Instant, and Creature Sorcery remain in their
     previous zone; resolving a multi-type Creature Instant or Artifact Sorcery spell goes to
     its owner's graveyard (never entering the battlefield) per CR 300.2 / 304.4 / 307.4 / 608.2n;
     Kindred Enchantment enters normally (CR 110.4).
   - Non-Room split cards (Instant // Sorcery and Creature // Instant) remain in their previous
     zone (CR 709.4 / 709.4c); Room split enchantments (*Walk-In Closet // Forgotten Cellar*) enter
     normally (CR 709.5).
   - Adventure, Omen, and Prepare cards with permanent front faces enter normally (CR 715.4 / 721.4).
   - MDFC (*Sink into Stupor // Soporific Springs*): entering front-face-up stays in its previous
     zone while playing the Land back face enters normally (CR 712.11–12).
   - TDFC (*Esper Origins // Summon: Esper Maduin*): entering front-face-up stays in its previous
     zone while entering transformed puts the Saga Creature onto the battlefield; a Creature // Instant
     TDFC enters front-face-up normally, stays in exile when put transformed from exile, and moves
     to owner's graveyard when entering transformed from the stack (CR 701.27j / 712.11b).
3. **Face-down entry, blink return, turning face up (CR 701.40g / 701.58g), & copy tokens**:
   - Manifesting or cloaking an instant or sorcery puts it onto `.battlefield` face down as a 2/2
     colorless creature (CR 701.40a / 701.58a / 708.2a).
   - Exiling and returning that manifested/cloaked instant or sorcery face up (Oracle ruling 9033)
     leaves it in `.exile` (CR 304.4 / 307.4).
   - Turning a face-down manifested or cloaked instant/sorcery face up (whether initiated by its
     controller or by an opponent) emits `PlayerEvent.revealed` attributed to its **controller**,
     leaves `status.faceDown = true`, and fires zero `turnedFaceUp` triggers (CR 701.40g / 701.58g).
   - Creating a token copy of a face-down manifested instant creates a 2/2 colorless creature token
     (CR 707.2 / 708.2a), whereas copying an instant/sorcery card in graveyard/exile creates nothing.
4. **Tokens (CR 111.5) & Conjuring**:
   - Custom instant/sorcery tokens, copy tokens of instant/sorcery cards (including via
     `CopyModification`), direct `createOneToken` / `createToken` calls with prohibited instant/sorcery
     `CardDef`s — even with *Chatterfang, Squirrel General* on the battlefield — create zero tokens
     (and zero Squirrel bonus tokens), and `conjureCards` onto `.battlefield` refuses single-faced
     instants and sorceries.
5. **Stack non-resolution vs. resolution, ETB replacement suppression, `StepOutcome`,
   `enterAsEnchant?` / `attacking`, opening-hand `mayBeginOnBattlefield`, CR 110.4c typeless
   permanents, & `replayEvents` determinism**:
   - Non-resolving single-faced instant/sorcery on `.stack` instructed to move to `.battlefield`
     stays on `.stack` (CR 304.4 / 307.4 / 400.4a).
   - Global/self ETB replacements (enters tapped, enters with counters, interactive ETB choices)
     open zero replacement prompts and add zero counters when an instant/sorcery cannot enter.
   - Interpreter `.moveZone _ (.battlefield _) .put` onto an instant/sorcery sets `StepOutcome`
     `succeeded = false`, `movedCount = 0`, `objects = #[]`, and skips spurious `enterAsEnchant?`
     and `attacking` prompts.
   - Opening-hand `mayBeginOnBattlefield` with `exileHand = true` on a synthetic instant stays in
     hand without prompting to exile a card from hand.
   - CR 110.4c: a permanent stripped of all permanent card types in Layer 4 remains on `.battlefield`
     across SBA checks and is still a permanent.
   - `Game.replayEvents g.events == g` determinism verified across key scenarios.
-/

namespace Mtg.Engine.Tests.InstantSorceryNoBf

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def isMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def testSorcery : CardDef := {
  name := "Test Divination"
  manaCost := ManaCost.ofGenericAndColor 2 .blue
  types := #[.sorcery]
  spellAbility := some { effect := { body := .player (.drawCards .you (.const 2)) } }
}

private def testKindredInstant : CardDef := {
  name := "Test Tarfire"
  manaCost := ManaCost.ofColor .red
  types := #[.kindred, .instant]
  subtypes := #[.goblin]
  spellAbility := some { effect := { body := .player (.drawCards .you (.const 1)) } }
}

private def testKindredSorcery : CardDef := {
  name := "Test Goblin Sorcery"
  manaCost := ManaCost.ofColor .red
  types := #[.kindred, .sorcery]
  subtypes := #[.goblin]
  spellAbility := some { effect := { body := .player (.drawCards .you (.const 1)) } }
}

private def testKindredEnchantment : CardDef := {
  name := "Test Bitterblossom"
  manaCost := ManaCost.ofGenericAndColor 1 .black
  types := #[.kindred, .enchantment]
  subtypes := #[.faerie]
}

private def testCreatureInstant : CardDef := {
  name := "Test Creature Instant"
  manaCost := ManaCost.ofColor .red
  types := #[.creature, .instant]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
  spellAbility := some { effect := { body := .player (.drawCards .you (.const 1)) } }
}

private def testArtifactSorcery : CardDef := {
  name := "Test Artifact Sorcery"
  manaCost := ManaCost.ofGeneric 1
  types := #[.artifact, .sorcery]
  spellAbility := some { effect := { body := .player (.drawCards .you (.const 1)) } }
}

private def testSplitInstantSorcery : CardDef := {
  name := "Wear Test"
  manaCost := ManaCost.ofColor .red
  types := #[.instant]
  subFaces := #[{
    kind := .split
    name := "Tear Test"
    manaCost := ManaCost.ofColor .white
    types := #[.sorcery]
  }]
}

private def testSplitCreatureInstant : CardDef := {
  name := "Half Creature"
  manaCost := ManaCost.ofColor .green
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
  subFaces := #[{
    kind := .split
    name := "Half Instant"
    manaCost := ManaCost.ofColor .red
    types := #[.instant]
  }]
}

private def testAdventureBear : CardDef := {
  grizzlyBears with
  name := "Adventuring Bear"
  subFaces := #[{
    kind := .adventure
    name := "Bear Stomp"
    manaCost := ManaCost.ofColor .red
    types := #[.instant]
    subtypes := #[.adventure]
  }]
}

private def testOmenBear : CardDef := {
  grizzlyBears with
  name := "Omen Bear"
  subFaces := #[{
    kind := .omen
    name := "Bear Omen"
    manaCost := ManaCost.ofColor .green
    types := #[.sorcery]
    subtypes := #[.omen]
  }]
}

private def testPrepareBear : CardDef := {
  grizzlyBears with
  name := "Prepared Bear"
  subFaces := #[{
    kind := .prepare
    name := "Bear Prep"
    manaCost := ManaCost.ofColor .blue
    types := #[.sorcery]
  }]
}

private def testCreatureInstantDfc : CardDef := {
  grizzlyBears with
  name := "Shifting Bear"
  otherFace := some {
    name := "Back Bolt"
    types := #[.instant]
    spellAbility := some { effect := { body := .player (.drawCards .you (.const 1)) } }
  }
}

private def testWatcher : CardDef := {
  name := "Zone Watcher"
  manaCost := ManaCost.ofGeneric 2
  types := #[.enchantment]
  triggeredAbilities := #[
    { word := .whenever
      pattern := .zoneChange .anyObject .any (.ofZone .battlefield)
      effect := { body := .player (.drawCards .you (.const 1)) } },
    { word := .whenever
      pattern := .turnedFaceUp .anyObject
      effect := { body := .player (.drawCards .you (.const 1)) } }
  ]
}

private def testGlobalEntersTapped : CardDef := {
  name := "Global Tapped Lock"
  manaCost := ManaCost.ofGeneric 2
  types := #[.enchantment]
  staticAbilities := #[
    .replacement none (.entersTapped (.matching { zones := { zones := #[.battlefield], owner := .any }, pred := .anyObject }) none)
  ]
}

private def testOpeningHandInstant : CardDef := {
  lightningBolt with
  name := "Opening Hand Bolt"
  staticAbilities := #[
    .ruleModifying none (.play (.mayBeginOnBattlefield false (some .luck) true))
  ]
}

private def countMovedEvents (g : Game) : Nat :=
  (g.events.filter fun e =>
    match e.change with
    | .rules (.zone (.moved ..)) => true
    | _ => false).size

private def countCreatedEvents (g : Game) : Nat :=
  (g.events.filter fun e =>
    match e.change with
    | .rules (.zone (.created ..)) => true
    | _ => false).size

/-! ### 1. Single-Faced Instants and Sorceries from Every Non-Stack Zone -/

#guard
  -- CR 304.4 / 307.4 / 400.4a: Single-faced instant (*Lightning Bolt*) and sorcery
  -- instructed to enter `.battlefield` face up from hand, library, graveyard, exile, and
  -- command zone stay in their previous zone with identical `ObjectId`, zero `moved` events,
  -- and zero ETB triggers.
  let zones : Array Zone := #[.hand ⟨0⟩, .library ⟨0⟩, .graveyard ⟨0⟩, .exile, .command]
  let base := addPermanent isMain testWatcher ⟨0⟩ ⟨0⟩
  let checkCard (c : CardDef) : Bool :=
    zones.all fun z =>
      let (g0, obj) := base.allocObject c ⟨0⟩ z none
      let movedBefore := countMovedEvents g0
      let triggersBefore := g0.waitingTriggers.size
      let (g1, retId) := g0.putOntoBattlefield obj.id ⟨0⟩
      retId == obj.id &&
        (g1.findObject? obj.id).any (fun o => o.zone == z && o.id == obj.id) &&
        !g1.battlefield.any (fun o => o.printed.name == c.name) &&
        countMovedEvents g1 == movedBefore &&
        g1.waitingTriggers.size == triggersBefore &&
        g1.pending == .none
  checkCard lightningBolt && checkCard testSorcery

/-! ### 2. Kindred, Multi-Type, Split, Room, Adventure, Omen, Prepare, MDFC, & TDFC -/

#guard
  -- CR 110.4 / 300.2 / 304.4 / 307.4 / 709.4 / 709.4c / 709.5 / 715.4 / 721.4:
  -- Prohibited cards stay in graveyard; allowed permanent cards enter normally.
  let blocked : Array CardDef := #[
    testKindredInstant,
    testKindredSorcery,
    testCreatureInstant,
    testArtifactSorcery,
    testSplitInstantSorcery,
    testSplitCreatureInstant
  ]
  let allowed : Array CardDef := #[
    testKindredEnchantment,
    walkInClosetForgottenCellar,
    testAdventureBear,
    testOmenBear,
    testPrepareBear
  ]
  let allBlockedOk := blocked.all fun c =>
    let (g0, obj) := isMain.allocObject c ⟨0⟩ (.graveyard ⟨0⟩) none
    let (g1, retId) := g0.putOntoBattlefield obj.id ⟨0⟩
    retId == obj.id &&
      (g1.findObject? obj.id).any (·.zone == .graveyard ⟨0⟩) &&
      !g1.battlefield.any (fun o => o.printed.name == c.name)
  let allAllowedOk := allowed.all fun c =>
    let (g0, obj) := isMain.allocObject c ⟨0⟩ (.graveyard ⟨0⟩) none
    let (g1, retId) := g0.putOntoBattlefield obj.id ⟨0⟩
    retId != obj.id &&
      (g1.findObject? retId).any (fun o => o.isOnBattlefield && o.printed.name == c.name)
  allBlockedOk && allAllowedOk

#guard
  -- CR 300.2 / 304.4 / 307.4 / 608.2n: Casting and resolving a multi-type Creature Instant
  -- or Artifact Sorcery spell draws its card and sends the spell to its owner's graveyard
  -- rather than putting it onto the battlefield.
  let g0 := withRedMana (addToHand isMain testCreatureInstant ⟨0⟩) ⟨0⟩ 2
  let ci := handCardNamed g0 ⟨0⟩ "Test Creature Instant"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ci.id)) ⟨0⟩ .pay) 40
  let ciOk :=
    !onBattlefield g1 "Test Creature Instant" &&
    (g1.player ⟨0⟩).graveyard.any (fun id => (g1.findObject? id).any (·.printed.name == "Test Creature Instant")) &&
    (g1.player ⟨0⟩).hand.size == 1
  let g2 := withRedMana (addToHand isMain testArtifactSorcery ⟨0⟩) ⟨0⟩ 2
  let asCard := handCardNamed g2 ⟨0⟩ "Test Artifact Sorcery"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast asCard.id)) ⟨0⟩ .pay) 40
  let asOk :=
    !onBattlefield g3 "Test Artifact Sorcery" &&
    (g3.player ⟨0⟩).graveyard.any (fun id => (g3.findObject? id).any (·.printed.name == "Test Artifact Sorcery")) &&
    (g3.player ⟨0⟩).hand.size == 1
  -- Mutate merge (CR 304.4 / 307.4 / 608.2n / 608.3e): a synthetic Creature Instant cast with
  -- mutate onto a legal non-Human creature (Grizzly Bears) must NOT merge onto the battlefield;
  -- it goes to its owner's graveyard and leaves Grizzly Bears unmerged.
  let mutateInstantBeast : CardDef := {
    name := "Mutate Instant Beast"
    manaCost := ManaCost.ofGenericAndColor 2 .red
    types := #[.creature, .instant]
    subtypes := #[.beast]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    keywords := #[.mutate (CostSpec.ofMana (ManaCost.ofColor .red))]
  }
  let mutateNormalBeast : CardDef := {
    mutateInstantBeast with
    name := "Mutate Normal Beast"
    types := #[.creature]
  }
  let gMut0 := withRedMana (addToHand (addPermanent isMain grizzlyBears ⟨0⟩ ⟨0⟩) mutateInstantBeast ⟨0⟩) ⟨0⟩ 2
  let mutInstCard := handCardNamed gMut0 ⟨0⟩ "Mutate Instant Beast"
  let mutBear := namedPermanent gMut0 "Grizzly Bears"
  let gMut1 := mustApply (mustApply (mustApply (mustApply gMut0 ⟨0⟩ (.cast mutInstCard.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent mutBear.id))) ⟨0⟩ .pay
  let gMutDone := Idle.settle gMut1 40
  let mutateInstantBlockedOk :=
    gMutDone.pending == .none &&
    gMutDone.stack.isEmpty &&
    (gMutDone.findObject? mutBear.id).any (fun o =>
      o.isOnBattlefield && gMutDone.name o == "Grizzly Bears" && o.mergedUnder.isEmpty) &&
    !onBattlefield gMutDone "Mutate Instant Beast" &&
    (gMutDone.player ⟨0⟩).graveyard.any (fun id => (gMutDone.findObject? id).any (·.printed.name == "Mutate Instant Beast"))
  -- Positive control: normal Creature with mutate DOES prompt over/under and merge onto Grizzly Bears.
  let gMutPos0 := withRedMana (addToHand (addPermanent isMain grizzlyBears ⟨0⟩ ⟨0⟩) mutateNormalBeast ⟨0⟩) ⟨0⟩ 2
  let mutNormCard := handCardNamed gMutPos0 ⟨0⟩ "Mutate Normal Beast"
  let mutPosBear := namedPermanent gMutPos0 "Grizzly Bears"
  let gMutPos1 := mustApply (mustApply (mustApply (mustApply gMutPos0 ⟨0⟩ (.cast mutNormCard.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent mutPosBear.id))) ⟨0⟩ .pay
  let gMutPos2 := passBoth gMutPos1
  let gMutPosDone := Idle.settle (mustApply gMutPos2 ⟨0⟩ (.chooseMode 0)) 40
  let mutatePositiveOk :=
    (gMutPosDone.findObject? mutPosBear.id).any (fun o =>
      o.isOnBattlefield && gMutPosDone.name o == "Mutate Normal Beast" && o.mergedUnder.size == 1)
  ciOk && asOk && mutateInstantBlockedOk && mutatePositiveOk

#guard
  -- CR 304.4 / 307.4 / 712.11–12: MDFC (*Sink into Stupor // Soporific Springs*) and TDFC
  -- (*Esper Origins // Summon: Esper Maduin* and Creature // Instant TDFC).
  -- (a) MDFC put front-face-up stays in graveyard; playing its Land back face enters normally;
  --     an active `.entersBackFaceUp none` replacement CANNOT flip an MDFC onto the battlefield,
  --     while normal `playBackFaceLand` still works and TDFC *Esper Origins* DOES flip.
  let (gM0, mGy) := isMain.allocObject sinkIntoStupor ⟨0⟩ (.graveyard ⟨0⟩) none
  let (gM1, _) := gM0.putOntoBattlefield mGy.id ⟨0⟩
  let mdfcStayOk := (gM1.findObject? mGy.id).any (·.zone == .graveyard ⟨0⟩)
  let gM2 := addToHand isMain sinkIntoStupor ⟨0⟩
  let mHand := handCardNamed gM2 ⟨0⟩ "Sink into Stupor"
  let gM3 := Idle.settle (mustApply gM2 ⟨0⟩ (.playBackFaceLand mHand.id)) 40
  let mdfcLandOk := onBattlefield gM3 "Soporific Springs"
  let backFaceRepSpec : ReplacementSpec := {
    id := { kind := .entersBackFaceUp }
    affectedPlayer := ⟨0⟩
    kind := .entersBackFaceUp none
  }
  let gMRep0 := gM0.createEffect (.replacement backFaceRepSpec .indefinite)
  let (gMRep1, _) := gMRep0.putOntoBattlefield mGy.id ⟨0⟩
  let gMRepHand0 := gM2.createEffect (.replacement backFaceRepSpec .indefinite)
  let mRepHand := handCardNamed gMRepHand0 ⟨0⟩ "Sink into Stupor"
  let gMRepHand1 := Idle.settle (mustApply gMRepHand0 ⟨0⟩ (.playBackFaceLand mRepHand.id)) 40
  let (gERep0, eRepGy) := (isMain.createEffect (.replacement backFaceRepSpec .indefinite)).allocObject
    esperOrigins ⟨0⟩ (.graveyard ⟨0⟩) none
  let (gERep1, eRepNew) := gERep0.putOntoBattlefield eRepGy.id ⟨0⟩
  let mdfcEtbRepBlockedOk :=
    (gMRep1.findObject? mGy.id).any (·.zone == .graveyard ⟨0⟩) &&
    !onBattlefield gMRep1 "Sink into Stupor" &&
    !onBattlefield gMRep1 "Soporific Springs" &&
    onBattlefield gMRepHand1 "Soporific Springs" &&
    (gERep1.findObject? eRepNew).any (fun o => o.isOnBattlefield && o.printed.name == "Summon: Esper Maduin")
  -- (b) TDFC Sorcery // Creature (*Esper Origins*): front-face-up stays in graveyard,
  --     transformed enters as *Summon: Esper Maduin*.
  let (gE0, eGy) := isMain.allocObject esperOrigins ⟨0⟩ (.graveyard ⟨0⟩) none
  let (gEStay, _) := gE0.putOntoBattlefield eGy.id ⟨0⟩
  let (gEBack, eNew) := gE0.putOntoBattlefield eGy.id ⟨0⟩ (nightBack := true)
  let esperOk :=
    (gEStay.findObject? eGy.id).any (·.zone == .graveyard ⟨0⟩) &&
    (gEBack.findObject? eNew).any (fun o => o.isOnBattlefield && o.printed.name == "Summon: Esper Maduin")
  -- (c) TDFC Creature // Instant: front-face-up enters; transformed from exile stays in exile;
  --     transformed from stack goes to owner's graveyard (CR 701.27j / 712.11b).
  let (gD0, dEx) := isMain.allocObject testCreatureInstantDfc ⟨0⟩ .exile none
  let (gDFront, dFrontId) := gD0.putOntoBattlefield dEx.id ⟨0⟩
  let (gDBackEx, _) := gD0.putOntoBattlefield dEx.id ⟨0⟩ (nightBack := true)
  let (gDSt0, dSt) := isMain.allocObject testCreatureInstantDfc ⟨0⟩ .stack (some ⟨0⟩)
  let (gDSt1, dGyId) := gDSt0.putOntoBattlefield dSt.id ⟨0⟩ (nightBack := true)
  let dfcOk :=
    (gDFront.findObject? dFrontId).any (fun o => o.isOnBattlefield && o.printed.name == "Shifting Bear") &&
    (gDBackEx.findObject? dEx.id).any (·.zone == .exile) &&
    (gDSt1.findObject? dGyId).any (·.zone == .graveyard ⟨0⟩) &&
    !gDSt1.battlefield.any (fun o => o.printed.name == "Shifting Bear" || o.printed.name == "Back Bolt")
  mdfcStayOk && mdfcLandOk && mdfcEtbRepBlockedOk && esperOk && dfcOk

/-! ### 3. Face-Down Entry, Blink Return (Ruling 9033), Turning Face Up, & Copy Tokens -/

#guard
  -- CR 304.4 / 307.4 / 701.40a,g / 701.58a,g / Oracle ruling 9033:
  -- (a) Manifesting Lightning Bolt and cloaking Test Divination put them onto the battlefield
  --     face down as 2/2 colorless creatures.
  let (g0, boltLib) := isMain.allocObject lightningBolt ⟨0⟩ (.library ⟨0⟩) none
  let (g0, sorcLib) := g0.allocObject testSorcery ⟨0⟩ (.library ⟨0⟩) none
  let g0 := addPermanent g0 testWatcher ⟨0⟩ ⟨0⟩
  let (g1, fdBoltId) := g0.putOntoBattlefield boltLib.id ⟨0⟩ (enterMods := #[.manifest])
  let (g1, fdSorcId) := g1.putOntoBattlefield sorcLib.id ⟨0⟩ (enterMods := #[.cloak])
  let enteredFdOk :=
    (g1.findObject? fdBoltId).any (fun o => o.isOnBattlefield && o.status.faceDown && o.status.manifested) &&
    (g1.findObject? fdSorcId).any (fun o => o.isOnBattlefield && o.status.faceDown && o.status.faceDownWard)
  -- (b) Opponent (player 1) tries to turn player 0's manifested Lightning Bolt face up ->
  --     player 0 (the controller!) emits `PlayerEvent.revealed`, Bolt stays face down,
  --     and Zone Watcher's `turnedFaceUp` trigger does NOT fire (CR 701.40g).
  let g1Clear := { g1 with waitingTriggers := #[] }
  let evBefore := g1Clear.events.size
  let g2 := g1Clear.turnPermanentFaceUp ⟨1⟩ fdBoltId (cause := .oneShotEffect none none (some ⟨1⟩))
  let boltRevealByCtrl :=
    (g2.events.extract evBefore g2.events.size).any fun e =>
      match e.change with
      | .rules (.player (.revealed p ids)) => p == ⟨0⟩ && ids == #[fdBoltId]
      | _ => false
  let boltNoTurnUpEvent :=
    !(g2.events.extract evBefore g2.events.size).any fun e =>
      match e.change with
      | .rules (.permanent (.turnedFaceUp ..)) => true
      | _ => false
  let turnUpBoltOk :=
    (g2.findObject? fdBoltId).any (·.status.faceDown) &&
    boltRevealByCtrl && boltNoTurnUpEvent && g2.waitingTriggers.isEmpty
  -- (c) Turning cloaked Test Divination face up also reveals by controller with CR 701.58g
  --     and stays face down.
  let evBefore2 := g2.events.size
  let g3 := g2.turnPermanentFaceUp ⟨1⟩ fdSorcId (cause := .oneShotEffect none none (some ⟨1⟩))
  let sorcRevealByCtrl :=
    (g3.events.extract evBefore2 g3.events.size).any fun e =>
      match e.change with
      | .rules (.player (.revealed p ids)) => p == ⟨0⟩ && ids == #[fdSorcId]
      | _ => false
  let turnUpSorcOk :=
    (g3.findObject? fdSorcId).any (·.status.faceDown) &&
    sorcRevealByCtrl && g3.log.back?.any (·.contains "CR 701.58g")
  -- (d) CR 707.2 / 708.2a: Creating a token copy of a face-down manifested instant creates
  --     a 2/2 colorless creature token!
  let copyFdSpec : TokenSpec := .copyOf (.target 0) #[]
  let copyFdEnv : StoredEvalEnv := { controller := ⟨0⟩, targetSlots := #[#[.permanent fdBoltId]] }
  let copyFdCard? := g3.resolveTokenPrinted? copyFdSpec 0 copyFdEnv ⟨0⟩
  let copyFdOk := copyFdCard?.any (fun c => !Game.cardFaceIsInstantOrSorcery c && c.types.contains .creature)
  -- (e) Oracle ruling 9033 / CR 304.4 / 307.4: Blinking (exile then return face up)
  --     leaves both Lightning Bolt and Test Divination in exile!
  let (g4, exBoltId) := g3.move fdBoltId .exile none
  let (g4, exSorcId) := g4.move fdSorcId .exile none
  let (g5, retBoltId) := g4.putOntoBattlefield exBoltId ⟨0⟩
  let (g5, retSorcId) := g5.putOntoBattlefield exSorcId ⟨0⟩
  let blinkStaysExiledOk :=
    retBoltId == exBoltId && retSorcId == exSorcId &&
    (g5.findObject? exBoltId).any (·.zone == .exile) &&
    (g5.findObject? exSorcId).any (·.zone == .exile) &&
    !g5.battlefield.any (fun o => o.printed.name == "Lightning Bolt" || o.printed.name == "Test Divination")
  enteredFdOk && turnUpBoltOk && turnUpSorcOk && copyFdOk && blinkStaysExiledOk

/-! ### 4. Tokens (CR 111.5) & Conjuring -/

#guard
  -- CR 111.5 / 304.4 / 307.4:
  -- (a) Custom instant/sorcery token & copy token of graveyard instant/sorcery return `none`.
  let customInst : TokenSpec := .custom { name? := some "Inst Tok", types := #[.instant], abilities := #[] }
  let customSorc : TokenSpec := .custom { name? := some "Sorc Tok", types := #[.creature, .sorcery], abilities := #[] }
  let (gGy, boltGy) := isMain.allocObject lightningBolt ⟨0⟩ (.graveyard ⟨0⟩) none
  let copyGySpec : TokenSpec := .copyOf (.target 0) #[]
  let copyGyEnv : StoredEvalEnv := { controller := ⟨0⟩, targetSlots := #[#[.card boltGy.id]] }
  let resolvedNoneOk :=
    (Game.tokenPrinted? customInst).isNone &&
    (Game.tokenPrinted? customSorc).isNone &&
    (gGy.resolveTokenPrinted? customInst 0 {} ⟨0⟩).isNone &&
    (gGy.resolveTokenPrinted? customSorc 0 {} ⟨0⟩).isNone &&
    (gGy.resolveTokenPrinted? copyGySpec 0 copyGyEnv ⟨0⟩).isNone &&
    (Game.finalizeCopyTokenPrinted grizzlyBears #[.addTypes #[.instant]]).isNone
  -- (b) Direct `createOneToken` and `createToken` (even with Chatterfang on the battlefield!)
  --     create ZERO instant/sorcery tokens AND ZERO bonus Squirrel tokens — including for DFC
  --     tokens whose front face is an instant or sorcery (Esper Origins TDFC without an
  --     `.entersBackFaceUp` replacement, and Sink into Stupor MDFC) AND reverse-face
  --     Creature // Instant tokens with an unconditional `.entersBackFaceUp .self` replacement!
  let creatureInstantEntersBackToken : CardDef := {
    testCreatureInstantDfc with
    name := "Flipping Bear"
    staticAbilities := #[StaticAbility.entersBackFaceUp]
  }
  let gChat := addPermanent isMain chatterfangSquirrelGeneral ⟨0⟩ ⟨0⟩
  let createdBefore := countCreatedEvents gChat
  let bfBefore := gChat.battlefield.size
  let (gChat1, tok1) := gChat.createOneToken ⟨0⟩ lightningBolt
  let (gChat2, tok2) := gChat1.createToken ⟨0⟩ testSorcery (count := 2) (applyFoodBonus := true)
  let (gChat3, tok3) := gChat2.createToken ⟨0⟩ testSplitInstantSorcery (count := 1) (applyFoodBonus := true)
  let (gChat4, tok4) := gChat3.createToken ⟨0⟩ esperOrigins (count := 1) (applyFoodBonus := true)
  let (gChat5, tok5) := gChat4.createToken ⟨0⟩ sinkIntoStupor (count := 1) (applyFoodBonus := true)
  let (gChat6, tok6) := gChat5.createToken ⟨0⟩ creatureInstantEntersBackToken (count := 1) (applyFoodBonus := true)
  -- Positive control: Creature // Instant token WITHOUT `.entersBackFaceUp` creates both token + Squirrel.
  let (gChatPos, _) := gChat.createToken ⟨0⟩ testCreatureInstantDfc (count := 1) (applyFoodBonus := true)
  let directTokensOk :=
    tok1.id == noSourceSentinelId && tok2.id == noSourceSentinelId &&
    tok3.id == noSourceSentinelId && tok4.id == noSourceSentinelId &&
    tok5.id == noSourceSentinelId && tok6.id == noSourceSentinelId &&
    gChat6.battlefield.size == bfBefore &&
    countCreatedEvents gChat6 == createdBefore &&
    !onBattlefield gChat6 "Squirrel" &&
    !onBattlefield gChat6 "Flipping Bear" &&
    !onBattlefield gChat6 "Back Bolt" &&
    onBattlefield gChatPos "Shifting Bear" &&
    onBattlefield gChatPos "Squirrel"
  -- (c) CR 111.5 token replacement effects (`.extraTokenWith`, `.replaceTokens`,
  --     `.replaceTokensWithSet`) whose replacement token is an instant/sorcery (custom or
  --     `.copyOf` an instant) create ZERO prohibited tokens and NEVER substitute a Treasure,
  --     Dragon, or Food fallback!
  let bonusBoltSpec : TokenSpec := .custom { name? := some "Bonus Bolt", types := #[.instant], abilities := #[] }
  let extraBoltEnch : CardDef := {
    name := "Extra Bolt Ench"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .replacement none (.extraTokenWith .you .anyObject bonusBoltSpec 1 false)
    ]
  }
  let gExBolt0 := addPermanent isMain extraBoltEnch ⟨0⟩ ⟨0⟩
  let (gExBolt1, _) := gExBolt0.createToken ⟨0⟩ Game.bearToken (count := 1) (applyFoodBonus := true)
  let extraBoltOk :=
    gExBolt1.battlefield.size == 2 &&
    onBattlefield gExBolt1 "Bear" &&
    !onBattlefield gExBolt1 "Treasure" &&
    !onBattlefield gExBolt1 "Bonus Bolt"
  let replBoltEnch : CardDef := {
    name := "Replace Bolt Ench"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .replacement none (.replaceTokens .you (.hasType .creature) bonusBoltSpec false false)
    ]
  }
  let gRepBolt0 := addPermanent isMain replBoltEnch ⟨0⟩ ⟨0⟩
  let (gRepBolt1, _) := gRepBolt0.createToken ⟨0⟩ Game.bearToken (count := 1) (applyFoodBonus := true)
  let replaceBoltOk :=
    gRepBolt1.battlefield.size == 1 &&
    !onBattlefield gRepBolt1 "Bear" &&
    !onBattlefield gRepBolt1 "Dragon" &&
    !onBattlefield gRepBolt1 "Bonus Bolt"
  let copyBoltSpec : TokenSpec :=
    .copyOf (.inZones { zones := #[.graveyard], owner := .any } (.hasType .instant)) #[]
  let replCopyBoltEnch : CardDef := {
    name := "Replace Copy Bolt Ench"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .replacement none (.replaceTokens .you (.hasType .creature) copyBoltSpec false false)
    ]
  }
  let gRepCopy0 := addPermanent isMain replCopyBoltEnch ⟨0⟩ ⟨0⟩
  let (gRepCopy0, _) := gRepCopy0.allocObject lightningBolt ⟨0⟩ (.graveyard ⟨0⟩) none
  let (gRepCopy1, _) := gRepCopy0.createToken ⟨0⟩ Game.bearToken (count := 1) (applyFoodBonus := true)
  let replaceCopyBoltOk :=
    gRepCopy1.battlefield.size == 1 &&
    !onBattlefield gRepCopy1 "Bear" &&
    !onBattlefield gRepCopy1 "Dragon" &&
    !onBattlefield gRepCopy1 "Lightning Bolt"
  let replSetMixedEnch : CardDef := {
    name := "Replace Set Mixed Ench"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .replacement none (.replaceTokensWithSet .you (.hasType .creature) #[.predefined .clue #[], bonusBoltSpec])
    ]
  }
  let gSetMix0 := addPermanent isMain replSetMixedEnch ⟨0⟩ ⟨0⟩
  let (gSetMix1, _) := gSetMix0.createToken ⟨0⟩ Game.bearToken (count := 1) (applyFoodBonus := true)
  let replaceSetMixedOk :=
    gSetMix1.battlefield.size == 2 &&
    onBattlefield gSetMix1 "Clue" &&
    !onBattlefield gSetMix1 "Food" &&
    !onBattlefield gSetMix1 "Bear" &&
    !onBattlefield gSetMix1 "Bonus Bolt"
  let replSetOnlyBoltEnch : CardDef := {
    name := "Replace Set Bolt Ench"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .replacement none (.replaceTokensWithSet .you (.hasType .creature) #[bonusBoltSpec])
    ]
  }
  let gSetBolt0 := addPermanent isMain replSetOnlyBoltEnch ⟨0⟩ ⟨0⟩
  let (gSetBolt1, _) := gSetBolt0.createToken ⟨0⟩ Game.bearToken (count := 1) (applyFoodBonus := true)
  let replaceSetOnlyBoltOk :=
    gSetBolt1.battlefield.size == 1 &&
    !onBattlefield gSetBolt1 "Food" &&
    !onBattlefield gSetBolt1 "Bear" &&
    !onBattlefield gSetBolt1 "Bonus Bolt"
  let replacementTokensOk :=
    extraBoltOk && replaceBoltOk && replaceCopyBoltOk && replaceSetMixedOk && replaceSetOnlyBoltOk
  -- (d) `conjureCards` onto `.battlefield` refuses single-faced instant and sorcery cards.
  let (gConj, conjIds) := isMain.conjureCards ⟨0⟩ #[lightningBolt, testSorcery] .battlefield
  let conjureOk :=
    conjIds.isEmpty &&
    !gConj.battlefield.any (fun o => o.printed.name == "Lightning Bolt" || o.printed.name == "Test Divination")
  resolvedNoneOk && directTokensOk && replacementTokensOk && conjureOk

/-! ### 5. Stack Non-Resolve, ETB Suppression, `StepOutcome`, Opening Hand, CR 110.4c, & Replay -/

#guard
  -- (a) CR 304.4 / 307.4 / 400.4a: Non-resolving single-faced instant on `.stack`
  --     instructed to move to `.battlefield` remains on `.stack`.
  let (gSt0, stBolt) := isMain.allocObject lightningBolt ⟨0⟩ .stack (some ⟨0⟩)
  let (gSt1, retSt) := gSt0.putOntoBattlefield stBolt.id ⟨0⟩
  let stackStayOk :=
    retSt == stBolt.id &&
    (gSt1.findObject? stBolt.id).any (·.zone == .stack) &&
    !onBattlefield gSt1 "Lightning Bolt"
  -- (b) Global ETB replacements (enters tapped + extra counters) open zero prompts and
  --     leave single-faced instant untouched in graveyard.
  let gEtb0 := addPermanent isMain testGlobalEntersTapped ⟨0⟩ ⟨0⟩
  let (gEtb0, gyBolt) := gEtb0.allocObject lightningBolt ⟨0⟩ (.graveyard ⟨0⟩) none
  let (gEtb1, _) := gEtb0.putOntoBattlefield gyBolt.id ⟨0⟩
    (extraEntersWith := #[(.plusOnePlusOne, 2)])
  let etbSuppressedOk :=
    gEtb1.pending == .none &&
    (gEtb1.findObject? gyBolt.id).any (fun o => o.zone == .graveyard ⟨0⟩ && o.status.plusOnePlusOne == 0)
  -- (c) Interpreter `.moveZone _ (.battlefield _) .put` on an instant in graveyard yields
  --     `StepOutcome.succeeded == false` so `"If you do, draw a card."` does NOT draw.
  let reanimateIfYouDo : CardDef := {
    name := "Reanimate Any Test"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .object { zones := #[.graveyard], owner := .any } .anyObject, count := .exact 1 }] }
        body := .bind ⟨0⟩ (.moveZone (.target 0) (.battlefield .controller) .put {})
          (.ifCond (.stepSucceeded ⟨0⟩) (.player (.drawCards .you (.const 1))) .noop)
      }
    }
  }
  let gInt0 := withRedMana (addToHand isMain reanimateIfYouDo ⟨0⟩) ⟨0⟩ 2
  let (gInt0, gyBoltInt) := gInt0.allocObject lightningBolt ⟨0⟩ (.graveyard ⟨0⟩) none
  let spellCard := handCardNamed gInt0 ⟨0⟩ "Reanimate Any Test"
  let gInt1 := Idle.settle (mustApply (proposeTargeted gInt0 ⟨0⟩ spellCard.id (.card gyBoltInt.id)) ⟨0⟩ .pay) 40
  let interpOutcomeOk :=
    gInt1.stack.isEmpty &&
    (gInt1.player ⟨0⟩).graveyard.any (fun id => (gInt1.findObject? id).any (·.printed.name == "Reanimate Any Test")) &&
    (gInt1.findObject? gyBoltInt.id).any (·.zone == .graveyard ⟨0⟩) &&
    !onBattlefield gInt1 "Lightning Bolt" &&
    (gInt1.player ⟨0⟩).hand.isEmpty
  -- Positive control: same spell targeting Grizzly Bears puts it onto the battlefield AND draws 1 card.
  let gIntPos0 := withRedMana (addToHand isMain reanimateIfYouDo ⟨0⟩) ⟨0⟩ 2
  let (gIntPos0, gyBearInt) := gIntPos0.allocObject grizzlyBears ⟨0⟩ (.graveyard ⟨0⟩) none
  let posSpell := handCardNamed gIntPos0 ⟨0⟩ "Reanimate Any Test"
  let gIntPos1 := Idle.settle (mustApply (proposeTargeted gIntPos0 ⟨0⟩ posSpell.id (.card gyBearInt.id)) ⟨0⟩ .pay) 40
  let interpPositiveOk :=
    gIntPos1.stack.isEmpty &&
    onBattlefield gIntPos1 "Grizzly Bears" &&
    (gIntPos1.player ⟨0⟩).hand.size == 1
  -- (d) Opening-hand `mayBeginOnBattlefield` with `exileHand = true` on a synthetic instant:
  --     stays in hand and does NOT prompt to exile a card from hand.
  let gOpen0 := addToHand (addToHand isMain testOpeningHandInstant ⟨0⟩) grizzlyBears ⟨0⟩
  let openInst := handCardNamed gOpen0 ⟨0⟩ "Opening Hand Bolt"
  let (gOpen1, _) := gOpen0.move openInst.id .battlefield (some ⟨0⟩)
    (extraEntersWith := #[(.luck, 1)]) (cause := some (.gameRule .staticAbility))
  let gOpen2 := gOpen1.finishBeginOnBattlefield openInst.id #[] (some ⟨0⟩)
  let openingHandOk :=
    (gOpen2.findObject? openInst.id).any (·.zone == .hand ⟨0⟩) &&
    !onBattlefield gOpen2 "Opening Hand Bolt" &&
    gOpen2.pending == .none &&
    (gOpen2.player ⟨0⟩).hand.size == 2
  -- (e) CR 110.4c: A permanent stripped of all permanent card types in Layer 4 remains
  --     on the battlefield across SBAs and is still a permanent.
  let gTypeless0 := addPermanent isMain grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent gTypeless0 "Grizzly Bears"
  let gTypeless1 := gTypeless0.createEffect
    (.layered (.objects #[bear.id])
      (.types .add #[] #[] #[] #[.creature]) .indefinite)
  let gTypeless2 := gTypeless1.checkSBA
  let typelessOk :=
    (gTypeless2.findObject? bear.id).any (fun o =>
      o.isOnBattlefield && (gTypeless2.types o).isEmpty)
  -- (f) Interpreter `enterAsEnchant?` and `attacking := true` moves targeting a single-faced
  --     instant skip spurious host/attack-target prompts and leave the card in its previous zone.
  let forestSlot : TargetSlot := {
    domain := .object .battlefield (.all #[.hasSubtype (.literal .forest), .controlledBy .you])
    count := .exact 1
  }
  let reanimateAsEnchant : CardDef := {
    name := "Reanimate Enchant Test"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .object { zones := #[.graveyard], owner := .any } .anyObject, count := .exact 1 }] }
        body := .bind ⟨0⟩
          (.moveZone (.target 0) (.battlefield .controller) .put { enterAsEnchant? := some forestSlot })
          (.ifCond (.stepSucceeded ⟨0⟩) (.player (.drawCards .you (.const 1))) .noop)
      }
    }
  }
  let gEnch0 := addPermanent (addPermanent (withRedMana (addToHand isMain reanimateAsEnchant ⟨0⟩) ⟨0⟩ 2) forest ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let (gEnch0, gyBoltEnch) := gEnch0.allocObject lightningBolt ⟨0⟩ (.graveyard ⟨0⟩) none
  let enchSpell := handCardNamed gEnch0 ⟨0⟩ "Reanimate Enchant Test"
  let gEnch1 := Idle.settle (mustApply (proposeTargeted gEnch0 ⟨0⟩ enchSpell.id (.card gyBoltEnch.id)) ⟨0⟩ .pay) 40
  let enterAsEnchantOk :=
    gEnch1.stack.isEmpty &&
    gEnch1.pending == .none &&
    (gEnch1.player ⟨0⟩).graveyard.any (fun id => (gEnch1.findObject? id).any (·.printed.name == "Reanimate Enchant Test")) &&
    (gEnch1.findObject? gyBoltEnch.id).any (·.zone == .graveyard ⟨0⟩) &&
    !onBattlefield gEnch1 "Lightning Bolt" &&
    (gEnch1.player ⟨0⟩).hand.isEmpty
  -- MDFC (*Sink into Stupor*) and TDFC (*Esper Origins*) with two Forests on the battlefield:
  -- `enterAsEnchant?` must also skip host prompts and leave them in graveyard!
  let gEnchM0 := addPermanent (addPermanent (withRedMana (addToHand isMain reanimateAsEnchant ⟨0⟩) ⟨0⟩ 2) forest ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let (gEnchM0, gySinkEnch) := gEnchM0.allocObject sinkIntoStupor ⟨0⟩ (.graveyard ⟨0⟩) none
  let enchSpellM := handCardNamed gEnchM0 ⟨0⟩ "Reanimate Enchant Test"
  let gEnchM1 := Idle.settle (mustApply (proposeTargeted gEnchM0 ⟨0⟩ enchSpellM.id (.card gySinkEnch.id)) ⟨0⟩ .pay) 40
  let enterAsEnchantMdfcOk :=
    gEnchM1.stack.isEmpty &&
    gEnchM1.pending == .none &&
    (gEnchM1.findObject? gySinkEnch.id).any (·.zone == .graveyard ⟨0⟩) &&
    !onBattlefield gEnchM1 "Sink into Stupor" &&
    (gEnchM1.player ⟨0⟩).hand.isEmpty
  let gEnchT0 := addPermanent (addPermanent (withRedMana (addToHand isMain reanimateAsEnchant ⟨0⟩) ⟨0⟩ 2) forest ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let (gEnchT0, gyEspEnch) := gEnchT0.allocObject esperOrigins ⟨0⟩ (.graveyard ⟨0⟩) none
  let enchSpellT := handCardNamed gEnchT0 ⟨0⟩ "Reanimate Enchant Test"
  let gEnchT1 := Idle.settle (mustApply (proposeTargeted gEnchT0 ⟨0⟩ enchSpellT.id (.card gyEspEnch.id)) ⟨0⟩ .pay) 40
  let enterAsEnchantTdfcOk :=
    gEnchT1.stack.isEmpty &&
    gEnchT1.pending == .none &&
    (gEnchT1.findObject? gyEspEnch.id).any (·.zone == .graveyard ⟨0⟩) &&
    !onBattlefield gEnchT1 "Esper Origins" &&
    (gEnchT1.player ⟨0⟩).hand.isEmpty
  let reanimateAttacking : CardDef := {
    name := "Reanimate Attacking Test"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .object { zones := #[.graveyard], owner := .any } .anyObject, count := .exact 1 }] }
        body := .moveZone (.target 0) (.battlefield .controller) .put { tapped := true, attacking := true }
      }
    }
  }
  let oppWalker : CardDef := { name := "Opp Walker", types := #[.planeswalker], loyalty := some 3 }
  let addOppWalker (g : Game) : Game :=
    insertObject g oppWalker ⟨1⟩ .battlefield (some ⟨1⟩) { counters := #[(.loyalty, 3)] }
  let gAtk0 := skipTo isMain .declareAttackers 40
  let gAtk0 := addOppWalker (withRedMana (addToHand gAtk0 reanimateAttacking ⟨0⟩) ⟨0⟩ 2)
  let (gAtk0, gySorcAtk) := gAtk0.allocObject testSorcery ⟨0⟩ (.graveyard ⟨0⟩) none
  let atkSpell := handCardNamed gAtk0 ⟨0⟩ "Reanimate Attacking Test"
  let gAtk1 := Idle.settle (mustApply (proposeTargeted gAtk0 ⟨0⟩ atkSpell.id (.card gySorcAtk.id)) ⟨0⟩ .pay) 40
  let enterAttackingOk :=
    (gAtk0.legalEnteringAttackTargets ⟨0⟩).size == 2 &&
    gAtk1.stack.isEmpty &&
    gAtk1.pending == .none &&
    (gAtk1.player ⟨0⟩).graveyard.any (fun id => (gAtk1.findObject? id).any (·.printed.name == "Reanimate Attacking Test")) &&
    (gAtk1.findObject? gySorcAtk.id).any (·.zone == .graveyard ⟨0⟩) &&
    !onBattlefield gAtk1 "Test Divination"
  -- MDFC (*Sink into Stupor*) entering attacking during combat with opponent planeswalker:
  -- skips attack-target prompt and stays in graveyard!
  let gAtkM0 := skipTo isMain .declareAttackers 40
  let gAtkM0 := addOppWalker (withRedMana (addToHand gAtkM0 reanimateAttacking ⟨0⟩) ⟨0⟩ 2)
  let (gAtkM0, gySinkAtk) := gAtkM0.allocObject sinkIntoStupor ⟨0⟩ (.graveyard ⟨0⟩) none
  let atkSpellM := handCardNamed gAtkM0 ⟨0⟩ "Reanimate Attacking Test"
  let gAtkM1 := Idle.settle (mustApply (proposeTargeted gAtkM0 ⟨0⟩ atkSpellM.id (.card gySinkAtk.id)) ⟨0⟩ .pay) 40
  let enterAttackingMdfcOk :=
    (gAtkM0.legalEnteringAttackTargets ⟨0⟩).size == 2 &&
    gAtkM1.stack.isEmpty &&
    gAtkM1.pending == .none &&
    (gAtkM1.findObject? gySinkAtk.id).any (·.zone == .graveyard ⟨0⟩) &&
    !onBattlefield gAtkM1 "Sink into Stupor"
  -- Immediate flicker returning tapped and attacking during combat with 2+ defenders on a
  -- manifested Lightning Bolt: skips spurious attack-target prompt and leaves Bolt in exile!
  let (gFlk0, flkLib) := (skipTo isMain .declareAttackers 40).allocObject lightningBolt ⟨0⟩ (.library ⟨0⟩) none
  let (gFlk0, fdFlkId) := gFlk0.putOntoBattlefield flkLib.id ⟨0⟩ (enterMods := #[.manifest])
  let gFlk0 := addOppWalker gFlk0
  let (gFlk1, exFlkId) := gFlk0.move fdFlkId .exile none
  let flkMods : MoveMods := { tapped := true, attacking := true }
  let flkCtx : InterpCtx := { controller := ⟨0⟩, sourceId := none }
  let gFlk2 := Game.finishExileImmediateReturn gFlk1 flkCtx ⟨0⟩ fdFlkId true flkMods false (.oneShotEffect none none (some ⟨0⟩))
  let flickerAttackBlockedOk :=
    (gFlk1.legalEnteringAttackTargets ⟨0⟩).size == 2 &&
    gFlk2.pending == .none &&
    (gFlk2.findObject? exFlkId).any (·.zone == .exile) &&
    !onBattlefield gFlk2 "Lightning Bolt"
  -- Manifest + attacking (and Cloak + attacking) on an instant/sorcery during combat with 2+
  -- legal defenders MUST NOT be pre-blocked: it opens the attack-target prompt and enters
  -- face down tapped and attacking the chosen planeswalker!
  let manifestAttackSpell : CardDef := {
    name := "Manifest Attack Test"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .object { zones := #[.graveyard], owner := .any } .anyObject, count := .exact 1 }] }
        body := .moveZone (.target 0) (.battlefield .controller) .put
          { enterAsManifest := true, tapped := true, attacking := true }
      }
    }
  }
  let gManAtk0 := skipTo isMain .declareAttackers 40
  let gManAtk0 := addOppWalker (withRedMana (addToHand gManAtk0 manifestAttackSpell ⟨0⟩) ⟨0⟩ 2)
  let oppPw := namedPermanent gManAtk0 "Opp Walker"
  let (gManAtk0, gyBoltMan) := gManAtk0.allocObject lightningBolt ⟨0⟩ (.graveyard ⟨0⟩) none
  let manAtkCard := handCardNamed gManAtk0 ⟨0⟩ "Manifest Attack Test"
  let gManAtk1 := passBoth (mustApply (proposeTargeted gManAtk0 ⟨0⟩ manAtkCard.id (.card gyBoltMan.id)) ⟨0⟩ .pay)
  let manifestPromptOpened :=
    match gManAtk1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseEnteringAttackTarget ..) => true
    | _ => false
  let gManAtk2 := mustApply gManAtk1 ⟨0⟩ (.chooseMode 1)
  let manifestAttackOk :=
    manifestPromptOpened &&
    gManAtk2.stack.isEmpty &&
    gManAtk2.pending == .none &&
    gManAtk2.battlefield.any (fun o =>
      o.status.faceDown && o.status.manifested && o.status.tapped &&
        o.status.attackingTarget == some (.planeswalker oppPw.id))
  let cloakAttackSpell : CardDef := {
    name := "Cloak Attack Test"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .object { zones := #[.graveyard], owner := .any } .anyObject, count := .exact 1 }] }
        body := .moveZone (.target 0) (.battlefield .controller) .put
          { enterAsCloak := true, tapped := true, attacking := true }
      }
    }
  }
  let gClkAtk0 := skipTo isMain .declareAttackers 40
  let gClkAtk0 := addOppWalker (withRedMana (addToHand gClkAtk0 cloakAttackSpell ⟨0⟩) ⟨0⟩ 2)
  let oppPwClk := namedPermanent gClkAtk0 "Opp Walker"
  let (gClkAtk0, gySorcClk) := gClkAtk0.allocObject testSorcery ⟨0⟩ (.graveyard ⟨0⟩) none
  let clkAtkCard := handCardNamed gClkAtk0 ⟨0⟩ "Cloak Attack Test"
  let gClkAtk1 := passBoth (mustApply (proposeTargeted gClkAtk0 ⟨0⟩ clkAtkCard.id (.card gySorcClk.id)) ⟨0⟩ .pay)
  let cloakPromptOpened :=
    match gClkAtk1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseEnteringAttackTarget ..) => true
    | _ => false
  let gClkAtk2 := mustApply gClkAtk1 ⟨0⟩ (.chooseMode 1)
  let cloakAttackOk :=
    cloakPromptOpened &&
    gClkAtk2.stack.isEmpty &&
    gClkAtk2.pending == .none &&
    gClkAtk2.battlefield.any (fun o =>
      o.status.faceDown && o.status.faceDownWard && o.status.tapped &&
        o.status.attackingTarget == some (.planeswalker oppPwClk.id))
  -- (g) CR 701.27e / 701.28e: Transforming a permanent whose back face is an instant or a
  --     non-Room split card with an instant half leaves it untransformed on the battlefield.
  let creatureSplitInstantDfc : CardDef := {
    grizzlyBears with
    name := "Split Back Bear"
    otherFace := some testSplitCreatureInstant
  }
  let gTr0 := addPermanent (addPermanent isMain testCreatureInstantDfc ⟨0⟩ ⟨0⟩) creatureSplitInstantDfc ⟨0⟩ ⟨0⟩
  let shiftBear := namedPermanent gTr0 "Shifting Bear"
  let splitBackBear := namedPermanent gTr0 "Split Back Bear"
  let gTr1 := (gTr0.transformPermanent ⟨0⟩ (some shiftBear.id)).transformPermanent ⟨0⟩ (some splitBackBear.id)
  let transformBlockedOk :=
    (gTr1.findObject? shiftBear.id).any (fun o => o.isOnBattlefield && !o.status.transformed) &&
    (gTr1.findObject? splitBackBear.id).any (fun o => o.isOnBattlefield && !o.status.transformed)
  -- (h) Interpreter `revealAndMayTurnFaceUp` on manifested instant and non-Room split instant
  --     reveals them without offering a turn-face-up choice prompt and leaves them face down.
  let revealTurnSpell : CardDef := {
    name := "Reveal Turn Up Test"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .object .battlefield .anyObject, count := .exact 1 }] }
        body := .permanent (.revealAndMayTurnFaceUp (.target 0) false)
      }
    }
  }
  let (gRev0, splitLib) := isMain.allocObject testSplitCreatureInstant ⟨0⟩ (.library ⟨0⟩) none
  let (gRev0, fdSplitId) := gRev0.putOntoBattlefield splitLib.id ⟨0⟩ (enterMods := #[.manifest])
  let gRev0 := withRedMana (addToHand gRev0 revealTurnSpell ⟨0⟩) ⟨0⟩ 2
  let revSpell := handCardNamed gRev0 ⟨0⟩ "Reveal Turn Up Test"
  let evRevBefore := gRev0.events.size
  let gRev1 := Idle.settle (mustApply (proposeTargeted gRev0 ⟨0⟩ revSpell.id (.permanent fdSplitId)) ⟨0⟩ .pay) 40
  let revealSplitOk :=
    gRev1.stack.isEmpty &&
    gRev1.pending == .none &&
    (gRev1.findObject? fdSplitId).any (fun o => o.isOnBattlefield && o.status.faceDown) &&
    (gRev1.events.extract evRevBefore gRev1.events.size).any fun e =>
      match e.change with
      | .rules (.player (.revealed p ids)) => p == ⟨0⟩ && ids == #[fdSplitId]
      | _ => false
  -- (i) `Game.replayEvents` determinism on the full interpreter, reveal, and opening-hand traces.
  let replayOk :=
    Game.replayEvents gInt1.events == gInt1 &&
    Game.replayEvents gIntPos1.events == gIntPos1 &&
    Game.replayEvents gEnch1.events == gEnch1 &&
    Game.replayEvents gRev1.events == gRev1 &&
    Game.replayEvents gOpen2.events == gOpen2
  stackStayOk && etbSuppressedOk && interpOutcomeOk && interpPositiveOk && openingHandOk &&
    typelessOk && enterAsEnchantOk && enterAsEnchantMdfcOk && enterAsEnchantTdfcOk &&
    enterAttackingOk && enterAttackingMdfcOk && flickerAttackBlockedOk &&
    manifestAttackOk && cloakAttackOk && transformBlockedOk &&
    revealSplitOk && replayOk

/-! ### 6. Copy-Replacement Deferral, `enterTransformed` Attack Routing, & Orientation-First `mayEnterFaceDown` -/

private def oppWalkerDef : CardDef :=
  { name := "Opp Walker", types := #[.planeswalker], loyalty := some 3 }

private def addOppWalker (g : Game) : Game :=
  insertObject g oppWalkerDef ⟨1⟩ .battlefield (some ⟨1⟩) { counters := #[(.loyalty, 3)] }

#guard
  -- CR 616.1c: Pending wildcard `.entersAsCopy none grizzlyBears` defers instant/sorcery
  -- pre-blocking in both `attacking` (2 legal defenders) and `enterAsEnchant?` (2 Forests).
  let bearCopySpec : ReplacementSpec := {
    id := { kind := .entersAsCopy }
    affectedPlayer := ⟨0⟩
    kind := .entersAsCopy none grizzlyBears
  }
  let reanimateAttacking : CardDef := {
    name := "Reanimate Attacking Test"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .object { zones := #[.graveyard], owner := .any } .anyObject, count := .exact 1 }] }
        body := .moveZone (.target 0) (.battlefield .controller) .put { tapped := true, attacking := true }
      }
    }
  }
  let gCopyAtk0 := (skipTo isMain .declareAttackers 40).createEffect (.replacement bearCopySpec .indefinite)
  let gCopyAtk0 := addOppWalker (withRedMana (addToHand gCopyAtk0 reanimateAttacking ⟨0⟩) ⟨0⟩ 2)
  let oppPwCopy := namedPermanent gCopyAtk0 "Opp Walker"
  let (gCopyAtk0, gyBoltCopy) := gCopyAtk0.allocObject lightningBolt ⟨0⟩ (.graveyard ⟨0⟩) none
  let copyAtkCard := handCardNamed gCopyAtk0 ⟨0⟩ "Reanimate Attacking Test"
  let gCopyAtk1 := passBoth (mustApply (proposeTargeted gCopyAtk0 ⟨0⟩ copyAtkCard.id (.card gyBoltCopy.id)) ⟨0⟩ .pay)
  let copyAtkPromptOpened :=
    match gCopyAtk1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseEnteringAttackTarget ..) => true
    | _ => false
  let gCopyAtk2 := mustApply gCopyAtk1 ⟨0⟩ (.chooseMode 1)
  let copyAttackOk :=
    (gCopyAtk0.legalEnteringAttackTargets ⟨0⟩).size == 2 &&
    copyAtkPromptOpened &&
    gCopyAtk2.stack.isEmpty &&
    gCopyAtk2.pending == .none &&
    gCopyAtk2.battlefield.any (fun o =>
      o.printed.name == "Grizzly Bears" && o.status.tapped &&
        o.status.attackingTarget == some (.planeswalker oppPwCopy.id))
  let forestSlot : TargetSlot := {
    domain := .object .battlefield (.all #[.hasSubtype (.literal .forest), .controlledBy .you])
    count := .exact 1
  }
  let reanimateAsEnchant : CardDef := {
    name := "Reanimate Enchant Test"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .object { zones := #[.graveyard], owner := .any } .anyObject, count := .exact 1 }] }
        body := .bind ⟨0⟩
          (.moveZone (.target 0) (.battlefield .controller) .put { enterAsEnchant? := some forestSlot })
          (.ifCond (.stepSucceeded ⟨0⟩) (.player (.drawCards .you (.const 1))) .noop)
      }
    }
  }
  let gCopyEnch0 := (addPermanent (addPermanent (withRedMana (addToHand isMain reanimateAsEnchant ⟨0⟩) ⟨0⟩ 2)
    forest ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩).createEffect (.replacement bearCopySpec .indefinite)
  let firstForest := namedPermanent gCopyEnch0 "Forest"
  let (gCopyEnch0, gyBoltCopyEnch) := gCopyEnch0.allocObject lightningBolt ⟨0⟩ (.graveyard ⟨0⟩) none
  let copyEnchCard := handCardNamed gCopyEnch0 ⟨0⟩ "Reanimate Enchant Test"
  let gCopyEnch1 := passBoth (mustApply (proposeTargeted gCopyEnch0 ⟨0⟩ copyEnchCard.id (.card gyBoltCopyEnch.id)) ⟨0⟩ .pay)
  let copyEnchPromptOpened :=
    match gCopyEnch1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true
    | _ => false
  let gCopyEnch2 := Idle.settle (mustApply gCopyEnch1 ⟨0⟩ (.choosePermanents #[firstForest.id])) 40
  let copyEnchantOk :=
    copyEnchPromptOpened &&
    gCopyEnch2.stack.isEmpty &&
    gCopyEnch2.pending == .none &&
    onBattlefield gCopyEnch2 "Grizzly Bears" &&
    (gCopyEnch2.player ⟨0⟩).hand.size == 1
  copyAttackOk && copyEnchantOk

#guard
  -- `enterTransformed` carried through `EnteringAttackItem.card` in `finishExileImmediateReturn`
  -- with 2 legal defenders: Creature // Instant stays in exile without prompting, while
  -- *Esper Origins* opens the defender choice and enters transformed as *Summon: Esper Maduin*
  -- tapped and attacking the chosen planeswalker.
  let flkCtx : InterpCtx := { controller := ⟨0⟩, sourceId := none }
  let flkTrMods : MoveMods := { tapped := true, attacking := true, enterTransformed := true }
  let (gFlkTrCi0, flkCiObj) := (skipTo isMain .declareAttackers 40).allocObject testCreatureInstantDfc ⟨0⟩ .battlefield (some ⟨0⟩)
  let gFlkTrCi0 := addOppWalker gFlkTrCi0
  let (gFlkTrCi1, exCiId) := gFlkTrCi0.move flkCiObj.id .exile none
  let gFlkTrCi2 := Game.finishExileImmediateReturn gFlkTrCi1 flkCtx ⟨0⟩ flkCiObj.id true flkTrMods false (.oneShotEffect none none (some ⟨0⟩))
  let flickerTrCiOk :=
    (gFlkTrCi1.legalEnteringAttackTargets ⟨0⟩).size == 2 &&
    gFlkTrCi2.pending == .none &&
    (gFlkTrCi2.findObject? exCiId).any (·.zone == .exile) &&
    !onBattlefield gFlkTrCi2 "Shifting Bear" &&
    !onBattlefield gFlkTrCi2 "Back Bolt"
  let (gFlkTrEsp0, flkEspLib) := (skipTo isMain .declareAttackers 40).allocObject esperOrigins ⟨0⟩ (.library ⟨0⟩) none
  let (gFlkTrEsp0, fdEspId) := gFlkTrEsp0.putOntoBattlefield flkEspLib.id ⟨0⟩ (enterMods := #[.manifest])
  let gFlkTrEsp0 := addOppWalker gFlkTrEsp0
  let oppPwFlkEsp := namedPermanent gFlkTrEsp0 "Opp Walker"
  let (gFlkTrEsp1, _) := gFlkTrEsp0.move fdEspId .exile none
  let gFlkTrEsp2 := Game.finishExileImmediateReturn gFlkTrEsp1 flkCtx ⟨0⟩ fdEspId true flkTrMods false (.oneShotEffect none none (some ⟨0⟩))
  let flkTrEspPromptOpened :=
    match gFlkTrEsp2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseEnteringAttackTarget ..) => true
    | _ => false
  let gFlkTrEsp3 := mustApply gFlkTrEsp2 ⟨0⟩ (.chooseMode 1)
  let flickerTrEsperOk :=
    (gFlkTrEsp1.legalEnteringAttackTargets ⟨0⟩).size == 2 &&
    flkTrEspPromptOpened &&
    gFlkTrEsp3.pending == .none &&
    gFlkTrEsp3.battlefield.any (fun o =>
      o.printed.name == "Summon: Esper Maduin" && o.status.transformed && o.status.tapped &&
        o.status.attackingTarget == some (.planeswalker oppPwFlkEsp.id))
  flickerTrCiOk && flickerTrEsperOk

#guard
  -- `enterTransformed` carried through `EnteringAttackItem.card` in `moveOneObject` with 2 legal
  -- defenders: Creature // Instant stays in graveyard without prompting, while *Esper Origins*
  -- opens the defender choice and enters transformed as *Summon: Esper Maduin* attacking Opp Walker.
  let reanimateTransformedAttacking : CardDef := {
    name := "Reanimate Transformed Attacking"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .object { zones := #[.graveyard], owner := .any } .anyObject, count := .exact 1 }] }
        body := .moveZone (.target 0) (.battlefield .controller) .put
          { tapped := true, attacking := true, enterTransformed := true }
      }
    }
  }
  let gMvTrCi0 := skipTo isMain .declareAttackers 40
  let gMvTrCi0 := addOppWalker (withRedMana (addToHand gMvTrCi0 reanimateTransformedAttacking ⟨0⟩) ⟨0⟩ 2)
  let (gMvTrCi0, gyCiTr) := gMvTrCi0.allocObject testCreatureInstantDfc ⟨0⟩ (.graveyard ⟨0⟩) none
  let mvTrCiCard := handCardNamed gMvTrCi0 ⟨0⟩ "Reanimate Transformed Attacking"
  let gMvTrCi1 := Idle.settle (mustApply (proposeTargeted gMvTrCi0 ⟨0⟩ mvTrCiCard.id (.card gyCiTr.id)) ⟨0⟩ .pay) 40
  let moveTrCiOk :=
    (gMvTrCi0.legalEnteringAttackTargets ⟨0⟩).size == 2 &&
    gMvTrCi1.stack.isEmpty &&
    gMvTrCi1.pending == .none &&
    (gMvTrCi1.findObject? gyCiTr.id).any (·.zone == .graveyard ⟨0⟩) &&
    !onBattlefield gMvTrCi1 "Shifting Bear" &&
    !onBattlefield gMvTrCi1 "Back Bolt"
  let gMvTrEsp0 := skipTo isMain .declareAttackers 40
  let gMvTrEsp0 := addOppWalker (withRedMana (addToHand gMvTrEsp0 reanimateTransformedAttacking ⟨0⟩) ⟨0⟩ 2)
  let oppPwMvEsp := namedPermanent gMvTrEsp0 "Opp Walker"
  let (gMvTrEsp0, gyEspTr) := gMvTrEsp0.allocObject esperOrigins ⟨0⟩ (.graveyard ⟨0⟩) none
  let mvTrEspCard := handCardNamed gMvTrEsp0 ⟨0⟩ "Reanimate Transformed Attacking"
  let gMvTrEsp1 := passBoth (mustApply (proposeTargeted gMvTrEsp0 ⟨0⟩ mvTrEspCard.id (.card gyEspTr.id)) ⟨0⟩ .pay)
  let mvTrEspPromptOpened :=
    match gMvTrEsp1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseEnteringAttackTarget ..) => true
    | _ => false
  let gMvTrEsp2 := mustApply gMvTrEsp1 ⟨0⟩ (.chooseMode 1)
  let moveTrEsperOk :=
    (gMvTrEsp0.legalEnteringAttackTargets ⟨0⟩).size == 2 &&
    mvTrEspPromptOpened &&
    gMvTrEsp2.pending == .none &&
    gMvTrEsp2.battlefield.any (fun o =>
      o.printed.name == "Summon: Esper Maduin" && o.status.transformed && o.status.tapped &&
        o.status.attackingTarget == some (.planeswalker oppPwMvEsp.id))
  moveTrCiOk && moveTrEsperOk

#guard
  -- `mayEnterFaceDown` + `attacking` with 2 legal defenders resolves face-down orientation
  -- (`chooseBool`) BEFORE selecting a defender: accepting opens `chooseEnteringAttackTarget`
  -- and enters face down attacking Opp Walker; declining skips defender choice and stays in graveyard.
  let reanimateMayFdAttacking : CardDef := {
    name := "Reanimate May Face Down Attacking"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .object { zones := #[.graveyard], owner := .any } .anyObject, count := .exact 1 }] }
        body := .moveZone (.target 0) (.battlefield .controller) .put
          { tapped := true, attacking := true, mayEnterFaceDown := true }
      }
    }
  }
  let gMayFd0 := skipTo isMain .declareAttackers 40
  let gMayFd0 := addOppWalker (withRedMana (addToHand gMayFd0 reanimateMayFdAttacking ⟨0⟩) ⟨0⟩ 2)
  let oppPwMayFd := namedPermanent gMayFd0 "Opp Walker"
  let (gMayFd0, gyBoltMayFd) := gMayFd0.allocObject lightningBolt ⟨0⟩ (.graveyard ⟨0⟩) none
  let mayFdCard := handCardNamed gMayFd0 ⟨0⟩ "Reanimate May Face Down Attacking"
  let gMayFd1 := passBoth (mustApply (proposeTargeted gMayFd0 ⟨0⟩ mayFdCard.id (.card gyBoltMayFd.id)) ⟨0⟩ .pay)
  let mayFdBoolPromptFirst :=
    match gMayFd1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true
    | _ => false
  let gMayFdAccept1 := mustApply gMayFd1 ⟨0⟩ .accept
  let mayFdAcceptAtkPrompt :=
    match gMayFdAccept1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseEnteringAttackTarget ..) => true
    | _ => false
  let gMayFdAccept2 := mustApply gMayFdAccept1 ⟨0⟩ (.chooseMode 1)
  let gMayFdDecline := mustApply gMayFd1 ⟨0⟩ .decline
  (gMayFd0.legalEnteringAttackTargets ⟨0⟩).size == 2 &&
    mayFdBoolPromptFirst &&
    mayFdAcceptAtkPrompt &&
    gMayFdAccept2.stack.isEmpty &&
    gMayFdAccept2.pending == .none &&
    gMayFdAccept2.battlefield.any (fun o =>
      o.status.faceDown && o.status.tapped &&
        o.status.attackingTarget == some (.planeswalker oppPwMayFd.id)) &&
    gMayFdDecline.stack.isEmpty &&
    gMayFdDecline.pending == .none &&
    (gMayFdDecline.findObject? gyBoltMayFd.id).any (·.zone == .graveyard ⟨0⟩) &&
    !gMayFdDecline.battlefield.any (fun o => o.status.faceDown || o.printed.name == "Lightning Bolt")

end Mtg.Engine.Tests.InstantSorceryNoBf
