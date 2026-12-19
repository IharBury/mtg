import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Convert (CR 701.28)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 701.28** (*Convert*, subrules **CR 701.28a–h** and cross-referenced
**CR 701.27a–g**, **CR 701.27i**, **CR 707.8**, **CR 712.7**, **CR 712.10**,
**CR 712.11a–b**, **CR 712.12a**, **CR 712.15**, and **CR 713.1c**):

1. **Parser, AST, `HasTextChange`, & Canonical `ToOracle` Round-Trips**:
   - One-shot `"Convert <obj>"`, delayed `"convert it at end of combat"` (*Slicer,
     High-Speed Antagonist*), `"return it to the battlefield converted under its
     owner's control"` (*Optimus Prime, Hero*), `"onto the battlefield converted"`,
     `"onto the battlefield tapped and converted"`, immediate & delayed end-step
     exile-and-return converted, static `"This creature enters converted."` and
     `"Creatures enter converted."` (`StaticReplacementSpec.entersBackFaceUp`),
     `"converts"` / `"converts into <Name>"` / `"transforms or converts into
     <characteristic>"` (`TriggerPattern.transformsInto`), `"as ... converts
     into ..."` replacements, `"can't convert"` / `"can't transform or convert"`
     locks, and Layer-3 `HasTextChange` on characteristic `intoPred?`
2. **Core CR 701.28a & CR 701.28c / 712.15 Conversion, Triggers, & Persistence**:
   - Bidirectional front ↔ back conversion, object identity preservation (`ObjectId`,
     `+1/+1` counters, marked damage, tapped status, Aura/Equipment attachments,
     until-EOT pumps, and designations), cross transform/convert trigger matching
     (unfiltered, name-filtered, and CR 701.27f characteristic-filtered),
     `"as ... converts into ..."` choice & emblem creation, *Optimus Prime, Hero*
     dying (including while stolen) returning converted under owner's control, and
     *Slicer*-style delayed end-of-combat conversion
3. **CR 701.28b Face-Up / Face-Down Separation & CR 712.12a**:
   - Converting never fires `"turned face up"` triggers; turning a face-down DFC
     face up never fires `"converts"` / `"transforms"` triggers; face-down DFCs
     cannot convert
4. **CR 701.28d / 712.7 / 707.8 / 713.1c Non-DFC, Token, Clone, & Meld Guards**:
   - Single-faced cards, single-faced tokens, *Clone* entering as a copy of a DFC,
     and melded permanents (*Ragnarok, Divine Deliverance*) do nothing on convert;
     double-faced token copies (CR 707.8a) convert cleanly
5. **CR 701.28e Instant / Sorcery Back-Face Guard**:
   - Converting a permanent whose other face is an instant or sorcery does nothing
6. **CR 701.28f Already-Converted / Already-Transformed Lock**:
   - Activated abilities, non-delayed triggered abilities, cross transform/convert
     abilities, and delayed triggered abilities of a permanent are ignored if that
     permanent already converted or transformed since stack entry / creation,
     while independent spells can still convert it
7. **CR 701.28g Can't Transform Blocks Convert**:
   - Both `"can't transform"` and `"can't convert"` block both actions
8. **CR 701.28h & CR 712.11a–b Entering the Battlefield Converted & Replay Determinism**:
   - Front-face-up DFC spell (self or external `"enters converted"`) and spell copy
     with an instant or sorcery back face go to owner's graveyard (with spell copy
     ceasing to exist on CR 704.5e SBA); permanent back face enters converted;
     non-stack DFC with instant/sorcery back face stays in origin zone (CR 712.11b);
     non-DFC card instructed to enter converted stays in origin zone (CR 712.11a);
     immediate and delayed end-step return converted; `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Convert

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def convMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def convEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def convRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def convPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:32] do
    if cur.over then break
    match cur.pending with
    | .chooseTriggerToStack _ =>
      cur := applyIdle cur
    | .none =>
      if cur.stack.isEmpty then break
      match cur.actor with
      | some p => cur := mustApply cur p .pass
      | none => break
    | _ => break
  return cur

/-! ### Fixtures -/

/-- *Optimus Prime, Hero // Optimus Prime, Autobot Leader* (CR 701.28a/h fixture,
omitting unmodeled CR 702.162 `More Than Meets the Eye` keyword). -/
private def convOptimusPrime : CardDef :=
  fromOracle [
    "Optimus Prime, Hero",
    "{3}{U}{R}{W}",
    "Legendary Artifact Creature — Robot",
    "4/8",
    "At the beginning of each end step, bolster 1.",
    "When Optimus Prime dies, return it to the battlefield converted under its owner's control.",
    "//",
    "Optimus Prime, Autobot Leader",
    "Legendary Artifact — Vehicle",
    "6/8",
    "Color indicator: White, Blue, Red",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "Trample",
    "Whenever you attack, bolster 2. The chosen creature gains trample until end of turn. When that creature deals combat damage to a player this turn, convert Optimus Prime."
  ]

/-- *Slicer, High-Speed Antagonist* back-face delayed-convert fixture (CR 701.28f). -/
private def convSlicerVehicle : CardDef :=
  fromOracle [
    "Slicer, High-Speed Antagonist",
    "{2}{R}",
    "Legendary Artifact — Vehicle",
    "3/2",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "First strike, haste",
    "Whenever Slicer deals combat damage to a player, convert it at end of combat.",
    "//",
    "Slicer, Hired Muscle",
    "Legendary Artifact Creature — Robot",
    "3/4",
    "Color indicator: Red",
    "Double strike, haste"
  ]

/-- Dual-face Robot // Vehicle with activated convert & transform abilities (CR 701.28a/f). -/
private def convAutobotScout : CardDef :=
  fromOracle [
    "Autobot Scout",
    "{1}{U}",
    "Artifact Creature — Robot",
    "2/2",
    "{0}: Convert this creature.",
    "{0}: Transform this creature.",
    "//",
    "Autobot Cruiser",
    "Artifact — Vehicle",
    "4/4",
    "Living metal",
    "{0}: Convert this artifact."
  ]

/-- One-shot convert instant. -/
private def convConvertBolt : CardDef :=
  fromOracle [
    "Spark Conversion",
    "{U}",
    "Instant",
    "Convert target creature."
  ]

/-- Reanimate converted sorcery (CR 701.28h / 712.11a–b). -/
private def convReanimateConverted : CardDef :=
  fromOracle [
    "Matrix Reassembly",
    "{1}{B}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield converted under your control."
  ]

/-- Reanimate tapped and converted sorcery. -/
private def convReanimateTappedConverted : CardDef :=
  fromOracle [
    "Tapped Matrix Reassembly",
    "{1}{B}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield tapped and converted."
  ]

/-- Immediate flicker converted instant. -/
private def convFlickerConverted : CardDef :=
  fromOracle [
    "Energon Blink",
    "{1}{W}",
    "Instant",
    "Exile target creature you control, then return it to the battlefield converted under its owner's control."
  ]

/-- Delayed end-step return converted instant. -/
private def convDelayedFlickerConverted : CardDef :=
  fromOracle [
    "Delayed Energon Blink",
    "{1}{W}",
    "Instant",
    "Exile target creature you control. Return it to the battlefield converted under its owner's control at the beginning of the next end step."
  ]

/-- DFC with creature front face and sorcery back face (CR 701.28e / 701.28h / 712.11b). -/
private def convCreatureSorceryDfc : CardDef :=
  fromOracle [
    "Cybertron Scholar",
    "{1}{U}",
    "Creature — Human Wizard",
    "2/2",
    "//",
    "Cybertron Lore",
    "Sorcery",
    "Draw a card."
  ]

/-- DFC creature with self `"This creature enters converted."` and instant back face (CR 701.28h). -/
private def convEntersConvertedInstantBack : CardDef :=
  fromOracle [
    "Glitched Seeker",
    "{1}{R}",
    "Creature — Robot",
    "2/1",
    "This creature enters converted.",
    "//",
    "Glitched Spark",
    "Instant",
    "Target player loses 1 life."
  ]

/-- DFC creature with permanent back face for external `"Creatures enter converted."` testing. -/
private def convPermanentBackDfc : CardDef :=
  fromOracle [
    "Bumblebee, Scout",
    "{1}{W}",
    "Artifact Creature — Robot",
    "2/2",
    "//",
    "Bumblebee, Coupe",
    "Artifact — Vehicle",
    "3/3",
    "Living metal"
  ]

/-- Enchantment with static `"Creatures enter converted."` (CR 701.28h). -/
private def convCreaturesEnterConverted : CardDef :=
  fromOracle [
    "AllSpark Conduit",
    "{2}{W}",
    "Enchantment",
    "Creatures enter converted."
  ]

/-- Watcher triggering on `"transforms"`, `"converts"`, name, and characteristic (CR 701.27f / 701.28a). -/
private def convWatchTransform : CardDef :=
  fromOracle [
    "Transform Watcher",
    "{1}{U}",
    "Enchantment",
    "Whenever a permanent you control transforms, draw a card."
  ]

private def convWatchConvert : CardDef :=
  fromOracle [
    "Convert Watcher",
    "{1}{U}",
    "Enchantment",
    "Whenever a permanent you control converts, draw a card."
  ]

private def convWatchIntoVehicle : CardDef :=
  fromOracle [
    "Vehicle Shift Watcher",
    "{1}{U}",
    "Enchantment",
    "Whenever a permanent you control transforms or converts into a Vehicle, draw a card."
  ]

private def convWatchIntoName : CardDef :=
  fromOracle [
    "Cruiser Name Watcher",
    "{1}{U}",
    "Enchantment",
    "Whenever a permanent you control converts into Autobot Cruiser, draw a card."
  ]

private def convWatchTurnFaceUp : CardDef :=
  fromOracle [
    "Face-Up Watcher",
    "{1}{U}",
    "Enchantment",
    "Whenever a permanent you control is turned face up, draw a card."
  ]

/-- `"As this creature converts into ..."` replacement fixture (CR 701.27i / 701.28a). -/
private def convAsConvertsDfc : CardDef :=
  fromOracle [
    "Dread Recruit",
    "{2}{B}",
    "Creature — Robot",
    "2/2",
    "//",
    "Dread Champion",
    "Creature — Robot",
    "4/4",
    "As this creature converts into Dread Champion, choose an opponent."
  ]

/-- `"can't transform"` & `"can't convert"` Auras (CR 701.28g). -/
private def convCantTransformAura : CardDef :=
  fromOracle [
    "Stasis Lock",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't transform."
  ]

private def convCantConvertAura : CardDef :=
  fromOracle [
    "Energon Lock",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't convert."
  ]

private def convCantEitherAura : CardDef :=
  fromOracle [
    "Total Shift Lock",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't transform or convert."
  ]

/-- DFC with non-delayed triggered ability trying to convert itself (CR 701.28f). -/
private def convSelfTriggerDfc : CardDef :=
  fromOracle [
    "Reactive Bot",
    "{1}{R}",
    "Artifact Creature — Robot",
    "2/2",
    "Whenever you gain life, convert this creature.",
    "//",
    "Reactive Jet",
    "Artifact — Vehicle",
    "4/3"
  ]

private def convGainLifeInstant : CardDef :=
  fromOracle [
    "Quick Mend",
    "{W}",
    "Instant",
    "You gain 1 life."
  ]

private def convVanillaBear : CardDef :=
  fromOracle [
    "Grizzly Bear Conv Test",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ]

private def convClone : CardDef :=
  fromOracle [
    "Clone Conv Test",
    "{3}{U}",
    "Creature — Shapeshifter",
    "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def convCopySpellInstant : CardDef :=
  fromOracle [
    "Forked Signal",
    "{U}{U}",
    "Instant",
    "Copy target creature spell you control."
  ]

private def convMurder : CardDef :=
  fromOracle [
    "Destroy Bot",
    "{1}{B}",
    "Instant",
    "Destroy target creature."
  ]

private def convPump : CardDef :=
  fromOracle [
    "Power Surge",
    "{G}",
    "Instant",
    "Target creature gets +2/+2 until end of turn."
  ]

private def convPlusAura : CardDef :=
  fromOracle [
    "Armor Plating",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def convMorphDfc : CardDef :=
  fromOracle [
    "Hidden Bot",
    "{2}{U}",
    "Creature — Robot",
    "2/2",
    "Morph {1}{U}",
    "//",
    "Revealed Jet",
    "Artifact — Vehicle",
    "4/4"
  ]

private def convPing : CardDef :=
  fromOracle [
    "Ping Bot",
    "{R}",
    "Instant",
    "This spell deals 1 damage to target creature."
  ]

private def convWolfTrigger : CardDef :=
  fromOracle [
    "Wolf Shift Watcher",
    "{1}{G}",
    "Enchantment",
    "Whenever a permanent you control converts into a Wolf, draw a card."
  ]

/-! ### 1. Parser, AST, `HasTextChange`, & Canonical `ToOracle` Round-Trips -/

#guard
  -- All Convert fixtures parse with zero modellingError and round-trip canonically
  convRoundtripOk convOptimusPrime &&
  convRoundtripOk convSlicerVehicle &&
  convRoundtripOk convAutobotScout &&
  convRoundtripOk convConvertBolt &&
  convRoundtripOk convReanimateConverted &&
  convRoundtripOk convReanimateTappedConverted &&
  convRoundtripOk convFlickerConverted &&
  convRoundtripOk convDelayedFlickerConverted &&
  convRoundtripOk convCreatureSorceryDfc &&
  convRoundtripOk convEntersConvertedInstantBack &&
  convRoundtripOk convPermanentBackDfc &&
  convRoundtripOk convCreaturesEnterConverted &&
  convRoundtripOk convWatchTransform &&
  convRoundtripOk convWatchConvert &&
  convRoundtripOk convWatchIntoVehicle &&
  convRoundtripOk convWatchIntoName &&
  convRoundtripOk convWatchTurnFaceUp &&
  convRoundtripOk convAsConvertsDfc &&
  convRoundtripOk convCantTransformAura &&
  convRoundtripOk convCantConvertAura &&
  convRoundtripOk convCantEitherAura &&
  convRoundtripOk convSelfTriggerDfc &&
  convRoundtripOk convWolfTrigger

#guard
  -- Exact AST verification for newly supported Convert phrasings
  let optDiesOk :=
    convOptimusPrime.triggeredAbilities.any fun tr =>
      match tr.effect.body with
      | .moveZone _ (.battlefield .owner) _ mods => mods.enterTransformed
      | _ => false
  let slicerDelOk :=
    convSlicerVehicle.triggeredAbilities.any fun tr =>
      match tr.effect.body with
      | .installEffect (.createDelayedTrigger dt) =>
        dt.pattern == .stepBegins .endOfCombat (.player .any) &&
          dt.effect.body == .permanent (.transform .this)
      | _ => false
  let selfEntersConvOk :=
    convEntersConvertedInstantBack.staticAbilities.contains StaticAbility.entersBackFaceUp
  let globalEntersConvOk :=
    convCreaturesEnterConverted.staticAbilities.any fun ab =>
      match ab with
      | .replacement none (.entersBackFaceUp (.matching f)) =>
        f.pred == .hasType .creature
      | _ => false
  let vehicleIntoPredOk :=
    convWatchIntoVehicle.triggeredAbilities.any fun tr =>
      match tr.pattern with
      | .transformsInto _ none (some (.hasSubtype (.literal s))) => s == .vehicle
      | _ => false
  let nameIntoOk :=
    convWatchIntoName.triggeredAbilities.any fun tr =>
      match tr.pattern with
      | .transformsInto _ (some "Autobot Cruiser") none => true
      | _ => false
  let cantConvOk :=
    convCantConvertAura.staticAbilities == convCantTransformAura.staticAbilities &&
    convCantEitherAura.staticAbilities == convCantTransformAura.staticAbilities
  let asConvOk :=
    convAsConvertsDfc.otherFace.any fun bf =>
      bf.staticAbilities.contains (.replacement none (.asTransformsChoose .opponent))
  -- CR 612.2: Layer-3 TextChange propagates into `transformsInto`'s `intoPred?`
  let textChangeOk :=
    match convWolfTrigger.triggeredAbilities[0]? with
    | some tr =>
      let tr' := HasTextChange.applyTextChanges #[.replaceCreatureType .wolf .elf] tr
      match tr'.pattern with
      | .transformsInto _ none (some (.hasSubtype (.literal s))) => s == .elf
      | _ => false
    | none => false
  optDiesOk && slicerDelOk && selfEntersConvOk && globalEntersConvOk &&
    vehicleIntoPredOk && nameIntoOk && cantConvOk && asConvOk && textChangeOk

/-! ### 2. CR 701.28a / 701.28c / 712.15 — Core Conversion, Persistence, & Triggers -/

#guard
  -- Bidirectional conversion preserves ObjectId, counters, damage, tapped, Aura, pump, and suspected
  let g0 := convEveryColor convMain ⟨0⟩ 6
  let g0 := addPermanent g0 convAutobotScout ⟨0⟩ ⟨0⟩
  let botId := (namedPermanent g0 "Autobot Scout").id
  -- Put +1/+1 counter, 1 damage, tapped, suspected, Aura (+1/+1), and +2/+2 pump on Autobot Scout
  let g1 := g0.record (GameEvent.counters g0.turnNumber (some ⟨0⟩) (g0.snapshot (g0.object! botId)) .plusOnePlusOne 1 false
    (cause := .gameRule .spellCast))
  let g1 := g1.record (GameEvent.tapped g1.turnNumber (g1.snapshot (g1.object! botId))
    (cause := .gameRule .spellCast))
  let g1 := g1.record (GameEvent.designation g1.turnNumber (g1.snapshot (g1.object! botId)) .suspected true
    (cause := .gameRule .spellCast))
  let g1 := addAttachedAura g1 convPlusAura (g1.object! botId) ⟨0⟩ ⟨0⟩
  let g1 := addToHand g1 convPing ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Ping Bot").id)
  let g1 := mustApply g1 ⟨0⟩ (.target (.permanent botId))
  let g1 := convPassAll (mustApply g1 ⟨0⟩ .pay)
  let g1 := addToHand g1 convPump ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Power Surge").id)
  let g1 := mustApply g1 ⟨0⟩ (.target (.permanent botId))
  let g1 := convPassAll (mustApply g1 ⟨0⟩ .pay)
  -- Convert via Spark Conversion instant (front -> back)
  let g2 := addToHand g1 convConvertBolt ⟨0⟩
  let g2 := mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Spark Conversion").id)
  let g2 := mustApply g2 ⟨0⟩ (.target (.permanent botId))
  let g2 := convPassAll (mustApply g2 ⟨0⟩ .pay)
  let backObj := g2.object! botId
  let backOk :=
    backObj.id == botId &&
    backObj.isOnBattlefield &&
    backObj.status.transformed &&
    backObj.transformCount == 1 &&
    g2.name backObj == "Autobot Cruiser" &&
    backObj.status.plusOnePlusOne == 1 &&
    backObj.status.damage == 1 &&
    backObj.status.tapped &&
    backObj.status.suspected &&
    -- 4/4 Vehicle (Living metal makes it a creature on P0's turn) +1/+1 counter +1/+1 Aura +2/+2 pump = 8/8
    g2.power backObj == 8 && g2.toughness backObj == 8
  -- Convert back to front face (back -> front)
  let g3 := addToHand g2 convConvertBolt ⟨0⟩
  let g3 := mustApply g3 ⟨0⟩ (.cast (handCardNamed g3 ⟨0⟩ "Spark Conversion").id)
  let g3 := mustApply g3 ⟨0⟩ (.target (.permanent botId))
  let g3 := convPassAll (mustApply g3 ⟨0⟩ .pay)
  let frontObj := g3.object! botId
  let frontOk :=
    frontObj.id == botId &&
    !frontObj.status.transformed &&
    frontObj.transformCount == 2 &&
    g3.name frontObj == "Autobot Scout" &&
    frontObj.status.plusOnePlusOne == 1 &&
    frontObj.status.damage == 1 &&
    frontObj.status.tapped &&
    frontObj.status.suspected &&
    -- 2/2 Robot +1/+1 counter +1/+1 Aura +2/+2 pump = 6/6
    g3.power frontObj == 6 && g3.toughness frontObj == 6
  backOk && frontOk

#guard
  -- CR 701.27f / 701.28a: transform, convert, name-filtered, and characteristic-filtered triggers
  let g0 := convEveryColor convMain ⟨0⟩ 6
  let g0 := addPermanent g0 convAutobotScout ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 convWatchTransform ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 convWatchConvert ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 convWatchIntoVehicle ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 convWatchIntoName ⟨0⟩ ⟨0⟩
  let botId := (namedPermanent g0 "Autobot Scout").id
  let handBefore := (g0.player ⟨0⟩).hand.size
  -- Front (Robot) -> Back (Autobot Cruiser, Vehicle): all 4 watchers fire (+4 cards)
  let g1 := addToHand g0 convConvertBolt ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Spark Conversion").id)
  let g1 := mustApply g1 ⟨0⟩ (.target (.permanent botId))
  let g1 := convPassAll (mustApply g1 ⟨0⟩ .pay)
  let draw1 := (g1.player ⟨0⟩).hand.size - handBefore
  -- Back (Autobot Cruiser, Vehicle) -> Front (Autobot Scout, Robot): only the 2 unfiltered watchers fire (+2 cards)
  let handBefore2 := (g1.player ⟨0⟩).hand.size
  let g2 := addToHand g1 convConvertBolt ⟨0⟩
  let g2 := mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Spark Conversion").id)
  let g2 := mustApply g2 ⟨0⟩ (.target (.permanent botId))
  let g2 := convPassAll (mustApply g2 ⟨0⟩ .pay)
  let draw2 := (g2.player ⟨0⟩).hand.size - handBefore2
  draw1 == 4 && draw2 == 2

#guard
  -- CR 701.27i / 701.28a: `"As this creature converts into Dread Champion, choose an opponent."`
  let g0 := convEveryColor convMain ⟨0⟩ 4
  let g0 := addPermanent g0 convAsConvertsDfc ⟨0⟩ ⟨0⟩
  let recId := (namedPermanent g0 "Dread Recruit").id
  let g1 := addToHand g0 convConvertBolt ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Spark Conversion").id)
  let g1 := mustApply g1 ⟨0⟩ (.target (.permanent recId))
  let g1 := convPassAll (mustApply g1 ⟨0⟩ .pay)
  (g1.findObject? recId).any fun o =>
    g1.name o == "Dread Champion" && o.status.chosenPlayer == some ⟨1⟩

#guard
  -- *Optimus Prime, Hero* dies (even while stolen by opponent) -> returns converted under owner's control
  let g0 := convEveryColor convMain ⟨0⟩ 6
  let g0 := addPermanent g0 convOptimusPrime ⟨0⟩ ⟨1⟩ -- owned by P0, controlled by P1
  let optId := (namedPermanent g0 "Optimus Prime, Hero").id
  let g1 := addToHand g0 convMurder ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Destroy Bot").id)
  let g1 := mustApply g1 ⟨0⟩ (.target (.permanent optId))
  let g1 := convPassAll (mustApply g1 ⟨0⟩ .pay)
  g1.battlefield.any fun o =>
    g1.name o == "Optimus Prime, Autobot Leader" &&
    o.status.transformed &&
    o.owner == ⟨0⟩ &&
    g1.controllerOf o == some ⟨0⟩

/-! ### 3. CR 701.28b Face-Up / Face-Down Separation & CR 712.12a -/

#guard
  -- (a) Converting a DFC never triggers `"turned face up"` watcher
  let g0 := convEveryColor convMain ⟨0⟩ 6
  let g0 := addPermanent g0 convAutobotScout ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 convWatchTurnFaceUp ⟨0⟩ ⟨0⟩
  let botId := (namedPermanent g0 "Autobot Scout").id
  let hand0 := (g0.player ⟨0⟩).hand.size
  let g1 := addToHand g0 convConvertBolt ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Spark Conversion").id)
  let g1 := mustApply g1 ⟨0⟩ (.target (.permanent botId))
  let g1 := convPassAll (mustApply g1 ⟨0⟩ .pay)
  let convNoFaceUpTrig :=
    (g1.object! botId).status.transformed && (g1.player ⟨0⟩).hand.size == hand0
  -- (b) Turning a face-down DFC face up never triggers `"converts"` or `"transforms"` watchers
  let gF0 := convEveryColor convMain ⟨0⟩ 6
  let gF0 := addPermanent gF0 convWatchConvert ⟨0⟩ ⟨0⟩
  let gF0 := addPermanent gF0 convWatchTransform ⟨0⟩ ⟨0⟩
  let gF0 := insertObject gF0 convMorphDfc ⟨0⟩ .battlefield (controller := some ⟨0⟩)
    (status := { faceDown := true })
  let fdId := (lastPermanent gF0).id
  let handF0 := (gF0.player ⟨0⟩).hand.size
  -- CR 712.12a: face-down DFC cannot convert
  let gFBlocked := gF0.transformPermanent ⟨0⟩ (some fdId)
  let fdCantConv :=
    (gFBlocked.object! fdId).status.faceDown && !(gFBlocked.object! fdId).status.transformed
  -- Now turn it face up via Morph special action -> watchers must NOT draw cards
  let morphTurnUpIdx :=
    ((gF0.activatedAbilitiesOf (gF0.object! fdId)).findIdx?
      (fun ab => ab.effect.body == .permanent (.turnFaceUp .this))).getD 0
  let gFUp := convPassAll (mustApply (mustApply gF0 ⟨0⟩ (.activate fdId morphTurnUpIdx)) ⟨0⟩ .pay)
  let faceUpNoConvTrig :=
    !(gFUp.object! fdId).status.faceDown &&
    gFUp.name (gFUp.object! fdId) == "Hidden Bot" &&
    (gFUp.player ⟨0⟩).hand.size == handF0
  convNoFaceUpTrig && fdCantConv && faceUpNoConvTrig

/-! ### 4. CR 701.28d / 712.7 / 707.8 / 713.1c — Non-DFC, Token, Clone, DFT Copy, & Meld -/

#guard
  -- (a) Single-faced creature cannot convert
  let g0 := convEveryColor convMain ⟨0⟩ 6
  let g0 := addPermanent g0 convVanillaBear ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Grizzly Bear Conv Test").id
  let ev0 := g0.events.size
  let g1 := g0.transformPermanent ⟨0⟩ (some bearId)
  let bearNoop :=
    !(g1.object! bearId).status.transformed &&
    !(g1.events.extract ev0 g1.events.size).any (fun | .rules _ (.permanent (.transformed ..)) .. => true | _ => false)
  -- (b) Single-faced token cannot convert
  let tokCard : CardDef := { convVanillaBear with name := "Bear Token", isToken := true }
  let gT0 := addPermanent convMain tokCard ⟨0⟩ ⟨0⟩
  let tokId := (namedPermanent gT0 "Bear Token").id
  let gT1 := gT0.transformPermanent ⟨0⟩ (some tokId)
  let tokNoop := !(gT1.object! tokId).status.transformed
  -- (c) Clone entering as a copy of a DFC cannot convert (CR 707.8 / 712.7 / 701.28d)
  let gC0 := convEveryColor convMain ⟨0⟩ 8
  let gC0 := addPermanent gC0 convAutobotScout ⟨0⟩ ⟨0⟩
  let scoutId := (namedPermanent gC0 "Autobot Scout").id
  let gC0 := addToHand gC0 convClone ⟨0⟩
  let gC1 := mustApply gC0 ⟨0⟩ (.cast (handCardNamed gC0 ⟨0⟩ "Clone Conv Test").id)
  let gC1 := convPassAll (mustApply gC1 ⟨0⟩ .pay)
  -- Pick the `entersAsCopy` replacement for Autobot Scout
  let gC2 :=
    match gC1.pending with
    | .chooseReplacement p opts =>
      match opts.find? (fun (r : ReplacementId) => r.kind == ReplacementEffectKind.entersAsCopy && r.grantor == some scoutId) with
      | some rid => convPassAll (mustApply gC1 p (.chooseReplacement rid))
      | none => gC1
    | _ => gC1
  let cloneId? :=
    (gC2.battlefield.find? fun (o : GameObject) => o.id != scoutId && gC2.name o == "Autobot Scout").map GameObject.id
  let cloneNoop :=
    match cloneId? with
    | some cid =>
      let gC3 := gC2.transformPermanent ⟨0⟩ (some cid)
      (gC3.findObject? cid).any fun (o : GameObject) =>
        !o.status.transformed && gC3.name o == "Autobot Scout" && o.printed.otherFace.isNone
    | none => false
  -- (d) Double-faced token copy DOES convert while staying a token (CR 701.28d / 707.8a / 712.7)
  let dftCard : CardDef :=
    { convAutobotScout with
      isToken := true
      otherFace := convAutobotScout.otherFace.map (fun f => { f with isToken := true }) }
  let gD0 := addPermanent convMain dftCard ⟨0⟩ ⟨0⟩
  let dftId := (namedPermanent gD0 "Autobot Scout").id
  let gD1 := gD0.transformPermanent ⟨0⟩ (some dftId)
  let dftOk :=
    (gD1.object! dftId).status.transformed &&
    (gD1.object! dftId).printed.isToken &&
    gD1.name (gD1.object! dftId) == "Autobot Cruiser"
  -- (e) Melded permanent cannot convert (CR 713.1c)
  let gMUp := emptyHand (emptyHand (skipTo started .upkeep 40) ⟨0⟩) ⟨1⟩
  let gM0 := addPermanent (addPermanent gMUp vanilleCheerfulLCie ⟨0⟩ ⟨0⟩) fangFearlessLCie ⟨0⟩ ⟨0⟩
  let gM1 := convEveryColor (convPassAll (skipTo gM0 .precombatMain 40)) ⟨0⟩ 12
  let gM1 :=
    match gM1.pending with
    | .resolutionChoice p _ => Idle.settle (mustApply gM1 p .accept) 40
    | _ => gM1
  let ragId? := (gM1.battlefield.find? fun (o : GameObject) => gM1.name o == "Ragnarok, Divine Deliverance").map (·.id)
  let meldNoop :=
    match ragId? with
    | some rid =>
      let evM := gM1.events.size
      let gM2 := gM1.transformPermanent ⟨0⟩ (some rid)
      (gM2.findObject? rid).any (fun (o : GameObject) => gM2.name o == "Ragnarok, Divine Deliverance") &&
      !(gM2.events.extract evM gM2.events.size).any (fun | .rules _ (.permanent (.transformed ..)) .. => true | _ => false)
    | none => false
  bearNoop && tokNoop && cloneNoop && dftOk && meldNoop

/-! ### 5. CR 701.28e — Instant or Sorcery Back Face Cannot Be Converted Into -/

#guard
  let g0 := convEveryColor convMain ⟨0⟩ 4
  let g0 := addPermanent g0 convCreatureSorceryDfc ⟨0⟩ ⟨0⟩
  let cid := (namedPermanent g0 "Cybertron Scholar").id
  let ev0 := g0.events.size
  let g1 := addToHand g0 convConvertBolt ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Spark Conversion").id)
  let g1 := mustApply g1 ⟨0⟩ (.target (.permanent cid))
  let g1 := convPassAll (mustApply g1 ⟨0⟩ .pay)
  (g1.findObject? cid).any (fun o => g1.name o == "Cybertron Scholar" && !o.status.transformed && o.transformCount == 0) &&
  !(g1.events.extract ev0 g1.events.size).any (fun | .rules _ (.permanent (.transformed ..)) .. => true | _ => false)

/-! ### 6. CR 701.28f — Already Converted / Transformed Lock -/

#guard
  -- (a) Two stacked activated convert abilities on the same permanent: first converts, second is ignored
  -- + (b) Cross transform + convert abilities on stack share the CR 701.28f / 701.27g lock
  -- + (e) Contrast: an independent spell CAN still convert a permanent that already converted
  let g0 := convEveryColor convMain ⟨0⟩ 4
  let g0 := addPermanent g0 convAutobotScout ⟨0⟩ ⟨0⟩
  let botId := (namedPermanent g0 "Autobot Scout").id
  let g1 := mustApply g0 ⟨0⟩ (.activate botId 0)
  let g2 := mustApply g1 ⟨0⟩ (.activate botId 0)
  let g3 := convPassAll g2
  let activatedLockOk :=
    (g3.object! botId).status.transformed &&
    (g3.object! botId).transformCount == 1 &&
    g3.name (g3.object! botId) == "Autobot Cruiser"
  let gX1 := mustApply g0 ⟨0⟩ (.activate botId 1) -- Transform
  let gX2 := mustApply gX1 ⟨0⟩ (.activate botId 0) -- Convert
  let gX3 := convPassAll gX2
  let crossLockOk :=
    (gX3.object! botId).status.transformed &&
    (gX3.object! botId).transformCount == 1 &&
    gX3.name (gX3.object! botId) == "Autobot Cruiser"
  let gInd := addToHand g3 convConvertBolt ⟨0⟩
  let gInd := mustApply gInd ⟨0⟩ (.cast (handCardNamed gInd ⟨0⟩ "Spark Conversion").id)
  let gInd := mustApply gInd ⟨0⟩ (.target (.permanent botId))
  let gInd := convPassAll (mustApply gInd ⟨0⟩ .pay)
  let independentOk :=
    !(gInd.object! botId).status.transformed &&
    (gInd.object! botId).transformCount == 2 &&
    gInd.name (gInd.object! botId) == "Autobot Scout"
  activatedLockOk && crossLockOk && independentOk

#guard
  -- (c) Non-delayed triggered ability of the permanent ignored if converted before it resolves
  let gT0 := convEveryColor convMain ⟨0⟩ 6
  let gT0 := addPermanent gT0 convSelfTriggerDfc ⟨0⟩ ⟨0⟩
  let rId := (namedPermanent gT0 "Reactive Bot").id
  let gT1 := addToHand (addToHand gT0 convGainLifeInstant ⟨0⟩) convConvertBolt ⟨0⟩
  let gT1 := mustApply gT1 ⟨0⟩ (.cast (handCardNamed gT1 ⟨0⟩ "Quick Mend").id)
  let gT1 := mustApply gT1 ⟨0⟩ .pay
  -- Let Quick Mend resolve so Reactive Bot's triggered ability is on the stack
  let gT2 := mustApply (mustApply gT1 ⟨0⟩ .pass) ⟨1⟩ .pass
  -- In response to Reactive Bot's trigger, convert Reactive Bot with Spark Conversion!
  let gT3 := mustApply gT2 ⟨0⟩ (.cast (handCardNamed gT2 ⟨0⟩ "Spark Conversion").id)
  let gT3 := mustApply gT3 ⟨0⟩ (.target (.permanent rId))
  let gT3 := convPassAll (mustApply gT3 ⟨0⟩ .pay)
  (gT3.object! rId).status.transformed &&
  (gT3.object! rId).transformCount == 1 &&
  gT3.name (gT3.object! rId) == "Reactive Jet"

#guard
  -- (d) Delayed triggered ability of the permanent (*Slicer* "convert it at end of combat")
  -- ignored if Slicer already converted after the delayed trigger was created!
  let gD0 := convEveryColor convMain ⟨0⟩ 6
  let gD0 := addPermanent gD0 convSlicerVehicle ⟨0⟩ ⟨0⟩
  let slId := (namedPermanent gD0 "Slicer, High-Speed Antagonist").id
  let gDAtk := skipToPending gD0 .declareAttackers 40
  let gDBlk := skipToPending (mustApply gDAtk ⟨0⟩ (.declareAttackers #[slId])) .declareBlockers 40
  let gDNoBlk := mustApply gDBlk ⟨1⟩ (.declareBlockers #[])
  -- Pass through declare blockers -> first strike combat damage deals 3 -> Slicer trigger resolves & creates delayed trigger!
  let gDCreated := mustApply (mustApply gDNoBlk ⟨0⟩ .pass) ⟨1⟩ .pass
  let gDCreated := convPassAll gDCreated
  let hasDelayed := !gDCreated.delayedTriggers.isEmpty
  -- Without early conversion, Slicer's delayed end-of-combat trigger converts it at end of combat
  let gDNormal := skipTo gDCreated .postcombatMain 60
  let normalDelayedOk :=
    (gDNormal.object! slId).status.transformed &&
    (gDNormal.object! slId).transformCount == 1 &&
    gDNormal.name (gDNormal.object! slId) == "Slicer, Hired Muscle"
  -- Convert Slicer manually with Spark Conversion BEFORE end of combat (refill mana after step change, CR 500.4)!
  let gDConv := addToHand (convEveryColor gDCreated ⟨0⟩ 4) convConvertBolt ⟨0⟩
  let gDConv := mustApply gDConv ⟨0⟩ (.cast (handCardNamed gDConv ⟨0⟩ "Spark Conversion").id)
  let gDConv := mustApply gDConv ⟨0⟩ (.target (.permanent slId))
  let gDConv := convPassAll (mustApply gDConv ⟨0⟩ .pay)
  let preEocTransformed := (gDConv.object! slId).status.transformed
  -- Advance to postcombatMain: the end-of-combat delayed trigger fires and MUST be ignored (CR 701.28f)!
  let gDPost := skipTo gDConv .postcombatMain 60
  hasDelayed && normalDelayedOk && preEocTransformed &&
  (gDPost.object! slId).status.transformed &&
  (gDPost.object! slId).transformCount == 1 &&
  gDPost.name (gDPost.object! slId) == "Slicer, Hired Muscle"

/-! ### 7. CR 701.28g — Can't Transform Blocks Convert (and Can't Convert Blocks Both) -/

#guard
  let g0 := convEveryColor convMain ⟨0⟩ 6
  let g0 := addPermanent g0 convAutobotScout ⟨0⟩ ⟨0⟩
  let botId := (namedPermanent g0 "Autobot Scout").id
  -- (a) "Enchanted creature can't transform." blocks Convert
  let gA := addAttachedAura g0 convCantTransformAura (g0.object! botId) ⟨1⟩ ⟨1⟩
  let gA := addToHand gA convConvertBolt ⟨0⟩
  let gA := mustApply gA ⟨0⟩ (.cast (handCardNamed gA ⟨0⟩ "Spark Conversion").id)
  let gA := mustApply gA ⟨0⟩ (.target (.permanent botId))
  let gA := convPassAll (mustApply gA ⟨0⟩ .pay)
  let blockedByCantTransform :=
    !(gA.object! botId).status.transformed && (gA.object! botId).transformCount == 0
  -- (b) "Enchanted creature can't convert." blocks both Convert and Transform
  let gB := addAttachedAura g0 convCantConvertAura (g0.object! botId) ⟨1⟩ ⟨1⟩
  let gB1 := convPassAll (mustApply gB ⟨0⟩ (.activate botId 0)) -- Convert
  let gB2 := convPassAll (mustApply gB1 ⟨0⟩ (.activate botId 1)) -- Transform
  let blockedByCantConvert :=
    !(gB2.object! botId).status.transformed && (gB2.object! botId).transformCount == 0
  blockedByCantTransform && blockedByCantConvert

/-! ### 8. CR 701.28h & CR 712.11a–b — Entering the Battlefield Converted & Replay Determinism -/

#guard
  -- (a) CR 701.28h: Front-face-up DFC creature spell with self `"This creature enters converted."`
  -- and an instant back face goes to its owner's graveyard instead of entering the battlefield
  let g0 := convEveryColor convMain ⟨0⟩ 6
  let g0 := addToHand g0 convEntersConvertedInstantBack ⟨0⟩
  let g1 := mustApply g0 ⟨0⟩ (.cast (handCardNamed g0 ⟨0⟩ "Glitched Seeker").id)
  let g1 := convPassAll (mustApply g1 ⟨0⟩ .pay)
  let selfEntersGyOk :=
    !g1.battlefield.any (fun o => g1.name o == "Glitched Seeker" || g1.name o == "Glitched Spark") &&
    (g1.player ⟨0⟩).graveyard.any (fun id => (g1.findObject? id).any (fun o => o.printed.name == "Glitched Seeker"))
  -- (b) CR 701.28h: External `"Creatures enter converted."` sends a front-face-up DFC creature spell
  -- with sorcery back face to its owner's graveyard, while a DFC with permanent back face enters converted!
  let gE0 := convEveryColor convMain ⟨0⟩ 8
  let gE0 := addPermanent gE0 convCreaturesEnterConverted ⟨0⟩ ⟨0⟩
  let gE1 := addToHand gE0 convCreatureSorceryDfc ⟨0⟩
  let gE1 := mustApply gE1 ⟨0⟩ (.cast (handCardNamed gE1 ⟨0⟩ "Cybertron Scholar").id)
  let gE1 := convPassAll (mustApply gE1 ⟨0⟩ .pay)
  let extSorceryGyOk :=
    !gE1.battlefield.any (fun o => gE1.name o == "Cybertron Scholar" || gE1.name o == "Cybertron Lore") &&
    (gE1.player ⟨0⟩).graveyard.any (fun id => (gE1.findObject? id).any (fun o => o.printed.name == "Cybertron Scholar"))
  let gE2 := addToHand gE0 convPermanentBackDfc ⟨0⟩
  let gE2 := mustApply gE2 ⟨0⟩ (.cast (handCardNamed gE2 ⟨0⟩ "Bumblebee, Scout").id)
  let gE2 := convPassAll (mustApply gE2 ⟨0⟩ .pay)
  let extPermBackOk :=
    gE2.battlefield.any (fun o => gE2.name o == "Bumblebee, Coupe" && o.status.transformed)
  -- Single-faced creature spell resolving while "Creatures enter converted." is on the battlefield
  -- still enters normally (CR 701.28d/h only applies to double-faced cards)
  let gE3 := addToHand gE0 convVanillaBear ⟨0⟩
  let gE3 := mustApply gE3 ⟨0⟩ (.cast (handCardNamed gE3 ⟨0⟩ "Grizzly Bear Conv Test").id)
  let gE3 := convPassAll (mustApply gE3 ⟨0⟩ .pay)
  let extSingleFacedOk :=
    gE3.battlefield.any (fun o => gE3.name o == "Grizzly Bear Conv Test" && !o.status.transformed)
  -- Two overlapping `"Creatures enter converted."` replacements commute and do NOT double-flip
  let gE4 := addPermanent gE0 convCreaturesEnterConverted ⟨0⟩ ⟨0⟩
  let gE4 := addToHand gE4 convPermanentBackDfc ⟨0⟩
  let gE4 := mustApply gE4 ⟨0⟩ (.cast (handCardNamed gE4 ⟨0⟩ "Bumblebee, Scout").id)
  let gE4 := convPassAll (mustApply gE4 ⟨0⟩ .pay)
  let doubleEntersConvOk :=
    gE4.battlefield.any (fun o => gE4.name o == "Bumblebee, Coupe" && o.status.transformed)
  -- (c) CR 701.28h + CR 704.5e: Copy of a front-face-up DFC spell with sorcery back face
  -- entering converted moves to owner's graveyard first and then ceases to exist via SBA!
  let gC0 := addToHand (addToHand gE0 convCreatureSorceryDfc ⟨0⟩) convCopySpellInstant ⟨0⟩
  let gC1 := mustApply gC0 ⟨0⟩ (.cast (handCardNamed gC0 ⟨0⟩ "Cybertron Scholar").id)
  let gC1 := mustApply gC1 ⟨0⟩ .pay
  let origSpellId := (gC1.stack.back!).objectId
  let gC2 := mustApply gC1 ⟨0⟩ (.cast (handCardNamed gC1 ⟨0⟩ "Forked Signal").id)
  let gC2 := mustApply gC2 ⟨0⟩ (.target (.card origSpellId))
  let gC2 := mustApply gC2 ⟨0⟩ .pay
  let evPreCopy := gC2.events.size
  let gC3 := convPassAll gC2
  let copyMovedToGy :=
    (gC3.events.extract evPreCopy gC3.events.size).any fun e =>
      match e with
      | .rules _ (.zone (.moved before _ .stack (.graveyard owner) ..)) _ _ =>
        before.isCopy && owner == ⟨0⟩
      | _ => false
  let copyCeasedSba :=
    (gC3.events.extract evPreCopy gC3.events.size).any fun e =>
      match e with
      | .rules _ (.zone (.ceasedToExist eo)) (.stateBased .copyOutsideStackOrBf) _ =>
        eo.isCopy
      | _ => false
  let copySpellOk :=
    copyMovedToGy && copyCeasedSba &&
    !gC3.battlefield.any (fun o => gC3.name o == "Cybertron Scholar" || gC3.name o == "Cybertron Lore") &&
    !gC3.objects.any (fun o => o.isCopy && o.zone == .graveyard ⟨0⟩)
  -- (d) CR 712.11b: Non-stack DFC with sorcery back face put onto battlefield converted stays in graveyard
  let gG0 := convEveryColor convMain ⟨0⟩ 6
  let gG0 := insertObject gG0 convCreatureSorceryDfc ⟨0⟩ (.graveyard ⟨0⟩)
  let gyDfcId := (gG0.player ⟨0⟩).graveyard.back!
  let gG1 := addToHand gG0 convReanimateConverted ⟨0⟩
  let gG1 := mustApply gG1 ⟨0⟩ (.cast (handCardNamed gG1 ⟨0⟩ "Matrix Reassembly").id)
  let gG1 := mustApply gG1 ⟨0⟩ (.target (.card gyDfcId))
  let gG1 := convPassAll (mustApply gG1 ⟨0⟩ .pay)
  let gySorceryStaysOk :=
    (gG1.findObject? gyDfcId).any (·.zone == .graveyard ⟨0⟩) &&
    !gG1.battlefield.any (fun o => gG1.name o == "Cybertron Scholar" || gG1.name o == "Cybertron Lore")
  -- (e) CR 712.11a: Non-DFC card put onto battlefield converted stays in its current zone
  let gN0 := convEveryColor convMain ⟨0⟩ 6
  let gN0 := insertObject gN0 convVanillaBear ⟨0⟩ (.graveyard ⟨0⟩)
  let gyBearId := (gN0.player ⟨0⟩).graveyard.back!
  let gN1 := addToHand gN0 convReanimateConverted ⟨0⟩
  let gN1 := mustApply gN1 ⟨0⟩ (.cast (handCardNamed gN1 ⟨0⟩ "Matrix Reassembly").id)
  let gN1 := mustApply gN1 ⟨0⟩ (.target (.card gyBearId))
  let gN1 := convPassAll (mustApply gN1 ⟨0⟩ .pay)
  let nonDfcStaysOk :=
    (gN1.findObject? gyBearId).any (·.zone == .graveyard ⟨0⟩) &&
    !gN1.battlefield.any (fun o => gN1.name o == "Grizzly Bear Conv Test")
  -- (f) Reanimate tapped and converted puts DFC onto battlefield tapped and back face up
  let gTap0 := convEveryColor convMain ⟨0⟩ 6
  let gTap0 := insertObject gTap0 convPermanentBackDfc ⟨0⟩ (.graveyard ⟨0⟩)
  let gyBeeId := (gTap0.player ⟨0⟩).graveyard.back!
  let gTap1 := addToHand gTap0 convReanimateTappedConverted ⟨0⟩
  let gTap1 := mustApply gTap1 ⟨0⟩ (.cast (handCardNamed gTap1 ⟨0⟩ "Tapped Matrix Reassembly").id)
  let gTap1 := mustApply gTap1 ⟨0⟩ (.target (.card gyBeeId))
  let gTap1 := convPassAll (mustApply gTap1 ⟨0⟩ .pay)
  let tapConvOk :=
    gTap1.battlefield.any (fun o => gTap1.name o == "Bumblebee, Coupe" && o.status.transformed && o.status.tapped)
  -- (g) Immediate & delayed end-step exile-and-return converted + replayEvents determinism
  let gF0 := convEveryColor convMain ⟨0⟩ 8
  let gF0 := addPermanent gF0 convPermanentBackDfc ⟨0⟩ ⟨0⟩
  let beeId := (namedPermanent gF0 "Bumblebee, Scout").id
  let gF1 := addToHand gF0 convFlickerConverted ⟨0⟩
  let gF1 := mustApply gF1 ⟨0⟩ (.cast (handCardNamed gF1 ⟨0⟩ "Energon Blink").id)
  let gF1 := mustApply gF1 ⟨0⟩ (.target (.permanent beeId))
  let gF1 := convPassAll (mustApply gF1 ⟨0⟩ .pay)
  let immFlickerOk :=
    gF1.battlefield.any (fun o => gF1.name o == "Bumblebee, Coupe" && o.status.transformed)
  let gDF0 := convEveryColor convMain ⟨0⟩ 8
  let gDF0 := addPermanent gDF0 convPermanentBackDfc ⟨0⟩ ⟨0⟩
  let dBeeId := (namedPermanent gDF0 "Bumblebee, Scout").id
  let gDF1 := addToHand gDF0 convDelayedFlickerConverted ⟨0⟩
  let gDF1 := mustApply gDF1 ⟨0⟩ (.cast (handCardNamed gDF1 ⟨0⟩ "Delayed Energon Blink").id)
  let gDF1 := mustApply gDF1 ⟨0⟩ (.target (.permanent dBeeId))
  let gDF1 := convPassAll (mustApply gDF1 ⟨0⟩ .pay)
  let gDF2 := convPassAll (skipTo gDF1 .end 60)
  let delayedFlickerOk :=
    gDF2.battlefield.any (fun o => gDF2.name o == "Bumblebee, Coupe" && o.status.transformed)
  let replayC := gC0.replayEvents (gC3.events.extract gC0.events.size gC3.events.size)
  let replayDF := gDF0.replayEvents (gDF2.events.extract gDF0.events.size gDF2.events.size)
  let replayOk :=
    replayC.battlefield.size == gC3.battlefield.size &&
    (replayC.player ⟨0⟩).graveyard.size == (gC3.player ⟨0⟩).graveyard.size &&
    replayDF.battlefield.any (fun o => replayDF.name o == "Bumblebee, Coupe" && o.status.transformed)
  selfEntersGyOk && extSorceryGyOk && extPermBackOk && extSingleFacedOk &&
    doubleEntersConvOk && copySpellOk &&
    gySorceryStaysOk && nonDfcStaysOk && tapConvOk &&
    immFlickerOk && delayedFlickerOk && replayOk

end Mtg.Engine.Tests.Convert
