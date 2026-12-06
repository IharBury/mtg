import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

section Phase22Regressions

-- Block 2 (Tests 6–10): Forsaken Monument reachability, `ProposalReversal` `linkedObjects` remapping,
-- Countersculpt interactive behold, non-indestructible `.loseKeywords`, and `orderObjects` `onTop` library owner.
namespace Part28dG6

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand (emptyHand miniAfterDraw p0) p1

-- 9. Non-indestructible `.loseKeywords` (`InstallEffect.lean` / `Layer56.lean`):
--    (a) Losing flying removes flying while preserving vigilance (does not fall back to `.all`).
--    (b) Losing keyword abilities with expanded triggers/activated abilities or specific ward costs
--        drops only the removed keywords' derived triggers, activated abilities, and matching ward costs
--        (preserving unrelated triggers, other ward costs like ward {1}, prowess, and cycling/equip).
private def angelDef : CardDef := {
  creature "P22 Angel" ManaCost.empty #[.angel] 3 3 with
  keywords := #[Keyword.flying, Keyword.vigilance]
}

private def gKw0 := addPermanent g0 angelDef p0 p0

private def angelId := (gKw0.permanentsOf p0).find? (·.name == "P22 Angel") |>.get!.id

-- (d) Shared-trigger distinct-parameter keywords (`suspend`, `impending`):
--     - Printed `suspend 3—{U}` + granted `suspend 3—{U}` + granted `suspend 5—{1}{U}` -> 2 keywords, 2 triggers;
--       losing `suspend 3—{U}` leaves `suspend 5—{1}{U}` and 1 trigger; losing `suspend 5—{1}{U}` leaves 0 triggers.
--     - Printed `impending 4—{2}` + granted `impending 2—{1}` -> 1 `impendingEndStep`;
--       losing `impending 2—{1}` keeps `impending 4—{2}` and 1 `impendingEndStep`;
--       losing `impending 4—{2}` leaves 0 `impendingEndStep`.
private def susp3 := KeywordAbility.suspend 3 (CostSpec.ofMana (ManaCost.ofColor .blue))

private def susp5 := KeywordAbility.suspend 5 (CostSpec.ofMana (ManaCost.ofGenericAndColor 1 .blue))

private def suspDef : CardDef := {
  creature "P22 Suspended" ManaCost.empty #[.illusion] 2 2 with
  keywords := #[susp3]
}

private def gSusp0 := insertObject g0 suspDef p0 .exile

private def suspId := (gSusp0.zoneObjects .exile).find? (·.name == "P22 Suspended") |>.get!.id

private def gSuspDup :=
  (gSusp0.createEffect
    (.layered (.objects #[suspId]) (.abilities { keywords := #[susp3] } .none) .untilEndOfTurn)
    (cause := some testCause)).createEffect
    (.layered (.objects #[suspId]) (.abilities { keywords := #[susp5] } .none) .untilEndOfTurn)
    (cause := some testCause)

private def gSuspLost3 :=
  gSuspDup.createEffect
    (.layered (.objects #[suspId]) (.abilities {} (.loseKeywords #[susp3])) .untilEndOfTurn)
    (cause := some testCause)

#guard
  -- 6. Live `Catalog.forsakenMonument` reachability (`hasUsableNonPlainManaAbility`):
  --    A non-plain `{T}, Pay 1 life: Add {G}` source does NOT falsely gain `{C}` from Forsaken Monument
  --    for a proposed `{C}` spell, whereas `{T}, Pay 1 life: Add {C}` does satisfy it.
  let painGreenArt : CardDef := {
    name := "P22 PainGreen"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := { items := #[.tapSelf, .payLife (.const 1)] }
      effect := { body := .player (.addMana .you { spec := .fixed #[.colored .green] }) }
    }]
  }
  let painColorlessArt : CardDef := {
    name := "P22 PainColorless"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := { items := #[.tapSelf, .payLife (.const 1)] }
      effect := { body := .player (.addMana .you { spec := .fixed #[.colorless] }) }
    }]
  }
  let colorlessSpell : CardDef := {
    name := "P22 ColorlessSpell"
    manaCost := { symbols := #[.colorless] }
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gFmGreen0 :=
    insertObject
      (addPermanent (addPermanent g0 Catalog.forsakenMonument p0 p0) painGreenArt p0 p0)
      colorlessSpell p0 (.hand p0)
  let gFmGreenProp := mustApply gFmGreen0 p0 (.cast (gFmGreen0.player p0).hand.back!)
  let gFmColorless0 :=
    insertObject
      (addPermanent (addPermanent g0 Catalog.forsakenMonument p0 p0) painColorlessArt p0 p0)
      colorlessSpell p0 (.hand p0)
  let gFmColorlessProp := mustApply gFmColorless0 p0 (.cast (gFmColorless0.player p0).hand.back!)
  let forsakenOk :=
    !gFmGreenProp.hasUsableNonPlainManaAbility p0 gFmGreenProp.proposedSpell &&
    gFmColorlessProp.hasUsableNonPlainManaAbility p0 gFmColorlessProp.proposedSpell
  mustHold "p22_forsaken" forsakenOk

#guard
  -- 7. `ProposalReversal` `GameObject.linkedObjects` & `ObjectChange.{linkedObjects, pushLinkedObject}` remapping:
  --    A reversible mana-ability sacrifice moves `sacBfId -> sacGyId` (`revMap` maps `sacGyId -> sacBfId`);
  --    an irreversible mana-ability action draws a card and records `sacGyId` on `GameObject.linkedObjects`,
  --    `.pushLinkedObject`, and `.linkedObjects`; reversing the proposal remaps all three back to `sacBfId`.
  let holderDef : CardDef := { name := "P22 Holder", types := #[.artifact] }
  let holderBDef : CardDef := { name := "P22 HolderB", types := #[.artifact] }
  let sacArtDef : CardDef := {
    name := "P22 SacArt"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := { items := #[.sacrifice (.exact 1) .self] }
      effect := { body := .player (.addMana .you { spec := .fixed #[.colored .blue] }) }
    }]
  }
  let dummySpell : CardDef := {
    name := "P22 DummySpell"
    manaCost := ManaCost.ofColors [.blue, .blue]
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gLk0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent g0 holderDef p0 p0) holderBDef p0 p0) sacArtDef p0 p0)
      dummySpell p0 (.hand p0)
  let h1Id := (gLk0.permanentsOf p0).find? (·.name == "P22 Holder") |>.get!.id
  let h2Id := (gLk0.permanentsOf p0).find? (·.name == "P22 HolderB") |>.get!.id
  let sacBfId := (gLk0.permanentsOf p0).find? (·.name == "P22 SacArt") |>.get!.id
  let gLkProp := mustApply gLk0 p0 (.cast (gLk0.player p0).hand.back!)
  let gLkSac := mustApply gLkProp p0 (.activate sacBfId 0)
  let sacGyId := (gLkSac.player p0).graveyard.back!
  let gLkWithKept :=
    gLkSac.withProposalAction (.manaAbility none) fun g =>
      let g := g.draw p0 1
      let keptMatId : ObjectId := ⟨g.nextObjectId⟩
      let keptMatObj : GameObject := {
        id := keptMatId, printed := mountain, owner := p0, controller := some p0, zone := .exile,
        linkedObjects := #[sacGyId]
      }
      g.changes #[
        .materializeObject keptMatObj (isInitial := false),
        .object h1Id (.pushLinkedObject sacGyId),
        .object h2Id (.linkedObjects #[sacGyId])
      ]
  let gLkRev := gLkWithKept.reverseProposedSpell (resumeContinuation := false)
  let remappedMat? := gLkRev.objects.find? (fun o => o.zone == .exile && o.name == mountain.name)
  let linkedRemapOk :=
    sacGyId != sacBfId &&
    (gLkRev.object! h1Id).linkedObjects == #[sacBfId] &&
    (gLkRev.object! h2Id).linkedObjects == #[sacBfId] &&
    remappedMat?.any (fun o => o.linkedObjects == #[sacBfId])
  mustHold "p22_linkedRemap" linkedRemapOk &&
  mustHold "p22.block2.replay" (replayOk #[gLkRev])

#guard
  -- 8. Live `Catalog.countersculpt` interactive behold (CR 701.4b):
  --    (a) 2 Jace candidates (1 on battlefield + 1 in hand): `.pay` opens `ProposalCostKind.beholdQuality .jace _`,
  --        rejects `.decline`; choosing hand Jace records `.revealed` + `.beheld` and casts Countersculpt;
  --        choosing battlefield Jace records `.beheld` WITHOUT `.revealed` and casts Countersculpt.
  --    (b) 1 Jace candidate: `.pay` auto-commits directly without prompting.
  let mkCountersculptReady (withHandJace : Bool) : Game × ObjectId × Option ObjectId :=
    let g1 :=
      (insertObject
        (insertObject g0 Catalog.jaceRealitySculptor p0 .battlefield (some p0) { counters := #[(.loyalty, 4)] })
        shock p1 (.hand p1)).record
        (GameEvent.manaAdded g0.turnNumber p1 #[{ mana := .colored .red }])
    let g1 := g1.record (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .blue }, { mana := .colored .blue }])
    let g1 := insertObject g1 Catalog.countersculpt p0 (.hand p0)
    let g1 := if withHandJace then insertObject g1 Catalog.jaceMultiverseArchitect p0 (.hand p0) else g1
    let bfJaceId := (g1.permanentsOf p0).find? (·.name == Catalog.jaceRealitySculptor.name) |>.get!.id
    let handJaceId? :=
      if withHandJace then some (g1.player p0).hand.back! else none
    let csHandId :=
      (g1.player p0).hand.find? (fun id => (g1.object! id).name == Catalog.countersculpt.name) |>.get!
    let shockHandId := (g1.player p1).hand.back!
    let gP1 := mustApply g1 p0 .pass
    let gShock0 := mustApply gP1 p1 (.cast shockHandId)
    let gShock1 := mustApply gShock0 p1 (.target (.player p0))
    let gShockCast := mustApply gShock1 p1 .pay
    let shockStackId := gShockCast.stack.back!.objectId
    let gP0Resp := mustApply gShockCast p1 .pass
    let gCs0 := mustApply gP0Resp p0 (.cast csHandId)
    let gCs1 := mustApply gCs0 p0 (.chooseAdditionalCost false)
    let gCs2 := mustApply gCs1 p0 (.target (.card shockStackId))
    let gCsPaid := mustApply gCs2 p0 .pay
    (gCsPaid, bfJaceId, handJaceId?)
  let (gCsTwoPrompt, csBfJaceId, csHandJaceId?) := mkCountersculptReady true
  let csHandJaceId := csHandJaceId?.get!
  let csDeclineErr :=
    match gCsTwoPrompt.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let evBeforeBehold := gCsTwoPrompt.events.size
  let gCsHandChosen := mustApply gCsTwoPrompt p0 (.choosePermanents #[csHandJaceId])
  let gCsBfChosen := mustApply gCsTwoPrompt p0 (.choosePermanents #[csBfJaceId])
  let hasRevealSince (g : Game) (idx : Nat) (id : ObjectId) : Bool :=
    (g.events.extract idx g.events.size).any fun ev =>
      match ev.change with
      | .rules (.player (.revealed _ ids)) => ids.contains id
      | _ => false
  let hasBeheldSince (g : Game) (idx : Nat) : Bool :=
    (g.events.extract idx g.events.size).any fun ev =>
      match ev.change with
      | .rules (.player (.beheld q sub)) => q == p0 && sub == CardSubtype.jace
      | _ => false
  let (gCsOneAuto, _, _) := mkCountersculptReady false
  let countersculptOk :=
    (match gCsTwoPrompt.pending with
     | .resolutionChoice q (.payProposalCost _ (.beholdQuality sub _)) => q == p0 && sub == CardSubtype.jace
     | _ => false) &&
    csDeclineErr &&
    gCsHandChosen.pending == .none &&
    gCsHandChosen.proposedSpell.isNone &&
    gCsHandChosen.stack.any (fun e => (gCsHandChosen.object! e.objectId).name == Catalog.countersculpt.name) &&
    hasRevealSince gCsHandChosen evBeforeBehold csHandJaceId &&
    hasBeheldSince gCsHandChosen evBeforeBehold &&
    gCsBfChosen.pending == .none &&
    gCsBfChosen.proposedSpell.isNone &&
    gCsBfChosen.stack.any (fun e => (gCsBfChosen.object! e.objectId).name == Catalog.countersculpt.name) &&
    !hasRevealSince gCsBfChosen evBeforeBehold csBfJaceId &&
    hasBeheldSince gCsBfChosen evBeforeBehold &&
    gCsOneAuto.pending == .none &&
    gCsOneAuto.proposedSpell.isNone &&
    gCsOneAuto.stack.any (fun e => (gCsOneAuto.object! e.objectId).name == Catalog.countersculpt.name)
  mustHold "p22_countersculpt" countersculptOk &&
  mustHold "p22.block2.replay" (replayOk #[gCsHandChosen]) &&
  mustHold "p22.block2.replay" (replayOk #[gCsBfChosen]) &&
  mustHold "p22.block2.replay" (replayOk #[gCsOneAuto]) &&
  mustHold "p22_loseKeywords" (gKw0.hasKeyword (gKw0.object! angelId) (· == Keyword.flying)) &&
  mustHold "p22_loseKeywords" (gKw0.hasKeyword (gKw0.object! angelId) (· == Keyword.vigilance))

#guard
  let gKwLost := gKw0.applyEffect p0
    (Effect.mkSpell .anyTarget (Instruction.loseKeywords (.target 0) #[Keyword.flying]))
    #[Target.permanent angelId]
  let ward1 := CostSpec.ofGeneric 1
  let ward2 := CostSpec.ofGeneric 2
  let cyc2 := KeywordAbility.cycling none (CostSpec.ofGeneric 2)
  let kwRichDef : CardDef := {
    creature "P22 KwRich" ManaCost.empty #[.knight] 2 2 with
    keywords := #[Keyword.exalted, Keyword.undying, .ward ward1, .ward ward2, Keyword.prowess, cyc2]
  }
  let eqKw := KeywordAbility.equip (.hasType .creature) (CostSpec.ofGeneric 1)
  let eqDef : CardDef := {
    name := "P22 Sword"
    types := #[.artifact]
    subtypes := #[.equipment]
    keywords := #[eqKw]
  }
  let gRich0 := addPermanent (addPermanent g0 kwRichDef p0 p0) eqDef p0 p0
  let richId := (gRich0.permanentsOf p0).find? (·.name == "P22 KwRich") |>.get!.id
  let eqId := (gRich0.permanentsOf p0).find? (·.name == "P22 Sword") |>.get!.id
  let gRichLostExW2 := gRich0.applyEffect p0
    (Effect.mkSpell .anyTarget (Instruction.loseKeywords (.target 0) #[Keyword.exalted, .ward ward2]))
    #[Target.permanent richId]
  let gRichLostCyc := gRichLostExW2.applyEffect p0
    (Effect.mkSpell .anyTarget (Instruction.loseKeywords (.target 0) #[cyc2]))
    #[Target.permanent richId]
  let gEqLost := gRich0.applyEffect p0
    (Effect.mkSpell .permanent (Instruction.loseKeywords (.target 0) #[eqKw]))
    #[Target.permanent eqId]
  -- (c) Multi-source non-cumulative keywords (printed + earlier Layer-6 grant):
  --     losing `undying`, `cycling {2}`, or `equip {1}` drops EVERY expanded trigger/activated copy,
  --     while a later-timestamp grant after removal still re-adds one copy.
  let gRichDup0 :=
    (gRich0.createEffect
      (.layered (.objects #[richId]) (.abilities { keywords := #[Keyword.undying, cyc2] } .none) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[eqId]) (.abilities { keywords := #[eqKw] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let gRichDupLost :=
    (gRichDup0.applyEffect p0
      (Effect.mkSpell .anyTarget (Instruction.loseKeywords (.target 0) #[Keyword.undying, cyc2]))
      #[Target.permanent richId]).applyEffect p0
      (Effect.mkSpell .permanent (Instruction.loseKeywords (.target 0) #[eqKw]))
      #[Target.permanent eqId]
  let gRichDupRegranted :=
    gRichDupLost.createEffect
      (.layered (.objects #[richId]) (.abilities { keywords := #[Keyword.undying] } .none) .untilEndOfTurn)
      (cause := some testCause)
  mustHold "p22_loseKeywords" (!gKwLost.hasKeyword (gKwLost.object! angelId) (· == Keyword.flying)) &&
  mustHold "p22_loseKeywords" (gKwLost.hasKeyword (gKwLost.object! angelId) (· == Keyword.vigilance)) &&
  mustHold "p22.block2.replay" (replayOk #[gKwLost]) &&
  mustHold "p22_loseKeywords" ((gRich0.triggeredAbilities (gRich0.object! richId)).size == 2) &&
  mustHold "p22_loseKeywords" ((gRich0.wardCostsOn (gRich0.object! richId)) == #[ward1, ward2]) &&
  mustHold "p22_loseKeywords" ((gRich0.activatedAbilitiesOf (gRich0.object! richId)).size == 1) &&
  mustHold "p22_loseKeywords" ((gRich0.prowessTriggers (gRich0.object! richId)).size == 1) &&
  mustHold "p22_loseKeywords" (!gRichLostExW2.hasKeyword (gRichLostExW2.object! richId) (· == Keyword.exalted)) &&
  mustHold "p22_loseKeywords" (gRichLostExW2.hasKeyword (gRichLostExW2.object! richId) (· == Keyword.undying)) &&
  mustHold "p22_loseKeywords" ((gRichLostExW2.triggeredAbilities (gRichLostExW2.object! richId)).size == 1) &&
  mustHold "p22_loseKeywords" ((gRichLostExW2.wardCostsOn (gRichLostExW2.object! richId)) == #[ward1]) &&
  mustHold "p22_loseKeywords" ((gRichLostExW2.activatedAbilitiesOf (gRichLostExW2.object! richId)).size == 1) &&
  mustHold "p22_loseKeywords" ((gRichLostExW2.prowessTriggers (gRichLostExW2.object! richId)).size == 1) &&
  mustHold "p22_loseKeywords" ((gRichLostCyc.activatedAbilitiesOf (gRichLostCyc.object! richId)).isEmpty) &&
  mustHold "p22.block2.replay" (replayOk #[gRichLostExW2]) &&
  mustHold "p22.block2.replay" (replayOk #[gRichLostCyc]) &&
  mustHold "p22_loseKeywords" ((gRich0.activatedAbilitiesOf (gRich0.object! eqId)).size == 1) &&
  mustHold "p22_loseKeywords" (gRich0.liveObjectHasExtraKeyword (gRich0.object! eqId) (.param .equip)) &&
  mustHold "p22_loseKeywords" (!gEqLost.hasKeyword (gEqLost.object! eqId) (· == eqKw)) &&
  mustHold "p22_loseKeywords" ((gEqLost.activatedAbilitiesOf (gEqLost.object! eqId)).isEmpty) &&
  mustHold "p22_loseKeywords" (!gEqLost.liveObjectHasExtraKeyword (gEqLost.object! eqId) (.param .equip)) &&
  mustHold "p22.block2.replay" (replayOk #[gEqLost]) &&
  mustHold "p22_loseKeywords" (!gRichDupLost.hasKeyword (gRichDupLost.object! richId) (· == Keyword.undying)) &&
  mustHold "p22_loseKeywords" ((gRichDupLost.triggeredAbilities (gRichDupLost.object! richId)).size == 1) &&
  mustHold "p22_loseKeywords" ((gRichDupLost.activatedAbilitiesOf (gRichDupLost.object! richId)).isEmpty) &&
  mustHold "p22_loseKeywords" (!gRichDupLost.hasKeyword (gRichDupLost.object! eqId) (· == eqKw)) &&
  mustHold "p22_loseKeywords" ((gRichDupLost.activatedAbilitiesOf (gRichDupLost.object! eqId)).isEmpty) &&
  mustHold "p22_loseKeywords" (gRichDupRegranted.hasKeyword (gRichDupRegranted.object! richId) (· == Keyword.undying)) &&
  mustHold "p22_loseKeywords" ((gRichDupRegranted.triggeredAbilities (gRichDupRegranted.object! richId)).size == 2) &&
  mustHold "p22_loseKeywords" ((gSuspDup.currentKeywords (gSuspDup.object! suspId)) == #[susp3, susp5]) &&
  mustHold "p22_loseKeywords" ((gSuspDup.triggeredAbilities (gSuspDup.object! suspId)).size == 2) &&
  mustHold "p22_loseKeywords" ((gSuspLost3.currentKeywords (gSuspLost3.object! suspId)) == #[susp5]) &&
  mustHold "p22_loseKeywords" ((gSuspLost3.triggeredAbilities (gSuspLost3.object! suspId)).size == 1)

#guard
  let imp4 := KeywordAbility.impending 4 (CostSpec.ofGeneric 2)
  let imp2 := KeywordAbility.impending 2 (CostSpec.ofGeneric 1)
  let impDef : CardDef := {
    creature "P22 Impending" ManaCost.empty #[.avatar] 5 5 with
    types := #[.enchantment, .creature]
    keywords := #[imp4]
  }
  let gSuspLostBoth :=
    gSuspLost3.createEffect
      (.layered (.objects #[suspId]) (.abilities {} (.loseKeywords #[susp5])) .untilEndOfTurn)
      (cause := some testCause)
  let gImp0 := addPermanent g0 impDef p0 p0
  let impId := (gImp0.permanentsOf p0).find? (·.name == "P22 Impending") |>.get!.id
  let gImpGranted :=
    gImp0.createEffect
      (.layered (.objects #[impId]) (.abilities { keywords := #[imp2] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let gImpLost2 :=
    gImpGranted.applyEffect p0
      (Effect.mkSpell .permanent (Instruction.loseKeywords (.target 0) #[imp2]))
      #[Target.permanent impId]
  let gImpLostBoth :=
    gImpLost2.applyEffect p0
      (Effect.mkSpell .permanent (Instruction.loseKeywords (.target 0) #[imp4]))
      #[Target.permanent impId]
  mustHold "p22_loseKeywords" ((gSuspLostBoth.currentKeywords (gSuspLostBoth.object! suspId)).isEmpty) &&
  mustHold "p22_loseKeywords" ((gSuspLostBoth.triggeredAbilities (gSuspLostBoth.object! suspId)).isEmpty) &&
  mustHold "p22_loseKeywords" ((gImpGranted.triggeredAbilities (gImpGranted.object! impId)) == #[TriggeredAbility.impendingEndStep]) &&
  mustHold "p22_loseKeywords" (gImpLost2.hasKeyword (gImpLost2.object! impId) (· == imp4)) &&
  mustHold "p22_loseKeywords" (!gImpLost2.hasKeyword (gImpLost2.object! impId) (· == imp2)) &&
  mustHold "p22_loseKeywords" ((gImpLost2.triggeredAbilities (gImpLost2.object! impId)) == #[TriggeredAbility.impendingEndStep]) &&
  mustHold "p22_loseKeywords" (!gImpLostBoth.hasKeyword (gImpLostBoth.object! impId) (· == imp4)) &&
  mustHold "p22_loseKeywords" ((gImpLostBoth.triggeredAbilities (gImpLostBoth.object! impId)).isEmpty)

#guard
  -- 10. `orderObjects` (`onTop := true`) library owner when `chooser != p`:
  --     Inspecting opponent's top 2 cards with `chooser := .you`, `action := .none`, `rest := .topAnyOrder`
  --     targets `.library p1` and reorders `p1`'s library (leaving `p0`'s untouched) on both reorder and decline.
  let gOrd0 :=
    insertObject
      (insertObject
        (insertObject g0 mountain p0 (.library p0))
        forest p1 (.library p1))
      plains p1 (.library p1)
  let p0LibBefore := (gOrd0.player p0).library
  let p1LibBefore := (gOrd0.player p1).library
  let p1Top := p1LibBefore[p1LibBefore.size - 1]!
  let p1Second := p1LibBefore[p1LibBefore.size - 2]!
  let gOrdPrompt := gOrd0.applyEffect p0
    { body := .player (.inspectLibrary {
        source := .topCards (.matching .opponent .any) (.const 2)
        action := .none
        rest := .topAnyOrder
        chooser := .you
      }) }
    #[]
  let gOrdReordered := mustApply gOrdPrompt p0 (.choosePermanents #[p1Top, p1Second])
  let gOrdDeclined := mustApply gOrdPrompt p0 .decline
  let p1LibReordered := (gOrdReordered.player p1).library
  let p1LibDeclined := (gOrdDeclined.player p1).library
  let orderTopOwnerOk :=
    (match gOrdPrompt.pending with
     | .resolutionChoice q (.orderObjects ids (.library owner) _ true) =>
       q == p0 && owner == p1 && ids.size == 2
     | _ => false) &&
    (gOrdReordered.player p0).library == p0LibBefore &&
    p1LibReordered[p1LibReordered.size - 1]! == p1Second &&
    p1LibReordered[p1LibReordered.size - 2]! == p1Top &&
    (gOrdDeclined.player p0).library == p0LibBefore &&
    p1LibDeclined == p1LibBefore
  -- 11. CR 101.4 / 121.2c / 805.6–7: Multi-player `.drawCards` uses `apnapOrder` (shared-turn team order).
  --     With interleaved 2HG seats `(p0, p2)` active team vs `(p1, p3)` opposing team, targeting `(p1, p2)`
  --     with `gleamingSplendor` draws active teammate `p2` BEFORE opponent `p1`.
  let p2 : PlayerId := ⟨2⟩
  let p3 : PlayerId := ⟨3⟩
  let g2hg0 : Game :=
    match Start.start {
      seats := #[
        { name := "P0", deck := testRedDeck, teammate := some p2 },
        { name := "P1", deck := testGreenDeck, teammate := some p3 },
        { name := "P2", deck := testRedDeck, teammate := some p0 },
        { name := "P3", deck := testGreenDeck, teammate := some p1 }
      ]
      format := .constructed
      seed := 222
      startingPlayer := some 0
    } with
    | .ok g => keepOpeningHands g 30
    | .error e => panic! e
  let pre2hgDrawIdx := g2hg0.events.size
  let g2hgDrawn :=
    g2hg0.applyAbilityEffect p0 Catalog.gleamingSplendor.activatedAbilities[0]!.effect
      #[.player p1, .player p2] none
  let drawOrder2hg := (g2hgDrawn.events.extract pre2hgDrawIdx g2hgDrawn.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.library _) (.hand pl) (.draw _) ..)) => some pl
    | _ => none
  let apnapDraw2hgOk := drawOrder2hg == #[p2, p1]
  mustHold "p22_orderTopOwner" orderTopOwnerOk &&
  mustHold "p22.block2.replay" (replayOk #[gOrdReordered]) &&
  mustHold "p22.block2.replay" (replayOk #[gOrdDeclined]) &&
  mustHold "p22_apnapDraw2hg" apnapDraw2hgOk &&
  mustHold "p22.block2.replay" (replayOk #[g2hgDrawn])

end Part28dG6

end Phase22Regressions

/-! ### Acyclic Refactor Regressions: CR 725.2c/d Scoped SBA Yielding & Multi-Object `.turnFaceUp` Pauses -/
section AcyclicRefactorRegressions

namespace Part28dG7

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def g0 := emptyHand miniAfterDraw p0
private def bearA : CardDef := creature "Acyclic Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "Acyclic Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def leyDef : CardDef := { name := "Acyclic Repl", types := #[.enchantment] }

#guard
  -- 1. CR 725.2c/d: `resumeInterpreter` and `runSpellModesAndEmpower` yield whenever
  --    `endCombatPhaseContinue` queues `.sbaFixpoint` anywhere above `taskInsertBase`
  --    (even when earlier work sits on top of `g.tasks`), keeping later instructions
  --    and later spell modes below both `.sbaFixpoint` and `finishEndCombatPhase (sbaDone := true)`
  --    so 725.2c still sees attacking creatures and `.untilEndOfCombat` effects.
  let gC0 := readyControlledForTurn (addPermanent g0 bearA p0 p0) p0
  let doomedId := (gC0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let gC2 := mustApply (gC0.beginStep .declareAttackers) p0 (.declareAttackers #[doomedId] (some p1))
  let gCReady := gC2.createEffect
    (.layered (.objects #[doomedId]) (.ptModify 0 (-2)) .untilEndOfCombat)
  let lifeBefore := (gCReady.player p0).life
  let (gSeqYielded, _) := gCReady.withFreshTaskScope fun g =>
    let g := g.chainWork (.logMessage "PRE_END_COMBAT")
    (g.runInstruction { controller := p0 }
      (.seq #[.turn (.endPhase .combat), .life (.gain .you (.const 5))]), ())
  let gSeqDone := gSeqYielded.runUntilIdleOrPrompt 0
  let seqStepIdx? := gSeqDone.events.findIdx? fun e =>
    match e.change with
    | .rules (.turn (.stepBegan .postcombatMain _)) => true
    | _ => false
  let seqLifeIdx? := gSeqDone.events.findIdx? fun e =>
    match e.change with
    | .rules (.life (.gained q 5)) => q == p0
    | _ => false
  let seqDiedAttacking := gSeqDone.events.any fun e =>
    match e.change with
    | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _)) =>
      before.id == doomedId && before.attacking
    | _ => false
  let seqOk :=
    gSeqYielded.step == .declareAttackers &&
    (gSeqYielded.player p0).life == lifeBefore &&
    gSeqDone.step == .postcombatMain &&
    !gSeqDone.battlefield.any (·.id == doomedId) &&
    seqDiedAttacking &&
    (gSeqDone.player p0).life == lifeBefore + 5 &&
    (match seqStepIdx?, seqLifeIdx? with
     | some si, some li => si < li
     | _, _ => false)
  let modeEnd : Effect := { body := .turn (.endPhase .combat) }
  let modeGain : Effect := { body := .life (.gain .you (.const 4)) }
  let (gModeYielded, _) := gCReady.withFreshTaskScope fun g =>
    let g := g.chainWork (.logMessage "PRE_END_MODE")
    (g.runSpellModesAndEmpower p0 #[modeEnd, modeGain] #[] false false false none none, ())
  let gModeDone := gModeYielded.runUntilIdleOrPrompt 0
  let modeStepIdx? := gModeDone.events.findIdx? fun e =>
    match e.change with
    | .rules (.turn (.stepBegan .postcombatMain _)) => true
    | _ => false
  let modeLifeIdx? := gModeDone.events.findIdx? fun e =>
    match e.change with
    | .rules (.life (.gained q 4)) => q == p0
    | _ => false
  let modeDiedAttacking := gModeDone.events.any fun e =>
    match e.change with
    | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _)) =>
      before.id == doomedId && before.attacking
    | _ => false
  let modeOk :=
    gModeYielded.step == .declareAttackers &&
    (gModeYielded.player p0).life == lifeBefore &&
    gModeDone.step == .postcombatMain &&
    !gModeDone.battlefield.any (·.id == doomedId) &&
    modeDiedAttacking &&
    (gModeDone.player p0).life == lifeBefore + 4 &&
    (match modeStepIdx?, modeLifeIdx? with
     | some si, some li => si < li
     | _, _ => false)
  mustHold "acyclic_cr725_seq" seqOk &&
  mustHold "acyclic_cr725_modes" modeOk &&
  mustHold "acyclic.replay" (replayOk #[gSeqDone, gModeDone])

#guard
  -- 2. Multi-object `.turnFaceUp` pauses when turning the first permanent face up opens
  --    `Pending.chooseReplacement` (leaving the second permanent face down and later
  --    instructions suspended until the replacement resolves).
  let gTfu0 := addPermanent (addPermanent (addPermanent (addPermanent g0 bearA p0 p0) bearB p0 p0) leyDef p0 p0) leyDef p0 p0
  let fd1Id := (gTfu0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let fd2Id := (gTfu0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let leys := (gTfu0.permanentsOf p0).filter (·.name == leyDef.name)
  let leyAId := leys[0]!.id
  let leyBId := leys[1]!.id
  let gTfu1 := insertObject gTfu0 bearA p0 .exile
  let exiledRetId := (gTfu1.zoneObjects .exile).back!.id
  let ridA : ReplacementId := { kind := .entersWithExtraCounters, object := some leyAId, counterKind := some .plusOnePlusOne }
  let ridB : ReplacementId := { kind := .entersWithExtraCounters, object := some leyBId, counterKind := some .plusOnePlusOne }
  let gTfuReady :=
    (((((setFaceDown (setFaceDown gTfu1 fd1Id true) fd2Id true).createEffect
      (.replacement {
        id := ridA, source := some leyAId, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridB, source := some leyBId, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).change
      (.queueLinkedExile #[exiledRetId])))
  let tfuLifeBefore := (gTfuReady.player p0).life
  let tfuInstr : Instruction := .seq #[
    .permanent (.turnFaceUp (.inZones .battlefield (.controlledBy .you))),
    .life (.gain .you (.const 3))
  ]
  let gTfuPaused :=
    (gTfuReady.runInstruction { controller := p0 } tfuInstr).runUntilIdleOrPrompt 0
  let gTfuDone := mustApply gTfuPaused p0 (.chooseReplacement ridA)
  let multiTurnFaceUpOk :=
    (match gTfuPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    !(gTfuPaused.object! fd1Id).status.faceDown &&
    (gTfuPaused.object! fd2Id).status.faceDown &&
    (gTfuPaused.player p0).life == tfuLifeBefore &&
    gTfuDone.pending == .none &&
    !(gTfuDone.object! fd1Id).status.faceDown &&
    !(gTfuDone.object! fd2Id).status.faceDown &&
    (gTfuDone.followMovedToZone? exiledRetId (· == .battlefield)).isSome &&
    (gTfuDone.player p0).life == tfuLifeBefore + 3
  mustHold "acyclic_multiTurnFaceUp" multiTurnFaceUpOk &&
  mustHold "acyclic.replay" (replayOk #[gTfuPaused, gTfuDone])

end Part28dG7

end AcyclicRefactorRegressions

/-! ### Phase 28 Regressions: pause-safe multi-object `.transform`, 4-stage CR 725.2b–d
`endCombatPhaseContinue`, simultaneous `.whileTapped` expiry, and pause-safe
`untapStepPermanents` + `exertCleared` -/
section Phase28Regressions

namespace Part28dG8

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩
private def g0 := emptyHand miniAfterDraw p0
private def g3Base := emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2
private def bearA : CardDef := creature "P28 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P28 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def wolfBack : CardDef := creature "P28 Wolf Back" (ManaCost.ofGeneric 0) #[.wolf] 3 3
private def dfcA : CardDef := { bearA with name := "P28 DFC A", otherFace := some wolfBack }
private def dfcB : CardDef := { bearB with name := "P28 DFC B", otherFace := some wolfBack }
private def copyBear1 : CardDef := creature "P28 Copy Alpha" (ManaCost.ofGeneric 2) #[.bear] 4 4
private def copyBear2 : CardDef := creature "P28 Copy Beta" (ManaCost.ofGeneric 2) #[.bear] 5 5
private def leyDef : CardDef := { name := "P28 Repl", types := #[.enchantment] }
private def hostDef : CardDef := creature "P28 Host" (ManaCost.ofGeneric 2) #[.bear] 2 2

/-- Add two competing `.entersWithExtraCounters` replacements on `p0`'s battlefield
plus an exiled creature card, returning `(g, ridA, ridB, exiledRetId)`. -/
private def setupCompetingEtbRepls (g : Game) : Game × ReplacementId × ReplacementId × ObjectId :=
  let g1 := addPermanent (addPermanent g leyDef p0 p0) leyDef p0 p0
  let leys := (g1.permanentsOf p0).filter (·.name == leyDef.name)
  let leyAId := leys[0]!.id
  let leyBId := leys[1]!.id
  let g2 := insertObject g1 bearA p0 .exile
  let exiledRetId := (g2.zoneObjects .exile).back!.id
  let ridA : ReplacementId := { kind := .entersWithExtraCounters, object := some leyAId, counterKind := some .plusOnePlusOne }
  let ridB : ReplacementId := { kind := .entersWithExtraCounters, object := some leyBId, counterKind := some .plusOnePlusOne }
  let g3 :=
    (g2.createEffect
      (.replacement {
        id := ridA, source := some leyAId, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridB, source := some leyBId, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)
  (g3, ridA, ridB, exiledRetId)

/-- Set up a 3-player board where `p2` has left the game, leaving behind a permanent
`hostId` owned by `p1` (default controller `p2`) that is controlled by `p0` via a
continuous `.control p0` effect of duration `dur` and carries `linkedExile := #[exiledRetId]`
plus two competing `.entersWithExtraCounters` replacements so expiring `dur` exiles
`hostId` under CR 800.4c and opens `Pending.chooseReplacement`. -/
private def setupDepartedControlLinkedExile (gBase : Game) (dur : EffectDuration) :
    Game × ObjectId × ReplacementId × ReplacementId × ObjectId :=
  let (g1, ridA, ridB, exiledRetId) := setupCompetingEtbRepls gBase
  let g2 := addPermanent g1 hostDef p1 p2
  let hostId := (g2.permanentsOf p2).find? (·.name == hostDef.name) |>.get!.id
  let g3 := (g2.changeObject hostId (.linkedExile #[exiledRetId])).createEffect
    (.layered (.objects #[hostId]) (.control p0) dur) (cause := some testCause)
  let g4 := g3.playerLeavesGame p2
  (g4, hostId, ridA, ridB, exiledRetId)

#guard
  -- 1. Pause-safe multi-object `.transform`: pauses after transforming the first permanent
  --    when `Pending.chooseReplacement` opens, keeping the second permanent untransformed
  --    and later `.seq` instructions suspended until the replacement resolves.
  let g1 := addPermanent (addPermanent g0 dfcA p0 p0) dfcB p0 p0
  let dfcAId := (g1.permanentsOf p0).find? (·.name == dfcA.name) |>.get!.id
  let dfcBId := (g1.permanentsOf p0).find? (·.name == dfcB.name) |>.get!.id
  let (g2, ridA, _, exiledRetId) := setupCompetingEtbRepls g1
  let gReady := g2.change (.queueLinkedExile #[exiledRetId])
  let lifeBefore := (gReady.player p0).life
  let instr : Instruction := .seq #[
    .permanent (.transform (.inZones .battlefield (.controlledBy .you))),
    .life (.gain .you (.const 3))
  ]
  let gPaused := (gReady.runInstruction { controller := p0 } instr).runUntilIdleOrPrompt 0
  let gDone := mustApply gPaused p0 (.chooseReplacement ridA)
  let ok :=
    (match gPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    (gPaused.object! dfcAId).status.transformed &&
    !(gPaused.object! dfcBId).status.transformed &&
    (gPaused.player p0).life == lifeBefore &&
    gDone.pending == .none &&
    (gDone.object! dfcAId).status.transformed &&
    (gDone.object! dfcBId).status.transformed &&
    (gDone.followMovedToZone? exiledRetId (· == .battlefield)).isSome &&
    (gDone.player p0).life == lifeBefore + 3
  mustHold "p28_multiTransformPause" ok &&
  mustHold "p28_multiTransformPause.replay" (replayOk #[gPaused, gDone])

#guard
  -- 2. CR 725.2b pause-safe stack `ceaseToExist`: pausing during `ceaseToExist` of a
  --    non-card stack object suspends exiling the remaining stack card and `.sbaFixpoint`
  --    until the replacement resolves.
  let g1 := (g3Base.beginStep .declareAttackers).change (.pending .none)
  let (g2, spellObj) := g1.allocObject bearA p0 .stack (some p0)
  let g3 := g2.change (.pushStack { objectId := spellObj.id, controller := p0, targets := #[] })
  let (g4, copyObj) := g3.allocObject bearB p0 .stack (some p0) (abilityEffect := some { body := .noop })
  let g5 := g4.change (.pushStack { objectId := copyObj.id, controller := p0, targets := #[] })
  let (g6, _, ridA, _, exiledRetId) := setupDepartedControlLinkedExile g5 (.whileInZone copyObj.id .stack)
  let lifeBefore := (g6.player p0).life
  let instr : Instruction := .seq #[
    .turn (.endPhase .combat),
    .life (.gain .you (.const 2))
  ]
  let gPaused := (g6.runInstruction { controller := p0 } instr).runUntilIdleOrPrompt 0
  let gDone := mustApply gPaused p0 (.chooseReplacement ridA)
  let ok :=
    g6.pending == .none &&
    (match gPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    (gPaused.findObject? copyObj.id).isNone &&
    (gPaused.findObject? spellObj.id).any (·.zone == .stack) &&
    gPaused.step == .declareAttackers &&
    (gPaused.player p0).life == lifeBefore &&
    gDone.pending == .none &&
    (gDone.followMovedToZone? spellObj.id (· == .exile)).isSome &&
    (gDone.followMovedToZone? exiledRetId (· == .battlefield)).isSome &&
    gDone.step == .postcombatMain &&
    (gDone.player p0).life == lifeBefore + 2
  mustHold "p28_cr725_ceaseToExistPause" ok &&
  mustHold "p28_cr725_ceaseToExistPause.replay" (replayOk #[gPaused, gDone])

#guard
  -- 3. CR 725.2d simultaneous combat-end expiry: `.untilEndOfCombat`,
  --    `.untilEndOfStepOrPhase (.phase .combat)`, and `.untilEndOfStepOrPhase (.step g.step)`
  --    all expire simultaneously (collapsing stacked copy logs and including phased-out
  --    permanents), preserving adventure/whileExiled play-from-exile permissions, and pausing
  --    before `emptyManaPools` / phase-step transition when expiry opens `g.sbaPaused`.
  let g1 := ((g3Base.beginStep .declareAttackers).change (.pending .none)).addMana p0 .colorless 2
  let g2 := addPermanent (addPermanent g1 bearA p0 p0) bearB p0 p0
  let copyTargetId := (g2.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let phasedId := (g2.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let g3 := g2.phaseOut (g2.object! phasedId) (cause := some testCause)
  let (g4, exNorm) := g3.allocObject bearA p0 .exile
  let (g5, exAdv) := g4.allocObject bearA p0 .exile
  let (g6, exWhile) := g5.allocObject bearA p0 .exile
  let (g7, _, ridA, _, exiledRetId) := setupDepartedControlLinkedExile g6 .untilEndOfCombat
  let gReady :=
    ((((((g7.createEffect (.layered (.objects #[copyTargetId]) (.copy copyBear1) .untilEndOfCombat) (cause := some testCause))
      |>.createEffect (.layered (.objects #[copyTargetId]) (.copy copyBear2) (.untilEndOfStepOrPhase (.phase .combat))) (cause := some testCause))
      |>.createEffect (.layered (.objects #[phasedId]) (.ptModify 3 0) (.untilEndOfStepOrPhase (.step .declareAttackers))) (cause := some testCause))
      |>.createEffect (.permission (some p0) (.playFromExile exNorm.id { player := p0 }) .untilEndOfCombat) (cause := some testCause))
      |>.createEffect (.permission (some p0) (.playFromExile exAdv.id { player := p0, fromAdventure := true }) .untilEndOfCombat) (cause := some testCause))
      |>.createEffect (.permission (some p0) (.playFromExile exWhile.id { player := p0, whileExiled := true }) .untilEndOfCombat) (cause := some testCause))
  let logBefore := gReady.log.size
  let gPaused := (gReady.runInstruction { controller := p0 } (.turn (.endPhase .combat))).runUntilIdleOrPrompt 0
  let gDone := mustApply gPaused p0 (.chooseReplacement ridA)
  let copyEndLogs := (gDone.log.extract logBefore gDone.log.size).filter (fun s => s.contains "is no longer a copy")
  let ok :=
    gReady.pending == .none &&
    (match gPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    !(gPaused.player p0).manaPool.units.isEmpty &&
    gPaused.step == .declareAttackers &&
    !gPaused.hasActiveCopy (gPaused.object! copyTargetId) &&
    !gPaused.activeEffects.any (fun (_, e) => e.duration == .untilEndOfStepOrPhase (.step .declareAttackers)) &&
    (gPaused.playPermissionOf? (gPaused.object! exNorm.id)).isNone &&
    (gPaused.playPermissionOf? (gPaused.object! exAdv.id)).isSome &&
    (gPaused.playPermissionOf? (gPaused.object! exWhile.id)).isSome &&
    gDone.pending == .none &&
    (gDone.player p0).manaPool.units.isEmpty &&
    gDone.step == .postcombatMain &&
    copyEndLogs.size == 1 &&
    (gDone.followMovedToZone? exiledRetId (· == .battlefield)).isSome &&
    (gDone.playPermissionOf? (gDone.object! exAdv.id)).isSome &&
    (gDone.playPermissionOf? (gDone.object! exWhile.id)).isSome
  mustHold "p28_cr725_simultaneousCombatExpiry" ok &&
  mustHold "p28_cr725_simultaneousCombatExpiry.replay" (replayOk #[gPaused, gDone])

#guard
  -- 4. CR 725.2d phase-begin expiry yielding before `stepped` (preserving `nextStep`
  --    across `phaseBegan` decrementing `additionalCombatPhases`) and step-begin expiry
  --    on `nextStep`.
  let g1a := (g3Base.beginStep .declareAttackers).change (.pending .none)
  let g1 := g1a.record (GameEvent.extraPhaseAdded g1a.turnNumber .combat .current (cause := testCause))
  let g2 := addPermanent g1 bearA p0 p0
  let buffId := (g2.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let (g3, _, ridA, _, exiledRetId) := setupDepartedControlLinkedExile g2 (.untilStepOrPhase (.phase .combat))
  let gReady := g3.createEffect
    (.layered (.objects #[buffId]) (.ptModify 4 0) (.untilStepOrPhase (.step .beginningOfCombat)))
    (cause := some testCause)
  let gPaused := (gReady.runInstruction { controller := p0 } (.turn (.endPhase .combat))).runUntilIdleOrPrompt 0
  let gDone := mustApply gPaused p0 (.chooseReplacement ridA)
  let ok :=
    gReady.pending == .none &&
    (match gPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    gPaused.additionalCombatPhases == 0 &&
    gPaused.step == .declareAttackers &&
    !gPaused.activeEffects.any (fun (_, e) => e.duration == .untilStepOrPhase (.phase .combat)) &&
    gPaused.activeEffects.any (fun (_, e) => e.duration == .untilStepOrPhase (.step .beginningOfCombat)) &&
    gDone.pending == .none &&
    gDone.step == .beginningOfCombat &&
    !gDone.activeEffects.any (fun (_, e) => e.duration == .untilStepOrPhase (.step .beginningOfCombat)) &&
    (gDone.followMovedToZone? exiledRetId (· == .battlefield)).isSome
  mustHold "p28_cr725_phaseAndStepBeginExpiry" ok &&
  mustHold "p28_cr725_phaseAndStepBeginExpiry.replay" (replayOk #[gPaused, gDone])

private def mkUntapBoard28 : Game × ObjectId × ObjectId × ObjectId :=
  let g1 := addPermanent (addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0)
    (creature "P28 Exerted" (ManaCost.ofGeneric 2) #[.bear] 2 2) p0 p0
  let srcId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let otherId := (g1.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let exertId := (g1.permanentsOf p0).find? (·.name == "P28 Exerted") |>.get!.id
  let g2a := g1.becomeTapped (g1.object! srcId) (cause := some testCause)
  let g2b := g2a.becomeTapped (g2a.object! otherId) (cause := some testCause)
  let g2 := g2b.record (GameEvent.exerted g2b.turnNumber (g2b.snapshot (g2b.object! exertId)) p0 (cause := testCause))
  (g2, srcId, otherId, exertId)

#guard
  -- 5a. Simultaneous stacked `.whileTapped` copy collapse + mid-list untap-expiry pause.
  let (gA0, srcA, otherA, exertA) := mkUntapBoard28
  let (gA1, _, ridA, _, exRetA) := setupDepartedControlLinkedExile gA0 (.whileTapped srcA)
  let gAReady :=
    (gA1.createEffect (.layered (.objects #[otherA]) (.copy copyBear1) (.whileTapped srcA)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[otherA]) (.copy copyBear2) (.whileTapped srcA)) (cause := some testCause)
  let logA0 := gAReady.log.size
  let gAPaused := (gAReady.untapStepPermanents #[srcA, otherA]).runUntilIdleOrPrompt 0
  let gADone := mustApply gAPaused p0 (.chooseReplacement ridA)
  let copyLogsA := (gADone.log.extract logA0 gADone.log.size).filter (fun s => s.contains "is no longer a copy")
  let okA :=
    (match gAPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    !(gAPaused.object! srcA).status.tapped &&
    (gAPaused.object! otherA).status.tapped &&
    (gAPaused.object! exertA).status.exertedUntilNextUntapOf.contains p0 &&
    gADone.pending == .none &&
    !(gADone.object! otherA).status.tapped &&
    !(gADone.object! exertA).status.exertedUntilNextUntapOf.contains p0 &&
    copyLogsA.size == 1 &&
    (gADone.followMovedToZone? exRetA (· == .battlefield)).isSome
  mustHold "p28_whileTappedAndUntapMidPause" okA &&
  mustHold "p28_untapA.replay" (replayOk #[gAPaused, gADone])

#guard
  -- 5b. Last-permanent untap-expiry pause still clears exert on resume (`rest = #[]`).
  let (gB0, srcB, _, exertB) := mkUntapBoard28
  let (gB1, _, ridB, _, _) := setupDepartedControlLinkedExile gB0 (.whileTapped srcB)
  let gBPaused := (gB1.untapStepPermanents #[srcB]).runUntilIdleOrPrompt 0
  let gBDone := mustApply gBPaused p0 (.chooseReplacement ridB)
  let okB :=
    (match gBPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    (gBPaused.object! exertB).status.exertedUntilNextUntapOf.contains p0 &&
    gBDone.pending == .none &&
    !(gBDone.object! exertB).status.exertedUntilNextUntapOf.contains p0
  mustHold "p28_untapLastExpiryClearsExert" okB &&
  mustHold "p28_untapB.replay" (replayOk #[gBPaused, gBDone])

#guard
  -- 5c. Last-permanent stun-counter post-removal pause still clears exert on resume (`rest = #[]`).
  let (gC0, srcC, _, exertC) := mkUntapBoard28
  let gC1 := gC0.recordPutCounters srcC .stun 1 (byPlayer := some p0) (cause := some testCause)
  let (gC2, _, ridC, _, _) := setupDepartedControlLinkedExile gC1 (.whileSourceHasCounter srcC .stun)
  let gCPaused := (gC2.untapStepPermanents #[srcC]).runUntilIdleOrPrompt 0
  let gCDone := mustApply gCPaused p0 (.chooseReplacement ridC)
  let okC :=
    (match gCPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    (gCPaused.object! srcC).status.stun == 0 &&
    (gCPaused.object! exertC).status.exertedUntilNextUntapOf.contains p0 &&
    gCDone.pending == .none &&
    !(gCDone.object! exertC).status.exertedUntilNextUntapOf.contains p0
  mustHold "p28_untapLastStunClearsExert" okC &&
  mustHold "p28_untapC.replay" (replayOk #[gCPaused, gCDone])

end Part28dG8

end Phase28Regressions

/-! ### Phase 29 Regressions (Defect #36): `.whileTapped` `coDepartingIds`, `playerLeavesTheGame`,
and historical `objectTappedAt`/`durationActiveAt`, plus `Game.drawPaused` `replaceDraw`
pause-safety across multi-player `.drawCards`, `beginRecruit`, and `applyConnive`/`finishConniveDraws` -/
section Phase29Regressions

namespace Part29G1

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩
private def g3Base := emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2
private def bearA : CardDef := creature "P29 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P29 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearC : CardDef := creature "P29 Bear C" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def copyBear : CardDef := creature "P29 Copy Wolf" (ManaCost.ofGeneric 3) #[.wolf] 4 4
private def abundanceDef : CardDef := {
  name := "P29 Abundance"
  types := #[.enchantment]
  staticAbilities := #[.replacement none (.replaceDrawWithRevealUntil .you true)]
}
private def extraConniveDef : CardDef := {
  name := "P29 Extra Connive"
  types := #[.enchantment]
  staticAbilities := #[.replacement none (.extraDrawOnConnive .you { zones := .battlefield, pred := .anyObject } 1)]
}

#guard
  -- 1. `.whileTapped` in `Expiry.Core.coDepartingIds`: departing tapped anchor includes
  --    co-departing `.control`, `.copy`, and `.commandEmblem` dependents (plus emblem-anchored
  --    dependents via `expandEmblemSources`) and suppresses spurious copy/control-reversion logs.
  let g1 := addPermanent (addPermanent (addPermanent g3Base bearA p0 p0) bearB p2 p1) bearC p2 p1
  let srcId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let dep1Id := (g1.permanentsOf p1).find? (·.name == bearB.name) |>.get!.id
  let dep2Id := (g1.permanentsOf p1).find? (·.name == bearC.name) |>.get!.id
  let g2 := g1.becomeTapped (g1.object! srcId) (cause := some testCause)
  let g3 := g2.createCommandObject p0 { name := "P29 Tap Emblem", types := #[] }
  let embId := (g3.objects.find? (·.name == "P29 Tap Emblem")).get!.id
  let g4 :=
    ((((g3.createEffect (.gameRule (.commandEmblem embId) (.whileTapped srcId)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[dep1Id]) (.control p0) (.whileTapped srcId)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[dep1Id]) (.copy copyBear) (.whileTapped srcId)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[dep2Id]) (.control p0) (.whileInZone embId .command)) (cause := some testCause))
  let gP1Left := g4.playerLeavesGame p1
  let coDeps := gP1Left.coDepartingIds #[srcId]
  let logBefore := gP1Left.log.size
  let (gAfter, _) := gP1Left.move srcId (.graveyard p0) none (cause := some testCause)
  let newLogs := gAfter.log.extract logBefore gAfter.log.size
  let ok :=
    (gP1Left.findObject? dep1Id).any (·.isOnBattlefield) &&
    (gP1Left.findObject? dep2Id).any (·.isOnBattlefield) &&
    coDeps.contains srcId &&
    coDeps.contains embId &&
    coDeps.contains dep1Id &&
    coDeps.contains dep2Id &&
    (gAfter.findObject? embId).isNone &&
    (gAfter.followMovedToZone? dep1Id (· == .exile)).isSome &&
    (gAfter.followMovedToZone? dep2Id (· == .exile)).isSome &&
    !newLogs.any (fun s => s.contains "is no longer a copy") &&
    !newLogs.any (fun s => s.contains "returns to")
  mustHold "p29_whileTappedCoDeparting" ok &&
  mustHold "p29_whileTappedCoDeparting.replay" (replayOk #[gP1Left, gAfter])

#guard
  -- 2. `.whileTapped` in `Leaving.PlayerLeave.playerLeavesTheGame` (`seedEmbs` and `preExpireLeave`):
  --    a departing player's tapped battlefield permanent expires `.whileTapped` command emblems
  --    (even when owned by another player) and `.whileTapped` copy effects on surviving permanents.
  let g1 := addPermanent (addPermanent g3Base bearA p1 p1) bearB p0 p0
  let srcId := (g1.permanentsOf p1).find? (·.name == bearA.name) |>.get!.id
  let p0BearId := (g1.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let g2 := g1.becomeTapped (g1.object! srcId) (cause := some testCause)
  let g3 := g2.createCommandObject p0 { name := "P29 P1-Anchored Emblem", types := #[] }
  let embId := (g3.objects.find? (·.name == "P29 P1-Anchored Emblem")).get!.id
  let gReady :=
    (g3.createEffect (.gameRule (.commandEmblem embId) (.whileTapped srcId)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[p0BearId]) (.copy copyBear) (.whileTapped srcId)) (cause := some testCause)
  let gAfter := gReady.concede p1
  let ok :=
    gReady.hasActiveCopy (gReady.object! p0BearId) &&
    gReady.name (gReady.object! p0BearId) == copyBear.name &&
    (gAfter.findObject? embId).isNone &&
    !gAfter.hasActiveCopy (gAfter.object! p0BearId) &&
    gAfter.name (gAfter.object! p0BearId) == bearB.name &&
    !gAfter.activeEffects.any (fun (_, e) => e.duration == .whileTapped srcId)
  mustHold "p29_whileTappedPlayerLeaves" ok &&
  mustHold "p29_whileTappedPlayerLeaves.replay" (replayOk #[gReady, gAfter])

#guard
  -- 3. Historical `objectTappedAt` / `durationActiveAt` / `durationActiveContinuouslySince`
  --    for `.whileTapped src` across untap, departure, retap, and continuous stay-tapped windows.
  let g1 := addPermanent g3Base bearA p0 p0
  let srcId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let idxUntapped := g1.events.size
  let gTapped := g1.becomeTapped (g1.object! srcId) (cause := some testCause)
  let idxTapped := gTapped.events.size
  let gUntapped := gTapped.untapPermanent (gTapped.object! srcId) (cause := some testCause)
  let (gLeft, _) := gTapped.move srcId (.graveyard p0) none (cause := some testCause)
  let gRetapped := gUntapped.becomeTapped (gUntapped.object! srcId) (cause := some testCause)
  let idxRetapped := gRetapped.events.size
  let gStayTapped := gRetapped.gainLife p0 1 (cause := some testCause)
  let ok :=
    -- After untap: historical at `idxTapped` was true, live & continuous false; at `idxUntapped` false.
    gUntapped.objectTappedAt srcId idxTapped &&
    gUntapped.durationActiveAt (.whileTapped srcId) idxTapped &&
    !gUntapped.durationActive (.whileTapped srcId) &&
    !gUntapped.durationActiveContinuouslySince (.whileTapped srcId) idxTapped &&
    !gUntapped.objectTappedAt srcId idxUntapped &&
    !gUntapped.durationActiveAt (.whileTapped srcId) idxUntapped &&
    -- After departure: historical at `idxTapped` was true, live & continuous false.
    gLeft.objectTappedAt srcId idxTapped &&
    gLeft.durationActiveAt (.whileTapped srcId) idxTapped &&
    !gLeft.durationActive (.whileTapped srcId) &&
    !gLeft.durationActiveContinuouslySince (.whileTapped srcId) idxTapped &&
    -- After retap: live true, historical at `idxUntapped` false, continuous from `idxTapped` false.
    gRetapped.durationActive (.whileTapped srcId) &&
    !gRetapped.durationActiveAt (.whileTapped srcId) idxUntapped &&
    !gRetapped.durationActiveContinuouslySince (.whileTapped srcId) idxUntapped &&
    gRetapped.durationActiveAt (.whileTapped srcId) idxTapped &&
    !gRetapped.durationActiveContinuouslySince (.whileTapped srcId) idxTapped &&
    -- Stays tapped continuously after `idxRetapped`: both true.
    gStayTapped.durationActiveAt (.whileTapped srcId) idxRetapped &&
    gStayTapped.durationActiveContinuouslySince (.whileTapped srcId) idxRetapped
  mustHold "p29_whileTappedHistory" ok &&
  mustHold "p29_whileTappedHistory.replay" (replayOk #[gUntapped, gLeft, gStayTapped])

#guard
  -- 4. `Game.drawPaused` across multi-player `.drawCards` (`Interpreter.Player`) under
  --    `.replaceDrawWithRevealUntil` (preserving APNAP order without clobbering `g.pending`),
  --    plus direct `g.draw` under an unrelated proposal prompt (no false pause).
  let g1 := addPermanent (g3Base.change (.pending .none)) abundanceDef p0 p0
  let g2 := insertObject (insertObject (insertObject (insertObject g1 forest p0 (.library p0))
    bearA p0 (.library p0)) bearB p1 (.library p1)) bearC p2 (.library p2)
  let h0Before := (g2.player p0).hand.size
  let h1Before := (g2.player p1).hand.size
  let h2Before := (g2.player p2).hand.size
  let gPaused := (g2.runInstruction { controller := p0 } (.player (.drawCards .eachPlayer (.const 1)))).runUntilIdleOrPrompt 0
  let isReplaceDrawP0 : Bool :=
    match gPaused.pending with
    | .resolutionChoice q (.chooseOption (.mode (.replaceDraw ..) _ _)) => q == p0
    | _ => false
  let gDone := mustApply gPaused p0 (.chooseMode 0)
  -- Direct `g.draw` under unrelated `.activateManaAbilities p0` prompt draws all cards without pausing:
  let gProp0 := (insertObject (insertObject g3Base bearA p0 (.library p0)) bearB p0 (.library p0)).change (.pending (.activateManaAbilities p0))
  let gPropDrew := gProp0.draw p0 2
  let ok :=
    gPaused.drawPaused &&
    !gPaused.sbaPaused &&
    isReplaceDrawP0 &&
    (gPaused.player p0).hand.size == h0Before &&
    (gPaused.player p1).hand.size == h1Before &&
    (gPaused.player p2).hand.size == h2Before &&
    gDone.pending == .none &&
    (gDone.player p0).hand.size == h0Before + 1 &&
    (gDone.player p1).hand.size == h1Before + 1 &&
    (gDone.player p2).hand.size == h2Before + 1 &&
    !gProp0.drawPaused &&
    gPropDrew.pending == .activateManaAbilities p0 &&
    gPropDrew.tasks.isEmpty &&
    (gPropDrew.player p0).hand.size == 2
  mustHold "p29_replaceDrawMultiPlayerAndDirect" ok &&
  mustHold "p29_replaceDrawMultiPlayerAndDirect.replay" (replayOk #[gPaused, gDone, gPropDrew])

#guard
  -- 5. `Library.beginRecruit` under `.replaceDrawWithRevealUntil`: pauses on `replaceDraw`
  --    without clobbering `g.pending` with recruit discard, then opens recruit discard on resume
  --    and creates a 1/1 Human Soldier token when a nonland card is discarded.
  let g1 := addPermanent (g3Base.change (.pending .none)) abundanceDef p0 p0
  let g2 := insertObject (insertObject g1 bearA p0 (.library p0)) forest p0 (.library p0)
  let gPaused := (g2.beginRecruit p0).runUntilIdleOrPrompt 0
  let isReplaceDraw : Bool :=
    match gPaused.pending with
    | .resolutionChoice q (.chooseOption (.mode (.replaceDraw ..) _ _)) => q == p0
    | _ => false
  let gDiscard := mustApply gPaused p0 (.chooseMode 1)
  let isRecruitDiscard : Bool :=
    match gDiscard.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 && spec.action == .discardChain #[] true
    | _ => false
  let drawnId := (gDiscard.player p0).hand.back!
  let gDone := mustApply gDiscard p0 (.choosePermanents #[drawnId])
  let ok :=
    gPaused.drawPaused &&
    isReplaceDraw &&
    (gPaused.player p0).hand.isEmpty &&
    isRecruitDiscard &&
    (gDiscard.player p0).hand.size == 1 &&
    gDone.pending == .none &&
    (gDone.player p0).hand.isEmpty &&
    (gDone.permanentsOf p0).any (fun o => o.printed.isToken && gDone.hasSubtype o .soldier)
  mustHold "p29_replaceDrawRecruit" ok &&
  mustHold "p29_replaceDrawRecruit.replay" (replayOk #[gPaused, gDiscard, gDone])

#guard
  -- 6. `SacrificeDiscard.applyConnive` / `finishConniveDraws` under `.replaceDrawWithRevealUntil`
  --    plus `.extraDrawOnConnive`: pauses cleanly on both the primary and extra connive draws
  --    without clobbering `g.pending`, then opens connive discard and puts a +1/+1 counter.
  let g1 := addPermanent (addPermanent (addPermanent (g3Base.change (.pending .none))
    bearC p0 p0) abundanceDef p0 p0) extraConniveDef p0 p0
  let conniverId := (g1.permanentsOf p0).find? (·.name == bearC.name) |>.get!.id
  let g2 := insertObject (insertObject (insertObject g1 bearA p0 (.library p0))
    bearB p0 (.library p0)) forest p0 (.library p0)
  let gP1 := (g2.applyConnive p0 (some conniverId)).runUntilIdleOrPrompt 0
  let isReplaceDraw (g : Game) : Bool :=
    match g.pending with
    | .resolutionChoice q (.chooseOption (.mode (.replaceDraw ..) _ _)) => q == p0
    | _ => false
  let gP2 := mustApply gP1 p0 (.chooseMode 1)
  let gDisc := mustApply gP2 p0 (.chooseMode 1)
  let isConniveDiscard : Bool :=
    match gDisc.pending with
    | .resolutionChoice q (.chooseObjects spec) => q == p0 && spec.candidates.size == 2
    | _ => false
  let discId := (gDisc.player p0).hand[0]!
  let gDone := mustApply gDisc p0 (.choosePermanents #[discId])
  let ok :=
    gP1.drawPaused &&
    isReplaceDraw gP1 &&
    (gP1.player p0).hand.isEmpty &&
    gP2.drawPaused &&
    isReplaceDraw gP2 &&
    (gP2.player p0).hand.size == 1 &&
    isConniveDiscard &&
    (gDisc.player p0).hand.size == 2 &&
    gDone.pending == .none &&
    (gDone.player p0).hand.size == 1 &&
    (gDone.object! conniverId).status.counters.count .plusOnePlusOne == 1
  mustHold "p29_replaceDrawConnive" ok &&
  mustHold "p29_replaceDrawConnive.replay" (replayOk #[gP1, gP2, gDisc, gDone])

end Part29G1

end Phase29Regressions

end Mtg.Engine.EventTests
