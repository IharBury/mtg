import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

-- Merged from Part28g.lean
namespace Mtg.Engine.EventTests.Shard1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 14 Regressions (Defects #15 & #16): Guarded Hand-Move Fast Paths, APNAP Multi-Player Filtered/Range Discards, Unified `(minTotal, maxTotal)` Trigger Bounds (`altCountIf?` & Constant Ranges), Continuation-Preserving CR 119.4 `.optional` `[.payLife]` & Hero Top-Exile, Scoped `.unlessPays`, & Source-Attributed Intervening-If Logs -/
section Phase14Regressions

namespace Part28bG3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g0 := emptyHand (emptyHand miniAfterDraw p0) p1

private def crA : CardDef := { bear with name := "P14 Bear A" }

private def crB : CardDef := { bear with name := "P14 Bear B" }

private def crC : CardDef := { bear with name := "P14 Bear C" }

private def landA : CardDef := { forest with name := "P14 Forest A" }

private def heroCard : CardDef := creature "P14 Hero Card" (ManaCost.ofGeneric 2) #[.hero] 2 2

private def gBot0 :=
  insertObject (insertObject (insertObject g0 landA p0 (.hand p0)) crA p0 (.hand p0)) crB p0 (.hand p0)

private def bLand := (gBot0.player p0).hand[0]!

private def bCrA := (gBot0.player p0).hand[1]!

private def bCrB := (gBot0.player p0).hand[2]!

-- 3. Multi-player APNAP filtered and range discards (simultaneous batch discard).
private def g3Base := (emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2).startNextTurnAndBegin

private def g3Ap1 := emptyHand (emptyHand (emptyHand g3Base p0) p1) p2

-- 5. Interactive CR 119.4 exact-life `.optional` `[.payLife]` (Niv-Mizzet, `onNo` + trailing `.seq`,
--    Kingpin with trailing `.seq`) & continuation-preserving Daredevil / custom Hero / Villain top-exile.
private def gExactLife2 := g0.loseLife p0 18 (cause := some testCause)

#guard
  let artA : CardDef := { name := "P14 Relic A", types := #[.artifact], manaCost := ManaCost.ofGeneric 2 }
  -- 1. Filtered, empty, range, and shuffle hand-to-bottom moves (no vacuous `Pending.putOnBottom`).
  let gEmptyBot0 := insertObject (insertObject g0 landA p0 (.hand p0)) artA p0 (.hand p0)
  let filtBotEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) (.library .owner .bottom) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gEmptyBot := gEmptyBot0.applyEffect p0 filtBotEff #[]
  let emptyBotOk :=
    gEmptyBot.pending == .none && (gEmptyBot.player p0).hand.size == 2
  let gFiltBotP := gBot0.applyEffect p0 filtBotEff #[]
  let filtBotRejectLand := !(gFiltBotP.apply p0 (.choosePermanents #[bLand])).isOk
  let gFiltBotDone := mustApply gFiltBotP p0 (.choosePermanents #[bCrB])
  let filtBotOk :=
    (match gFiltBotP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[bCrA, bCrB] && spec.policy == .range 1 1 false
     | _ => false) &&
    filtBotRejectLand &&
    gFiltBotDone.pending == .none &&
    (gFiltBotDone.player p0).library[0]?.any (fun lid => (gFiltBotDone.object! lid).name == crB.name) &&
    (gFiltBotDone.findObject? bLand).any (·.zone == .hand p0)
  mustHold "p14_handToBottom" emptyBotOk &&
  mustHold "p14.replay" (replayOk #[gEmptyBot]) &&
  mustHold "p14_handToBottom" filtBotOk &&
  mustHold "p14.replay" (replayOk #[gFiltBotDone])

#guard
  let rangeBotEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) (.library .owner .bottom) .put
      { choice? := some { chooser := .controller, count := .upTo (.const 2) } }
  }
  let gRangeBotP := gBot0.applyEffect p0 rangeBotEff #[]
  let gRangeBotDecl := mustApply gRangeBotP p0 .decline
  let gRangeBotTwo := mustApply gRangeBotP p0 (.choosePermanents #[bLand, bCrA])
  let rangeBotOk :=
    (match gRangeBotP.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.policy == .range 0 2 true
     | _ => false) &&
    gRangeBotDecl.pending == .none && (gRangeBotDecl.player p0).hand.size == 3 &&
    gRangeBotTwo.pending == .none && (gRangeBotTwo.player p0).hand.size == 1 &&
    (gRangeBotTwo.player p0).library.size == (gBot0.player p0).library.size + 2
  let shufBotEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) (.library .owner .bottom) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1) }, shuffleAfter := true }
  }
  let gShufBotP := gBot0.applyEffect p0 shufBotEff #[]
  let gShufBotDone := mustApply gShufBotP p0 (.choosePermanents #[bCrA])
  let shufBotOk :=
    (match gShufBotP.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.policy == .range 1 1 false
     | _ => false) &&
    gShufBotDone.pending == .none && (gShufBotDone.player p0).hand.size == 2 &&
    (gShufBotDone.player p0).library.size == (gBot0.player p0).library.size + 1
  let stdBotEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) (.library .owner .bottom) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gStdBotP := gBot0.applyEffect p0 stdBotEff #[]
  let stdBotOk := gStdBotP.pending == .putOnBottom p0 1
  mustHold "p14_handToBottom" rangeBotOk &&
  mustHold "p14.replay" (replayOk #[gRangeBotDecl]) &&
  mustHold "p14.replay" (replayOk #[gRangeBotTwo]) &&
  mustHold "p14_handToBottom" shufBotOk &&
  mustHold "p14.replay" (replayOk #[gShufBotDone]) &&
  mustHold "p14_handToBottom" stdBotOk &&
  mustHold "p14.replay" (replayOk #[gStdBotP])

#guard
  -- 2. Mandatory, non-controller, and tapped hand-creature-to-battlefield moves (plus standard optional parity).
  let mandHandCrEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) (.battlefield .controller) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gMandCrP := gBot0.applyEffect p0 mandHandCrEff #[]
  let mandCrRejectDecl := !(gMandCrP.apply p0 .decline).isOk
  let gMandCrDone := mustApply gMandCrP p0 (.choosePermanents #[bCrA])
  let mandCrOk :=
    (match gMandCrP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[bCrA, bCrB] && spec.policy == .range 1 1 false
     | _ => false) &&
    mandCrRejectDecl &&
    gMandCrDone.pending == .none &&
    (gMandCrDone.permanentsOf p0).any (·.name == crA.name)
  let gOppCrHand0 :=
    insertObject (insertObject g0 crA p1 (.hand p1)) crB p1 (.hand p1)
  let ohCrA := (gOppCrHand0.player p1).hand[0]!
  let ohCrB := (gOppCrHand0.player p1).hand[1]!
  let nonCtrlCrEff : Effect := {
    targets := .opponent
    body := .moveZone (.inZones (.handOf (.target 0)) (.hasType .creature)) (.battlefield .controller) .put
      { choice? := some { chooser := .player (.target 0), count := .upTo (.const 1) } }
  }
  let gNonCtrlP := gOppCrHand0.applyEffect p0 nonCtrlCrEff #[.player p1]
  let gNonCtrlDone := mustApply gNonCtrlP p1 (.choosePermanents #[ohCrB])
  let nonCtrlCrOk :=
    (match gNonCtrlP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p1 && spec.candidates == #[ohCrA, ohCrB] && spec.policy == .range 0 1 true
     | _ => false) &&
    gNonCtrlDone.pending == .none &&
    (gNonCtrlDone.permanentsOf p0).any (·.name == crB.name) &&
    !(gNonCtrlDone.permanentsOf p1).any (·.name == crB.name)
  mustHold "p14_handCrToBf" mandCrOk &&
  mustHold "p14.replay" (replayOk #[gMandCrDone]) &&
  mustHold "p14_handCrToBf" nonCtrlCrOk &&
  mustHold "p14.replay" (replayOk #[gNonCtrlDone])

#guard
  let tappedHandCrEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) (.battlefield .controller) .put
      { choice? := some { chooser := .controller, count := .upTo (.const 1) }, tapped := true }
  }
  let gTappedCrP := gBot0.applyEffect p0 tappedHandCrEff #[]
  let gTappedCrDone := mustApply gTappedCrP p0 (.choosePermanents #[bCrA])
  let tappedCrOk :=
    (match gTappedCrP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[bCrA, bCrB] && spec.policy == .range 0 1 true
     | _ => false) &&
    gTappedCrDone.pending == .none &&
    (gTappedCrDone.permanentsOf p0).any (fun o => o.name == crA.name && o.status.tapped)
  let optHandCrEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) (.battlefield .controller) .put
      { choice? := some { chooser := .controller, count := .upTo (.const 1) } }
  }
  let gOptCrP := gBot0.applyEffect p0 optHandCrEff #[]
  let gOptCrDecl := mustApply gOptCrP p0 .decline
  let gOptCrDone := mustApply gOptCrP p0 (.choosePermanents #[bCrB])
  let optCrOk :=
    gOptCrDecl.pending == .none && (gOptCrDecl.player p0).hand.size == 3 &&
    gOptCrDone.pending == .none &&
    (gOptCrDone.permanentsOf p0).any (fun o => o.name == crB.name && !o.status.tapped)
  mustHold "p14_handCrToBf" tappedCrOk &&
  mustHold "p14.replay" (replayOk #[gTappedCrDone]) &&
  mustHold "p14_handCrToBf" optCrOk &&
  mustHold "p14.replay" (replayOk #[gOptCrDecl]) &&
  mustHold "p14.replay" (replayOk #[gOptCrDone])

#guard
  let crD : CardDef := { bear with name := "P14 Bear D" }
  -- Verify active player is `p1`, so APNAP order is `[p1, p2, p0]`.
  let gMpFilt0 :=
    insertObject (insertObject (insertObject
      (insertObject
        (insertObject (insertObject (insertObject g3Ap1 landA p1 (.hand p1)) crA p1 (.hand p1)) crB p1 (.hand p1))
        landA p2 (.hand p2))
      landA p0 (.hand p0)) crC p0 (.hand p0)) crD p0 (.hand p0)
  let mpP1Land := (gMpFilt0.player p1).hand[0]!
  let mpP1CrA := (gMpFilt0.player p1).hand[1]!
  let mpP1CrB := (gMpFilt0.player p1).hand[2]!
  let mpP0Land := (gMpFilt0.player p0).hand[0]!
  let mpP0CrC := (gMpFilt0.player p0).hand[1]!
  let mpP0CrD := (gMpFilt0.player p0).hand[2]!
  let mpFiltDiscEff : Effect := {
    body := .moveZone (.inZones (.handOf .eachPlayer) (.hasType .creature)) .graveyard .discard
      { choice? := some { chooser := .player .eachPlayer, count := .exact (.const 1) } }
  }
  let gMpFiltP1 := gMpFilt0.applyEffect p0 mpFiltDiscEff #[]
  let mpFiltP1RejectLand := !(gMpFiltP1.apply p1 (.discard mpP1Land)).isOk
  let gMpFiltP0 := mustApply gMpFiltP1 p1 (.discard mpP1CrB)
  let mpFiltP0RejectLand := !(gMpFiltP0.apply p0 (.discard mpP0Land)).isOk
  let gMpFiltDone := mustApply gMpFiltP0 p0 (.discard mpP0CrD)
  let mpFiltDiscOk :=
    g3Ap1.activePlayer == p1 &&
    (match gMpFiltP1.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p1 && spec.candidates == #[mpP1CrA, mpP1CrB] &&
       spec.policy == .range 1 1 false && spec.acceptDiscardAlias && spec.liveZone? == some .hand
     | _ => false) &&
    mpFiltP1RejectLand &&
    -- Simultaneous: `mpP1CrB` stays in `p1`'s hand while `p0` is prompted (`p2` skipped with 0 matching creatures).
    (match gMpFiltP0.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[mpP0CrC, mpP0CrD] &&
       spec.policy == .range 1 1 false && spec.acceptDiscardAlias
     | _ => false) &&
    (gMpFiltP0.findObject? mpP1CrB).any (·.zone == .hand p1) &&
    mpFiltP0RejectLand &&
    gMpFiltDone.pending == .none &&
    (gMpFiltDone.followMovedToZone? mpP1CrB (· == .graveyard p1)).isSome &&
    (gMpFiltDone.followMovedToZone? mpP0CrD (· == .graveyard p0)).isSome &&
    (gMpFiltDone.player p2).hand.size == 1
  mustHold "p14_multiPlayerDiscard" mpFiltDiscOk &&
  mustHold "p14.replay" (replayOk #[gMpFiltDone])

#guard
  let gMpRng0 :=
    insertObject (insertObject
      (insertObject (insertObject
        (insertObject (insertObject g3Ap1 landA p1 (.hand p1)) crA p1 (.hand p1))
        landA p2 (.hand p2)) crB p2 (.hand p2))
      landA p0 (.hand p0)) crC p0 (.hand p0)
  let mrP2CrB := (gMpRng0.player p2).hand[1]!
  let mrP0Land := (gMpRng0.player p0).hand[0]!
  let mrP0CrC := (gMpRng0.player p0).hand[1]!
  let mpRngDiscEff : Effect := {
    body := .moveZone (.inZones (.handOf .eachPlayer) .anyObject) .graveyard .discard
      { choice? := some { chooser := .player .eachPlayer, count := .upTo (.const 2) } }
  }
  let gMpRngP1 := gMpRng0.applyEffect p0 mpRngDiscEff #[]
  let gMpRngP2 := mustApply gMpRngP1 p1 .decline
  let gMpRngP0 := mustApply gMpRngP2 p2 (.discard mrP2CrB)
  let gMpRngDone := mustApply gMpRngP0 p0 (.choosePermanents #[mrP0Land, mrP0CrC])
  let mpRngDiscOk :=
    (match gMpRngP1.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p1 && spec.policy == .range 0 2 true
     | _ => false) &&
    (match gMpRngP2.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p2 && spec.policy == .range 0 2 true
     | _ => false) &&
    (match gMpRngP0.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.policy == .range 0 2 true
     | _ => false) &&
    (gMpRngP0.findObject? mrP2CrB).any (·.zone == .hand p2) &&
    gMpRngDone.pending == .none &&
    (gMpRngDone.player p1).hand.size == 2 &&
    (gMpRngDone.player p2).hand.size == 1 &&
    (gMpRngDone.followMovedToZone? mrP2CrB (· == .graveyard p2)).isSome &&
    (gMpRngDone.player p0).hand.isEmpty &&
    (gMpRngDone.followMovedToZone? mrP0Land (· == .graveyard p0)).isSome &&
    (gMpRngDone.followMovedToZone? mrP0CrC (· == .graveyard p0)).isSome
  mustHold "p14_multiPlayerDiscard" mpRngDiscOk &&
  mustHold "p14.replay" (replayOk #[gMpRngDone])

#guard
  -- 4a. Live `altCountIf?` trigger bounds (*Captain James T. Kirk*).
  let kirkAb := captainJamesTKirk.triggeredAbilities[0]!
  let gKirkFull0 := insertObject (addPermanent g0 captainJamesTKirk p0 p0) landA p0 (.hand p0)
  let kirkFullSrc := (gKirkFull0.permanentsOf p0).find? (·.name == captainJamesTKirk.name) |>.get!
  let gKirkFullP := gKirkFull0.putTriggeredAbilityOnStack p0 kirkFullSrc kirkAb "enters" (eventCause := some testCause)
  let gKirkFullM1 := mustApply gKirkFullP p0 (.chooseMode 1)
  let gKirkFullRes := gKirkFullM1.resolveTop
  let kirkFullOk :=
    (match gKirkFullP.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 1 1 #[]) ..)) => who == p0
     | _ => false) &&
    gKirkFullM1.pending == .none &&
    (gKirkFullRes.permanentsOf p0).any (fun o => o.printed.isToken && o.name == "Officer")
  let gKirkEmpty0 := addPermanent g0 captainJamesTKirk p0 p0
  let kirkEmptySrc := (gKirkEmpty0.permanentsOf p0).find? (·.name == captainJamesTKirk.name) |>.get!
  let gKirkEmptyP := gKirkEmpty0.putTriggeredAbilityOnStack p0 kirkEmptySrc kirkAb "enters" (eventCause := some testCause)
  let kirkEmptyRejectDecl0 := !(gKirkEmptyP.apply p0 .decline).isOk
  let gKirkEmptyM2 := mustApply gKirkEmptyP p0 (.chooseMode 2)
  let gKirkEmptyDecl1 := mustApply gKirkEmptyM2 p0 .decline
  let gKirkEmptyAll3 := mustApply (mustApply gKirkEmptyM2 p0 (.chooseMode 1)) p0 (.chooseMode 0)
  let gKirkEmptyRes := gKirkEmptyAll3.resolveTop
  let kirkEmptyOk :=
    (match gKirkEmptyP.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 1 3 #[]) ..)) => who == p0
     | _ => false) &&
    kirkEmptyRejectDecl0 &&
    (match gKirkEmptyM2.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 1 3 #[2]) ..)) => who == p0
     | _ => false) &&
    gKirkEmptyDecl1.pending == .none &&
    gKirkEmptyAll3.pending == .none &&
    (gKirkEmptyRes.player p0).hand.size == 1 &&
    (gKirkEmptyRes.permanentsOf p0).any (fun o =>
      o.printed.isToken && o.name == "Officer" && gKirkEmptyRes.power o == 2 && gKirkEmptyRes.toughness o == 1) &&
    (gKirkEmptyRes.permanentsOf p0).any (fun o =>
      o.name == captainJamesTKirk.name && gKirkEmptyRes.power o == 3 && gKirkEmptyRes.toughness o == 2)
  mustHold "p14_modalTriggersKirk" (kirkFullOk && kirkEmptyOk) &&
  mustHold "p14.replay" (replayOk #[gKirkFullRes, gKirkEmptyDecl1, gKirkEmptyRes])

#guard
  -- 4b. Constant-range `0..2` trigger & up-to `.chosenX` / `.eventAmount` parity under unified `(0, cap)`.
  let upTo2Ab : TriggeredAbility := TriggeredAbility.mkModal .thisEnters #[
    { body := Instruction.gainLifeFixed 2 },
    { body := Instruction.drawFixed 1 }
  ] (minModes := .const 0) (maxModes := .const 2)
  let gRng02Src0 := addPermanent g0 crA p0 p0
  let rng02Src := (gRng02Src0.permanentsOf p0).find? (·.name == crA.name) |>.get!
  let gRng02P := gRng02Src0.putTriggeredAbilityOnStack p0 rng02Src upTo2Ab "enters" (eventCause := some testCause)
  let gRng02Decl0 := mustApply gRng02P p0 .decline
  let gRng02M0 := mustApply gRng02P p0 (.chooseMode 0)
  let gRng02Decl1 := mustApply gRng02M0 p0 .decline
  let gRng02Both := mustApply gRng02M0 p0 (.chooseMode 1)
  let gRng02Res := gRng02Both.resolveTop
  let rng02Ok :=
    (match gRng02P.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => who == p0
     | _ => false) &&
    gRng02Decl0.pending == .none &&
    (gRng02Decl0.stack.back?.any fun se => se.targetsAnnounced && (gRng02Decl0.chosenModesOf (gRng02Decl0.object! se.objectId)).isEmpty) &&
    (match gRng02M0.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[0]) ..)) => who == p0
     | _ => false) &&
    gRng02Decl1.pending == .none &&
    gRng02Both.pending == .none &&
    (gRng02Res.player p0).life == (gRng02Src0.player p0).life + 2 &&
    (gRng02Res.player p0).hand.size == 1
  let upToXAb := TriggeredAbility.mkTrigger .thisEnters Effect.enterChooseUpToXModes
  let x2Src := { rng02Src with chosenX := some 2 }
  let gUpToXP := gRng02Src0.putTriggeredAbilityOnStack p0 x2Src upToXAb "enters" (eventCause := some testCause)
  let gUpToXDecl := mustApply gUpToXP p0 .decline
  let gEvtAmtP := gRng02Src0.putReflexiveTrigger p0 (some rng02Src.id)
    { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
    (lastKnownPower := some 2)
  let gEvtAmtDecl := mustApply gEvtAmtP p0 .decline
  let ok :=
    rng02Ok &&
    (match gUpToXP.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => who == p0
     | _ => false) &&
    gUpToXDecl.pending == .none &&
    (match gEvtAmtP.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => who == p0
     | _ => false) &&
    gEvtAmtDecl.pending == .none
  mustHold "p14_modalTriggersRange02" ok &&
  mustHold "p14.replay" (replayOk #[gRng02Decl0, gRng02Decl1, gRng02Res, gUpToXDecl, gEvtAmtDecl])

#guard
  -- 4c. Constant-range `1..2` trigger + leave-revalidation.
  let oneOrBothAb : TriggeredAbility := TriggeredAbility.mkModal .thisEnters #[
    { body := Instruction.gainLifeFixed 2 },
    { targets := .ofDomain (.object .battlefield (.isToken true))
      body := Instruction.destroy (.target 0) }
  ] (minModes := .const 1) (maxModes := .const 2)
  let oneOrBothDef : CardDef := { crA with name := "P14 OneOrBoth", triggeredAbilities := #[oneOrBothAb] }
  let (g12Base, _) := (addPermanent miniThreePlayer oneOrBothDef p0 p0).createOneToken p1
    { bear with name := "P14 P1 Token", isToken := true } (cause := some testCause)
  let src12 := (g12Base.permanentsOf p0).find? (·.name == "P14 OneOrBoth") |>.get!
  let g12P := g12Base.putTriggeredAbilityOnStack p0 src12 oneOrBothAb "enters" (eventCause := some testCause)
  let obj12Id := g12P.stack.back!.objectId
  let rng12RejectDecl0 := !(g12P.apply p0 .decline).isOk
  let g12Picked0 := mustApply g12P p0 (.chooseMode 0)
  let g12FinAfterLeave := g12Picked0.concede p1
  let g12Picked1 := mustApply g12P p0 (.chooseMode 1)
  let g12ReopenAfterLeave := g12Picked1.concede p1
  let rng12ReopenRejectDecl := !(g12ReopenAfterLeave.apply p0 .decline).isOk
  let g12ReopenDone := mustApply g12ReopenAfterLeave p0 (.chooseMode 0)
  let rng12LeaveOk :=
    (match g12P.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger oid 1 2 #[]) ..)) => who == p0 && oid == obj12Id
     | _ => false) &&
    rng12RejectDecl0 &&
    g12FinAfterLeave.pending == .none &&
    (g12FinAfterLeave.stack.find? (·.objectId == obj12Id)).any (·.targetsAnnounced) &&
    g12FinAfterLeave.chosenModesOf (g12FinAfterLeave.object! obj12Id) == #[0] &&
    (match g12ReopenAfterLeave.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger oid 1 2 #[]) ..)) => who == p0 && oid == obj12Id
     | _ => false) &&
    rng12ReopenRejectDecl &&
    g12ReopenDone.pending == .none &&
    g12ReopenDone.chosenModesOf (g12ReopenDone.object! obj12Id) == #[0]
  mustHold "p14_modalTriggersRange12Leave" rng12LeaveOk &&
  mustHold "p14.replay" (replayOk #[g12FinAfterLeave, g12ReopenDone])

#guard
  let gNiv0 := addPermanent gExactLife2 nivMizzetGhostCounsel p0 p0
  let nivId := (gNiv0.permanentsOf p0).find? (·.name == nivMizzetGhostCounsel.name) |>.get!.id
  let nivAb := nivMizzetGhostCounsel.triggeredAbilities[0]!
  let gNivP := gNiv0.applyTriggeredAbility p0 nivAb (some nivId) #[] #[] (some 2)
  let gNivDecl := mustApply gNivP p0 .decline
  let gNivAcc := mustApply gNivP p0 .accept
  let gNivCantChange := (gNiv0.createEffect (.lifeCantChange p0) (cause := some testCause)).applyTriggeredAbility
    p0 nivAb (some nivId) #[] #[] (some 2)
  let nivExactLifeOk :=
    (match gNivP.pending with
     | .resolutionChoice who (.chooseBool _ (some { items := #[.payLife (.const 2)], .. }) ..) => who == p0
     | _ => false) &&
    gNivDecl.pending == .none && (gNivDecl.player p0).life == 2 && (gNivDecl.player p0).hand.isEmpty &&
    gNivAcc.pending == .none && (gNivAcc.player p0).life == 0 && (gNivAcc.player p0).hand.size == 2 &&
    gNivCantChange.pending == .none && (gNivCantChange.player p0).life == 2 && (gNivCantChange.player p0).hand.isEmpty
  mustHold "p14_nivExactLife" nivExactLifeOk &&
  mustHold "p14.replay" (replayOk #[gNivDecl]) &&
  mustHold "p14.replay" (replayOk #[gNivAcc]) &&
  mustHold "p14.replay" (replayOk #[gNivCantChange])

#guard
  let payLifeSeqEff : Effect := {
    body := .seq #[
      .optional .you (some { items := #[.payLife (.const 2)] }) (Instruction.drawFixed 1) (Instruction.gainLifeFixed 4),
      Instruction.gainLifeFixed 1
    ]
  }
  let gPlSeqP := gExactLife2.applyEffect p0 payLifeSeqEff #[]
  let gPlSeqAcc := mustApply gPlSeqP p0 .accept
  let gPlSeqDecl := mustApply gPlSeqP p0 .decline
  let gPlSeqUnpay := (g0.loseLife p0 19 (cause := some testCause)).applyEffect p0 payLifeSeqEff #[]
  let payLifeOnNoSeqOk :=
    gPlSeqAcc.pending == .none && (gPlSeqAcc.player p0).life == 1 && (gPlSeqAcc.player p0).hand.size == 1 &&
    gPlSeqDecl.pending == .none && (gPlSeqDecl.player p0).life == 7 && (gPlSeqDecl.player p0).hand.isEmpty &&
    gPlSeqUnpay.pending == .none && (gPlSeqUnpay.player p0).life == 6 && (gPlSeqUnpay.player p0).hand.isEmpty
  mustHold "p14_payLifeOnNoSeq" payLifeOnNoSeqOk &&
  mustHold "p14.replay" (replayOk #[gPlSeqAcc]) &&
  mustHold "p14.replay" (replayOk #[gPlSeqDecl]) &&
  mustHold "p14.replay" (replayOk #[gPlSeqUnpay])

#guard
  -- Continuation-preserving *The Kingpin of Crime* at exact 2 life with trailing `.seq` `gainLifeFixed 3`.
  let gKp0 := addPermanent gExactLife2 theKingpinOfCrime p0 p0
  let kpId := (gKp0.permanentsOf p0).find? (·.name == theKingpinOfCrime.name) |>.get!.id
  let kpSeqEff : Effect := {
    body := .seq #[theKingpinOfCrime.triggeredAbilities[0]!.effect.body, Instruction.gainLifeFixed 3]
  }
  let gKpP := gKp0.applyUnifiedAbility p0 kpSeqEff #[] (some kpId)
  let gKpAcc := mustApply gKpP p0 .accept
  let gKpDecl := mustApply gKpP p0 .decline
  let kingpinSeqOk :=
    (match gKpP.pending with | .resolutionChoice who (.chooseBool ..) => who == p0 | _ => false) &&
    gKpAcc.pending == .none && (gKpAcc.player p0).life == 3 &&
    gKpAcc.assignCombatDamageEqualToughness == some p0 &&
    gKpDecl.pending == .none && (gKpDecl.player p0).life == 5 &&
    gKpDecl.assignCombatDamageEqualToughness == none &&
    gKpDecl.log.any (fun s => mentions s "wasn't paid")
  mustHold "p14_kingpinSeq" kingpinSeqOk &&
  mustHold "p14.replay" (replayOk #[gKpAcc]) &&
  mustHold "p14.replay" (replayOk #[gKpDecl])

#guard
  -- Continuation-preserving *Daredevil* (both live parsed trigger and builder `youAttackingExileTopHeroPump`),
  -- custom non-Daredevil Hero top-exile, and non-Hero Villain top-exile.
  let gDd0 := insertObject (addPermanent g0 daredevilManWithoutFear p0 p0) heroCard p0 (.library p0)
  let ddId := (gDd0.permanentsOf p0).find? (·.name == daredevilManWithoutFear.name) |>.get!.id
  let ddParsedSeqEff : Effect := {
    body := .seq #[daredevilManWithoutFear.triggeredAbilities[0]!.effect.body, Instruction.gainLifeFixed 3]
  }
  let gDdParsedP := gDd0.applyUnifiedAbility p0 ddParsedSeqEff #[] (some ddId)
  let gDdParsedAcc := mustApply gDdParsedP p0 .accept
  let gDdParsedDecl := mustApply gDdParsedP p0 .decline
  let ddSeqEff : Effect := {
    body := .seq #[Effect.youAttackingExileTopHeroPump.body, Instruction.gainLifeFixed 3]
  }
  let gDdP := gDd0.applyUnifiedAbility p0 ddSeqEff #[] (some ddId)
  let gDdAcc := mustApply gDdP p0 .accept
  let gDdDecl := mustApply gDdP p0 .decline
  let daredevilSeqOk :=
    (match gDdParsedP.pending with | .resolutionChoice who (.chooseBool _ none 1 ..) => who == p0 | _ => false) &&
    gDdParsedAcc.pending == .none &&
    (gDdParsedAcc.player p0).life == (gDd0.player p0).life + 3 &&
    gDdParsedAcc.pumpOf (gDdParsedAcc.object! ddId) == (2, 1) &&
    (gDdParsedAcc.objects.find? (fun o => o.zone == .exile && o.name == heroCard.name)).any (gDdParsedAcc.mayPlayFromExile p0) &&
    gDdParsedDecl.pending == .none &&
    (gDdParsedDecl.player p0).life == (gDd0.player p0).life + 3 &&
    gDdParsedDecl.pumpOf (gDdParsedDecl.object! ddId) == (0, 0) &&
    (match gDdP.pending with | .resolutionChoice who (.chooseBool _ none 1 .accept ..) => who == p0 | _ => false) &&
    gDdAcc.pending == .none &&
    (gDdAcc.player p0).life == (gDd0.player p0).life + 3 &&
    gDdAcc.pumpOf (gDdAcc.object! ddId) == (2, 1) &&
    (gDdAcc.objects.find? (fun o => o.zone == .exile && o.name == heroCard.name)).any (gDdAcc.mayPlayFromExile p0) &&
    gDdDecl.pending == .none &&
    (gDdDecl.player p0).life == (gDd0.player p0).life + 3 &&
    gDdDecl.pumpOf (gDdDecl.object! ddId) == (0, 0) &&
    gDdDecl.log.any (fun s => mentions s "doesn't exile the top card")
  mustHold "p14_daredevilSeq" daredevilSeqOk &&
  mustHold "p14.replay" (replayOk #[gDdParsedAcc]) &&
  mustHold "p14.replay" (replayOk #[gDdParsedDecl]) &&
  mustHold "p14.replay" (replayOk #[gDdAcc]) &&
  mustHold "p14.replay" (replayOk #[gDdDecl])

#guard
  let villainCard : CardDef := creature "P14 Villain Card" (ManaCost.ofGeneric 2) #[.villain] 2 2
  let customHeroExileEff : Effect := {
    body := .seq #[
      .optional .you none
        (.bind ⟨0⟩
          (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile
            { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } })
          (.ifCond (.exists (.filter (.stepObjects ⟨0⟩) (.hasSubtype (.literal .hero))))
            (Instruction.pumpFixed .this 3 3)
            .noop))
        (Instruction.gainLifeFixed 2),
      Instruction.gainLifeFixed 1
    ]
  }
  let gCustHero0 := insertObject (addPermanent g0 crA p0 p0) heroCard p0 (.library p0)
  let custHeroSrc := (gCustHero0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let gCustHeroP := gCustHero0.applyUnifiedAbility p0 customHeroExileEff #[] (some custHeroSrc)
  let gCustHeroAcc := mustApply gCustHeroP p0 .accept
  let gCustHeroDecl := mustApply gCustHeroP p0 .decline
  let customHeroOk :=
    gCustHeroAcc.pending == .none &&
    gCustHeroAcc.pumpOf (gCustHeroAcc.object! custHeroSrc) == (3, 3) &&
    (gCustHeroAcc.player p0).life == (gCustHero0.player p0).life + 1 &&
    gCustHeroDecl.pending == .none &&
    (gCustHeroDecl.player p0).life == (gCustHero0.player p0).life + 3
  let villainExileEff : Effect := {
    body := .seq #[
      .optional .you none
        (.bind ⟨0⟩
          (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile
            { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } })
          (.ifCond (.exists (.filter (.stepObjects ⟨0⟩) (.hasSubtype (.literal .villain))))
            (Instruction.pumpFixed .this 3 3)
            .noop))
        .noop,
      Instruction.gainLifeFixed 1
    ]
  }
  let gVil0 := insertObject (addPermanent g0 crA p0 p0) villainCard p0 (.library p0)
  let vilSrc := (gVil0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let gVilP := gVil0.applyUnifiedAbility p0 villainExileEff #[] (some vilSrc)
  let gVilAcc := mustApply gVilP p0 .accept
  let villainExileOk :=
    (match gVilP.pending with
     | .resolutionChoice who (.chooseBool _ none 1 _ _ _ guard) => who == p0 && guard.declineLog?.isNone
     | _ => false) &&
    gVilAcc.pending == .none &&
    gVilAcc.pumpOf (gVilAcc.object! vilSrc) == (3, 3) &&
    (gVilAcc.player p0).life == (gVil0.player p0).life + 1
  mustHold "p14_customHero" customHeroOk &&
  mustHold "p14.replay" (replayOk #[gCustHeroAcc]) &&
  mustHold "p14.replay" (replayOk #[gCustHeroDecl]) &&
  mustHold "p14_villainExile" villainExileOk &&
  mustHold "p14.replay" (replayOk #[gVilAcc])

#guard
  -- 6. Non-Jace `.unlessPays .activePlayer` (runs on active team, preserves `ctx.targets`, formats `{R}`),
  --    colored-cost `.unlessPays` (`{1}{U}`), and Jace parity without clobbering `ctx.targets`.
  let redCost : CostSpec := { items := #[.mana (ManaCost.ofColor .red)] }
  let nonJaceUnlessEff : Effect := {
    targets := .opponent
    body := .seq #[
      .unlessPays .activePlayer redCost (Instruction.drawFixed 1),
      Instruction.loseLifeFixed 2 (.target 0)
    ]
  }
  let gNj0 := g0.addMana p0 (.colored .red) 1 (cause := some testCause)
  let gNjP := gNj0.applyEffect p0 nonJaceUnlessEff #[.player p1]
  let gNjDecl := mustApply gNjP p0 .decline
  let gNjPay := mustApply gNjP p0 .accept
  let nonJaceUnlessOk :=
    gNj0.activePlayer == p0 &&
    (match gNjP.pending with
     | .resolutionChoice who (.chooseBool prompt ..) =>
       who == p0 && mentions prompt "{R}" && !mentions prompt "Jace" && !mentions prompt "{0}"
     | _ => false) &&
    gNjDecl.pending == .none && (gNjDecl.player p0).hand.size == 1 &&
    (gNjDecl.player p1).life == (gNj0.player p1).life - 2 &&
    gNjPay.pending == .none && (gNjPay.player p0).hand.isEmpty &&
    (gNjPay.player p1).life == (gNj0.player p1).life - 2
  let oneBlueCost : CostSpec := { items := #[.mana { symbols := #[.generic 1, .colored .blue] }] }
  let coloredUnlessEff : Effect := {
    targets := .opponent
    body := .unlessPays (.target 0) oneBlueCost (Instruction.drawFixed 1)
  }
  let gCol0 := (g0.addMana p1 .colorless 1 (cause := some testCause)).addMana p1 (.colored .blue) 1 (cause := some testCause)
  let gColP := gCol0.applyEffect p0 coloredUnlessEff #[.player p1]
  let gColPay := mustApply gColP p1 .accept
  let coloredUnlessOk :=
    (match gColP.pending with
     | .resolutionChoice who (.chooseBool prompt ..) =>
       who == p1 && mentions prompt "{1}{U}" && !mentions prompt "{0}"
     | _ => false) &&
    gColPay.pending == .none && (gColPay.player p0).hand.isEmpty
  mustHold "p14_unlessPays" nonJaceUnlessOk &&
  mustHold "p14.replay" (replayOk #[gNjDecl]) &&
  mustHold "p14.replay" (replayOk #[gNjPay]) &&
  mustHold "p14_unlessPays" coloredUnlessOk &&
  mustHold "p14.replay" (replayOk #[gColPay])

#guard
  let jaceAb := jaceMultiverseArchitect.triggeredAbilities[0]!
  let gJaceSame0 := addPermanent g0 jaceMultiverseArchitect p0 p0
  let jaceSameId := (gJaceSame0.permanentsOf p0).find? (·.name == jaceMultiverseArchitect.name) |>.get!.id
  let gJaceSameTurn := gJaceSame0.recordPutCounters jaceSameId .loyalty 4 (some p0) (cause := some testCause)
  let gJaceSkipped := gJaceSameTurn.applyTriggeredAbility p0 jaceAb (some jaceSameId)
  let gJaceOpp0 := addPermanent g0.startNextTurnAndBegin jaceMultiverseArchitect p0 p0
  let jaceOppId := (gJaceOpp0.permanentsOf p0).find? (·.name == jaceMultiverseArchitect.name) |>.get!.id
  let gJaceOppTurn0 := gJaceOpp0.recordPutCounters jaceOppId .loyalty 4 (some p0) (cause := some testCause)
  let jaceSeqEff : Effect := {
    targets := .opponent
    body := .seq #[jaceAb.effect.body, Instruction.loseLifeFixed 2 (.target 0)]
  }
  let gJaceP := gJaceOppTurn0.applyUnifiedAbility p0 jaceSeqEff #[.player p1] (some jaceOppId)
  let gJaceDecl := mustApply gJaceP p1 .decline
  let jaceParityOk :=
    gJaceSkipped.pending == .none &&
    !gJaceSkipped.cantAttackJace p0 (gJaceSkipped.object! jaceSameId) &&
    (match gJaceP.pending with
     | .resolutionChoice who (.chooseBool prompt ..) =>
       who == p1 && mentions prompt "{2}" && mentions prompt "Jace"
     | _ => false) &&
    gJaceDecl.pending == .none &&
    gJaceDecl.cantAttackJace p1 (gJaceDecl.object! jaceOppId) &&
    (gJaceDecl.player p1).life == (gJaceOppTurn0.player p1).life - 2
  mustHold "p14_unlessPays" jaceParityOk &&
  mustHold "p14.replay" (replayOk #[gJaceSkipped]) &&
  mustHold "p14.replay" (replayOk #[gJaceDecl])

#guard
  -- 7. Non-misattributed intervening-if failure logs.
  let falseCond : Condition := .cmp .ge (.playerMetric .life .you) (.const 100)
  let gIfBear0 := addPermanent g0 bear p0 p0
  let ifBearId := (gIfBear0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gIfIron0 := addPermanent g0 ironManMasterOfMachines p0 p0
  let ifIronId := (gIfIron0.permanentsOf p0).find? (·.name == ironManMasterOfMachines.name) |>.get!.id
  let gIfTorch0 := addPermanent g0 humanTorchJohnnyStorm p0 p0
  let ifTorchId := (gIfTorch0.permanentsOf p0).find? (·.name == humanTorchJohnnyStorm.name) |>.get!.id
  let gIfWhip0 := addPermanent g0 whiplashVengefulEngineer p0 p0
  let ifWhipId := (gIfWhip0.permanentsOf p0).find? (·.name == whiplashVengefulEngineer.name) |>.get!.id
  let unrelatedDrawAb : TriggeredAbility :=
    { TriggeredAbility.mkTrigger .thisEnters (Effect.draw 1) with interveningIf? := some falseCond }
  let unrelatedDmgAb : TriggeredAbility :=
    { TriggeredAbility.mkTrigger .thisEnters { targets := .player, body := Instruction.dealDamageFixed (.players (.target 0)) 1 } with
      interveningIf? := some falseCond }
  let gIfUnrelDraw := gIfBear0.applyTriggeredAbility p0 unrelatedDrawAb (some ifBearId)
  let gIfUnrelDmg := gIfBear0.applyTriggeredAbility p0 unrelatedDmgAb (some ifBearId) #[.player p1]
  let gIfIron := gIfIron0.applyTriggeredAbility p0 ironManMasterOfMachines.triggeredAbilities[0]! (some ifIronId)
  let gIfTorch := gIfTorch0.applyTriggeredAbility p0 humanTorchJohnnyStorm.triggeredAbilities[0]! (some ifTorchId) #[.player p1]
  let gIfWhip := gIfWhip0.applyTriggeredAbility p0 whiplashVengefulEngineer.triggeredAbilities[0]! (some ifWhipId)
  let interveningIfLogsOk :=
    gIfUnrelDraw.log.any (fun s => mentions s "Event Bear's ability has no effect") &&
    !gIfUnrelDraw.log.any (fun s => mentions s "Iron Man") &&
    gIfUnrelDmg.log.any (fun s => mentions s "Event Bear's ability has no effect") &&
    !gIfUnrelDmg.log.any (fun s => mentions s "Human Torch") &&
    gIfIron.log.any (fun s => mentions s "No artifact entered under your control this turn" && mentions s "Iron Man, Master of Machines") &&
    gIfTorch.log.any (fun s => mentions s "Human Torch, Johnny Storm's ability has no effect") &&
    gIfWhip.log.any (fun s => mentions s "Whiplash, Vengeful Engineer isn't equipped")
  mustHold "p14_interveningIfLogs" interveningIfLogsOk &&
  mustHold "p14.replay" (replayOk #[gIfUnrelDraw]) &&
  mustHold "p14.replay" (replayOk #[gIfUnrelDmg]) &&
  mustHold "p14.replay" (replayOk #[gIfIron]) &&
  mustHold "p14.replay" (replayOk #[gIfTorch]) &&
  mustHold "p14.replay" (replayOk #[gIfWhip])

end Part28bG3


end Phase14Regressions

/-!
## Phase 15 — Interactive Library Inspection / Hand Reveal & Residual Interpreter Shortcut Regressions

Verifies Defect #17 (interactive *Pattern Buffer Preservation*, *Satyr Wayfinder*, *Herald's Horn*,
mandatory *Hoshi Sato, Exolinguist*, *Hit It!*, *Branching Timeline* take-all parity, multiplayer
*Gift of Perfection*, interactive 2-player & 3-player *Fact or Fiction*, interactive `.reveal`
selection + bound discard on *Klaw, Sonic Subjugator* and filtered `.reveal`) and Defect #18
(`ctx`/`.bind`-preserving `isSacEachCreature` / `isNontokenSacEach` & multi-count/filtered
`.forEach` sacrifice, guarded `isSingleDiscardDraw`, `ctx`-preserving villain connive, and
source-attributed `.ifCond` logs), plus `replayOk` determinism.
-/
section Phase15Regressions

namespace Part28bG4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g0 := emptyHand miniAfterDraw p0

private def g3 := emptyHand miniThreePlayer p0

private def landA : CardDef := { name := "P15 Land A", types := #[.land], subtypes := #[.forest] }

private def landB : CardDef := { name := "P15 Land B", types := #[.land], subtypes := #[.island] }

private def crGreen : CardDef := {
  name := "P15 Green Bear", manaCost := ManaCost.ofColor .green,
  types := #[.creature], subtypes := #[.bear], power := some (.fixed 2), toughness := some (.fixed 2)
}

private def crRed : CardDef := {
  name := "P15 Red Ogre", manaCost := ManaCost.ofColor .red,
  types := #[.creature], subtypes := #[.ogre], power := some (.fixed 3), toughness := some (.fixed 3)
}

private def crVillain : CardDef := {
  name := "P15 Villain", manaCost := ManaCost.ofColor .black,
  types := #[.creature], subtypes := #[.villain], power := some (.fixed 2), toughness := some (.fixed 2)
}

private def instA : CardDef := { name := "P15 Instant A", manaCost := ManaCost.ofColor .red, types := #[.instant] }

private def instB : CardDef := { name := "P15 Instant B", manaCost := ManaCost.ofColor .blue, types := #[.instant] }

private def revealedIdsSince (g : Game) (startIdx : Nat) : Array ObjectId :=
  (g.events.extract startIdx g.events.size).foldl (fun acc e =>
    match e.change with
    | .rules (.player (.revealed _ ids)) => acc ++ ids
    | _ => acc) #[]

private def hasRevealEventSince (g : Game) (startIdx : Nat) : Bool :=
  !(revealedIdsSince g startIdx).isEmpty

#guard
  -- 1. Interactive *Pattern Buffer Preservation*: mandatory 1-of-2 pick, rejects decline,
  --    emits no `GameEvent.revealed`, sends the unchosen card to graveyard.
  let gPbp0 := insertObject (insertObject g0 landA p0 (.library p0)) landB p0 (.library p0)
  let pbpIdx := gPbp0.events.size
  let pbpTop1 := (gPbp0.player p0).library.back!
  let pbpTop2 := (gPbp0.player p0).library[(gPbp0.player p0).library.size - 2]!
  let gPbpP := gPbp0.applyEffect p0 patternBufferPreservation.spellEffect.get! #[]
  let pbpRejectsDecline := !(gPbpP.applyAction p0 .decline).isOk
  let gPbpDone := mustApply gPbpP p0 (.choosePermanents #[pbpTop2])
  let patternBufferOk :=
    (match gPbpP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.policy == .range 1 1 false
     | _ => false) &&
    pbpRejectsDecline &&
    !hasRevealEventSince gPbpP pbpIdx &&
    gPbpDone.pending == .none &&
    !hasRevealEventSince gPbpDone pbpIdx &&
    (gPbpDone.followMovedToZone? pbpTop2 (· == .hand p0)).isSome &&
    (gPbpDone.followMovedToZone? pbpTop1 (· == .graveyard p0)).isSome
  mustHold "p15_patternBuffer" patternBufferOk &&
  mustHold "p15.replay" (replayOk #[gPbpP]) &&
  mustHold "p15.replay" (replayOk #[gPbpDone])

#guard
  -- 2. Interactive *Satyr Wayfinder*: reveals top 4, prompts optional land pick,
  --    choosing land puts it to hand + rest to graveyard; declining puts all 4 to graveyard.
  let gSw0 :=
    insertObject (insertObject (insertObject (insertObject g0 instA p0 (.library p0)) landA p0 (.library p0))
      instB p0 (.library p0)) landB p0 (.library p0)
  let swIdx := gSw0.events.size
  let swGy0 := (gSw0.player p0).graveyard.size
  let gSwP := gSw0.applyTriggeredAbility p0 satyrWayfinder.triggeredAbilities[0]! none
  let swLands :=
    match gSwP.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let gSwTake := mustApply gSwP p0 (.choosePermanents #[swLands[0]!])
  let gSwDecl := mustApply gSwP p0 .decline
  let satyrWayfinderOk :=
    (match gSwP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.policy == .range 0 1 true
     | _ => false) &&
    hasRevealEventSince gSwP swIdx &&
    gSwTake.pending == .none &&
    (gSwTake.player p0).hand.size == 1 &&
    (gSwTake.followMovedToZone? swLands[0]! (· == .hand p0)).isSome &&
    (gSwTake.player p0).graveyard.size == swGy0 + 3 &&
    gSwDecl.pending == .none &&
    (gSwDecl.player p0).hand.isEmpty &&
    (gSwDecl.player p0).graveyard.size == swGy0 + 4
  mustHold "p15_satyrWayfinder" satyrWayfinderOk &&
  mustHold "p15.replay" (replayOk #[gSwTake]) &&
  mustHold "p15.replay" (replayOk #[gSwDecl])

#guard
  -- 3. Interactive *Herald's Horn*: matching top card prompts reveal+take vs decline;
  --    non-matching top card does not prompt.
  let gHhBase := insertObject g0 heraldsHorn p0 .battlefield (some p0) { chosenCreatureType := some .bear }
  let hhId := (gHhBase.permanentsOf p0).find? (·.name == heraldsHorn.name) |>.get!.id
  let hhAb := heraldsHorn.triggeredAbilities[0]!
  let gHhMatch0 := insertObject gHhBase crGreen p0 (.library p0)
  let hhMatchTop := (gHhMatch0.player p0).library.back!
  let hhMatchIdx := gHhMatch0.events.size
  let gHhMatchP := gHhMatch0.applyTriggeredAbility p0 hhAb (some hhId)
  let gHhMatchTake := mustApply gHhMatchP p0 (.choosePermanents #[hhMatchTop])
  let gHhMatchDecl := mustApply gHhMatchP p0 .decline
  let gHhMiss0 := insertObject gHhBase crRed p0 (.library p0)
  let hhMissTop := (gHhMiss0.player p0).library.back!
  let gHhMiss := gHhMiss0.applyTriggeredAbility p0 hhAb (some hhId)
  let heraldsHornOk :=
    (match gHhMatchP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[hhMatchTop] && spec.policy == .range 0 1 true
     | _ => false) &&
    !hasRevealEventSince gHhMatchP hhMatchIdx &&
    gHhMatchTake.pending == .none &&
    hasRevealEventSince gHhMatchTake hhMatchIdx &&
    (gHhMatchTake.followMovedToZone? hhMatchTop (· == .hand p0)).isSome &&
    gHhMatchDecl.pending == .none &&
    !hasRevealEventSince gHhMatchDecl hhMatchIdx &&
    (gHhMatchDecl.player p0).library.back? == some hhMatchTop &&
    gHhMiss.pending == .none &&
    (gHhMiss.player p0).library.back? == some hhMissTop
  mustHold "p15_heraldsHorn" heraldsHornOk &&
  mustHold "p15.replay" (replayOk #[gHhMatchTake]) &&
  mustHold "p15.replay" (replayOk #[gHhMatchDecl]) &&
  mustHold "p15.replay" (replayOk #[gHhMiss])

#guard
  -- 4. Mandatory *Hoshi Sato, Exolinguist*: rejects decline, emits no `GameEvent.revealed`.
  let gHoshi0 :=
    insertObject (insertObject (addPermanent g0 hoshiSatoExolinguist p0 p0) landA p0 (.library p0)) landB p0 (.library p0)
  let hoshiId := (gHoshi0.permanentsOf p0).find? (·.name == hoshiSatoExolinguist.name) |>.get!.id
  let hoshiIdx := gHoshi0.events.size
  let hoshiTop1 := (gHoshi0.player p0).library.back!
  let hoshiTop2 := (gHoshi0.player p0).library[(gHoshi0.player p0).library.size - 2]!
  let gHoshiP := gHoshi0.applyTriggeredAbility p0 hoshiSatoExolinguist.triggeredAbilities[0]! (some hoshiId)
  let hoshiRejectsDecline := !(gHoshiP.applyAction p0 .decline).isOk
  let gHoshiDone := mustApply gHoshiP p0 (.choosePermanents #[hoshiTop2])
  let hoshiOk :=
    (match gHoshiP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.policy == .range 1 1 false
     | _ => false) &&
    hoshiRejectsDecline &&
    !hasRevealEventSince gHoshiP hoshiIdx &&
    gHoshiDone.pending == .none &&
    !hasRevealEventSince gHoshiDone hoshiIdx &&
    (gHoshiDone.followMovedToZone? hoshiTop2 (· == .hand p0)).isSome &&
    (gHoshiDone.followMovedToZone? hoshiTop1 (· == .library p0)).isSome
  -- 5. Interactive *Hit It!*: rejects decline, puts chosen land onto battlefield TAPPED
  --    (not graveyard), and puts the other 4 cards into graveyard.
  let gHit0 :=
    insertObject (insertObject (insertObject (insertObject (insertObject
      (addPermanent g0 hitIt p0 p0) instA p0 (.library p0)) landA p0 (.library p0))
      instB p0 (.library p0)) landB p0 (.library p0)) instA p0 (.library p0)
  let hitId := (gHit0.permanentsOf p0).find? (·.name == hitIt.name) |>.get!.id
  let hitGy0 := (gHit0.player p0).graveyard.size
  let gHitP := gHit0.applyTriggeredAbility p0 hitIt.triggeredAbilities[0]! (some hitId)
  let hitLands :=
    match gHitP.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let hitRejectsDecline := !(gHitP.applyAction p0 .decline).isOk
  let gHitDone := mustApply gHitP p0 (.choosePermanents #[hitLands[0]!])
  let hitLandOnBf? := gHitDone.followMovedToZone? hitLands[0]! (· == .battlefield)
  let hitItOk :=
    (match gHitP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.policy == .range 1 1 false
     | _ => false) &&
    hitRejectsDecline &&
    gHitDone.pending == .none &&
    hitLandOnBf?.any (fun o => o.status.tapped && gHitDone.isLand o) &&
    (gHitDone.player p0).graveyard.size == hitGy0 + 4
  mustHold "p15_hoshiSato" hoshiOk &&
  mustHold "p15.replay" (replayOk #[gHoshiDone]) &&
  mustHold "p15_hitIt" hitItOk &&
  mustHold "p15.replay" (replayOk #[gHitDone])

#guard
  let landC : CardDef := { name := "P15 Land C", types := #[.land], subtypes := #[.mountain] }
  -- 6. *Branching Timeline* mandatory take-all parity: puts all revealed permanent cards
  --    onto the battlefield tapped without prompting, rest on bottom.
  let gBt0 :=
    insertObject (insertObject (insertObject
      (addPermanent (addPermanent (addPermanent g0 landA p0 p0) landB p0 p0) landC p0 p0)
      instA p0 (.library p0)) crGreen p0 (.library p0)) crRed p0 (.library p0)
  let btInstId := (gBt0.player p0).library[(gBt0.player p0).library.size - 3]!
  let gBtDone := gBt0.applyEffect p0 branchingTimeline.spellEffect.get! #[]
  let btGreen? := (gBtDone.permanentsOf p0).find? (·.name == crGreen.name)
  let btRed? := (gBtDone.permanentsOf p0).find? (·.name == crRed.name)
  let branchingTimelineOk :=
    gBtDone.pending == .none &&
    btGreen?.any (·.status.tapped) &&
    btRed?.any (·.status.tapped) &&
    (gBtDone.followMovedToZone? btInstId (· == .library p0)).isSome
  mustHold "p15_branchingTimeline" branchingTimelineOk &&
  mustHold "p15.replay" (replayOk #[gBtDone])

#guard
  -- 7. Multiplayer *Gift of Perfection*: reveals across both opponents in APNAP order,
  --    prompts on multiple revealed creatures, assimilates chosen creature under controller,
  --    and puts each opponent's remaining revealed cards on bottom of their library.
  let gGop0 :=
    insertObject (insertObject (insertObject (insertObject g3
      crGreen p1 (.library p1)) instA p1 (.library p1))
      crRed p2 (.library p2)) instB p2 (.library p2)
  let p1CrId := (gGop0.player p1).library[(gGop0.player p1).library.size - 2]!
  let p1InstId := (gGop0.player p1).library.back!
  let p2CrId := (gGop0.player p2).library[(gGop0.player p2).library.size - 2]!
  let p2InstId := (gGop0.player p2).library.back!
  let p1Lib0 := (gGop0.player p1).library.size
  let p2Lib0 := (gGop0.player p2).library.size
  let gGopP := gGop0.applyEffect p0 giftOfPerfection.spellEffect.get! #[]
  let gopRejectsDecline := !(gGopP.applyAction p0 .decline).isOk
  let gGopMid := mustApply gGopP p0 (.choosePermanents #[p2CrId])
  let gGopDone := (gGopMid.resolvePendingRandom (Rng.ofSeed 15) (Rng.ofSeed_ne_zero 15)).2
  let gopAssim? := gGopDone.followMovedToZone? p2CrId (· == .battlefield)
  let giftOfPerfectionOk :=
    (match gGopP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[p1CrId, p2CrId] && spec.policy == .range 1 1 false
     | _ => false) &&
    gopRejectsDecline &&
    gGopDone.pending == .none &&
    gopAssim?.any (fun o =>
      gGopDone.controlledBy o p0 &&
      o.status.plusOnePlusOne == 1 &&
      gGopDone.isArtifact o && gGopDone.isCreature o &&
      gGopDone.hasSubtype o .borg && !gGopDone.hasSubtype o .ogre) &&
    (gGopDone.player p1).library.size == p1Lib0 &&
    (gGopDone.followMovedToZone? p1CrId (· == .library p1)).isSome &&
    (gGopDone.followMovedToZone? p1InstId (· == .library p1)).isSome &&
    (gGopDone.player p2).library.size == p2Lib0 - 1 &&
    (gGopDone.followMovedToZone? p2InstId (· == .library p2)).isSome
  mustHold "p15_giftOfPerfection" giftOfPerfectionOk &&
  mustHold "p15.replay" (replayOk #[gGopDone])

#guard
  -- 8. Interactive *Fact or Fiction* (2-player direct opponent split + controller pick;
  --    3-player opponent selection + opponent split + controller pick).
  let gFof2Split := g0.applyEffect p0 factOrFiction.spellEffect.get! #[]
  let fof2Cands :=
    match gFof2Split.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let gFof2Pick := mustApply gFof2Split p1 (.choosePermanents (fof2Cands.extract 0 2))
  let gFof2Acc := mustApply gFof2Pick p0 .accept
  let gFof2Decl := mustApply gFof2Pick p0 .decline
  let gFof3Opp := g3.applyEffect p0 factOrFiction.spellEffect.get! #[]
  let gFof3Split := mustApply gFof3Opp p0 (.chooseMode 1) -- pick p2
  let fof3Cands :=
    match gFof3Split.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let gFof3Pick := mustApply gFof3Split p2 (.choosePermanents (fof3Cands.extract 0 1))
  let gFof3Done := mustApply gFof3Pick p0 .decline -- pick Pile 2 (4 cards)
  let factOrFictionOk :=
    (match gFof2Split.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p1 && spec.candidates.size == 5 && spec.policy == .range 0 5 true
     | _ => false) &&
    (match gFof2Pick.pending with
     | .resolutionChoice who (.chooseBool ..) => who == p0
     | _ => false) &&
    gFof2Acc.pending == .none && (gFof2Acc.player p0).hand.size == 2 && (gFof2Acc.player p0).graveyard.size == 3 &&
    gFof2Decl.pending == .none && (gFof2Decl.player p0).hand.size == 3 && (gFof2Decl.player p0).graveyard.size == 2 &&
    (match gFof3Opp.pending with
     | .resolutionChoice who (.chooseOption (.player ps ..)) => who == p0 && ps == #[p1, p2]
     | _ => false) &&
    (match gFof3Split.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p2 && spec.candidates.size == 5
     | _ => false) &&
    gFof3Done.pending == .none && (gFof3Done.player p0).hand.size == 4 && (gFof3Done.player p0).graveyard.size == 1
  mustHold "p15_factOrFiction" factOrFictionOk &&
  mustHold "p15.replay" (replayOk #[gFof2Acc]) &&
  mustHold "p15.replay" (replayOk #[gFof2Decl]) &&
  mustHold "p15.replay" (replayOk #[gFof3Done])

#guard
  -- 9. Interactive `.reveal` selection + bound discard:
  --    (a) Live *Klaw, Sonic Subjugator* with `hand.size > n`: opponent picks `n` cards without
  --        revealing unchosen hand cards, then controller picks 1 of the revealed cards to discard.
  --    (b) General filtered `.reveal` with `.bind`.
  let gKlaw0 :=
    insertObject (insertObject (insertObject (insertObject
      (insertObject (emptyHand g0 p1) crGreen p0 (.graveyard p0))
      landA p1 (.hand p1)) landB p1 (.hand p1)) instA p1 (.hand p1)) instB p1 (.hand p1)
  let klawHand := (gKlaw0.player p1).hand
  let klawIdx := gKlaw0.events.size
  let gKlawRevP := gKlaw0.applyTriggeredAbility p0 klawSonicSubjugator.triggeredAbilities[0]! none #[.player p1]
  let klawChosenRev := #[klawHand[0]!, klawHand[2]!]
  let gKlawDiscP := mustApply gKlawRevP p1 (.choosePermanents klawChosenRev)
  let klawRevIds := revealedIdsSince gKlawDiscP klawIdx
  let gKlawDone := mustApply gKlawDiscP p0 (.choosePermanents #[klawHand[2]!])
  let klawOk :=
    (match gKlawRevP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p1 && spec.candidates.size == 4 && spec.policy == .range 2 2 false
     | _ => false) &&
    !hasRevealEventSince gKlawRevP klawIdx &&
    klawRevIds == klawChosenRev &&
    !klawRevIds.contains klawHand[1]! && !klawRevIds.contains klawHand[3]! &&
    (match gKlawDiscP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == klawChosenRev && spec.policy == .range 1 1 false
     | _ => false) &&
    gKlawDone.pending == .none &&
    (gKlawDone.player p1).hand.size == 3 &&
    (gKlawDone.followMovedToZone? klawHand[2]! (· == .graveyard p1)).isSome &&
    (gKlawDone.player p1).hand.contains klawHand[0]! &&
    (gKlawDone.player p1).hand.contains klawHand[1]! &&
    (gKlawDone.player p1).hand.contains klawHand[3]!
  mustHold "p15_klaw" klawOk &&
  mustHold "p15.replay" (replayOk #[gKlawDiscP]) &&
  mustHold "p15.replay" (replayOk #[gKlawDone])

#guard
  let filtRevealEff : Effect := {
    body := .bind ⟨0⟩
      (.player (.reveal .you (.inZones .yourHand (.hasType .creature)) (some (.upTo (.const 1)))))
      (.ifCond (.stepSucceeded ⟨0⟩) (Instruction.gainLifeFixed 3) .noop)
  }
  let gFrev0 := insertObject (insertObject (insertObject g0 landA p0 (.hand p0)) crGreen p0 (.hand p0)) crRed p0 (.hand p0)
  let frevCands := ((gFrev0.player p0).hand).filter fun id => (gFrev0.findObject? id).any gFrev0.isCreature
  let frevIdx := gFrev0.events.size
  let gFrevP := gFrev0.applyEffect p0 filtRevealEff #[]
  let gFrevTake := mustApply gFrevP p0 (.choosePermanents #[frevCands[0]!])
  let gFrevDecl := mustApply gFrevP p0 .decline
  let filteredRevealOk :=
    (match gFrevP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == frevCands && spec.policy == .range 0 1 true
     | _ => false) &&
    gFrevTake.pending == .none &&
    revealedIdsSince gFrevTake frevIdx == #[frevCands[0]!] &&
    (gFrevTake.player p0).life == (gFrev0.player p0).life + 3 &&
    gFrevDecl.pending == .none &&
    !hasRevealEventSince gFrevDecl frevIdx &&
    (gFrevDecl.player p0).life == (gFrev0.player p0).life
  mustHold "p15_filteredReveal" filteredRevealOk &&
  mustHold "p15.replay" (replayOk #[gFrevTake]) &&
  mustHold "p15.replay" (replayOk #[gFrevDecl])

#guard
  -- 10. `ctx`/`.bind`-preserving `isSacEachCreature` / `isNontokenSacEach` &
  --     multi-count / filtered `.forEach` sacrifice fallthrough.
  let boundEachSacEff : Effect := {
    body := .bind ⟨0⟩ Effect.triggerEachPlayerSacrificesCreature.body
      (.ifCond (.stepSucceeded ⟨0⟩) (Instruction.gainLifeFixed 4) .noop)
  }
  let gBsac0 := addPermanent (addPermanent g0 crGreen p0 p0) crRed p1 p1
  let bsac0 := (gBsac0.permanentsOf p0).find? (·.name == crGreen.name) |>.get!.id
  let bsac1 := (gBsac0.permanentsOf p1).find? (·.name == crRed.name) |>.get!.id
  let gBsacP0 := gBsac0.applyEffect p0 boundEachSacEff #[]
  let gBsacP1 := mustApply gBsacP0 p0 (.sacrifice bsac0)
  let gBsacDone := mustApply gBsacP1 p1 (.sacrifice bsac1)
  let boundNontokenSacEff : Effect := {
    body := .bind ⟨0⟩ Effect.deathDeathtouchOppSac.body
      (.ifCond (.stepSucceeded ⟨0⟩) (Instruction.gainLifeFixed 5) .noop)
  }
  let gBntP := gBsac0.applyEffect p0 boundNontokenSacEff #[]
  let gBntDone := mustApply gBntP p1 (.sacrifice bsac1)
  let twoSacEachEff : Effect := {
    body := .forEach (.eachPlayer .any) ⟨0⟩
      (.moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers ⟨0⟩))]))
        .graveyard .sacrifice
        { choice? := some { chooser := .player (.stepPlayers ⟨0⟩), count := .exact (.const 2) } })
  }
  let gTwoSac0 := addPermanent (addPermanent (addPermanent g0 crGreen p0 p0) crRed p0 p0) crVillain p0 p0
  let tsIds := (gTwoSac0.creaturesControlledBy p0).map (·.id)
  let gTwoSacP := gTwoSac0.applyEffect p0 twoSacEachEff #[]
  let gTwoSacDone := mustApply gTwoSacP p0 (.choosePermanents #[tsIds[0]!, tsIds[1]!])
  let filtSacEachEff : Effect := {
    body := .forEach (.eachPlayer .any) ⟨0⟩
      (.moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers ⟨0⟩))]))
        .graveyard .sacrifice
        { choice? := some ({
            chooser := .player (.stepPlayers ⟨0⟩)
            count := .exact (.const 1)
            filter? := some (.hasColor (.literal .green))
          }) })
  }
  let crGreen2 : CardDef := { crGreen with name := "P15 Green Elf" }
  let gFiltSac0 := addPermanent (addPermanent (addPermanent g0 crGreen p0 p0) crGreen2 p0 p0) crRed p0 p0
  let gFiltSacP := gFiltSac0.applyEffect p0 filtSacEachEff #[]
  let greenId := (gFiltSac0.permanentsOf p0).find? (·.name == crGreen.name) |>.get!.id
  let redId := (gFiltSac0.permanentsOf p0).find? (·.name == crRed.name) |>.get!.id
  let gFiltSacDone := mustApply gFiltSacP p0 (.choosePermanents #[greenId])
  let forEachSacOk :=
    gBsacDone.pending == .none &&
    (gBsacDone.player p0).life == (gBsac0.player p0).life + 4 &&
    gBntDone.pending == .none &&
    (gBntDone.player p0).life == (gBsac0.player p0).life + 5 &&
    (match gTwoSacP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 3 && spec.policy == .range 2 2 false
     | _ => false) &&
    gTwoSacDone.pending == .none && (gTwoSacDone.creaturesControlledBy p0).size == 1 &&
    (match gFiltSacP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.candidates.contains greenId &&
         !spec.candidates.contains redId && spec.policy == .range 1 1 false
     | _ => false) &&
    gFiltSacDone.pending == .none &&
    (gFiltSacDone.findObject? greenId).isNone &&
    (gFiltSacDone.findObject? redId).isSome
  mustHold "p15_forEachSac" forEachSacOk &&
  mustHold "p15.replay" (replayOk #[gBsacDone]) &&
  mustHold "p15.replay" (replayOk #[gBntDone]) &&
  mustHold "p15.replay" (replayOk #[gTwoSacDone]) &&
  mustHold "p15.replay" (replayOk #[gFiltSacDone])

#guard
  -- 11. Guarded `isSingleDiscardDraw` (`onNo`, `drawWho != .you`, `cost.bindVar?`) &
  --     `ctx`-preserving villain connive (with `onNo` and trailing `.seq`).
  let discCost : CostSpec := { items := #[.discard (.count (.const 1)) .hand] }
  let discOnNoEff : Effect := {
    body := .optional .you (some discCost) (Instruction.drawFixed 1) (Instruction.loseLifeFixed 2) 1
  }
  let gDno0 := insertObject g0 landA p0 (.hand p0)
  let gDnoP := gDno0.applyEffect p0 discOnNoEff #[]
  let gDnoDecl := mustApply gDnoP p0 .decline
  let discDrawOppEff : Effect := {
    targets := .opponent
    body := .optional .you (some discCost) (Instruction.drawFixed 1 (.target 0)) .noop 1
  }
  let gDopp0 := insertObject (emptyHand g0 p1) landA p0 (.hand p0)
  let doppCard := (gDopp0.player p0).hand.back!
  let gDoppP := gDopp0.applyEffect p0 discDrawOppEff #[.player p1]
  let gDoppPay := mustApply gDoppP p0 (.choosePermanents #[doppCard])
  let discBindCost : CostSpec := { items := #[.discard (.count (.const 1)) .hand], bindVar? := some ⟨0⟩ }
  let discBindEff : Effect := {
    body := .seq #[
      .optional .you (some discBindCost) (Instruction.drawFixed 1) .noop 1,
      .ifCond (.exists (.filter (.stepObjects ⟨0⟩) (.hasType .land))) (Instruction.gainLifeFixed 6) .noop
    ]
  }
  let gDbind0 := insertObject g0 landA p0 (.hand p0)
  let dbindCard := (gDbind0.player p0).hand.back!
  let gDbindP := gDbind0.applyEffect p0 discBindEff #[]
  let gDbindPay := mustApply gDbindP p0 (.choosePermanents #[dbindCard])
  let villainSeqEff : Effect := {
    body := .seq #[
      .optional .you none (.player (.connive .triggerSubject)) (Instruction.gainLifeFixed 5) 1,
      Instruction.gainLifeFixed 2
    ]
  }
  let gVcon0 := insertObject (addPermanent (addPermanent g0 bear p0 p0) crVillain p0 p0) instA p0 (.hand p0)
  let vSrcId := (gVcon0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let vVilId := (gVcon0.permanentsOf p0).find? (·.name == crVillain.name) |>.get!.id
  let gVconP := gVcon0.applyUnifiedAbility p0 villainSeqEff #[.permanent vVilId] (some vSrcId)
  let gVconDecl := mustApply gVconP p0 .decline
  let gVconAcc0 := mustApply gVconP p0 .accept
  let gVconAcc := mustApply gVconAcc0 p0 (.discard ((gVconAcc0.player p0).hand.back!))
  let discardAndVillainOk :=
    gDnoDecl.pending == .none && (gDnoDecl.player p0).life == (gDno0.player p0).life - 2 &&
    gDoppPay.pending == .none && (gDoppPay.player p0).hand.isEmpty && (gDoppPay.player p1).hand.size == 1 &&
    gDbindPay.pending == .none && (gDbindPay.player p0).life == (gDbind0.player p0).life + 6 &&
    gVconDecl.pending == .none && (gVconDecl.player p0).life == (gVcon0.player p0).life + 7 &&
    gVconAcc.pending == .none && (gVconAcc.player p0).life == (gVcon0.player p0).life + 2 &&
    (gVconAcc.object! vVilId).status.plusOnePlusOne == 1
  mustHold "p15_discardAndVillain" discardAndVillainOk &&
  mustHold "p15.replay" (replayOk #[gDnoDecl]) &&
  mustHold "p15.replay" (replayOk #[gDoppPay]) &&
  mustHold "p15.replay" (replayOk #[gDbindPay]) &&
  mustHold "p15.replay" (replayOk #[gVconDecl]) &&
  mustHold "p15.replay" (replayOk #[gVconAcc])

#guard
  let relicDef : CardDef := { name := "P15 Test Relic", types := #[.artifact] }
  -- 12. Source-attributed `.ifCond` failure logs (non-Viv-Vision power ≥ 4 and non-Mind-Stone harnessed).
  let gIf0 := addPermanent (addPermanent g0 bear p0 p0) relicDef p0 p0
  let ifBearId := (gIf0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let ifRelicId := (gIf0.permanentsOf p0).find? (·.name == relicDef.name) |>.get!.id
  let pow4Eff : Effect := {
    body := .ifCond (.cmp .ge (.objectStat .power .this) (.const 4)) (Instruction.drawFixed 1) .noop
  }
  let harnessEff : Effect := {
    body := .ifCond TriggeredAbility.condSourceHarnessed (Instruction.drawFixed 1) .noop
  }
  let gIfPow := gIf0.applyUnifiedAbility p0 pow4Eff #[] (some ifBearId)
  let gIfHar := gIf0.applyUnifiedAbility p0 harnessEff #[] (some ifRelicId)
  let ifCondLogsOk :=
    gIfPow.log.any (fun s => mentions s "Event Bear's power is not 4 or greater") &&
    !gIfPow.log.any (fun s => mentions s "Viv Vision") &&
    gIfHar.log.any (fun s => mentions s "P15 Test Relic is not harnessed") &&
    !gIfHar.log.any (fun s => mentions s "The Mind Stone")
  -- 13. PR #760 review regressions: *Proteus Staff* vs. *Jhoira, Weatherlight Corsair*
  --     (a) *Proteus Staff* targeting opponent's creature enters the revealed creature under
  --         the opponent's control and prompts `.orderObjects` (`.bottomAnyOrder`) for the rest.
  --     (b) *Jhoira, Weatherlight Corsair* targeting opponent enters the historic permanent
  --         under your control, leaves `.bottomRandom` (`Pending.resolveRandom`), and loses MV life.
  let gPs0 :=
    insertObject (insertObject (insertObject
      (addPermanent (addPermanent g0 proteusStaff p0 p0) crRed p1 p1)
      crGreen p1 (.library p1)) instA p1 (.library p1)) instB p1 (.library p1)
  let psId := (gPs0.permanentsOf p0).find? (·.name == proteusStaff.name) |>.get!.id
  let psTargetId := (gPs0.permanentsOf p1).find? (·.name == crRed.name) |>.get!.id
  let psLib := (gPs0.player p1).library
  let psTop1 := psLib.back!
  let psTop2 := psLib[psLib.size - 2]!
  let psHitCr := psLib[psLib.size - 3]!
  let gPsAsk := gPs0.applyUnifiedAbility p0 proteusStaff.activatedAbilities[0]!.effect #[.permanent psTargetId] (some psId)
  let gPsDone := mustApply gPsAsk p1 (.choosePermanents #[psTop2, psTop1])
  let psHitBf? := gPsDone.followMovedToZone? psHitCr (· == .battlefield)
  let psBot0? := (gPsDone.player p1).library[0]?
  let psBot1? := (gPsDone.player p1).library[1]?
  let proteusStaffOk :=
    (match gPsAsk.pending with
     | .resolutionChoice who (.orderObjects ids dest _ false) =>
       who == p1 && dest == .library p1 && ids == #[psTop1, psTop2]
     | _ => false) &&
    gPsDone.pending == .none &&
    psHitBf?.any (fun o => gPsDone.controlledBy o p1 && !gPsDone.controlledBy o p0) &&
    psBot0? == (gPsDone.followMovedToZone? psTop2 (· == .library p1)).map (·.id) &&
    psBot1? == (gPsDone.followMovedToZone? psTop1 (· == .library p1)).map (·.id)
  mustHold "p15_ifCondLogs" ifCondLogsOk &&
  mustHold "p15.replay" (replayOk #[gIfPow]) &&
  mustHold "p15.replay" (replayOk #[gIfHar]) &&
  mustHold "p15_proteusStaff" proteusStaffOk &&
  mustHold "p15.replay" (replayOk #[gPsAsk]) &&
  mustHold "p15.replay" (replayOk #[gPsDone])

#guard
  let historicArt3 : CardDef := { name := "P15 Historic Relic", manaCost := ManaCost.ofGeneric 3, types := #[.artifact] }
  let gJh0 :=
    insertObject (insertObject (insertObject
      (addPermanent g0 jhoiraWeatherlightCorsair p0 p0)
      historicArt3 p1 (.library p1)) instA p1 (.library p1)) instB p1 (.library p1)
  let jhId := (gJh0.permanentsOf p0).find? (·.name == jhoiraWeatherlightCorsair.name) |>.get!.id
  let jhLib := (gJh0.player p1).library
  let jhHit := jhLib[jhLib.size - 3]!
  let gJhAsk := gJh0.applyTriggeredAbility p0 jhoiraWeatherlightCorsair.triggeredAbilities[0]! (some jhId) #[.player p1]
  let gJhDone := (gJhAsk.resolvePendingRandom (Rng.ofSeed 15) (Rng.ofSeed_ne_zero 15)).2
  let jhHitBf? := gJhDone.followMovedToZone? jhHit (· == .battlefield)
  let jhoiraOppOk :=
    (match gJhAsk.pending with
     | .resolveRandom (.orderInto ids (.library q) _) => q == p1 && ids.size == 2
     | _ => false) &&
    gJhDone.pending == .none &&
    jhHitBf?.any (fun o => gJhDone.controlledBy o p0 && !gJhDone.controlledBy o p1) &&
    (gJhDone.player p0).life == (gJh0.player p0).life - 3
  mustHold "p15_jhoiraOpp" jhoiraOppOk &&
  mustHold "p15.replay" (replayOk #[gJhAsk]) &&
  mustHold "p15.replay" (replayOk #[gJhDone])

end Part28bG4


end Phase15Regressions

end Mtg.Engine.EventTests.Shard1

-- Merged from Part28h.lean
namespace Mtg.Engine.EventTests.Shard2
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

/- ### Acyclic Refactor Regressions: CR 725.2c/d Scoped SBA Yielding & Multi-Object `.turnFaceUp` Pauses -/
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

end Mtg.Engine.EventTests.Shard2

-- Merged from Part28i.lean
namespace Mtg.Engine.EventTests.Shard3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 30 Regressions (Defect #37): `.whileControlledBy` & `.whilePlayerHasCounter`
expiry/co-departure/player-leave/historical/protection/installation/proposal-reversal parity,
`.attachAuraToPlayer` departure continuation, and pause-safe APNAP multi-creature `.connive`
& multi-player `.amass` execution -/
section Phase30Regressions

namespace Part30G1

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩
private def g3Base := emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2
private def g2Base := emptyHand (emptyHand miniAfterDraw p0) p1

private def bearA : CardDef := creature "P30 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P30 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearC : CardDef := creature "P30 Bear C" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearD : CardDef := creature "P30 Bear D" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearE : CardDef := creature "P30 Bear E" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def copyWolf1 : CardDef := creature "P30 Wolf One" (ManaCost.ofGeneric 3) #[.wolf] 3 3
private def copyWolf2 : CardDef := creature "P30 Wolf Two" (ManaCost.ofGeneric 4) #[.wolf] 4 4

#guard
  -- 1. Simultaneous `.whileControlledBy` expiry via `reconcileControlWithSnapshotWith`
  --    (including `restoreCopiesWhereWith` preserving `preRef` control state so stacked
  --    copies collapse into 1 copy-end log, command emblem cessation, CR 800.4c exile of
  --    departed-default-controller permanent, and chained `.whileControlledBy` control loss).
  let g1 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g3Base
    bearA p0 p0) bearB p0 p0) bearC p0 p2) bearD p1 p1) bearE p1 p1
  let aId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let bId := (g1.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let cId := (g1.permanentsOf p2).find? (·.name == bearC.name) |>.get!.id
  let dId := (g1.permanentsOf p1).find? (·.name == bearD.name) |>.get!.id
  let eId := (g1.permanentsOf p1).find? (·.name == bearE.name) |>.get!.id
  let g2 := g1.createCommandObject p0 { name := "P30 Ctrl Emblem", types := #[] }
  let embId := (g2.objects.find? (·.name == "P30 Ctrl Emblem")).get!.id
  let g3 :=
    ((((((g2.createEffect (.layered (.objects #[bId]) (.copy copyWolf1) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[bId]) (.copy copyWolf2) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.gameRule (.commandEmblem embId) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[cId]) (.control p0) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[dId]) (.control p0) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[eId]) (.control p0) (.whileControlledBy dId p0)) (cause := some testCause))
  let gP2Left := g3.playerLeavesGame p2
  let logBefore := gP2Left.log.size
  -- p1 steals bearA -> p0 loses control of bearA -> all `.whileControlledBy aId p0` AND chained
  -- `.whileControlledBy dId p0` expire simultaneously in one reconciliation pass.
  let gAfter := gP2Left.createEffect
    (.layered (.objects #[aId]) (.control p1) .indefinite)
    (cause := some testCause)
  let newLogs := gAfter.log.extract logBefore gAfter.log.size
  let copyLogs := newLogs.filter (fun s => s.contains "is no longer a copy")
  let ok :=
    (gP2Left.findObject? cId).any (·.isOnBattlefield) &&
    gP2Left.name (gP2Left.object! bId) == copyWolf2.name &&
    gP2Left.controllerOf (gP2Left.object! dId) == some p0 &&
    gP2Left.controllerOf (gP2Left.object! eId) == some p0 &&
    gAfter.controllerOf (gAfter.object! aId) == some p1 &&
    gAfter.name (gAfter.object! bId) == bearB.name &&
    copyLogs.size == 1 &&
    newLogs.any (fun s => s.contains "P30 Ctrl Emblem ends") &&
    (gAfter.findObject? embId).isNone &&
    (gAfter.followMovedToZone? cId (· == .exile)).isSome &&
    !newLogs.any (fun s => s.contains s!"{bearC.name} returns to") &&
    gAfter.controllerOf (gAfter.object! dId) == some p1 &&
    gAfter.controllerOf (gAfter.object! eId) == some p1 &&
    !gAfter.activeEffects.any (fun (_, e) =>
      e.duration == .whileControlledBy aId p0 || e.duration == .whileControlledBy dId p0)
  mustHold "p30_whileControlledBySimultaneousReconcile" ok &&
  mustHold "p30_whileControlledBySimultaneousReconcile.replay" (replayOk #[gP2Left, gAfter])

#guard
  -- 2. `.whileControlledBy` in `coDepartingIds`, `effectExpiresWithLeavingObj` / leaving move,
  --    `EffectQueries.{controlUntilSourceLeaves,copyUntilSourceLeaves}`,
  --    `Layer6.resolveGrantedProtectionKw`, and `Leaving.PlayerLeave` (departing controller `ctrl == p`).
  let g1 := insertObject (addPermanent (addPermanent g3Base bearB p2 p1) bearC p0 p0)
    bearA p0 .battlefield (some p0) { chosenColor := some .red }
  let srcId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let depId := (g1.permanentsOf p1).find? (·.name == bearB.name) |>.get!.id
  let protId := (g1.permanentsOf p0).find? (·.name == bearC.name) |>.get!.id
  let g2 := g1.createCommandObject p0 { name := "P30 WCB Emb", types := #[] }
  let embId := (g2.objects.find? (·.name == "P30 WCB Emb")).get!.id
  let g3 :=
    ((((g2.createEffect (.gameRule (.commandEmblem embId) (.whileControlledBy srcId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[depId]) (.control p0) (.whileControlledBy srcId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[depId]) (.copy copyWolf1) (.whileControlledBy srcId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[protId])
        (.abilities { keywords := #[.protection (.color .chosenOnSource)] } .none)
        (.whileControlledBy srcId p0)) (cause := some (.gameRule .continuousEffect)))
  let gP1Left := g3.playerLeavesGame p1
  let coDeps := gP1Left.coDepartingIds #[srcId]
  let hasRedProt := gP1Left.hasKeyword (gP1Left.object! protId) (· == .protection (.color (.literal .red)))
  let ctrlSrc := gP1Left.controlUntilSourceLeaves (gP1Left.object! depId)
  let copySrc := gP1Left.copyUntilSourceLeaves (gP1Left.object! depId)
  let logBefore := gP1Left.log.size
  let (gMoved, _) := gP1Left.move srcId (.graveyard p0) none (cause := some testCause)
  let moveLogs := gMoved.log.extract logBefore gMoved.log.size
  -- Departing controller `ctrl == p1` (anchor owned by surviving p0, emblem owned by p0):
  let gL0 := addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0
  let lSrc := (gL0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let lTarget := (gL0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let gL1 := gL0.createCommandObject p0 { name := "P30 P1Ctrl Emb", types := #[] }
  let lEmb := (gL1.objects.find? (·.name == "P30 P1Ctrl Emb")).get!.id
  let gL2 :=
    ((((gL1.createEffect (.layered (.objects #[lSrc]) (.control p1) .indefinite) (cause := some testCause))
      |>.createEffect (.gameRule (.commandEmblem lEmb) (.whileControlledBy lSrc p1)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[lTarget]) (.copy copyWolf1) (.whileControlledBy lSrc p1)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[lTarget]) (.abilities { keywords := #[Keyword.flying] } .none) (.whileControlledBy lSrc p1)) (cause := some testCause))
  let gLAfter := gL2.concede p1
  let ok :=
    hasRedProt &&
    ctrlSrc == some srcId &&
    copySrc == some srcId &&
    coDeps.contains srcId &&
    coDeps.contains embId &&
    coDeps.contains depId &&
    (gMoved.findObject? embId).isNone &&
    (gMoved.followMovedToZone? depId (· == .exile)).isSome &&
    !moveLogs.any (fun s => s.contains "is no longer a copy") &&
    !moveLogs.any (fun s => s.contains "returns to") &&
    !gMoved.hasKeyword (gMoved.object! protId) (· == .protection (.color (.literal .red))) &&
    gL2.hasActiveCopy (gL2.object! lTarget) &&
    gL2.hasKeyword (gL2.object! lTarget) (· == Keyword.flying) &&
    (gLAfter.findObject? lEmb).isNone &&
    !gLAfter.hasActiveCopy (gLAfter.object! lTarget) &&
    !gLAfter.hasKeyword (gLAfter.object! lTarget) (· == Keyword.flying) &&
    !gLAfter.activeEffects.any (fun (_, e) => e.duration == .whileControlledBy lSrc p1)
  mustHold "p30_whileControlledByCoDepartingAndLeaving" ok &&
  mustHold "p30_whileControlledByCoDepartingAndLeaving.replay" (replayOk #[gP1Left, gMoved, gLAfter])

#guard
  -- 3. Historical `objectControllerAt?` / `playerStillInGameAt` / `durationActiveAt` /
  --    `durationActiveContinuouslySince` for `.whileControlledBy` and `.whilePlayerHasCounter`.
  let g1 := addPermanent g3Base bearA p0 p0
  let srcId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let idxP0 := g1.events.size
  let gStolen := g1.createEffect (.layered (.objects #[srcId]) (.control p1) .indefinite) (cause := some testCause)
  let idxP1 := gStolen.events.size
  let stealEid := gStolen.activeEffects.back!.1
  let gReverted := gStolen.expireEffectById stealEid (cause := some testCause)
  let idxReverted := gReverted.events.size
  let gStayP0 := gReverted.gainLife p0 1 (cause := some testCause)
  -- Phase out and phase back in interrupts `durationActiveContinuouslySince`:
  let gPhOut := gReverted.phaseOut (gReverted.object! srcId) (cause := some testCause)
  let gPhIn := gPhOut.phaseIn (gPhOut.object! srcId) (cause := some testCause)
  -- `.whilePlayerHasCounter` across counter put and player loss/leave:
  let gCnt := g3Base.record (GameEvent.playerCounters g3Base.turnNumber p1 .contract (.put 1) (cause := testCause))
  let idxHasCnt := gCnt.events.size
  let gLost := gCnt.record (GameEvent.playerLost gCnt.turnNumber p1 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))
  let idxLost := gLost.events.size
  let gLeft := gLost.playerLeavesGame p1
  let ok :=
    gStolen.objectControllerAt? srcId idxP0 == some p0 &&
    gStolen.durationActiveAt (.whileControlledBy srcId p0) idxP0 &&
    !gStolen.durationActiveAt (.whileControlledBy srcId p1) idxP0 &&
    gStolen.objectControllerAt? srcId idxP1 == some p1 &&
    gStolen.durationActiveAt (.whileControlledBy srcId p1) idxP1 &&
    !gStolen.durationActive (.whileControlledBy srcId p0) &&
    -- After reverting back to p0: live is true, historical at `idxP1` was p1 (false for p0),
    -- continuous since `idxP0` is false (interrupted by steal!), continuous since `idxReverted` is true.
    gStayP0.durationActive (.whileControlledBy srcId p0) &&
    !gStayP0.durationActiveAt (.whileControlledBy srcId p0) idxP1 &&
    !gStayP0.durationActiveContinuouslySince (.whileControlledBy srcId p0) idxP0 &&
    gStayP0.durationActiveContinuouslySince (.whileControlledBy srcId p0) idxReverted &&
    -- Phase out + phase in interrupts continuous control window:
    gPhIn.durationActive (.whileControlledBy srcId p0) &&
    !gPhIn.durationActiveContinuouslySince (.whileControlledBy srcId p0) idxReverted &&
    -- `.whilePlayerHasCounter` respects `PlayerEvent.lost` and `PlayerEvent.leftGame`:
    gCnt.durationActive (.whilePlayerHasCounter p1 .contract) &&
    !gLost.durationActive (.whilePlayerHasCounter p1 .contract) &&
    gLeft.durationActiveAt (.whilePlayerHasCounter p1 .contract) idxHasCnt &&
    !gLeft.durationActiveAt (.whilePlayerHasCounter p1 .contract) idxLost &&
    !gLeft.durationActiveContinuouslySince (.whilePlayerHasCounter p1 .contract) idxHasCnt &&
    !gLeft.durationActive (.whilePlayerHasCounter p1 .contract)
  mustHold "p30_whileControlledByAndCounterHistory" ok &&
  mustHold "p30_whileControlledByAndCounterHistory.replay" (replayOk #[gStayP0, gPhIn, gLeft])

#guard
  -- 4. `InstallEffect` unified `effectDurationStillValid` (`.applyRule`, `.applyContinuous`,
  --    and `registerGenericDelayed` checking `stillInGame` / `.whileControlledBy` / `.whileSourceHasCounter`)
  --    and `ProposalReversal` `cleanupRemappedLeavingId` expiring `.whileControlledBy`.
  let g1 := addPermanent (addPermanent g3Base bearA p0 p0) bearB p1 p1
  let aId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let bId := (g1.permanentsOf p1).find? (·.name == bearB.name) |>.get!.id
  -- `.applyRule` refuses `.whileControlledBy bId p0` (p1 controls bId) and `.whileHasCounter aId .oil` (0 counters):
  let ruleOpCtrl : Instruction :=
    .installEffect (.applyRule (.whileControlledBy (.target 0) .you) (.player (.cantGainLife .you)))
  let ruleOpCnt : Instruction :=
    .installEffect (.applyRule (.whileHasCounter (.target 0) .stun) (.player (.cantGainLife .you)))
  let gNoRule1 := g1.runInstruction { controller := p0, sourceId := some aId, targets := #[.permanent bId] } ruleOpCtrl
  let gNoRule2 := g1.runInstruction { controller := p0, sourceId := some aId, targets := #[.permanent aId] } ruleOpCnt
  -- Departed player `p1` with a contract counter: `.applyRule`, `.applyContinuous`, and `registerGenericDelayed` all refuse.
  let gP1Cnt := g1.record (GameEvent.playerCounters g1.turnNumber p1 .contract (.put 1) (cause := testCause))
  let gP1Lost := gP1Cnt.record (GameEvent.playerLost gP1Cnt.turnNumber p1 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))
  let durP1Cnt : DurationExpr := .whilePlayerHasCounter (.matching .anyPlayer (.isSeat 1)) .contract
  let gNoRule3 := gP1Lost.runInstruction { controller := p0, sourceId := some aId }
    (.installEffect (.applyRule durP1Cnt (.player (.cantGainLife .you))))
  let gNoCont := gP1Lost.runInstruction { controller := p0, sourceId := some aId }
    (.installEffect (.applyContinuous durP1Cnt .this (.grantKeywords #[Keyword.flying])))
  let gNoDelay := gP1Lost.runInstruction { controller := p0, sourceId := some aId }
    (.installEffect (.createDelayedTrigger {
      pattern := .playerAction (.seat 1) .losesGame
      effect := Effect.gainLife 1
      duration := durP1Cnt
      oneShot := false
    }))
  -- ProposalReversal `cleanupRemappedLeavingId` expires `.whileControlledBy` anchored to remapped leaving object:
  let sacArtDef : CardDef := {
    name := "P30 SacArt"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := { items := #[.sacrifice (.exact 1) .self] }
      effect := { body := .player (.addMana .you { spec := .fixed #[.colored .blue] }) }
    }]
  }
  let dummySpell : CardDef := {
    name := "P30 DummySpell"
    manaCost := ManaCost.ofColors [.blue, .blue]
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gPr0 := insertObject (addPermanent (addPermanent g2Base bearA p0 p0) sacArtDef p0 p0) dummySpell p0 (.hand p0)
  let hostId := (gPr0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let sacId := (gPr0.permanentsOf p0).find? (·.name == "P30 SacArt") |>.get!.id
  let gPr1 := gPr0.createEffect
    (.layered (.objects #[hostId]) (.abilities { keywords := #[Keyword.flying] } .none) (.whileControlledBy sacId p0))
    (cause := some testCause)
  let gPrProp := mustApply gPr1 p0 (.cast (gPr1.player p0).hand.back!)
  let gPrSac := mustApply gPrProp p0 (.activate sacId 0)
  let gPrDraw := gPrSac.withProposalAction (.manaAbility none) fun g => g.draw p0 1
  let gPrRev := gPrDraw.reverseProposedSpell (resumeContinuation := false)
  let ok :=
    gNoRule1.activeEffects.size == g1.activeEffects.size &&
    gNoRule2.activeEffects.size == g1.activeEffects.size &&
    gNoRule3.activeEffects.size == gP1Lost.activeEffects.size &&
    gNoCont.activeEffects.size == gP1Lost.activeEffects.size &&
    gNoDelay.delayedTriggers.size == gP1Lost.delayedTriggers.size &&
    gPr1.hasKeyword (gPr1.object! hostId) (· == Keyword.flying) &&
    !gPrSac.hasKeyword (gPrSac.object! hostId) (· == Keyword.flying) &&
    gPrRev.hasKeyword (gPrRev.object! hostId) (· == Keyword.flying)
  mustHold "p30_installAndProposalReversal" ok &&
  mustHold "p30_installAndProposalReversal.replay" (replayOk #[gPrRev])

#guard
  -- 5. `.whilePlayerHasCounter` player loss/leave:
  --    (a) With p2 surviving (game continues): p1 loses at 0 life -> Miss Highwater-style
  --        `DelayedTriggerExpiry.whilePlayerHasCounter` STILL fires on `pre`, while all
  --        `.whilePlayerHasCounter p1 .contract` continuous effects expire cleanly (copy log,
  --        non-p1-owned emblem ceases, granted flying gone, control returns to p2); after p1
  --        is gone, `TriggerMatch` suppresses post-leave triggers and `clearTurnActivations`
  --        expires the delayed triggers.
  --    (b) CR 800.4c exile when p2 already left and p0 controlled p2's permanent under
  --        `.whilePlayerHasCounter p1 .contract`, then p1 leaves.
  let g1 := addPermanent (addPermanent (addPermanent (addPermanent g3Base
    bearA p0 p0) bearB p1 p1) bearC p0 p2) missHighwater p0 p0
  let p0Bear := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let p2Bear := (g1.permanentsOf p2).find? (·.name == bearC.name) |>.get!.id
  let mhId := (g1.permanentsOf p0).find? (·.name == missHighwater.name) |>.get!.id
  let g2 := g1.record (GameEvent.playerCounters g1.turnNumber p1 .contract (.put 1) (cause := testCause))
  let g3 := g2.createCommandObject p0 { name := "P30 Contract Emb", types := #[] }
  let embId := (g3.objects.find? (·.name == "P30 Contract Emb")).get!.id
  let g4 :=
    ((((g3.createEffect (.layered (.objects #[p0Bear]) (.copy copyWolf1) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause))
      |>.createEffect (.gameRule (.commandEmblem embId) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[p2Bear]) (.control p0) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[p0Bear]) (.abilities { keywords := #[Keyword.flying] } .none) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause))
  let g5 := g4.registerDelayedTrigger {
    controller := p0
    source := g4.findObject? mhId
    kind := .generic (.playerAction (.seat 1) .losesGame) .perOccurrence none (Effect.gainLife 3) false
      (.whilePlayerHasCounter p1 .contract) #[] #[]
    cause := testCause
  }
  let g6 := g5.registerDelayedTrigger {
    controller := p0
    source := g5.findObject? mhId
    kind := .generic (.gainLife (.seat 0)) .perOccurrence none (Effect.gainLife 1) false
      (.whilePlayerHasCounter p1 .contract) #[] #[]
    cause := testCause
  }
  -- (a) p1 drops to 0 life while p2 is still alive -> game continues:
  let logBefore := g6.log.size
  let gP1Zero := g6.loseLife p1 20 (cause := some testCause)
  let gAfterSba := gP1Zero.checkSBA
  let sbaLogs := gAfterSba.log.extract logBefore gAfterSba.log.size
  let mhQueued := gAfterSba.waitingTriggers.any (fun t => t.controller == p0) ||
    gAfterSba.stack.any (fun e => e.controller == p0)
  let trigCountBefore := gAfterSba.waitingTriggers.size
  let gGainAfter := gAfterSba.withBatch (some testCause) fun g => g.gainLife p0 2 (cause := some testCause)
  let noPostLeaveTrig := gGainAfter.waitingTriggers.size == trigCountBefore
  let gCleaned := gGainAfter.clearTurnActivations
  -- (b) CR 800.4c exile when p2 already left and p1 loses/leaves (4-player board so game stays active):
  let g4P0 := g3Base.change (.addPlayer { id := ⟨3⟩, name := "Dana", life := 20 })
  let g4P1 := addPermanent g4P0 bearC p0 p2
  let p2Bear4 := (g4P1.permanentsOf p2).find? (·.name == bearC.name) |>.get!.id
  let g4P2 := g4P1.record (GameEvent.playerCounters g4P1.turnNumber p1 .contract (.put 1) (cause := testCause))
  let g4P3 := g4P2.createEffect (.layered (.objects #[p2Bear4]) (.control p0) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause)
  let gP2Left := g4P3.playerLeavesGame p2
  let gExileAfter := (gP2Left.loseLife p1 20 (cause := some testCause)).checkSBA
  let ok :=
    !gAfterSba.over &&
    mhQueued &&
    (gAfterSba.player p1).leftTheGame &&
    sbaLogs.any (fun s => s.contains "is no longer a copy") &&
    sbaLogs.any (fun s => s.contains "P30 Contract Emb ends") &&
    (gAfterSba.findObject? embId).isNone &&
    gAfterSba.controllerOf (gAfterSba.object! p2Bear) == some p2 &&
    !gAfterSba.hasActiveCopy (gAfterSba.object! p0Bear) &&
    !gAfterSba.hasKeyword (gAfterSba.object! p0Bear) (· == Keyword.flying) &&
    !gAfterSba.activeEffects.any (fun (_, e) => e.duration == .whilePlayerHasCounter p1 .contract) &&
    noPostLeaveTrig &&
    !gCleaned.delayedTriggers.any (fun dt =>
      match dt.kind with
      | .generic _ _ _ _ _ (.whilePlayerHasCounter q _) _ _ => q == p1
      | _ => false) &&
    (gP2Left.findObject? p2Bear4).any (·.isOnBattlefield) &&
    (gExileAfter.followMovedToZone? p2Bear4 (· == .exile)).isSome
  mustHold "p30_whilePlayerHasCounterLeaveAndMissHighwater" ok &&
  mustHold "p30_whilePlayerHasCounterLeaveAndMissHighwater.replay" (replayOk #[gAfterSba, gCleaned, gExileAfter])

#guard
  -- 6. `Leaving.Redirect` `.attachAuraToPlayer`: when `q != p` and `opps'.isEmpty` with
  --    non-empty `remainingAuras`, advance through `remainingAuras` and attach to remaining
  --    legal opponent instead of silently dropping `remainingAuras`.
  let curseDef (nm : String) : CardDef := {
    name := nm
    types := #[.enchantment]
    subtypes := #[.aura, .curse]
    staticAbilities := #[.enchantRestriction { domain := .player .any }]
  }
  let g1 := addPermanent (addPermanent g3Base (curseDef "P30 Curse One") p0 p0) (curseDef "P30 Curse Two") p0 p0
  let aura1 := (g1.permanentsOf p0).find? (·.name == "P30 Curse One") |>.get!.id
  let aura2 := (g1.permanentsOf p0).find? (·.name == "P30 Curse Two") |>.get!.id
  let gPrompt := g1.change (.pending (.resolutionChoice p0 (.chooseOption (.attachAuraToPlayer aura1 #[p1] #[aura2] #[p1, p2]))))
  let gAfter := gPrompt.concede p1
  let ok :=
    gAfter.pending == .none &&
    (gAfter.followMovedToZone? aura1 (· == .graveyard p0)).isSome &&
    (gAfter.object! aura2).attachedToPlayer == some p2
  mustHold "p30_attachAuraToPlayerDeparture" ok &&
  mustHold "p30_attachAuraToPlayerDeparture.replay" (replayOk #[gPrompt, gAfter])

#guard
  -- 7. Pause-safe multi-creature `.connive`:
  --    (a) Same controller with 2 creatures: pauses on creature 1 discard without clobbering
  --        `g.conniveSource` or drawing for creature 2, then resumes for creature 2.
  --    (b) Multi-controller APNAP ordering: active player `p0`'s creature connives BEFORE
  --        non-active `p1`'s creature even when `p1`'s creature entered first.
  let g1 := addPermanent (addPermanent (g2Base.change (.pending .none)) bearA p0 p0) bearB p0 p0
  let c1 := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let c2 := (g1.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let g2 := insertObject (insertObject g1 bearC p0 (.library p0)) bearD p0 (.library p0)
  let gSameP1 := (g2.runInstruction { controller := p0 }
    (.player (.connive (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))))).runUntilIdleOrPrompt 0
  let h1 := (gSameP1.player p0).hand
  let gSameP2 := mustApply gSameP1 p0 (.choosePermanents #[h1[0]!])
  let h2 := (gSameP2.player p0).hand
  let gSameDone := mustApply gSameP2 p0 (.choosePermanents #[h2[0]!])
  -- (b) Multi-controller APNAP: p1's bear added first, p0's bear added second; p0 is activePlayer.
  let gM1 := addPermanent (addPermanent (g2Base.change (.pending .none)) bearA p1 p1) bearB p0 p0
  let mP1 := (gM1.permanentsOf p1).find? (·.name == bearA.name) |>.get!.id
  let mP0 := (gM1.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let gM2 := insertObject (insertObject gM1 bearC p0 (.library p0)) bearD p1 (.library p1)
  let gApnap1 := (gM2.runInstruction { controller := p0 }
    (.player (.connive (.inZones .battlefield (.hasType .creature))))).runUntilIdleOrPrompt 0
  let gApnap2 := mustApply gApnap1 p0 (.choosePermanents #[(gApnap1.player p0).hand[0]!])
  let gApnapDone := mustApply gApnap2 p1 (.choosePermanents #[(gApnap2.player p1).hand[0]!])
  let ok :=
    -- Same-controller checks:
    gSameP1.conniveSource == some c1 &&
    h1.size == 1 &&
    gSameP2.conniveSource == some c2 &&
    h2.size == 1 &&
    (gSameP2.object! c1).status.counters.count .plusOnePlusOne == 1 &&
    gSameDone.pending == .none &&
    (gSameDone.object! c1).status.counters.count .plusOnePlusOne == 1 &&
    (gSameDone.object! c2).status.counters.count .plusOnePlusOne == 1 &&
    -- APNAP multi-controller checks (p0 prompted first, then p1):
    gApnap1.conniveSource == some mP0 &&
    (match gApnap1.pending with | .resolutionChoice q _ => q == p0 | _ => false) &&
    (gApnap1.player p1).hand.isEmpty &&
    gApnap2.conniveSource == some mP1 &&
    (match gApnap2.pending with | .resolutionChoice q _ => q == p1 | _ => false) &&
    (gApnap2.object! mP0).status.counters.count .plusOnePlusOne == 1 &&
    gApnapDone.pending == .none &&
    (gApnapDone.object! mP0).status.counters.count .plusOnePlusOne == 1 &&
    (gApnapDone.object! mP1).status.counters.count .plusOnePlusOne == 1
  mustHold "p30_multiCreatureConnive" ok &&
  mustHold "p30_multiCreatureConnive.replay" (replayOk #[gSameP1, gSameP2, gSameDone, gApnap1, gApnap2, gApnapDone])

#guard
  -- 8. Pause-safe multi-player `.amass` when player 1 controls multiple Armies (`armies.size > 1`):
  --    pauses on `ObjectChoiceAction.amassArmy` without amassing for player 2 yet, then finishes
  --    player 1's chosen Army and runs player 2's amass cleanly on resume.
  let armyDef (nm : String) : CardDef := creature nm (ManaCost.ofGeneric 2) #[.orc, .army] 1 1
  let g1 := addPermanent (addPermanent (g2Base.change (.pending .none)) (armyDef "P30 Army 1") p0 p0) (armyDef "P30 Army 2") p0 p0
  let army1 := (g1.permanentsOf p0).find? (·.name == "P30 Army 1") |>.get!.id
  let gPaused := (g1.runInstruction { controller := p0 }
    (.player (.amass .eachPlayer .orc (.const 2)))).runUntilIdleOrPrompt 0
  let isAmassPrompt : Bool :=
    match gPaused.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 &&
      match spec.action with
      | .amassArmy sub n _ => sub == .orc && n == 2
      | _ => false
    | _ => false
  let gDone := mustApply gPaused p0 (.choosePermanents #[army1])
  let p1Armies := (gDone.permanentsOf p1).filter (fun o => gDone.hasSubtype o .army)
  let ok :=
    isAmassPrompt &&
    (gPaused.permanentsOf p1).isEmpty &&
    gDone.pending == .none &&
    (gDone.object! army1).status.counters.count .plusOnePlusOne == 2 &&
    p1Armies.size == 1 &&
    p1Armies[0]!.status.counters.count .plusOnePlusOne == 2
  mustHold "p30_multiPlayerAmass" ok &&
  mustHold "p30_multiPlayerAmass.replay" (replayOk #[gPaused, gDone])

#guard
  -- 9. Scoped Layer 2 control parity across `objectControllerAt?`, `durationActive`,
  --    `durationActiveAt`, and `durationActiveContinuouslySince` (CR 613.1a–b / 613.7–8):
  --    (a) CR 613.8 dependency: `.creaturesControlledBy p0 -> .control p1` created BEFORE
  --        `.objects #[id] -> .control p2` yields `p2` (matching live `controllerOf`).
  --    (b) `.creaturesWithout #[Keyword.flying] -> .control p1` with Layer 1a copy and
  --        Layer 1b face-down masking (turning face up or copying a flyer breaks continuous
  --        `.whileControlledBy` control).
  --    (c) `.permanentsOfSubtype p0 .bear -> .control p1` matching a Changeling creature.
  --    (d) Stack object stays on its base controller even while scoped battlefield control
  --        effects are active.
  let flyerDef : CardDef :=
    { creature "P30 Flyer" (ManaCost.ofGeneric 2) #[.bird] 2 2 with keywords := #[Keyword.flying] }
  let changelingDef : CardDef :=
    { creature "P30 Shapeshifter" (ManaCost.ofGeneric 2) #[.shapeshifter] 2 2 with
        keywords := #[.simple .changeling] }
  -- (a) CR 613.8 dependency: scoped `.creaturesControlledBy p0 -> .control p1` waits on `.objects -> .control p2`
  let gDep0 := addPermanent g3Base bearA p0 p0
  let depId := (gDep0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let gDep1 := gDep0.createEffect (.layered (.creaturesControlledBy p0) (.control p1) .indefinite) (cause := some testCause)
  let idxDep1 := gDep1.events.size
  let gDep2 := gDep1.createEffect (.layered (.objects #[depId]) (.control p2) .indefinite) (cause := some testCause)
  let idxDep2 := gDep2.events.size
  -- (b) `.creaturesWithout #[Keyword.flying]` + Layer 1a copy + Layer 1b face-down
  let gCw0 := addPermanent g3Base bearB p0 p0
  let cwId := (gCw0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let gCw1 := gCw0.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite) (cause := some testCause)
  let idxCwP1 := gCw1.events.size
  let gCwCopy := gCw1.createEffect (.layered (.objects #[cwId]) (.copy flyerDef) .indefinite) (cause := some testCause)
  let idxCwCopy := gCwCopy.events.size
  let copyEid := gCwCopy.activeEffects.back!.1
  let gCwRestored := gCwCopy.expireEffectById copyEid (cause := some testCause)
  let gFd0 := addPermanent g3Base flyerDef p0 p0
  let fdId := (gFd0.permanentsOf p0).find? (·.name == flyerDef.name) |>.get!.id
  let gFdDown := gFd0.record (GameEvent.turnedFaceDown gFd0.turnNumber (gFd0.snapshot (gFd0.object! fdId)) (cause := testCause))
  let gFdCtrl := gFdDown.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite) (cause := some testCause)
  let idxFdDown := gFdCtrl.events.size
  let gFdUp := gFdCtrl.record (GameEvent.turnedFaceUp gFdCtrl.turnNumber (gFdCtrl.snapshot (gFdCtrl.object! fdId)) (cause := testCause))
  let idxFdUp := gFdUp.events.size
  -- (c) `.permanentsOfSubtype p0 .bear` matching Changeling creature
  let gSub0 := addPermanent g3Base changelingDef p0 p0
  let chId := (gSub0.permanentsOf p0).find? (·.name == changelingDef.name) |>.get!.id
  let gSub1 := gSub0.createEffect (.layered (.permanentsOfSubtype p0 .bear) (.control p1) .indefinite) (cause := some testCause)
  -- (d) Stack object stays on base controller despite scoped battlefield control effect
  let gStk0 := insertObject g3Base bearC p0 .stack (some p0)
  let stkId := (gStk0.zoneObjects .stack).find? (·.name == bearC.name) |>.get!.id
  let gStk1 := gStk0.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite) (cause := some testCause)
  let ok :=
    -- (a) dependency checks
    gDep2.controllerOf (gDep2.object! depId) == some p2 &&
    gDep2.objectControllerAt? depId idxDep1 == some p1 &&
    gDep2.objectControllerAt? depId idxDep2 == some p2 &&
    gDep2.durationActive (.whileControlledBy depId p2) &&
    !gDep2.durationActive (.whileControlledBy depId p1) &&
    gDep2.durationActiveAt (.whileControlledBy depId p1) idxDep1 &&
    gDep2.durationActiveAt (.whileControlledBy depId p2) idxDep2 &&
    !gDep2.durationActiveContinuouslySince (.whileControlledBy depId p1) idxDep1 &&
    -- (b) `.creaturesWithout` + Layer 1a copy + Layer 1b face-down
    gCw1.controllerOf (gCw1.object! cwId) == some p1 &&
    gCw1.durationActive (.whileControlledBy cwId p1) &&
    gCwRestored.objectControllerAt? cwId idxCwP1 == some p1 &&
    gCwRestored.objectControllerAt? cwId idxCwCopy == some p0 &&
    gCwRestored.objectControllerAt? cwId gCwRestored.events.size == some p1 &&
    gCwRestored.durationActive (.whileControlledBy cwId p1) &&
    !gCwRestored.durationActiveContinuouslySince (.whileControlledBy cwId p1) idxCwP1 &&
    gFdCtrl.controllerOf (gFdCtrl.object! fdId) == some p1 &&
    gFdCtrl.durationActive (.whileControlledBy fdId p1) &&
    gFdUp.controllerOf (gFdUp.object! fdId) == some p0 &&
    gFdUp.objectControllerAt? fdId idxFdDown == some p1 &&
    gFdUp.objectControllerAt? fdId idxFdUp == some p0 &&
    !gFdUp.durationActiveContinuouslySince (.whileControlledBy fdId p1) idxFdDown &&
    -- (c) `.permanentsOfSubtype` + Changeling
    gSub1.controllerOf (gSub1.object! chId) == some p1 &&
    gSub1.objectControllerAt? chId gSub1.events.size == some p1 &&
    gSub1.durationActive (.whileControlledBy chId p1) &&
    -- (d) Stack object stays on base controller
    gStk1.controllerOf (gStk1.object! stkId) == some p0 &&
    gStk1.objectControllerAt? stkId gStk1.events.size == some p0 &&
    gStk1.durationActive (.whileControlledBy stkId p0)
  mustHold "p30_scopedLayer2ControlHistory" ok &&
  mustHold "p30_scopedLayer2ControlHistory.replay" (replayOk #[gDep2, gCwRestored, gFdUp, gSub1, gStk1])

#guard
  -- 10. Paused phasing reconciliation preserves pre-batch `Game` via `preStateSnap` so
  --     `.phaseOutPermanentsLoop #[]` / `.phaseInControlledLoop #[]` resuming after a
  --     `.chooseReplacement` / `.chooseLegend` pause still emits pre-batch copy-end logs,
  --     control-return logs, and CR 800.4c co-departure cleanup for `.whileControlledBy`.
  let g0 := addPermanent (addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0) bearC p1 p1
  let srcId := (g0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let copyHostId := (g0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let stolenId := (g0.permanentsOf p1).find? (·.name == bearC.name) |>.get!.id
  let g1 :=
    (g0.createEffect (.layered (.objects #[copyHostId]) (.copy copyWolf1) (.whileControlledBy srcId p0))
      (cause := some testCause)).createEffect
      (.layered (.objects #[stolenId]) (.control p0) (.whileControlledBy srcId p0))
      (cause := some testCause)
  -- Capture pre-batch snapshot & pre-control snapshot, phase out `srcId` without reconciling,
  -- simulate an interactive pause, then resume via `.phaseOutPermanentsLoop #[] ... (some preSnap)`.
  let preCtrls := g1.capturePreControlSnapshot
  let preSnap := g1.captureOpenBatchSnapshot
  let logBefore := g1.log.size
  let gPhasedOnly := g1.phaseOut (g1.object! srcId) (cause := some testCause) (reconcile := false)
  let gResumed :=
    (gPhasedOnly.pushTask (.work (.phaseOutPermanentsLoop #[] (some testCause) #[] (some preCtrls) true (some preSnap))))
      |>.runUntilIdleOrPrompt 0
  let resumedLogs := gResumed.log.extract logBefore gResumed.log.size
  -- Also verify `phaseInControlled` pausing on `.chooseReplacement` threads `preStateSnap`
  -- through `.phaseInControlledLoop` when a `.whileControlledBy` effect loses control during phase-in:
  let leyADef : CardDef := { name := "P30 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P30 LeyB", types := #[.enchantment] }
  let flyerDef : CardDef :=
    { creature "P30 InFlyer" (ManaCost.ofGeneric 2) #[.bird] 2 2 with keywords := #[Keyword.flying] }
  let g4 := g3Base.change (.addPlayer { id := ⟨3⟩, name := "Dana", life := 20 })
  let gIn0 :=
    addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g4
      bearA p0 p0) bearB p0 p0) bearC ⟨3⟩ p1) bearD p0 p0) leyADef p0 p0) leyBDef p0 p0
  let phSrcId := (gIn0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let inCopyHostId := (gIn0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let inJailId := (gIn0.permanentsOf p1).find? (·.name == bearC.name) |>.get!.id
  let inVicId := (gIn0.permanentsOf p0).find? (·.name == bearD.name) |>.get!.id
  let leyAId := (gIn0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let leyBId := (gIn0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let ridA : ReplacementId := { kind := .entersWithExtraCounters, object := some leyAId, counterKind := some .plusOnePlusOne }
  let ridB : ReplacementId := { kind := .entersWithExtraCounters, object := some leyBId, counterKind := some .plusOnePlusOne }
  let gIn1 :=
    ((((((((gIn0.exileUntilSourceLeaves (some inJailId) (gIn0.object! inVicId) (cause := some testCause)).createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) .indefinite) (cause := some testCause)).concede p1).createEffect
      (.layered (.objects #[inCopyHostId]) (.copy copyWolf1) (.whileControlledBy inJailId p0)) (cause := some testCause)).phaseOut
      (gIn0.object! phSrcId) (cause := some testCause)).createEffect
      (.layered (.objects #[inJailId]) (.copy flyerDef) (.whileSourceOnBattlefield phSrcId)) (cause := some testCause)).createEffect
      (.replacement {
        id := ridA, source := some leyAId, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridB, source := some leyBId, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause))
  let inLogBefore := gIn1.log.size
  let gInPaused := gIn1.phaseInControlled p0
  let gInDone := (mustApply gInPaused p0 (.chooseReplacement ridA)).drainPendingContinuations
  let inLogs := gInDone.log.extract inLogBefore gInDone.log.size
  let ok :=
    -- Resumed `.phaseOutPermanentsLoop #[]` with `preStateSnap` emits both pre-batch copy-end & control-return logs:
    !gResumed.hasActiveCopy (gResumed.object! copyHostId) &&
    gResumed.controllerOf (gResumed.object! stolenId) == some p1 &&
    resumedLogs.any (fun s => s.contains "P30 Bear B is no longer a copy of P30 Wolf One") &&
    resumedLogs.any (fun s => s.contains "P30 Bear C returns to") &&
    -- Paused `phaseInControlled` preserves pre-batch copy-end log & completes linked-exile return:
    gInPaused.sbaPaused &&
    !gInDone.hasActiveCopy (gInDone.object! inCopyHostId) &&
    inLogs.any (fun s => s.contains "P30 Bear B is no longer a copy of P30 Wolf One")
  mustHold "p30_pausedPhasingPreStateSnap" ok &&
  mustHold "p30_pausedPhasingPreStateSnap.replay" (replayOk #[gResumed, gInPaused, gInDone])

#guard
  -- 11. CR 611.2c creation-time phasing lock parity across `controllerOf`, live `durationActive`,
  --     `objectControllerAt?`, and `durationActiveAt` for phased-in permanents:
  --     (a) A timed/one-shot scoped `.control` effect created while `src` was phased out does NOT
  --         apply to `src` once `src` phases in (`durationActive (.whileControlledBy src p0)` stays true).
  --     (b) A timed/one-shot scoped `.copy flyerDef` effect created while `src` was phased out does NOT
  --         mask `src` from a static `.creaturesWithout #[Keyword.flying] (.control p1)` once `src`
  --         phases in (`controllerOf`, `durationActive`, and `objectControllerAt?` all report `p1`).
  let flyerDef : CardDef :=
    { creature "P30 LockFlyer" (ManaCost.ofGeneric 2) #[.bird] 2 2 with keywords := #[Keyword.flying] }
  let gA0 := addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0
  let srcA := (gA0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let hostA := (gA0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let gAOut := gA0.phaseOut (gA0.object! srcA) (cause := some testCause)
  -- Create a one-shot `.creaturesControlledBy p0 -> .control p1` effect while `srcA` is phased out:
  let gALocked := gAOut.createEffect
    (.layered (.creaturesControlledBy p0) (.control p1) .indefinite)
    (cause := some testCause)
  -- Phase `srcA` back in and anchor a `.whileControlledBy srcA p0` flying effect on `hostA`:
  let gAIn := (gALocked.phaseIn (gALocked.object! srcA) (cause := some testCause)).createEffect
    (.layered (.objects #[hostA]) (.abilities { keywords := #[Keyword.flying] } .none) (.whileControlledBy srcA p0))
    (cause := some testCause)
  -- (b) Scoped timed `.copy flyerDef` created while `srcB` is phased out, plus static `.creaturesWithout`:
  let gB0 := addPermanent (addPermanent g3Base bearC p0 p0) bearD p0 p0
  let srcB := (gB0.permanentsOf p0).find? (·.name == bearC.name) |>.get!.id
  let hostB := (gB0.permanentsOf p0).find? (·.name == bearD.name) |>.get!.id
  let gBOut := gB0.phaseOut (gB0.object! srcB) (cause := some testCause)
  let gBLocked :=
    (gBOut.createEffect (.layered (.creaturesControlledBy p0) (.copy flyerDef) .untilEndOfTurn)
      (cause := some (.gameRule .staticAbility))).createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite)
      (cause := some (.gameRule .staticAbility))
  let gBIn := (gBLocked.phaseIn (gBLocked.object! srcB) (cause := some testCause)).createEffect
    (.layered (.objects #[hostB]) (.abilities { keywords := #[Keyword.flying] } .none) (.whileControlledBy srcB p1))
    (cause := some testCause)
  let ok :=
    -- (a) Locked-out scoped `.control p1` does not affect `srcA` after phase-in:
    gAIn.controllerOf (gAIn.object! srcA) == some p0 &&
    gAIn.durationActive (.whileControlledBy srcA p0) &&
    !gAIn.durationActive (.whileControlledBy srcA p1) &&
    gAIn.objectControllerAt? srcA gAIn.events.size == some p0 &&
    gAIn.durationActiveAt (.whileControlledBy srcA p0) gAIn.events.size &&
    gAIn.hasKeyword (gAIn.object! hostA) (· == Keyword.flying) &&
    -- (b) Locked-out scoped `.copy flyerDef` does not block static `.creaturesWithout #[flying] -> .control p1`:
    !gBIn.hasActiveCopy (gBIn.object! srcB) &&
    gBIn.controllerOf (gBIn.object! srcB) == some p1 &&
    gBIn.durationActive (.whileControlledBy srcB p1) &&
    !gBIn.durationActive (.whileControlledBy srcB p0) &&
    gBIn.objectControllerAt? srcB gBIn.events.size == some p1 &&
    gBIn.durationActiveAt (.whileControlledBy srcB p1) gBIn.events.size &&
    gBIn.hasKeyword (gBIn.object! hostB) (· == Keyword.flying)
  mustHold "p30_liveDurationPhasingLock" ok &&
  mustHold "p30_liveDurationPhasingLock.replay" (replayOk #[gAIn, gBIn])

end Part30G1

end Phase30Regressions

end Mtg.Engine.EventTests.Shard3
