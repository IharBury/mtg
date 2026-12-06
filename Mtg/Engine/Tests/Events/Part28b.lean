import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 12 Regressions: Defect #7 Interactive `chooseObjects` Prompts,
Collision-Free Nested `VarId` Execution, and Declarative Kicker / Event-Amount /
Zero-Min Modal Target Validation -/
section Phase12Regressions

namespace Part28bG1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 12 guard failed: {label}"

private def g0 := emptyHand miniAfterDraw p0

private def crA : CardDef := { bear with name := "P12 Bear A" }

private def crB : CardDef := { bear with name := "P12 Bear B" }

private def crC : CardDef := { bear with name := "P12 Bear C" }

private def artA : CardDef := { name := "P12 Relic A", types := #[.artifact] }

private def artB : CardDef := { name := "P12 Relic B", types := #[.artifact] }

-- 1b. `execMoveZone` filtered single sacrifice, multi-permanent sacrifice, and optional sacrifice.
private def gSac0 :=
  addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g0 crA p0 p0) crB p0 p0) crC p0 p0) artA p0 p0) artB p0 p0

private def bfCrA := (gSac0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id

private def bfCrB := (gSac0.permanentsOf p0).find? (·.name == crB.name) |>.get!.id

private def bfCrC := (gSac0.permanentsOf p0).find? (·.name == crC.name) |>.get!.id

private def bfArtA := (gSac0.permanentsOf p0).find? (·.name == artA.name) |>.get!.id

private def bfArtB := (gSac0.permanentsOf p0).find? (·.name == artB.name) |>.get!.id

-- Filtered single sacrifice (1 artifact): uses interactive `chooseObjects` with `acceptSacrificeAlias`.
private def sacArtEff : Effect := {
  body := .moveZone (.inZones .battlefield (.all #[.controlledBy .you, .hasType .artifact])) .graveyard .sacrifice
    { choice? := some { chooser := .controller, count := .exact (.const 1) } }
}

private def gSacArtP := gSac0.applyEffect p0 sacArtEff #[]

-- 1e. `execPermanent` `assimilate` choice (`assimilateObjects`).
private def gAssim0 := insertObject (insertObject g0 crA p1 (.graveyard p1)) crB p1 (.graveyard p1)

private def gyOppA := (gAssim0.player p1).graveyard[0]!

private def gyOppB := (gAssim0.player p1).graveyard[1]!

private def assimEff : Effect := {
  body := .permanent (.assimilate (.inZones (.graveyardOf .opponents) (.hasType .creature))
    (some { chooser := .controller, count := .exact (.const 1) }) false)
}

private def gAssimP := gAssim0.applyEffect p0 assimEff #[]

#guard
  -- 1a. `execMoveZone` reveal-then-move fallback: prompts interactively via
  --     `ResolutionChoice.chooseObjects`, enforces bounds, and moves non-first pick.
  let revPutEff : Effect := {
    body := .moveZone (.inZones (.handOf .you) (.hasType .creature)) (.library .owner .top false) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1), revealFirst := true } }
  }
  let gRev0 := insertObject (insertObject (insertObject g0 crA p0 (.hand p0)) crB p0 (.hand p0)) crC p0 (.hand p0)
  let hA := (gRev0.player p0).hand[0]!
  let hB := (gRev0.player p0).hand[1]!
  let hC := (gRev0.player p0).hand[2]!
  let gRevPrompt := gRev0.applyEffect p0 revPutEff #[]
  let revPromptSpecOk :=
    match gRevPrompt.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[hA, hB, hC] &&
      spec.policy == .range 1 1 false && spec.liveZone? == some .hand
    | _ => false
  let revRevealedOk :=
    gRevPrompt.events.any fun ev =>
      match ev.change with
      | .rules (.player (.revealed who ids)) => who == p0 && ids == #[hA, hB, hC]
      | _ => false
  let revRejectDecline := !(gRevPrompt.apply p0 .decline).isOk
  let revRejectTooMany := !(gRevPrompt.apply p0 (.choosePermanents #[hA, hB])).isOk
  let gRevDone := mustApply gRevPrompt p0 (.choosePermanents #[hB])
  let revMovedNonFirstOk :=
    gRevDone.pending == .none &&
    (gRevDone.player p0).library.back?.any (fun id => (gRevDone.object! id).name == crB.name) &&
    (gRevDone.findObject? hA).any (·.zone == .hand p0) &&
    (gRevDone.findObject? hC).any (·.zone == .hand p0)
  let sacArtSpecOk :=
    match gSacArtP.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[bfArtA, bfArtB] &&
      spec.policy == .range 1 1 false && spec.acceptSacrificeAlias && spec.liveZone? == some .battlefield
    | _ => false
  let sacArtRejectCr := !(gSacArtP.apply p0 (.sacrifice bfCrA)).isOk
  mustHold "p12_revealMove" revPromptSpecOk &&
  mustHold "p12_revealMove" revRevealedOk &&
  mustHold "p12_revealMove" revRejectDecline &&
  mustHold "p12_revealMove" revRejectTooMany &&
  mustHold "p12_revealMove" revMovedNonFirstOk &&
  mustHold "p12.replay" (replayOk #[gRevDone]) &&
  mustHold "p12_sacFallback" sacArtSpecOk &&
  mustHold "p12_sacFallback" sacArtRejectCr

#guard
  let sacArtRejectDecl := !(gSacArtP.apply p0 .decline).isOk
  let gSacArtDone := mustApply gSacArtP p0 (.sacrifice bfArtB)
  let sacArtMovedOk :=
    gSacArtDone.pending == .none &&
    (gSacArtDone.followMovedToZone? bfArtB (· == .graveyard p0)).isSome &&
    (gSacArtDone.findObject? bfArtA).any (·.isOnBattlefield)
  -- Multi-permanent sacrifice (2 creatures among 3): enforces exact 2 and accepts non-first pair.
  let sacTwoCrEff : Effect := {
    body := .moveZone (.inZones .battlefield (.all #[.controlledBy .you, .hasType .creature])) .graveyard .sacrifice
      { choice? := some { chooser := .controller, count := .exact (.const 2) } }
  }
  let gSacTwoP := gSac0.applyEffect p0 sacTwoCrEff #[]
  let sacTwoSpecOk :=
    match gSacTwoP.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[bfCrA, bfCrB, bfCrC] &&
      spec.policy == .range 2 2 false && spec.liveZone? == some .battlefield
    | _ => false
  let sacTwoRejectOne := !(gSacTwoP.apply p0 (.choosePermanents #[bfCrB])).isOk
  let sacTwoRejectThree := !(gSacTwoP.apply p0 (.choosePermanents #[bfCrA, bfCrB, bfCrC])).isOk
  let gSacTwoDone := mustApply gSacTwoP p0 (.choosePermanents #[bfCrB, bfCrC])
  let sacTwoMovedOk :=
    gSacTwoDone.pending == .none &&
    (gSacTwoDone.findObject? bfCrA).any (·.isOnBattlefield) &&
    (gSacTwoDone.followMovedToZone? bfCrB (· == .graveyard p0)).isSome &&
    (gSacTwoDone.followMovedToZone? bfCrC (· == .graveyard p0)).isSome
  mustHold "p12_sacFallback" sacArtRejectDecl &&
  mustHold "p12_sacFallback" sacArtMovedOk &&
  mustHold "p12.replay" (replayOk #[gSacArtDone]) &&
  mustHold "p12_sacFallback" sacTwoSpecOk &&
  mustHold "p12_sacFallback" sacTwoRejectOne &&
  mustHold "p12_sacFallback" sacTwoRejectThree &&
  mustHold "p12_sacFallback" sacTwoMovedOk &&
  mustHold "p12.replay" (replayOk #[gSacTwoDone])

#guard
  -- Optional sacrifice (`up to 2`): declining sacrifices nothing.
  let sacOptEff : Effect := {
    body := .moveZone (.inZones .battlefield (.all #[.controlledBy .you, .hasType .creature])) .graveyard .sacrifice
      { choice? := some { chooser := .controller, count := .upTo (.const 2) } }
  }
  let gSacOptP := gSac0.applyEffect p0 sacOptEff #[]
  let gSacOptDecl := mustApply gSacOptP p0 .decline
  let sacOptDeclOk :=
    gSacOptDecl.pending == .none &&
    (gSacOptDecl.findObject? bfCrA).any (·.isOnBattlefield) &&
    (gSacOptDecl.findObject? bfCrB).any (·.isOnBattlefield) &&
    (gSacOptDecl.findObject? bfCrC).any (·.isOnBattlefield)
  -- 1c. `execMoveZone` general object-choice fallback + `linkedExile` unlink & `liveZone?` guard.
  let gLink0 :=
    insertObject (insertObject (insertObject (addPermanent g0 artA p0 p0) crA p0 .exile) crB p0 .exile) crC p0 .exile
  let linkSrcId := (gLink0.permanentsOf p0).find? (·.name == artA.name) |>.get!.id
  let exA := (gLink0.zoneObjects .exile).find? (·.name == crA.name) |>.get!.id
  let exB := (gLink0.zoneObjects .exile).find? (·.name == crB.name) |>.get!.id
  let exC := (gLink0.zoneObjects .exile).find? (·.name == crC.name) |>.get!.id
  let gLink1 := gLink0.changeObject linkSrcId (.linkedExile #[exA, exB, exC])
  let moveLinkedEff : Effect := {
    body := .moveZone (.linkedExile .this) (.hand .owner) .put
      { choice? := some { chooser := .controller, count := .upTo (.const 2) } }
  }
  let gLinkP := gLink1.applyAbilityEffect p0 moveLinkedEff #[] (some linkSrcId)
  let linkSpecOk :=
    match gLinkP.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[exA, exB, exC] &&
      spec.policy == .range 0 2 true && spec.liveZone? == some .exile
    | _ => false
  let gLinkDone := mustApply gLinkP p0 (.choosePermanents #[exB, exC])
  let linkMovedAndUnlinkedOk :=
    gLinkDone.pending == .none &&
    (gLinkDone.findObject? exA).any (·.zone == .exile) &&
    (gLinkDone.followMovedToZone? exB (· == .hand p0)).isSome &&
    (gLinkDone.followMovedToZone? exC (· == .hand p0)).isSome &&
    (gLinkDone.findObject? linkSrcId).any (·.linkedExile == #[exA])
  let gLinkDecl := mustApply gLinkP p0 .decline
  let linkDeclOk :=
    gLinkDecl.pending == .none &&
    (gLinkDecl.findObject? linkSrcId).any (·.linkedExile == #[exA, exB, exC])
  -- Live-zone guard rejects an object that left exile before answering.
  let gLinkStale := gLinkP.moveToOwnerGraveyard (gLinkP.object! exB) "stale-test"
  let linkLiveZoneGuardOk := !(gLinkStale.apply p0 (.choosePermanents #[exB])).isOk
  mustHold "p12_sacFallback" sacOptDeclOk &&
  mustHold "p12.replay" (replayOk #[gSacOptDecl]) &&
  mustHold "p12_generalMove" linkSpecOk &&
  mustHold "p12_generalMove" linkMovedAndUnlinkedOk &&
  mustHold "p12.replay" (replayOk #[gLinkDone]) &&
  mustHold "p12_generalMove" linkDeclOk &&
  mustHold "p12.replay" (replayOk #[gLinkDecl]) &&
  mustHold "p12_generalMove" linkLiveZoneGuardOk

#guard
  -- 1d. `execPermanent` general tap/untap choice (`setTappedObjects`).
  let tapRangeEff : Effect := {
    body := .permanent (.setTapped (.inZones .battlefield (.all #[.controlledBy .you, .hasType .creature])) true
      (some { chooser := .controller, count := .between (.const 1) (.const 2) }))
  }
  let gTapP := gSac0.applyEffect p0 tapRangeEff #[]
  let tapSpecOk :=
    match gTapP.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[bfCrA, bfCrB, bfCrC] &&
      spec.policy == .range 1 2 false && spec.liveZone? == some .battlefield
    | _ => false
  let tapRejectDecl := !(gTapP.apply p0 .decline).isOk
  let tapRejectThree := !(gTapP.apply p0 (.choosePermanents #[bfCrA, bfCrB, bfCrC])).isOk
  let gTapDone := mustApply gTapP p0 (.choosePermanents #[bfCrB, bfCrC])
  let tapDoneOk :=
    gTapDone.pending == .none &&
    (gTapDone.findObject? bfCrA).any (!·.status.tapped) &&
    (gTapDone.findObject? bfCrB).any (·.status.tapped) &&
    (gTapDone.findObject? bfCrC).any (·.status.tapped)
  let untapOptEff : Effect := {
    body := .permanent (.setTapped (.inZones .battlefield (.all #[.controlledBy .you, .hasType .creature, .tapped true])) false
      (some { chooser := .controller, count := .upTo (.const 2) }))
  }
  let gUntapP := gTapDone.applyEffect p0 untapOptEff #[]
  let gUntapDone := mustApply gUntapP p0 (.choosePermanents #[bfCrC])
  let untapDoneOk :=
    gUntapDone.pending == .none &&
    (gUntapDone.findObject? bfCrB).any (·.status.tapped) &&
    (gUntapDone.findObject? bfCrC).any (!·.status.tapped)
  let assimSpecOk :=
    match gAssimP.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[gyOppA, gyOppB] &&
      spec.policy == .range 1 1 false && spec.liveZone? == some .graveyard
    | _ => false
  mustHold "p12_tapUntapChoice" tapSpecOk &&
  mustHold "p12_tapUntapChoice" tapRejectDecl &&
  mustHold "p12_tapUntapChoice" tapRejectThree &&
  mustHold "p12_tapUntapChoice" tapDoneOk &&
  mustHold "p12.replay" (replayOk #[gTapDone]) &&
  mustHold "p12_tapUntapChoice" untapDoneOk &&
  mustHold "p12.replay" (replayOk #[gUntapDone]) &&
  mustHold "p12_assimilateChoice" assimSpecOk

#guard
  let assimRejectDecl := !(gAssimP.apply p0 .decline).isOk
  let gAssimDone := mustApply gAssimP p0 (.choosePermanents #[gyOppB])
  let assimDoneOk :=
    gAssimDone.pending == .none &&
    (gAssimDone.findObject? gyOppA).any (·.zone == .graveyard p1) &&
    (gAssimDone.permanentsOf p0).any fun o =>
      o.name == crB.name && o.status.plusOnePlusOne == 1 &&
      gAssimDone.isArtifact o && gAssimDone.hasSubtype o .borg
  -- 2a. Collision-free outer `.bind ⟨998⟩` around put-from-hand optional with `onNo` (`ifStepSucceeded`).
  let gVar998 := insertObject g0 artA p0 (.hand p0)
  let handArtId := (gVar998.player p0).hand[0]!
  let life998Before := (gVar998.player p0).life
  let hand998Before := (gVar998.player p0).hand.size
  let outer998Eff : Effect := {
    body := .bind ⟨998⟩ (.life (.gain .you (.const 3)))
      (.seq #[
        .optional .you none
          (.moveZone (.inZones .yourHand (.hasType .artifact)) (.battlefield .controller) .put {})
          (.player (.drawCards .you (.const 2))),
        .life (.gain .you (.stepMetric .lifeChanged ⟨998⟩))
      ])
  }
  let g998P := gVar998.applyEffect p0 outer998Eff #[]
  let g998Put := mustApply g998P p0 (.choosePermanents #[handArtId])
  let g998Decl := mustApply g998P p0 .decline
  let var998Ok :=
    g998Put.pending == .none &&
    (g998Put.followMovedToZone? handArtId (· == .battlefield)).isSome &&
    (g998Put.player p0).hand.size == hand998Before - 1 &&
    (g998Put.player p0).life == life998Before + 6 &&
    g998Decl.pending == .none &&
    (g998Decl.findObject? handArtId).any (·.zone == .hand p0) &&
    (g998Decl.player p0).hand.size == hand998Before + 2 &&
    (g998Decl.player p0).life == life998Before + 6
  mustHold "p12_assimilateChoice" assimRejectDecl &&
  mustHold "p12_assimilateChoice" assimDoneOk &&
  mustHold "p12.replay" (replayOk #[gAssimDone]) &&
  mustHold "p12_var998" var998Ok &&
  mustHold "p12.replay" (replayOk #[g998Put]) &&
  mustHold "p12.replay" (replayOk #[g998Decl])

#guard
  -- 2b. Collision-free outer `.bind ⟨950⟩` around optional draw-then-opponents-draw (`onBoolChoice.thenIfSucceeded?`).
  let life950Before := (g0.player p0).life
  let p0Hand950 := (g0.player p0).hand.size
  let p1Hand950 := (g0.player p1).hand.size
  let outer950Eff : Effect := {
    body := .bind ⟨950⟩ (.life (.gain .you (.const 4)))
      (.seq #[
        .optional .you none
          (.seq #[.player (.drawCards .you (.const 2)), .player (.drawCards .opponents (.const 1))])
          .noop,
        .life (.gain .you (.stepMetric .lifeChanged ⟨950⟩))
      ])
  }
  let g950P := g0.applyEffect p0 outer950Eff #[]
  let g950Acc := mustApply g950P p0 .accept
  let g950Decl := mustApply g950P p0 .decline
  let var950Ok :=
    g950Acc.pending == .none &&
    (g950Acc.player p0).hand.size == p0Hand950 + 2 &&
    (g950Acc.player p1).hand.size == p1Hand950 + 1 &&
    (g950Acc.player p0).life == life950Before + 8 &&
    g950Decl.pending == .none &&
    (g950Decl.player p0).hand.size == p0Hand950 &&
    (g950Decl.player p1).hand.size == p1Hand950 &&
    (g950Decl.player p0).life == life950Before + 8
  mustHold "p12_var950" var950Ok &&
  mustHold "p12.replay" (replayOk #[g950Acc]) &&
  mustHold "p12.replay" (replayOk #[g950Decl])

#guard
  -- 3a. Declarative kicker `altDomainIf?` across multi-slot synthetic kicked spells
  --     and same-domain `.anyNumber` promotion (The Eagles Are Coming! pattern).
  let synthKickSlot : TargetSlot := {
    domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you])
    count := .exact 1
    altDomainIf? := some (.castPred (.wasKicked .this), .object .battlefield (.hasType .creature))
  }
  let synthKickSpell : CardDef := {
    name := "P12 Twin Kicker"
    manaCost := ManaCost.zero
    types := #[.instant]
    keywords := #[.kicker (CostSpec.ofMana (ManaCost.ofGeneric 1))]
    spellAbility := some {
      effect := {
        targets := { slots := #[synthKickSlot, synthKickSlot] }
        body := .seq #[.permanent (.setTapped (.target 0) true none), .permanent (.setTapped (.target 1) true none)]
      }
    }
  }
  let gKick0 :=
    addPermanent (addPermanent (addPermanent (insertObject g0 synthKickSpell p0 (.hand p0)) crA p0 p0) crB p1 p1) crC p1 p1
  let kickSpellId := (gKick0.player p0).hand[0]!
  let ownCr := (gKick0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let oppCr1 := (gKick0.permanentsOf p1).find? (·.name == crB.name) |>.get!.id
  let oppCr2 := (gKick0.permanentsOf p1).find? (·.name == crC.name) |>.get!.id
  let unkickedSpec := synthKickSpell.spellEffect.get!.targets
  let kickedSpec := (kickedSpellEffect synthKickSpell.spellEffect.get!).targets
  let gKickBase := addPermanent gKick0 forest p0 p0
  let kickForestId := (gKickBase.permanentsOf p0).find? (·.name == "Forest") |>.get!.id
  let gKickCast := mustApply gKickBase p0 (.cast kickSpellId)
  let gKickYes := mustApply gKickCast p0 (.announceKicker true)
  let gKickT1 := mustApply gKickYes p0 (.target (.permanent oppCr1))
  let gKickT2 := mustApply gKickT1 p0 (.target (.permanent oppCr2))
  let gKickPaid := mustApply (mustApply gKickT2 p0 (.tapForMana kickForestId (.colored .green))) p0 .pay
  let gKickRes := mustApply (mustApply gKickPaid p0 .pass) p1 .pass
  let eaglesCard := parseOracleCard! (String.intercalate "\n" [
    "The Eagles Are Coming!", "{1}{W}", "Instant",
    "Kicker {2}{W}{W} (You may pay an additional {2}{W}{W} as you cast this spell.)",
    "Choose target creature you own. If this spell was kicked, instead choose any number of target creatures you own. Return each chosen creature to your hand. At the beginning of the next upkeep, create a 4/4 white Bird Soldier creature token with flying for each creature returned to your hand this way."
  ])
  let eaglesUnkicked := eaglesCard.spellEffect.get!.targets.slots[0]!.count
  let eaglesKicked := (kickedSpellEffect eaglesCard.spellEffect.get!).targets.slots[0]!.count
  let kickerDeclOk :=
    unkickedSpec.slots.size == 2 &&
    kickedSpec.slots.size == 2 &&
    !(gKick0.legalTargetsForSlot p0 unkickedSpec.slots[0]! none).contains (.permanent oppCr1) &&
    !(gKick0.legalTargetsForSlot p0 unkickedSpec.slots[1]! none).contains (.permanent oppCr2) &&
    (gKick0.legalTargetsForSlot p0 unkickedSpec.slots[0]! none).contains (.permanent ownCr) &&
    (gKick0.legalTargetsForSlot p0 kickedSpec.slots[0]! none).contains (.permanent oppCr1) &&
    (gKick0.legalTargetsForSlot p0 kickedSpec.slots[1]! none).contains (.permanent oppCr2) &&
    (gKickRes.findObject? oppCr1).any (·.status.tapped) &&
    (gKickRes.findObject? oppCr2).any (·.status.tapped) &&
    (gKickRes.findObject? ownCr).any (!·.status.tapped) &&
    eaglesUnkicked == .exact 1 && eaglesKicked == .anyNumber
  mustHold "p12_kickerDecl" kickerDeclOk &&
  mustHold "p12.replay" (replayOk #[gKickRes])

#guard
  -- 3b. Declarative `xBound? := some .eventAmount` target capping on a synthetic trigger
  --     (distinct from `Heroic Feast`) plus parsed `Heroic Feast` itself.
  let synthEventAmtDef : CardDef := {
    name := "P12 Lifetap Watcher"
    types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.ofPattern (.gainLife .you)
        (.permanent (.setTapped (.target 0) true none))
        (spec := TargetSpec.creature.asUpToEventAmount)
    ]
  }
  let gEvt0 :=
    addPermanent (addPermanent (addPermanent (addPermanent g0 synthEventAmtDef p0 p0) crA p0 p0) crB p0 p0) crC p0 p0
  let eCrA := (gEvt0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let eCrB := (gEvt0.permanentsOf p0).find? (·.name == crB.name) |>.get!.id
  let gEvtGain1 := (gEvt0.withBatch (some testCause) fun g => g.gainLife p0 1 (cause := some testCause)).receivePriority p0
  let evt1RejectTwo := !(gEvtGain1.apply p0 (.targets #[.permanent eCrA, .permanent eCrB])).isOk
  let gEvt1PickOne := mustApply gEvtGain1 p0 (.targets #[.permanent eCrB])
  let gEvt1Res := mustApply (mustApply gEvt1PickOne p0 .pass) p1 .pass
  let gEvtGain2 := (gEvt0.withBatch (some testCause) fun g => g.gainLife p0 2 (cause := some testCause)).receivePriority p0
  let gEvt2PickTwo := mustApply gEvtGain2 p0 (.targets #[.permanent eCrA, .permanent eCrB])
  let gEvt2Res := mustApply (mustApply gEvt2PickTwo p0 .pass) p1 .pass
  let heroicFeastCard := parseOracleCard! (String.intercalate "\n" [
    "Heroic Feast", "{2}{G}", "Enchantment",
    "When this enchantment enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Whenever you gain life, choose up to that many target creatures you control. Put a +1/+1 counter on each of them."
  ])
  let gFeast0 :=
    addPermanent (addPermanent (addPermanent g0 heroicFeastCard p0 p0) crA p0 p0) crB p0 p0
  let fCrA := (gFeast0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let fCrB := (gFeast0.permanentsOf p0).find? (·.name == crB.name) |>.get!.id
  let gFeastGain1 := (gFeast0.withBatch (some testCause) fun g => g.gainLife p0 1 (cause := some testCause)).receivePriority p0
  let feastRejectTwo := !(gFeastGain1.apply p0 (.targets #[.permanent fCrA, .permanent fCrB])).isOk
  let gFeastPickOne := mustApply gFeastGain1 p0 (.targets #[.permanent fCrB])
  let gFeastRes := mustApply (mustApply gFeastPickOne p0 .pass) p1 .pass
  let eventAmtDeclOk :=
    evt1RejectTwo &&
    (gEvt1Res.findObject? eCrA).any (!·.status.tapped) &&
    (gEvt1Res.findObject? eCrB).any (·.status.tapped) &&
    (gEvt2Res.findObject? eCrA).any (·.status.tapped) &&
    (gEvt2Res.findObject? eCrB).any (·.status.tapped) &&
    feastRejectTwo &&
    (gFeastRes.findObject? fCrA).any (·.status.plusOnePlusOne == 0) &&
    (gFeastRes.findObject? fCrB).any (·.status.plusOnePlusOne == 1)
  mustHold "p12_eventAmtDecl" eventAmtDeclOk &&
  mustHold "p12.replay" (replayOk #[gEvt1Res]) &&
  mustHold "p12.replay" (replayOk #[gEvt2Res]) &&
  mustHold "p12.replay" (replayOk #[gFeastRes])

#guard
  let enchA : CardDef := { name := "P12 Ench A", types := #[.enchantment] }
  -- 3c. Declarative 0-min `ModalSpec` (parsed `Call Damage Control` + synthetic `"Choose up to two —"` spell).
  let cdcCard := parseOracleCard! (String.intercalate "\n" [
    "Call Damage Control", "{1}{G}", "Sorcery",
    "Choose up to two. Return those cards from your graveyard to your hand.",
    "• Target artifact card.",
    "• Target creature card.",
    "• Target enchantment card.",
    "• Target land card."
  ])
  let cdcModalOk :=
    cdcCard.isModal && cdcCard.allowsZeroTargets &&
    match cdcCard.modalSpec? with
    | some ms => ms.minModes == .const 0 && ms.maxModes == .const 2 && ms.modes.size == 4
    | none => false
  let synthModalSpell : CardDef := {
    name := "P12 Flexible Decree"
    manaCost := ManaCost.zero
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        body := .chooseModes {
          minModes := .const 0
          maxModes := .const 2
          modes := #[
            { targets := { slots := #[{ domain := .object (.graveyardOf .you) (.hasType .artifact), count := .exact 1 }] }
              body := .moveZone (.target 0) (.hand .owner) .put {} },
            { targets := { slots := #[{ domain := .object (.graveyardOf .you) (.hasType .enchantment), count := .exact 1 }] }
              body := .moveZone (.target 0) (.hand .owner) .put {} },
            { body := .life (.gain .you (.const 2)) }
          ]
        }
      }
    }
  }
  let gMod0 :=
    insertObject (insertObject (insertObject g0 synthModalSpell p0 (.hand p0)) artA p0 (.graveyard p0)) enchA p0 (.graveyard p0)
  let modSpellId := (gMod0.player p0).hand[0]!
  let gyArtId := (gMod0.player p0).graveyard[0]!
  let gyEnchId := (gMod0.player p0).graveyard[1]!
  let modLife0 := (gMod0.player p0).life
  -- Cast with 0 modes via `.decline`: succeeds cleanly and resolves with no effect.
  let gModCast := mustApply gMod0 p0 (.cast modSpellId)
  let gModZero := mustApply gModCast p0 .decline
  let gModZeroRes := mustApply (mustApply gModZero p0 .pass) p1 .pass
  -- Cast with 2 modes (mode 1 = enchantment + mode 2 = gain 2 life): rejects artifact for mode 1, accepts enchantment!
  let gModM1 := mustApply gModCast p0 (.chooseMode 1)
  let gModTwo := mustApply gModM1 p0 (.chooseMode 2)
  let modRejectWrongType := !(gModTwo.apply p0 (.target (.card gyArtId))).isOk
  let gModTwoTgt := mustApply gModTwo p0 (.target (.card gyEnchId))
  let gModTwoRes := mustApply (mustApply gModTwoTgt p0 .pass) p1 .pass
  let modalDeclOk :=
    cdcModalOk &&
    synthModalSpell.isModal && synthModalSpell.allowsZeroTargets &&
    gModZero.stack.size == 1 &&
    (gModZeroRes.player p0).life == modLife0 &&
    (gModZeroRes.findObject? gyArtId).any (·.zone == .graveyard p0) &&
    modRejectWrongType &&
    (gModTwoRes.followMovedToZone? gyEnchId (· == .hand p0)).isSome &&
    (gModTwoRes.findObject? gyArtId).any (·.zone == .graveyard p0) &&
    (gModTwoRes.player p0).life == modLife0 + 2
  mustHold "p12_modalDecl" modalDeclOk &&
  mustHold "p12.replay" (replayOk #[gModZeroRes]) &&
  mustHold "p12.replay" (replayOk #[gModTwoRes])

end Part28bG1


end Phase12Regressions

/-! ### Phase 13 Regressions: Filtered & Reveal-First Hand/Tap Choices and Unified Modal Dispatch -/
section Phase13Regressions

namespace Part28bG2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 13 guard failed: {label}"

private def g0 := emptyHand (emptyHand miniAfterDraw p0) p1

private def crA : CardDef := { bear with name := "P13 Bear A" }

private def crB : CardDef := { bear with name := "P13 Bear B" }

private def artA : CardDef := { name := "P13 Relic A", types := #[.artifact], manaCost := ManaCost.ofGeneric 2 }

private def sorcA : CardDef := { name := "P13 Sorc A", types := #[.sorcery], manaCost := ManaCost.ofGeneric 1 }

private def landA : CardDef := { forest with name := "P13 Forest A" }

-- 2. `revealFirst` `.exile` & `.discard`: narrow predicates, counts != 1, and standard 1..1 parity.
private def gOppHand0 :=
  insertObject (insertObject (insertObject (insertObject (insertObject g0 landA p1 (.hand p1)) sorcA p1 (.hand p1)) crA p1 (.hand p1)) crB p1 (.hand p1)) artA p1 (.hand p1)

private def ohSorc := (gOppHand0.player p1).hand[1]!

private def ohCrA := (gOppHand0.player p1).hand[2]!

private def ohCrB := (gOppHand0.player p1).hand[3]!

-- 4. Arbitrary-arity `unusedThisTurn` (2 modes) and `unusedEver` (4 modes).
private def gModSrc0 := addPermanent g0 crA p0 p0

private def modSrcId := (gModSrc0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id

private def gEa0 := addPermanent (addPermanent g0 crA p0 p0) crB p1 p1

private def eaSrcId := (gEa0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id

private def eaOppCrId := (gEa0.permanentsOf p1).find? (·.name == crB.name) |>.get!.id

private def p13ArtB : CardDef := { name := "P13 Relic B", types := #[.artifact], manaCost := ManaCost.ofGeneric 5 }
private def gP13Hand0 :=
  insertObject (insertObject (insertObject (insertObject g0 landA p0 (.hand p0)) crA p0 (.hand p0)) crB p0 (.hand p0)) p13ArtB p0 (.hand p0)

#guard
  -- 1a. Filtered discard (`ch.filter?`, non-trivial `objs` pred, and `ch.extremeMetric?`)
  --     when `cands.size > lo`: prompts via `chooseObjects` over matching candidates only,
  --     rejects non-matching hand cards, and accepts `.discard` alias.
  let hLand := (gP13Hand0.player p0).hand[0]!
  let hCrA := (gP13Hand0.player p0).hand[1]!
  let hCrB := (gP13Hand0.player p0).hand[2]!
  let hArtB := (gP13Hand0.player p0).hand[3]!
  let filtDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
      { choice? := some { chooser := .controller, count := .exact (.const 1), filter? := some (.hasType .creature) } }
  }
  let gFiltP := gP13Hand0.applyEffect p0 filtDiscEff #[]
  let filtSpecOk :=
    match gFiltP.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[hCrA, hCrB] &&
      spec.policy == .range 1 1 false && spec.acceptDiscardAlias && spec.liveZone? == some .hand
    | _ => false
  let filtRejectLand := !(gFiltP.apply p0 (.discard hLand)).isOk
  let filtRejectArt := !(gFiltP.apply p0 (.choosePermanents #[hArtB])).isOk
  let gFiltDone := mustApply gFiltP p0 (.discard hCrB)
  let filtDoneOk :=
    gFiltDone.pending == .none &&
    (gFiltDone.followMovedToZone? hCrB (· == .graveyard p0)).isSome &&
    (gFiltDone.findObject? hCrA).any (·.zone == .hand p0) &&
    (gFiltDone.findObject? hLand).any (·.zone == .hand p0)
  let objPredDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) .graveyard .discard
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gObjPredP := gP13Hand0.applyEffect p0 objPredDiscEff #[]
  let objPredRejectLand := !(gObjPredP.apply p0 (.discard hLand)).isOk
  let gObjPredDone := mustApply gObjPredP p0 (.discard hCrA)
  let objPredOk :=
    (match gObjPredP.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.candidates == #[hCrA, hCrB]
     | _ => false) &&
    objPredRejectLand &&
    (gObjPredDone.followMovedToZone? hCrA (· == .graveyard p0)).isSome
  let artB2 : CardDef := { p13ArtB with name := "P13 Relic B2" }
  let gExt0 := insertObject gP13Hand0 artB2 p0 (.hand p0)
  let hArtB2 := (gExt0.player p0).hand[4]!
  let extDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
      { choice? := some { chooser := .controller, count := .exact (.const 1), extremeMetric? := some (true, .stat .manaValue) } }
  }
  let gExtP := gExt0.applyEffect p0 extDiscEff #[]
  let extRejectLow := !(gExtP.apply p0 (.discard hCrA)).isOk
  let gExtDone := mustApply gExtP p0 (.discard hArtB2)
  let extOk :=
    (match gExtP.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.candidates == #[hArtB, hArtB2]
     | _ => false) &&
    extRejectLow &&
    (gExtDone.followMovedToZone? hArtB2 (· == .graveyard p0)).isSome
  mustHold "p13_filteredDiscard" (filtSpecOk && filtRejectLand && filtRejectArt && filtDoneOk && objPredOk && extOk) &&
  mustHold "p13.replay" (replayOk #[gFiltDone, gObjPredDone, gExtDone])

#guard
  -- 1b. Single-player range discard (`upTo` and `between`): honors `lo`/`hi` bounds and decline.
  let hLand := (gP13Hand0.player p0).hand[0]!
  let hCrA := (gP13Hand0.player p0).hand[1]!
  let hCrB := (gP13Hand0.player p0).hand[2]!
  let upToDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
      { choice? := some { chooser := .controller, count := .upTo (.const 2) } }
  }
  let gUpToDiscP := gP13Hand0.applyEffect p0 upToDiscEff #[]
  let upToRejectThree := !(gUpToDiscP.apply p0 (.choosePermanents #[hLand, hCrA, hCrB])).isOk
  let gUpToDiscDecl := mustApply gUpToDiscP p0 .decline
  let gUpToDiscTwo := mustApply gUpToDiscP p0 (.choosePermanents #[hLand, hCrB])
  let betweenDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
      { choice? := some { chooser := .controller, count := .between (.const 1) (.const 2) } }
  }
  let gBetDiscP := gP13Hand0.applyEffect p0 betweenDiscEff #[]
  let betRejectDecl := !(gBetDiscP.apply p0 .decline).isOk
  let betRejectThree := !(gBetDiscP.apply p0 (.choosePermanents #[hLand, hCrA, hCrB])).isOk
  let gBetDiscOne := mustApply gBetDiscP p0 (.discard hCrA)
  let ok :=
    upToRejectThree &&
    gUpToDiscDecl.pending == .none && (gUpToDiscDecl.player p0).hand.size == 4 &&
    gUpToDiscTwo.pending == .none && (gUpToDiscTwo.player p0).hand.size == 2 &&
    betRejectDecl && betRejectThree &&
    gBetDiscOne.pending == .none && (gBetDiscOne.followMovedToZone? hCrA (· == .graveyard p0)).isSome
  mustHold "p13_rangeDiscard" ok &&
  mustHold "p13.replay" (replayOk #[gUpToDiscDecl, gUpToDiscTwo, gBetDiscOne])

#guard
  let ohLand := (gOppHand0.player p1).hand[0]!
  let ohArtA := (gOppHand0.player p1).hand[4]!
  -- 2a. Narrow `revealFirst` `.exile` (creature card only): rejects nonland sorcery!
  let revExileCrEff : Effect := {
    targets := .opponent
    body := .moveZone (.inZones (.handOf (.target 0)) (.hasType .creature)) .exile .exile
      { choice? := some { chooser := .controller, count := .exact (.const 1), revealFirst := true } }
  }
  let gRevExCrP := gOppHand0.applyEffect p0 revExileCrEff #[.player p1]
  let revExCrRejectSorc := !(gRevExCrP.apply p0 (.choosePermanents #[ohSorc])).isOk
  let gRevExCrDone := mustApply gRevExCrP p0 (.choosePermanents #[ohCrB])
  let revExCrOk :=
    (match gRevExCrP.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.candidates == #[ohCrA, ohCrB]
     | _ => false) &&
    revExCrRejectSorc &&
    (gRevExCrDone.followMovedToZone? ohCrB (· == .exile)).isSome &&
    (gRevExCrDone.findObject? ohSorc).any (·.zone == .hand p1)
  -- 2b. `revealFirst` `.exile` with count 2 (`lo = 2, hi = 2`, nonland): rejects 1, exiles 2!
  let revExileTwoEff : Effect := {
    targets := .opponent
    body := .moveZone (.inZones (.handOf (.target 0)) (.not (.hasType .land))) .exile .exile
      { choice? := some { chooser := .controller, count := .exact (.const 2), revealFirst := true } }
  }
  let gRevEx2P := gOppHand0.applyEffect p0 revExileTwoEff #[.player p1]
  let revEx2RejectOne := !(gRevEx2P.apply p0 (.choosePermanents #[ohSorc])).isOk
  let revEx2RejectLand := !(gRevEx2P.apply p0 (.choosePermanents #[ohLand, ohSorc])).isOk
  let gRevEx2Done := mustApply gRevEx2P p0 (.choosePermanents #[ohSorc, ohArtA])
  let revEx2Ok :=
    (match gRevEx2P.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.policy == .range 2 2 false && spec.candidates == #[ohSorc, ohCrA, ohCrB, ohArtA]
     | _ => false) &&
    revEx2RejectOne && revEx2RejectLand &&
    (gRevEx2Done.followMovedToZone? ohSorc (· == .exile)).isSome &&
    (gRevEx2Done.followMovedToZone? ohArtA (· == .exile)).isSome
  mustHold "p13_revealFirst" revExCrOk &&
  mustHold "p13.replay" (replayOk #[gRevExCrDone]) &&
  mustHold "p13_revealFirst" revEx2Ok &&
  mustHold "p13.replay" (replayOk #[gRevEx2Done])

#guard
  -- 2c. Narrow `revealFirst` `.discard` (creature card, up to 2): honors predicate, decline, and chooser attribution.
  let revDiscCrUpTo2Eff : Effect := {
    targets := .opponent
    body := .moveZone (.inZones (.handOf (.target 0)) (.hasType .creature)) .graveyard .discard
      { choice? := some { chooser := .controller, count := .upTo (.const 2), revealFirst := true } }
  }
  let gRevDiscP := gOppHand0.applyEffect p0 revDiscCrUpTo2Eff #[.player p1]
  let revDiscRejectSorc := !(gRevDiscP.apply p0 (.discard ohSorc)).isOk
  let gRevDiscDecl := mustApply gRevDiscP p0 .decline
  let gRevDiscDone := mustApply gRevDiscP p0 (.choosePermanents #[ohCrA, ohCrB])
  let revDiscChooserAttrOk :=
    gRevDiscDone.log.any fun s =>
      mentions s s!"{(gRevDiscDone.player p0).name} chooses {crA.name}. {(gRevDiscDone.player p1).name} discards it"
  let revDiscOk :=
    (match gRevDiscP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.policy == .range 0 2 true && spec.candidates == #[ohCrA, ohCrB]
     | _ => false) &&
    revDiscRejectSorc &&
    gRevDiscDecl.pending == .none && (gRevDiscDecl.player p1).hand.size == 5 &&
    (gRevDiscDone.followMovedToZone? ohCrA (· == .graveyard p1)).isSome &&
    (gRevDiscDone.followMovedToZone? ohCrB (· == .graveyard p1)).isSome &&
    revDiscChooserAttrOk
  -- 2d. Standard 1..1 nonland `revealFirst` `.exile` preserves `.exiledBy` link on source.
  let gStdRev0 := addPermanent gOppHand0 crA p0 p0
  let stdSrcId := (gStdRev0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let stdRevExileEff : Effect := {
    targets := .opponent
    body := .moveZone (.inZones (.handOf (.target 0)) (.all #[.not (.hasType .land), .isKind .card])) .exile .exile
      { choice? := some { chooser := .controller, count := .exact (.const 1), revealFirst := true } }
  }
  let gStdRevP := gStdRev0.applyUnifiedAbility p0 stdRevExileEff #[.player p1] (some stdSrcId)
  let gStdRevDone := mustApply gStdRevP p0 (.choosePermanents #[ohSorc])
  let stdRevLinkedOk :=
    (gStdRevDone.followMovedToZone? ohSorc (· == .exile)).any fun o => o.exiledBy == some stdSrcId
  mustHold "p13_revealFirst" revDiscOk &&
  mustHold "p13.replay" (replayOk #[gRevDiscDecl]) &&
  mustHold "p13.replay" (replayOk #[gRevDiscDone]) &&
  mustHold "p13_revealFirst" stdRevLinkedOk &&
  mustHold "p13.replay" (replayOk #[gStdRevDone])

#guard
  let humanA : CardDef := creature "P13 Citizen A" (ManaCost.ofGeneric 1) #[.human] 1 1
  let humanB : CardDef := creature "P13 Citizen B" (ManaCost.ofGeneric 1) #[.human] 1 1
  -- 3. Empty and non-Human `.anyNumber` tap choices (no spurious prompt, no Human hijacking).
  let tapAnyArtEff : Effect := {
    body := .permanent (.setTapped (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you, .tapped false])) true
      (some { chooser := .controller, count := .anyNumber }))
  }
  let gEmptyTapArt := g0.applyEffect p0 tapAnyArtEff #[]
  let tapAnyCrEff : Effect := {
    body := .permanent (.setTapped (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you, .tapped false])) true
      (some { chooser := .controller, count := .anyNumber }))
  }
  let gOnlyHumans := addPermanent (addPermanent g0 humanA p0 p0) humanB p0 p0
  let humAId := (gOnlyHumans.permanentsOf p0).find? (·.name == humanA.name) |>.get!.id
  let humBId := (gOnlyHumans.permanentsOf p0).find? (·.name == humanB.name) |>.get!.id
  let gNonHumanTapP := gOnlyHumans.applyEffect p0 tapAnyCrEff #[]
  let gNonHumanTapDecl := mustApply gNonHumanTapP p0 .decline
  let gNonHumanTapTappedA := gNonHumanTapP.becomeTapped (gNonHumanTapP.object! humAId)
  let nonHumanRejectAlreadyTapped := !(gNonHumanTapTappedA.apply p0 (.choosePermanents #[humAId])).isOk
  let gNonHumanTapB := mustApply gNonHumanTapP p0 (.choosePermanents #[humBId])
  let tapAnyHumanEff : Effect := {
    body := .permanent (.setTapped (.inZones .battlefield (.all #[.hasSubtype (.literal .human), .controlledBy .you, .tapped false])) true
      (some { chooser := .controller, count := .anyNumber }))
  }
  let gEmptyTapHuman := g0.applyEffect p0 tapAnyHumanEff #[]
  let gHumanTapDecl := mustApply (gOnlyHumans.applyEffect p0 tapAnyHumanEff #[]) p0 .decline
  let tapChoicesOk :=
    gEmptyTapArt.pending == .none &&
    gEmptyTapHuman.pending == .none &&
    (match gNonHumanTapP.pending with | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.requireUntapped && spec.declineLog?.isNone | _ => false) &&
    gNonHumanTapDecl.pending == .none &&
    !gNonHumanTapDecl.log.any (fun s => mentions s "taps no Humans") &&
    nonHumanRejectAlreadyTapped &&
    (gNonHumanTapB.object! humBId).status.tapped && !(gNonHumanTapB.object! humAId).status.tapped &&
    gHumanTapDecl.log.any (fun s => mentions s "taps no Humans")
  mustHold "p13_tapChoices" tapChoicesOk &&
  mustHold "p13.replay" (replayOk #[gEmptyTapArt]) &&
  mustHold "p13.replay" (replayOk #[gEmptyTapHuman]) &&
  mustHold "p13.replay" (replayOk #[gNonHumanTapDecl]) &&
  mustHold "p13.replay" (replayOk #[gNonHumanTapB]) &&
  mustHold "p13.replay" (replayOk #[gHumanTapDecl])

#guard
  let unused2TurnEff : Effect := {
    body := .chooseModes {
      unusedThisTurn := true
      modes := #[
        { body := Instruction.gainLifeFixed 1 },
        { body := Instruction.gainLifeFixed 3 }
      ]
    }
  }
  let gU2_0 := gModSrc0.applyTriggeredAbility p0 (.onStep unused2TurnEff) (some modSrcId)
  let gU2_1 := mustApply gU2_0 p0 (.chooseMode 1)
  let gU2_2 := gU2_1.applyTriggeredAbility p0 (.onStep unused2TurnEff) (some modSrcId)
  let u2RejectUsed := !(gU2_2.apply p0 (.chooseMode 1)).isOk
  let gU2_3 := mustApply gU2_2 p0 (.chooseMode 0)
  let gU2_4 := gU2_3.applyTriggeredAbility p0 (.onStep unused2TurnEff) (some modSrcId)
  let unused2Ok :=
    (match gU2_0.pending with | .resolutionChoice _ (.chooseOption (.mode _ avail _)) => avail == #[0, 1] | _ => false) &&
    (match gU2_2.pending with | .resolutionChoice _ (.chooseOption (.mode _ avail _)) => avail == #[0] | _ => false) &&
    u2RejectUsed &&
    (gU2_3.player p0).life == (gModSrc0.player p0).life + 4 &&
    gU2_4.pending == .none &&
    gU2_4.log.any (fun s => mentions s "all modes have been chosen this turn")
  let unused4EverEff : Effect := {
    body := .chooseModes {
      unusedEver := true
      modes := #[
        { body := Instruction.gainLifeFixed 1 },
        { body := Instruction.gainLifeFixed 2 },
        { body := Instruction.gainLifeFixed 4 },
        { body := Instruction.gainLifeFixed 8 }
      ]
    }
  }
  let gU4_0 := gModSrc0.applyTriggeredAbility p0 (.onStep unused4EverEff) (some modSrcId)
  let gU4_1 := mustApply gU4_0 p0 (.chooseMode 3)
  let gU4_2 := mustApply (gU4_1.applyTriggeredAbility p0 (.onStep unused4EverEff) (some modSrcId)) p0 (.chooseMode 0)
  let gU4_3 := mustApply (gU4_2.applyTriggeredAbility p0 (.onStep unused4EverEff) (some modSrcId)) p0 (.chooseMode 2)
  let gU4_4 := mustApply (gU4_3.applyTriggeredAbility p0 (.onStep unused4EverEff) (some modSrcId)) p0 (.chooseMode 1)
  let gU4_5 := gU4_4.applyTriggeredAbility p0 (.onStep unused4EverEff) (some modSrcId)
  let unused4Ok :=
    (match gU4_0.pending with | .resolutionChoice _ (.chooseOption (.mode _ avail _)) => avail == #[0, 1, 2, 3] | _ => false) &&
    (gU4_1.player p0).life == (gModSrc0.player p0).life + 8 &&
    (gU4_4.player p0).life == (gModSrc0.player p0).life + 15 &&
    gU4_5.pending == .none &&
    gU4_5.log.any (fun s => mentions s "all modes have been chosen")
  mustHold "p13_unused2" unused2Ok &&
  mustHold "p13.replay" (replayOk #[gU2_3]) &&
  mustHold "p13.replay" (replayOk #[gU2_4]) &&
  mustHold "p13_unused4" unused4Ok &&
  mustHold "p13.replay" (replayOk #[gU4_4]) &&
  mustHold "p13.replay" (replayOk #[gU4_5])

#guard
  -- 5. Pause-safe multi-mode `chosenX` execution across an interactive discard mode + target slot alignment.
  let chosenXEff : Effect := {
    body := .chooseModes {
      minModes := .const 0
      maxModes := .chosenX
      modes := #[
        { body := .seq #[Instruction.drawFixed 1, Instruction.discardFixed 1] },
        { targets := .opponent
          body := Instruction.loseLifeFixed 2 (.target 0) },
        { targets := .ofDomain (.object .battlefield (.isToken true))
          body := Instruction.destroy (.target 0) },
        { body := Instruction.gainLifeFixed 3 }
      ]
    }
  }
  let (gCx0, cxTok) := (insertObject gModSrc0 landA p0 (.hand p0)).createToken p1 Game.soldier11whiteToken
  -- Record modes out of order (`#[3, 1, 2, 0]`) to verify printed-order sorting and slot shifting.
  let gCx1 := #[3, 1, 2, 0].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber modSrcId m (lifetime := true))) gCx0
  let p0LifeCx0 := (gCx1.player p0).life
  let p1LifeCx0 := (gCx1.player p1).life
  let gCxPaused := gCx1.applyTriggeredAbility p0 (.onEnter chosenXEff) (some modSrcId)
    #[Target.player p1, Target.permanent cxTok.id]
  let cxPausedMidMode0Ok :=
    (match gCxPaused.pending with
     | .resolutionChoice who (.chooseObjects { action := .discardChain .., .. }) => who == p0
     | _ => false) &&
    (gCxPaused.player p0).life == p0LifeCx0 &&
    (gCxPaused.player p1).life == p1LifeCx0 &&
    gCxPaused.battlefield.any (·.id == cxTok.id)
  let cxDiscId := (gCxPaused.player p0).hand[0]!
  let gCxDone := mustApply gCxPaused p0 (.discard cxDiscId)
  let chosenXPauseSafeOk :=
    cxPausedMidMode0Ok &&
    gCxDone.pending == .none &&
    (gCxDone.player p1).life == p1LifeCx0 - 2 &&
    !gCxDone.battlefield.any (·.id == cxTok.id) &&
    (gCxDone.player p0).life == p0LifeCx0 + 3
  -- 6. Generic multi-mode `.eventAmount` trigger execution + *Hawkeye's Trick Arrows* parity + CR 700.17 `facedDilemma`.
  let synthEvtAmtEff : Effect := {
    body := .chooseModes {
      minModes := .const 0
      maxModes := .eventAmount
      modes := #[
        { targets := .creature, body := Instruction.tap (.target 0) },
        { targets := .player, body := Instruction.loseLifeFixed 3 (.target 0) },
        { body := Instruction.gainLifeFixed 4 }
      ]
    }
  }
  let gEaStack := gEa0.putReflexiveTrigger p0 (some eaSrcId) synthEvtAmtEff (lastKnownPower := some 2)
  let gEaModes := mustApply (mustApply gEaStack p0 (.chooseMode 1)) p0 (.chooseMode 0)
  let gEaTgts := mustApply (mustApply gEaModes p0 (.target (.permanent eaOppCrId))) p0 (.target (.player p1))
  let gEaRes := gEaTgts.resolveTop
  let synthEvtAmtOk :=
    (match gEaStack.pending with | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => who == p0 | _ => false) &&
    (gEaRes.object! eaOppCrId).status.tapped &&
    (gEaRes.player p1).life == (gEa0.player p1).life - 3 &&
    GameEvent.dilemmasFaced gEaRes.events gEaRes.turnNumber p0 == 1
  mustHold "p13_chosenXPauseSafe" chosenXPauseSafeOk &&
  mustHold "p13.replay" (replayOk #[gCxPaused]) &&
  mustHold "p13.replay" (replayOk #[gCxDone]) &&
  mustHold "p13_synthEvtAmt" synthEvtAmtOk &&
  mustHold "p13.replay" (replayOk #[gEaRes])

#guard
  -- Hawkeye's Trick Arrows 3-mode parity (Net + Explosive + Boomerang, chosen out of order `[2, 0, 1]`).
  let gHk0 := insertObject gEa0 landA p0 (.hand p0)
  let hkHandCard := (gHk0.player p0).hand[0]!
  let gHkStack :=
    gHk0.putReflexiveTrigger p0 (some eaSrcId)
      { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
      (lastKnownPower := some 3)
  let gHkDecl := mustApply gHkStack p0 .decline
  let gHkAllModes :=
    mustApply (mustApply (mustApply gHkStack p0 (.chooseMode 2)) p0 (.chooseMode 0)) p0 (.chooseMode 1)
  let gHkTgts := mustApply (mustApply gHkAllModes p0 (.target (.permanent eaOppCrId))) p0 (.target (.player p1))
  let gHkPaused := gHkTgts.resolveTop
  let gHkDone := mustApply gHkPaused p0 (.discard hkHandCard)
  let hawkeyeParityOk :=
    GameEvent.dilemmasFaced gHkDecl.events gHkDecl.turnNumber p0 == 0 &&
    GameEvent.dilemmasFaced gHkAllModes.events gHkAllModes.turnNumber p0 == 1 &&
    (match gHkPaused.pending with
     | .resolutionChoice who (.chooseObjects { action := .discardChain .., .. }) => who == p0
     | _ => false) &&
    gHkDone.pending == .none &&
    gHkDone.cantBlockUntilEot (gHkDone.object! eaOppCrId) &&
    (gHkDone.player p1).life == (gHk0.player p1).life - 2 &&
    (gHkDone.followMovedToZone? hkHandCard (· == .graveyard p0)).isSome &&
    (gHkDone.player p0).hand.size == 1
  mustHold "p13_hawkeyeParity" hawkeyeParityOk &&
  mustHold "p13.replay" (replayOk #[gHkDecl]) &&
  mustHold "p13.replay" (replayOk #[gHkPaused]) &&
  mustHold "p13.replay" (replayOk #[gHkDone])

end Part28bG2


end Phase13Regressions

end Mtg.Engine.EventTests
