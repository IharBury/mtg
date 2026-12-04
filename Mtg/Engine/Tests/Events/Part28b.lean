import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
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

#guard
  let artB : CardDef := { name := "P13 Relic B", types := #[.artifact], manaCost := ManaCost.ofGeneric 5 }
  -- 1a. Filtered discard (`ch.filter?`, non-trivial `objs` pred, and `ch.extremeMetric?`)
  --     when `cands.size > lo`: prompts via `chooseObjects` over matching candidates only,
  --     rejects non-matching hand cards, and accepts `.discard` alias.
  let gHand0 :=
    insertObject (insertObject (insertObject (insertObject g0 landA p0 (.hand p0)) crA p0 (.hand p0)) crB p0 (.hand p0)) artB p0 (.hand p0)
  let hLand := (gHand0.player p0).hand[0]!
  let hCrA := (gHand0.player p0).hand[1]!
  let hCrB := (gHand0.player p0).hand[2]!
  let hArtB := (gHand0.player p0).hand[3]!
  -- Via `ch.filter?`: discard 1 creature card.
  let filtDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
      { choice? := some { chooser := .controller, count := .exact (.const 1), filter? := some (.hasType .creature) } }
  }
  let gFiltP := gHand0.applyEffect p0 filtDiscEff #[]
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
  -- Via non-trivial `objs` predicate: discard 1 creature card with `ch.filter? == none`.
  let objPredDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) .graveyard .discard
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gObjPredP := gHand0.applyEffect p0 objPredDiscEff #[]
  let objPredRejectLand := !(gObjPredP.apply p0 (.discard hLand)).isOk
  let gObjPredDone := mustApply gObjPredP p0 (.discard hCrA)
  let objPredOk :=
    (match gObjPredP.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.candidates == #[hCrA, hCrB]
     | _ => false) &&
    objPredRejectLand &&
    (gObjPredDone.followMovedToZone? hCrA (· == .graveyard p0)).isSome
  -- Via `ch.extremeMetric?`: discard card with highest mana value (tie between two 5-MV cards).
  let artB2 : CardDef := { artB with name := "P13 Relic B2" }
  let gExt0 := insertObject gHand0 artB2 p0 (.hand p0)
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
  -- 1b. Single-player range discard (`upTo` and `between`): honors `lo`/`hi` bounds and decline.
  let upToDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
      { choice? := some { chooser := .controller, count := .upTo (.const 2) } }
  }
  let gUpToDiscP := gHand0.applyEffect p0 upToDiscEff #[]
  let upToRejectThree := !(gUpToDiscP.apply p0 (.choosePermanents #[hLand, hCrA, hCrB])).isOk
  let gUpToDiscDecl := mustApply gUpToDiscP p0 .decline
  let gUpToDiscTwo := mustApply gUpToDiscP p0 (.choosePermanents #[hLand, hCrB])
  let betweenDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
      { choice? := some { chooser := .controller, count := .between (.const 1) (.const 2) } }
  }
  let gBetDiscP := gHand0.applyEffect p0 betweenDiscEff #[]
  let betRejectDecl := !(gBetDiscP.apply p0 .decline).isOk
  let betRejectThree := !(gBetDiscP.apply p0 (.choosePermanents #[hLand, hCrA, hCrB])).isOk
  let gBetDiscOne := mustApply gBetDiscP p0 (.discard hCrA)
  let filteredAndRangeDiscardOk :=
    filtSpecOk && filtRejectLand && filtRejectArt && filtDoneOk &&
    objPredOk && extOk &&
    upToRejectThree &&
    gUpToDiscDecl.pending == .none && (gUpToDiscDecl.player p0).hand.size == 4 &&
    gUpToDiscTwo.pending == .none && (gUpToDiscTwo.player p0).hand.size == 2 &&
    betRejectDecl && betRejectThree &&
    gBetDiscOne.pending == .none && (gBetDiscOne.followMovedToZone? hCrA (· == .graveyard p0)).isSome
  mustHold "p13_filteredAndRangeDiscard" filteredAndRangeDiscardOk &&
  mustHold "p13.replay" (replayOk #[gFiltDone]) &&
  mustHold "p13.replay" (replayOk #[gObjPredDone]) &&
  mustHold "p13.replay" (replayOk #[gExtDone]) &&
  mustHold "p13.replay" (replayOk #[gUpToDiscDecl]) &&
  mustHold "p13.replay" (replayOk #[gUpToDiscTwo]) &&
  mustHold "p13.replay" (replayOk #[gBetDiscOne])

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
  -- 4. Live `altCountIf?` trigger bounds (*Captain James T. Kirk*), parser-produced constant-range
  --    (`0..2` and `1..2`) modal triggers + leave-revalidation, and `.eventAmount`/`.chosenX` parity.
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
  -- Constant-range `0..2` trigger.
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
  -- Constant-range `1..2` trigger + leave-revalidation.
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
  -- Up-to `.chosenX` & `.eventAmount` parity under unified `(0, cap)`.
  let upToXAb := TriggeredAbility.mkTrigger .thisEnters Effect.enterChooseUpToXModes
  let x2Src := { rng02Src with chosenX := some 2 }
  let gUpToXP := gRng02Src0.putTriggeredAbilityOnStack p0 x2Src upToXAb "enters" (eventCause := some testCause)
  let gUpToXDecl := mustApply gUpToXP p0 .decline
  let gEvtAmtP := gRng02Src0.putReflexiveTrigger p0 (some rng02Src.id)
    { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
    (lastKnownPower := some 2)
  let gEvtAmtDecl := mustApply gEvtAmtP p0 .decline
  let modalTriggersOk :=
    kirkFullOk && kirkEmptyOk && rng02Ok && rng12LeaveOk &&
    (match gUpToXP.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => who == p0
     | _ => false) &&
    gUpToXDecl.pending == .none &&
    (match gEvtAmtP.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => who == p0
     | _ => false) &&
    gEvtAmtDecl.pending == .none
  mustHold "p14_modalTriggers" modalTriggersOk &&
  mustHold "p14.replay" (replayOk #[gKirkFullRes]) &&
  mustHold "p14.replay" (replayOk #[gKirkEmptyDecl1]) &&
  mustHold "p14.replay" (replayOk #[gKirkEmptyRes]) &&
  mustHold "p14.replay" (replayOk #[gRng02Decl0]) &&
  mustHold "p14.replay" (replayOk #[gRng02Decl1]) &&
  mustHold "p14.replay" (replayOk #[gRng02Res]) &&
  mustHold "p14.replay" (replayOk #[g12FinAfterLeave]) &&
  mustHold "p14.replay" (replayOk #[g12ReopenDone]) &&
  mustHold "p14.replay" (replayOk #[gUpToXDecl]) &&
  mustHold "p14.replay" (replayOk #[gEvtAmtDecl])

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
  let gGopDone := (gGopMid.resolvePendingRandom (Rng.ofSeed 15)).2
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
  let gJhDone := (gJhAsk.resolvePendingRandom (Rng.ofSeed 15)).2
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

end Mtg.Engine.EventTests
