import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase24Item1EventAlignment

def opp24i1 : PlayerId := ⟨1⟩

def exA24i1 : ReplacementId := { kind := .exileOppDeath, object := some ⟨1981⟩ }
def exB24i1 : ReplacementId := { kind := .exileOppDeath, object := some ⟨1982⟩ }

/-- Add one (or, with `twice`, two competing) `.exileInsteadOfGraveyard` replacements;
two force a CR 616.1 `Pending.chooseReplacement` pause on a graveyard-bound move. -/
def withGyExile24i1 (g : Game) (twice : Bool) : Game :=
  let g := g.createEffect
    (.replacement { id := exA24i1, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
    (cause := some testCause)
  if twice then
    g.createEffect
      (.replacement { id := exB24i1, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
      (cause := some testCause)
  else g

def rAdd24i1 : ReplacementId := { kind := .extraCounterOnPermanents, object := some ⟨1985⟩ }
def rMul24i1 : ReplacementId := { kind := .multiplyCountersPut, object := some ⟨1986⟩ }

/-- With `twice`, two competing counter-put replacements on `oid` (add 1, double) that
pause on `Pending.chooseReplacement`; otherwise a single `mult := 0` replacement
that leaves no counters placed (CR 122.1 / 614.6 / 616.1). -/
def withCounterReps24i1 (g : Game) (oid : ObjectId) (kind : CounterKind) (twice : Bool) : Game :=
  if twice then
    let g := g.createEffect (.replacement {
      id := rAdd24i1, source := none, controller := some me, affectedPlayer := me
      kind := .modifyCountersPut (some oid) (some kind) (add := 1) (mult := 1) }) (cause := some testCause)
    g.createEffect (.replacement {
      id := rMul24i1, source := none, controller := some me, affectedPlayer := me
      kind := .modifyCountersPut (some oid) (some kind) (add := 0) (mult := 2) }) (cause := some testCause)
  else
    g.createEffect (.replacement {
      id := rMul24i1, source := none, controller := some me, affectedPlayer := me
      kind := .modifyCountersPut (some oid) (some kind) (add := 0) (mult := 0) }) (cause := some testCause)

def newLogs24i1 (g0 g : Game) : Array String := g.log.extract g0.log.size g.log.size

def paused24i1 (g : Game) : Bool :=
  match g.pending with | .chooseReplacement .. => true | _ => false

/-- Answer a pending replacement choice with its first option. -/
def resolveChoice24i1 (g : Game) : Game :=
  match g.pending with
  | .chooseReplacement p cs => mustApply g p (.chooseReplacement cs[0]!)
  | _ => g

-- 1. Pause-safe `.toHand` (CR 400.3 owner's hand / 614.6 arrival logs), no mid-resolution
--    priority/SBAs in `.eachOppDiscardThenPlusOne` (CR 117.3b / 608.2c,n / 704.4), and
--    deferred counter logs (CR 122.1 / 614.6 / 616.1).
namespace Part4G20

#guard
  -- 1a. `.toHand` puts an opponent-owned card into its OWNER's hand and logs accordingly:
  let gTH0 : Game :=
    insertObject (insertObject miniAfterDraw bear opp24i1 (.graveyard opp24i1)) hero me (.graveyard me)
  let thOppId := (gTH0.objects.filter (fun o => o.name == bear.name && o.zone == .graveyard opp24i1))[0]!.id
  let thMyId := (gTH0.objects.filter (fun o => o.name == hero.name && o.zone == .graveyard me))[0]!.id
  let gTH1 : Game := gTH0.finishChooseCards me #[thOppId, thMyId] .toHand
  let thLogs := newLogs24i1 gTH0 gTH1
  let ownerHandOk : Bool :=
    (gTH1.followMovedToZone? thOppId (· == .hand opp24i1)).isSome &&
    (gTH1.followMovedToZone? thMyId (· == .hand me)).isSome &&
    thLogs.any (·.contains s!"puts {bear.name} into {(gTH1.player opp24i1).name}'s hand") &&
    thLogs.any (·.contains s!"puts {hero.name} into their hand")
  -- 1b. A stack-leave replacement choice on the first chosen card pauses BEFORE the second
  --     card moves; the exiled card logs no hand move, the second card logs on arrival:
  let stA : ReplacementId := { kind := .flashbackExile, object := some ⟨1983⟩ }
  let stB : ReplacementId := { kind := .flashbackExile, object := some ⟨1984⟩ }
  let gTHP0 : Game :=
    let g := insertObject (insertObject miniAfterDraw bear me .stack (some me)) hero me (.graveyard me)
    let spId := (g.objects.filter (fun o => o.name == bear.name && o.zone == .stack))[0]!.id
    let g := g.putStackEntry me spId
    let g := g.createEffect (.replacement {
      id := stA, affectedPlayer := me, kind := .exileInsteadOfStackLeave none }) (cause := some testCause)
    g.createEffect (.replacement {
      id := stB, affectedPlayer := me, kind := .exileInsteadOfStackLeave none }) (cause := some testCause)
  let thSpId := (gTHP0.objects.filter (fun o => o.name == bear.name && o.zone == .stack))[0]!.id
  let thGyId := (gTHP0.objects.filter (fun o => o.name == hero.name && o.zone == .graveyard me))[0]!.id
  let gTHP1 : Game := gTHP0.finishChooseCards me #[thSpId, thGyId] .toHand
  let gTHP2 : Game := resolveChoice24i1 gTHP1
  let thpLogs := newLogs24i1 gTHP0 gTHP2
  let toHandPauseOk : Bool :=
    paused24i1 gTHP1 &&
    (gTHP1.findObject? thGyId).any (·.zone == .graveyard me) &&
    !(newLogs24i1 gTHP0 gTHP1).any (·.contains "into their hand") &&
    !paused24i1 gTHP2 &&
    (gTHP2.followMovedToZone? thSpId (· == .exile)).isSome &&
    (gTHP2.followMovedToZone? thGyId (· == .hand me)).isSome &&
    !thpLogs.any (·.contains s!"puts {bear.name} into") &&
    thpLogs.any (·.contains s!"puts {hero.name} into their hand") &&
    thpLogs.any (·.contains s!"{bear.name} is exiled instead of leaving the stack (CR 614.6)")
  -- 1c. `.eachOppDiscardThenPlusOne` with empty-handed opponents: +1/+1 on the source but
  --     no SBA check mid-resolution (a lethally damaged creature stays on the battlefield):
  let gEO0 : Game :=
    let g := (miniAfterDraw.player opp24i1).hand.foldl (fun acc hid =>
      (acc.move hid .exile none (cause := some testCause)).1) miniAfterDraw
    let g := addPermanent (addPermanent g bear me me) hero opp24i1 opp24i1
    let heroId := (g.battlefield.filter (·.name == hero.name))[0]!.id
    setMarkedDamage g heroId 5
  let eoSrcId := (gEO0.battlefield.filter (·.name == bear.name))[0]!.id
  let eoHeroId := (gEO0.battlefield.filter (·.name == hero.name))[0]!.id
  let gEO1 : Game := gEO0.applyUnifiedAbility me Effect.eachOppDiscardThenPlusOne #[] (some eoSrcId)
  let noMidResolutionSbaOk : Bool :=
    (gEO1.player opp24i1).hand.isEmpty &&
    (gEO1.object! eoSrcId).status.plusOnePlusOne == 1 &&
    (gEO1.findObject? eoHeroId).any (·.isOnBattlefield)
  mustHold "1a.ownerHandOk" ownerHandOk &&
  mustHold "1.replay" (replayOk #[gTH1]) &&
  mustHold "1b.toHandPauseOk" toHandPauseOk &&
  mustHold "1.replay" (replayOk #[gTHP1]) &&
  mustHold "1.replay" (replayOk #[gTHP2]) &&
  mustHold "1c.noMidResolutionSbaOk" noMidResolutionSbaOk &&
  mustHold "1.replay" (replayOk #[gEO1])

#guard
  -- 1d. `.putCauseCountersOnSource`: no log when replacements leave no counters; across a
  --     counter-put replacement pause the log is deferred until the counters land:
  let fraCause (g : Game) (srcId : ObjectId) : Game :=
    let abId : ObjectId := ⟨g.nextObjectId⟩
    let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot (g.object! srcId)) me
      (spec := {
        sourceId := some srcId
        triggerCauseId := some ⟨1990⟩
        triggerCauseStatus := some { counters := #[(.plusOnePlusOne, 2)] } }))
    g.changes #[.pushContinuationFrame {}, .resolvingAbility (some abId)]
  let gPC0 : Game := addPermanent miniAfterDraw bear me me
  let pcSrcId := (gPC0.battlefield.filter (·.name == bear.name))[0]!.id
  let copyCauseEff : Effect := { body := .permanent (.modifyCounters (.copyFromLki .triggerSubject) .this) }
  let gPCZero0 : Game := fraCause (withCounterReps24i1 gPC0 pcSrcId .plusOnePlusOne false) pcSrcId
  let gPCZero1 : Game :=
    gPCZero0.applyAbilityEffect me copyCauseEff #[] (some pcSrcId)
  let gPCPause0 : Game := fraCause (withCounterReps24i1 gPC0 pcSrcId .plusOnePlusOne true) pcSrcId
  let gPCPause1 : Game :=
    gPCPause0.applyAbilityEffect me copyCauseEff #[] (some pcSrcId)
  let gPCPause2 : Game := resolveChoice24i1 gPCPause1
  let gPCNorm0 : Game := fraCause gPC0 pcSrcId
  let gPCNorm1 : Game :=
    gPCNorm0.applyAbilityEffect me copyCauseEff #[] (some pcSrcId)
  let causeCountersLogOk : Bool :=
    (gPCZero1.object! pcSrcId).status.plusOnePlusOne == 0 &&
    !(newLogs24i1 gPCZero0 gPCZero1).any (·.contains "Counters are put on") &&
    paused24i1 gPCPause1 &&
    !(newLogs24i1 gPCPause0 gPCPause1).any (·.contains "Counters are put on") &&
    (gPCPause2.object! pcSrcId).status.plusOnePlusOne > 0 &&
    (newLogs24i1 gPCPause0 gPCPause2).any (·.contains "Counters are put on") &&
    (gPCNorm1.object! pcSrcId).status.plusOnePlusOne == 2 &&
    (newLogs24i1 gPCNorm0 gPCNorm1).any (·.contains "Counters are put on")
  -- 1e. Optional `.moveAll` counters accept: the same gating / deferral for moved counter logs:
  let gMv0 : Game :=
    let g := insertObject miniAfterDraw bear me .battlefield (some me)
      (status := { counters := #[(.plusOnePlusOne, 2)] })
    addPermanent g hero me me
  let mvSrcId := (gMv0.battlefield.filter (·.name == bear.name))[0]!.id
  let mvDstId := (gMv0.battlefield.filter (·.name == hero.name))[0]!.id
  let moveAllEff : Effect := {
    targets := .creature
    body := .optional .you none (.permanent (.modifyCounters (.moveAll .this none) (.target 0))) .noop
  }
  let askMove (g : Game) : Game :=
    g.applyAbilityEffect me moveAllEff #[.permanent mvDstId] (some mvSrcId)
  let gMvZero0 : Game := askMove (withCounterReps24i1 gMv0 mvDstId .plusOnePlusOne false)
  let gMvZero1 : Game := mustApply gMvZero0 me .accept
  let gMvPause0 : Game := askMove (withCounterReps24i1 gMv0 mvDstId .plusOnePlusOne true)
  let gMvPause1 : Game := mustApply gMvPause0 me .accept
  let gMvPause2 : Game := resolveChoice24i1 gMvPause1
  let gMvNorm0 : Game := askMove gMv0
  let gMvNorm1 : Game := mustApply gMvNorm0 me .accept
  let mvLogNeedle := s!"{hero.name} gets"
  let moveCountersLogOk : Bool :=
    (gMvZero1.object! mvDstId).status.plusOnePlusOne == 0 &&
    !(newLogs24i1 gMvZero0 gMvZero1).any (·.contains mvLogNeedle) &&
    paused24i1 gMvPause1 &&
    !(newLogs24i1 gMvPause0 gMvPause1).any (·.contains mvLogNeedle) &&
    (gMvPause2.object! mvDstId).status.plusOnePlusOne > 0 &&
    (newLogs24i1 gMvPause0 gMvPause2).any (·.contains mvLogNeedle) &&
    (gMvNorm1.object! mvDstId).status.plusOnePlusOne == 2 &&
    (newLogs24i1 gMvNorm0 gMvNorm1).any (·.contains mvLogNeedle)
  mustHold "1d.causeCountersLogOk" causeCountersLogOk &&
  mustHold "1.replay" (replayOk #[gPCZero1]) &&
  mustHold "1.replay" (replayOk #[gPCPause1]) &&
  mustHold "1.replay" (replayOk #[gPCPause2]) &&
  mustHold "1.replay" (replayOk #[gPCNorm1]) &&
  mustHold "1e.moveCountersLogOk" moveCountersLogOk &&
  mustHold "1.replay" (replayOk #[gMvZero1]) &&
  mustHold "1.replay" (replayOk #[gMvPause1]) &&
  mustHold "1.replay" (replayOk #[gMvPause2]) &&
  mustHold "1.replay" (replayOk #[gMvNorm1])

end Part4G20

-- 2. `Leaving.redirectPendingAfterLeave` preserves the outer `pendingReplacement` across a
--    graveyard replacement choice in all six branches (CR 616.1 / 800.4a,f–h).
#guard
  let base : Game :=
    let g := insertObject (addPermanent miniAfterDraw bear me me) hero me .stack (some me)
    let spId := (g.objects.filter (fun o => o.name == hero.name && o.zone == .stack))[0]!.id
    let g := g.putStackEntry me spId
    let g := withGyExile24i1 g true
    g.changes #[.pushContinuationFrame {}, .pushTask (.work (.restorePending (.scry me 1)))]
  let bearId := (base.battlefield.filter (·.name == bear.name))[0]!.id
  let spId := (base.objects.filter (fun o => o.name == hero.name && o.zone == .stack))[0]!.id
  let run (g0 : Game) (movedId : ObjectId) : Game × Game × Bool :=
    let (g1, _) := g0.redirectPendingAfterLeave opp24i1
    let g1 := if g1.pending == .none then g1.drainPendingContinuations else g1
    let g2 := resolveChoice24i1 g1
    (g1, g2,
      paused24i1 g1 && g2.pending == .scry me 1 &&
        (g2.followMovedToZone? movedId (· == .exile)).isSome)
  let runSac (mode : MultiPlayerCollectMode) (prompt : String) (autoSingle : Bool := false) :
      Game × Game × Bool :=
    let g0 := base.changes #[
      .pushTask (.interp {
        ctx := { controller := me }
        queue := #[]
        stack := #[.collectPlayersChoice mode (some opp24i1) #[] #[(me, #[bearId])]] }),
      .pending (.resolutionChoice opp24i1 (.chooseObjects {
        candidates := #[]
        prompt
        policy := .range 1 1 false
        defaultPick := .first 1
        action := .resumeInterp
        acceptSacrificeAlias := true
        liveZone? := some .battlefield
        autoResolveOnSingle := autoSingle }))]
    run g0 bearId
  let (gC1, gC2, counterOk) := run
    (base.change (.pending (.resolutionChoice opp24i1 (.chooseBool "may pay {2}"
      (cost? := some (CostSpec.ofGeneric 2)) (defaultAns := .payManaForAgent)
      (kind := .interp true (some spId)))))) spId
  let (gW1, gW2, wardOk) := run (base.change (.pending (.payWard opp24i1 spId CostSpec.discardCard))) spId
  let (gS1, gS2, chooseSacOk) := runSac (.sacrificeCreatures (.hasType .creature)) "sacrifice a creature"
  let (gE1, gE2, eachOk) := runSac
    (.sacrificeCreatures (.hasType .creature) (allowEmptyMsg := false) (createBeastFor? := some me))
    "sacrifice a creature"
  let (gN1, gN2, nontokenOk) := runSac
    (.sacrificeCreatures (.all #[.hasType .creature, .isToken false]))
    "sacrifice a nontoken creature: choose <id>"
  let (gD1, gD2, damagerOk) := runSac
    (.sacrificeCreatures (.all #[.hasType .creature, .history (.dealtDamageThisTurn true (some (.player .you)) true)])
      (temptFor? := some me))
    "choose a creature that dealt combat damage to sacrifice" true
  mustHold "2.payOrLetCounter" counterOk &&
  mustHold "2.payWard" wardOk &&
  mustHold "2.chooseSacrificeCreature" chooseSacOk &&
  mustHold "2.sacrificeCreatureEach" eachOk &&
  mustHold "2.sacrificeNontokenEach" nontokenOk &&
  mustHold "2.sacrificeDamager" damagerOk &&
  mustHold "2.replay" (replayOk #[gC1, gC2, gW1, gW2, gS1, gS2, gE1, gE2, gN1, gN2, gD1, gD2])

-- 3. Discards and sacrifices log only on arrival in the owner's graveyard
--    (CR 400.3 / 614.6 / 701.9a / 701.21a).
namespace Part4G22

private def gSync : Game := withGyExile24i1 miniAfterDraw false

private def gPause : Game := withGyExile24i1 miniAfterDraw true

#guard
  let handCard (g : Game) : ObjectId := (g.player me).hand.back!
  let unwrap (g : Game) (r : Except String Game) : Game :=
    match r with | .ok g' => g' | .error _ => g
  let check (g0 : Game) (f : Game → ObjectId → Game) (needle : String) (exiled : Bool) :
      Game × Bool :=
    let cid := handCard g0
    let g1 := resolveChoice24i1 (f g0 cid)
    let logs := newLogs24i1 g0 g1
    let ok :=
      if exiled then
        (g1.followMovedToZone? cid (· == .exile)).isSome && !logs.any (·.contains needle)
      else
        (g1.followMovedToZone? cid (· == .graveyard me)).isSome && logs.any (·.contains needle)
    (g1, ok)
  -- 3a. Cost discard (`payCostPickItems`):
  let costDisc (g : Game) (cid : ObjectId) : Game := g.payCostPickItems me none none .discardACard #[cid]
  let (gCd1, cdSyncOk) := check gSync costDisc " discards " true
  let (gCd2, cdPauseOk) := check gPause costDisc " discards " true
  let (gCd3, cdNormOk) := check miniAfterDraw costDisc " discards " false
  -- 3b. `discardSource` activation cost:
  let srcDisc (g : Game) (cid : ObjectId) : Game :=
    unwrap g (g.payActivationExtraCosts me cid false false (discardSource := true))
  let (gSd1, sdSyncOk) := check gSync srcDisc " discards " true
  let (gSd2, sdPauseOk) := check gPause srcDisc " discards " true
  let (gSd3, sdNormOk) := check miniAfterDraw srcDisc " discards " false
  -- 3c. `discardHandIdsLoop` with `logEach`:
  let loopDisc (g : Game) (cid : ObjectId) : Game := g.discardHandIdsLoop me #[cid] (logEach := true)
  let (gLd1, ldSyncOk) := check gSync loopDisc " discards " true
  let (gLd2, ldPauseOk) := check gPause loopDisc " discards " true
  let (gLd3, ldNormOk) := check miniAfterDraw loopDisc " discards " false
  -- 3d. `discardFromHandRandomly`: neither line logs when the card is exiled instead:
  let randDisc (g : Game) (cid : ObjectId) : Game := g.discardFromHandRandomly me cid
  let (gRd1, rdSyncOk) := check gSync randDisc "discards" true
  let (gRd2, rdPauseOk) := check gPause randDisc "discards" true
  let (gRd3, rdNormOk) := check miniAfterDraw randDisc "discards a card at random" false
  -- 3e. `discardFromHand` with chooser gates chooser line on graveyard arrival:
  let nonlandSetup (g : Game) : Game :=
    let g := (g.player me).hand.foldl (fun acc hid =>
      (acc.move hid .exile none (cause := some testCause)).1) g
    insertObject g bear me (.hand me)
  let nlDisc (g : Game) (_ : ObjectId) : Game :=
    match (g.revealedHandChoices me false)[0]? with
    | some cid => g.discardFromHand me cid (chooser := some opp24i1)
    | none => g
  let (gNl1, nlSyncOk) := check (nonlandSetup gSync) nlDisc "discards it" true
  let (gNl2, nlPauseOk) := check (nonlandSetup gPause) nlDisc "discards it" true
  let (gNl3, nlNormOk) := check (nonlandSetup miniAfterDraw) nlDisc "discards it" false
  -- 3f. Cleanup discard of an opponent-owned card goes to its OWNER's graveyard (CR 400.3):
  let gCl0 : Game := insertObject miniAfterDraw bear opp24i1 (.hand me)
  let clId := (gCl0.player me).hand.back!
  let gCl1 : Game := gCl0.discardCleanupIds me #[clId]
  let gClEx0 : Game := withGyExile24i1 gCl0 true
  let gClEx1 : Game := gClEx0.discardCleanupIds me #[clId]
  let gClEx2 : Game := resolveChoice24i1 gClEx1
  let cleanupOk : Bool :=
    (gCl1.followMovedToZone? clId (· == .graveyard opp24i1)).isSome &&
    (newLogs24i1 gCl0 gCl1).any (·.contains s!"discards {bear.name} (cleanup)") &&
    paused24i1 gClEx1 &&
    (gClEx2.followMovedToZone? clId (· == .exile)).isSome &&
    !(newLogs24i1 gClEx0 gClEx2).any (·.contains "(cleanup)")
  mustHold "3a.costDiscard" cdSyncOk &&
  mustHold "3.replay" (replayOk #[gCd1]) &&
  mustHold "3a.costDiscard" cdPauseOk &&
  mustHold "3.replay" (replayOk #[gCd2]) &&
  mustHold "3a.costDiscard" cdNormOk &&
  mustHold "3.replay" (replayOk #[gCd3]) &&
  mustHold "3b.discardSource" sdSyncOk &&
  mustHold "3.replay" (replayOk #[gSd1]) &&
  mustHold "3b.discardSource" sdPauseOk &&
  mustHold "3.replay" (replayOk #[gSd2]) &&
  mustHold "3b.discardSource" sdNormOk &&
  mustHold "3.replay" (replayOk #[gSd3]) &&
  mustHold "3c.discardHandIdsLoop" ldSyncOk &&
  mustHold "3.replay" (replayOk #[gLd1]) &&
  mustHold "3c.discardHandIdsLoop" ldPauseOk &&
  mustHold "3.replay" (replayOk #[gLd2]) &&
  mustHold "3c.discardHandIdsLoop" ldNormOk &&
  mustHold "3.replay" (replayOk #[gLd3]) &&
  mustHold "3d.discardRandomly" rdSyncOk &&
  mustHold "3.replay" (replayOk #[gRd1]) &&
  mustHold "3d.discardRandomly" rdPauseOk &&
  mustHold "3.replay" (replayOk #[gRd2]) &&
  mustHold "3d.discardRandomly" rdNormOk &&
  mustHold "3.replay" (replayOk #[gRd3]) &&
  mustHold "3e.discardNonlandFrom" nlSyncOk &&
  mustHold "3.replay" (replayOk #[gNl1]) &&
  mustHold "3e.discardNonlandFrom" nlPauseOk &&
  mustHold "3.replay" (replayOk #[gNl2]) &&
  mustHold "3e.discardNonlandFrom" nlNormOk &&
  mustHold "3.replay" (replayOk #[gNl3]) &&
  mustHold "3f.cleanupOk" cleanupOk &&
  mustHold "3.replay" (replayOk #[gCl1]) &&
  mustHold "3.replay" (replayOk #[gClEx1]) &&
  mustHold "3.replay" (replayOk #[gClEx2])

#guard
  -- 3g. Sacrifices: `sacrificeToGraveyard` and `.movedAsSacrificed`:
  let sacCheck (g0 : Game) (f : Game → ObjectId → Game) (needle : String) (exiled : Bool) :
      Game × Bool :=
    let g0 := addPermanent g0 bear me me
    let bid := (g0.battlefield.filter (·.name == bear.name))[0]!.id
    let g1 := resolveChoice24i1 (f g0 bid)
    let logs := newLogs24i1 g0 g1
    let ok :=
      if exiled then
        (g1.followMovedToZone? bid (· == .exile)).isSome && !logs.any (·.contains needle) &&
          logs.any (·.contains s!"{bear.name} is exiled instead of dying (CR 614.6)")
      else
        (g1.followMovedToZone? bid (· == .graveyard me)).isSome && logs.any (·.contains needle)
    (g1, ok)
  let sacToGy (g : Game) (bid : ObjectId) : Game :=
    g.sacrificeToGraveyard (g.object! bid) s!"P24 sacrifices {bear.name}"
  let (gSt1, stSyncOk) := sacCheck gSync sacToGy "P24 sacrifices" true
  let (gSt2, stPauseOk) := sacCheck gPause sacToGy "P24 sacrifices" true
  let (gSt3, stNormOk) := sacCheck miniAfterDraw sacToGy "P24 sacrifices" false
  let movedSac (g : Game) (bid : ObjectId) : Game :=
    g.applyEffect me { body := Instruction.sacrifice .this } #[] (sourceId := some bid)
  let (gMs1, msSyncOk) := sacCheck gSync movedSac "is sacrificed" true
  let (gMs2, msPauseOk) := sacCheck gPause movedSac "is sacrificed" true
  let (gMs3, msNormOk) := sacCheck miniAfterDraw movedSac "is sacrificed" false
  mustHold "3g.sacrificeToGraveyard" stSyncOk &&
  mustHold "3.replay" (replayOk #[gSt1]) &&
  mustHold "3g.sacrificeToGraveyard" stPauseOk &&
  mustHold "3.replay" (replayOk #[gSt2]) &&
  mustHold "3g.sacrificeToGraveyard" stNormOk &&
  mustHold "3.replay" (replayOk #[gSt3]) &&
  mustHold "3g.movedAsSacrificed" msSyncOk &&
  mustHold "3.replay" (replayOk #[gMs1]) &&
  mustHold "3g.movedAsSacrificed" msPauseOk &&
  mustHold "3.replay" (replayOk #[gMs2]) &&
  mustHold "3g.movedAsSacrificed" msNormOk &&
  mustHold "3.replay" (replayOk #[gMs3])

end Part4G22

-- 4. CR 303.4g stack-Aura graveyard log gated on arrival, non-battlefield `exileInstead`
--    wording (CR 614.6 / 700.4), and Palantír influence log gated on counter delta (CR 122.1).
#guard
  let auraDef : CardDef := aura "P24 Hostless Aura" ManaCost.empty "Enchant creature"
  let auraOnStack (g : Game) : Game × ObjectId :=
    let g := insertObject g auraDef me .stack (some me)
    let aid := (g.objects.filter (fun o => o.name == auraDef.name && o.zone == .stack))[0]!.id
    (g.putStackEntry me aid, aid)
  let auraRun (g0 : Game) : Game × Game × ObjectId :=
    let (g0, aid) := auraOnStack g0
    let g1 := (g0.move aid .battlefield none (cause := some testCause)).1
    (g0, resolveChoice24i1 g1, aid)
  let goesLog := "goes to the graveyard (can't be attached legally; CR 303.4g)"
  let (gA0, gA1, aNormId) := auraRun miniAfterDraw
  let (gAS0, gAS1, aSyncId) := auraRun (withGyExile24i1 miniAfterDraw false)
  let (gAP0, gAP1, aPauseId) := auraRun (withGyExile24i1 miniAfterDraw true)
  let aura303Ok : Bool :=
    (gA1.followMovedToZone? aNormId (· == .graveyard me)).isSome &&
    (newLogs24i1 gA0 gA1).any (·.contains goesLog) &&
    (gAS1.followMovedToZone? aSyncId (· == .exile)).isSome &&
    !(newLogs24i1 gAS0 gAS1).any (·.contains goesLog) &&
    (newLogs24i1 gAS0 gAS1).any (·.contains s!"{auraDef.name} is exiled instead of going to a graveyard (CR 614.6)") &&
    !(newLogs24i1 gAS0 gAS1).any (·.contains "instead of dying") &&
    (gAP1.followMovedToZone? aPauseId (· == .exile)).isSome &&
    !(newLogs24i1 gAP0 gAP1).any (·.contains goesLog)

  -- Palantír: `mult := 0` leaves no influence counter (no log, still scries); a paused
  -- counter-put replacement defers the log until the counter lands:
  let gPl0 : Game := addPermanent miniAfterDraw bear me me
  let plId := (gPl0.battlefield.filter (·.name == bear.name))[0]!.id
  let gPlZero0 : Game := withCounterReps24i1 gPl0 plId .influence false
  let palantirTrig : TriggeredAbility := TriggeredAbility.onYourEndStepPalantir
  let gPlZero1 : Game := gPlZero0.applyTriggeredAbility me palantirTrig (some plId) #[.player opp24i1]
  let gPlPause0 : Game := withCounterReps24i1 gPl0 plId .influence true
  let gPlPause1 : Game := gPlPause0.applyTriggeredAbility me palantirTrig (some plId) #[.player opp24i1]
  let gPlPause2 : Game := resolveChoice24i1 gPlPause1
  let gPlNorm1 : Game := gPl0.applyTriggeredAbility me palantirTrig (some plId) #[.player opp24i1]
  let isScry (g : Game) : Bool := match g.pending with | .scry p 2 => p == me | _ => false
  let palantirOk : Bool :=
    (gPlZero1.object! plId).status.influence == 0 &&
    !(newLogs24i1 gPlZero0 gPlZero1).any (·.contains "gets an influence counter") &&
    isScry gPlZero1 &&
    paused24i1 gPlPause1 &&
    !(newLogs24i1 gPlPause0 gPlPause1).any (·.contains "gets an influence counter") &&
    (gPlPause2.object! plId).status.influence > 0 &&
    (newLogs24i1 gPlPause0 gPlPause2).any (·.contains "gets an influence counter") &&
    isScry gPlPause2 &&
    (newLogs24i1 gPl0 gPlNorm1).any (·.contains "gets an influence counter")
  mustHold "4a.aura303Ok" aura303Ok &&
  mustHold "4b.palantirOk" palantirOk &&
  mustHold "4.replay" (replayOk #[gA1, gAS1, gAP1, gPlZero1, gPlPause1, gPlPause2, gPlNorm1])

end Phase24Item1EventAlignment

section Phase24Item2EventAlignment

def opp24i2 : PlayerId := ⟨1⟩

def newLogs24i2 (g0 g : Game) : Array String := g.log.extract g0.log.size g.log.size

def isErr24i2 (r : Except String Game) : Bool :=
  match r with
  | .error _ => true
  | .ok _ => false

/-- A sorcery with mana cost `{1}` and flashback `{3}` (CR 702.34a). -/
def fbDraw24i2 : CardDef := {
  name := "P24i2 Flashback Draw"
  manaCost := ManaCost.ofGeneric 1
  types := #[.sorcery]
  keywords := #[.flashback (CostSpec.ofGeneric 3)]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
}

def freeDraw24i2 : CardDef := {
  name := "P24i2 Free Draw"
  manaCost := ManaCost.empty
  types := #[.sorcery]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
}

/-- A creature with a `{2}` sorcery Adventure (CR 716.2). -/
def adventurer24i2 : CardDef := {
  bear with
  name := "P24i2 Adventurer"
  subFaces := #[{
    kind := .adventure
    name := "P24i2 Side Quest"
    manaCost := ManaCost.ofGeneric 2
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }}]
}

/-- *Galadriel's Dismissal* (HOC; `Mtg.Engine.Catalog.galadrielSDismissal`, not imported
here): `{W}` instant, kicker `{2}{W}`, "Target creature phases out. If this spell was kicked,
each creature target player controls phases out instead." (`Effect.phaseOutKicker`). -/
def dismissal24i2 : CardDef := {
  name := "Galadriel's Dismissal"
  manaCost := ManaCost.ofColor .white
  types := #[.instant]
  keywords := #[.kicker (CostSpec.ofMana (ManaCost.ofGenericAndColor 2 .white))]
  spellAbility := some { effect := Effect.phaseOutKicker }
}

/-- *Iron Hills Stalwart*'s ETB (`Mtg.Engine.Catalog.ironHillsStalwart`, not imported here):
"attach target Equipment you control to up to one target creature you control". -/
def stalwart24i2 : CardDef := {
  bear with
  name := "P24i2 Stalwart"
  triggeredAbilities := #[TriggeredAbility.onEnterAttachTargetEquipment]
}

def gyId24i2 (g : Game) (name : String) : ObjectId :=
  ((g.player me).graveyard.filter (fun id => (g.object! id).name == name))[0]!

def stackId24i2 (g : Game) (name : String) : ObjectId :=
  (g.objects.filter (fun o => o.name == name && o.zone == .stack))[0]!.id

/-- No zone change was replaced by the CR 702.34a flashback exile replacement. -/
def noFlashbackExile24i2 (g : Game) : Bool :=
  !g.events.any (fun e =>
    match e.cause? with
    | some (.replaced rep _) => rep.kind == .flashbackExile
    | _ => false)

-- 1. CR 106.6 / 118.9 / 400.7 / 601.2b,f / 611.2a / 702.34a Flashback cost & exile scoping,
--    active-duration `hasFlashbackPermission`, and `canPayAnnouncedAdditional` restriction flags.
#guard
  -- 1a. A real Flashback cast pays the flashback cost and is exiled as it leaves the stack:
  let gFb0 : Game := (insertObject miniAfterDraw fbDraw24i2 me (.graveyard me)).addMana me .colorless 3
  let fbGyId := gyId24i2 gFb0 fbDraw24i2.name
  let gFbProp : Game := mustApply gFb0 me (.cast fbGyId)
  let gFbCast : Game := mustApply gFbProp me .pay
  let fbSpId := stackId24i2 gFbCast fbDraw24i2.name
  let (gFbMoved, fbMovedId) := gFbCast.move fbSpId (.graveyard me) none
  let realFlashbackOk :=
    gFbProp.proposedSpell.any (·.cost.manaValue == 3) &&
    gFbCast.stack.size == 1 &&
    gFbCast.castViaFlashback (gFbCast.object! fbSpId) &&
    (gFbMoved.object! fbMovedId).zone == .exile &&
    !noFlashbackExile24i2 gFbMoved

  -- 1b. *Bilbo, Thief in the Night*-style `mayCastFromGraveyard` of the same card is NOT a
  --     Flashback cast: it pays the `{1}` mana cost, and leaving the stack applies only the
  --     card's own "exile it instead" replacement (no CR 616.1 choice against flashback exile):
  let gBb0 : Game := (insertObject miniAfterDraw fbDraw24i2 me (.graveyard me)).addMana me .colorless 1
  let bbGyId := gyId24i2 gBb0 fbDraw24i2.name
  let gBb1 : Game := (gBb0.change (.pushContinuationFrame {})).change
    (.pending (.resolutionChoice me (.castDuringResolution {
      eligible := #[bbGyId]
      withoutPaying := false
      exileInstantSorceryInstead := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromGraveyardArtifactInstantOrSorcery
    })))
  let gBbProp : Game := mustApply gBb1 me (.cast bbGyId)
  let gBbCast : Game := mustApply gBbProp me .pay
  let bbSpId := stackId24i2 gBbCast fbDraw24i2.name
  let (gBbMoved, bbMovedId) := gBbCast.move bbSpId (.graveyard me) none
  let bilboNotFlashbackOk :=
    gBbProp.proposedSpell.any (·.cost.manaValue == 1) &&
    gBbCast.stack.size == 1 &&
    !gBbCast.castViaFlashback (gBbCast.object! bbSpId) &&
    !(match gBbMoved.pending with | .chooseReplacement .. => true | _ => false) &&
    (gBbMoved.object! bbMovedId).zone == .exile &&
    noFlashbackExile24i2 gBbMoved &&
    gBbCast.playCostStart (gBbCast.object! bbSpId) fbDraw24i2 == fbDraw24i2.manaCost

  -- 1c. `hasFlashbackPermission` reads the grant only while its duration is active: a grant that
  --     expired for another reason (an earlier cleanup) no longer matches once the card moved:
  let gPm0 : Game := insertObject miniAfterDraw bear me (.graveyard me)
  let pmGyId := gyId24i2 gPm0 bear.name
  let gPmLive : Game := gPm0.createEffect (.flashbackUntilEot pmGyId) (cause := some testCause)
  let gPmExp : Game := gPmLive.expireEffect (.flashbackUntilEot pmGyId)
  let (gPmLiveSt, liveStId) := gPmLive.move pmGyId .stack (some me)
  let (gPmExpSt, expStId) := gPmExp.move pmGyId .stack (some me)
  let permDurationOk :=
    gPmLive.hasFlashbackPermission (gPmLive.object! pmGyId) &&
    !gPmExp.hasFlashbackPermission (gPmExp.object! pmGyId) &&
    gPmLiveSt.hasFlashbackPermission (gPmLiveSt.object! liveStId) &&
    !gPmExpSt.hasFlashbackPermission (gPmExpSt.object! expStId)

  -- 1d. `canPayAnnouncedAdditional` honours every CR 106.6 restriction flag for the spell:
  let addl (nm : String) (tys : Array CardType) (subs : Array CardSubtype) : CardDef :=
    { name := nm, manaCost := ManaCost.ofGeneric 1, types := tys, subtypes := subs
      spellAbility := some { additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.sacrificeArtifactOrCreatureOrPayGeneric 2)] }}
  let instDef := addl "P24i2 Addl Instant" #[.instant] #[]
  let heroDef := addl "P24i2 Addl Hero" #[.creature] #[.hero]
  let villDef := addl "P24i2 Addl Villain" #[.creature] #[.villain]
  let artDef := addl "P24i2 Addl Artifact" #[.artifact] #[]
  let plainDef := addl "P24i2 Addl Plain" #[.creature] #[]
  let payWith (d : CardDef) (pool : ManaPool) : Bool :=
    let g := insertObject miniAfterDraw d me (.hand me)
    g.canPayAnnouncedAdditional me (g.object! (g.player me).hand.back!) pool
  let pInst := ManaPool.empty.add .colorless 3 (restriction := some .instantOrSorcery)
  let pHero := ManaPool.empty.add .colorless 3 (restriction := some .hero)
  let pVill := ManaPool.empty.add .colorless 3 (restriction := some .villain)
  let pCant := ManaPool.empty.add .colorless 3 (restriction := some .cantNonartifact)
  let pCreat := ManaPool.empty.add .colorless 3 (restriction := some .creatureSource)
  let pFree := ManaPool.empty.add .colorless 3
  let restrictionFlagsOk :=
    payWith instDef pInst && !payWith plainDef pInst &&
    payWith heroDef pHero && !payWith plainDef pHero &&
    payWith villDef pVill && !payWith plainDef pVill &&
    payWith artDef pCant && !payWith plainDef pCant &&
    !payWith plainDef pCreat && payWith plainDef pFree
  mustHold "1a.realFlashbackOk" realFlashbackOk &&
  mustHold "1b.bilboNotFlashbackOk" bilboNotFlashbackOk &&
  mustHold "1c.permDurationOk" permDurationOk &&
  mustHold "1d.restrictionFlagsOk" restrictionFlagsOk &&
  mustHold "1.replay" (replayOk #[gFbProp, gFbCast, gFbMoved, gBbProp, gBbCast, gBbMoved])

-- 2. CR 601.2b–c / 702.33a,d,g / 734.1 target-replacing Kicker (*Galadriel's Dismissal*).
#guard
  -- With no creature anywhere only the kicked "target player" is legal: the spell may still be
  -- proposed; kicking proceeds to player targets, declining the kicker reverses the proposal.
  let gGd0 : Game :=
    (insertObject miniAfterDraw dismissal24i2 me (.hand me)).addMana me (.colored .white) 4
  let gdId := (gGd0.player me).hand.back!
  let gGdProp : Game := mustApply gGd0 me (.cast gdId)
  let gGdKick : Game := mustApply gGdProp me (.announceKicker true)
  let gdKickSpell := gGdKick.object! gGdKick.stack.back!.objectId
  let gGdTgt : Game := mustApply gGdKick me (.target (.player opp24i2))
  let gGdPaid : Game := mustApply gGdTgt me .pay
  let gGdNoKick : Game := mustApply gGdProp me (.announceKicker false)
  let kickerOk :=
    !gGd0.battlefield.any (fun o => gGd0.isCreature o) &&
    gGd0.canCast me (gGd0.object! gdId) &&
    dismissal24i2.kicker.isSome &&
    gGdProp.pending == .chooseKicker me &&
    gGdKick.pending == .chooseTargets me &&
    (gGdKick.legalProposedTargets me gdKickSpell).contains (.player opp24i2) &&
    gGdPaid.stack.size == 1 &&
    gGdPaid.wasKicked gGdPaid.stack.back!.objectId &&
    gGdNoKick.proposedSpell.isNone &&
    gGdNoKick.stack.isEmpty &&
    (gGdNoKick.player me).hand.contains gdId &&
    (newLogs24i2 gGd0 gGdNoKick).any (·.contains "has no legal target and can't be cast")
  mustHold "2.kickerOk" kickerOk &&
  mustHold "2.replay" (replayOk #[gGdProp, gGdKick, gGdTgt, gGdPaid, gGdNoKick])

-- 3. CR 601.3e / 716.3a–b Adventure library-top & life payment, and CR 608.2d / 734.1
--    *Cosmic Cube* `Pending.mayCastFromLooked` legality & checkpoint.
#guard
  -- 3a. A creature-only library-top permission can't cast the (sorcery) Adventure half:
  let topCasterDef : CardDef := { bear with name := "P24i2 Top Caster", staticAbilities := #[.mayCastCreaturesFromTop] }
  let gTop0 : Game := insertObject (addPermanent miniAfterDraw topCasterDef me me) adventurer24i2 me (.library me)
  let topAdvId := (gTop0.player me).library.back!
  let topAdventureOk :=
    !gTop0.canCastAdventure me (gTop0.object! topAdvId) &&
    isErr24i2 (gTop0.apply me (.castAdventure topAdvId)) &&
    gTop0.canCast me (gTop0.object! topAdvId)

  -- 3b. "Pay life equal to its mana value" reads the Adventure spell (MV 2), not the creature (MV 0):
  let gLf0 : Game := insertObject miniAfterDraw adventurer24i2 me .exile
  let lfId := (gLf0.objects.filter (fun o => o.name == adventurer24i2.name && o.zone == .exile))[0]!.id
  let gLf1 : Game := gLf0.createEffect
    (.playPermission lfId { player := me, whileExiled := true, payLifeEqualManaValue := true })
    (cause := some testCause)
  let gLfProp : Game := mustApply gLf1 me (.castAdventure lfId)
  let gLfPaid : Game := mustApply gLfProp me .pay
  let lifeAdventureOk :=
    gLfProp.proposedSpell.any (·.payLife == 2) &&
    gLfPaid.stack.size == 1 &&
    (gLfPaid.player me).life + 2 == (gLf1.player me).life

  -- 3c. Cosmic Cube rejects a looked-at card with no legal target or an unpayable mandatory
  --     sacrifice, but accepts a castable one:
  let remDef : CardDef := {
    name := "P24i2 Removal", manaCost := ManaCost.empty, types := #[.sorcery]
    spellAbility := some { effect := { targets := .creature, body := Instruction.destroy (.target 0) } }}
  let sacDef : CardDef := { freeDraw24i2 with name := "P24i2 Sac Draw", spellAbility := some { additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }}
  let gCc0 : Game :=
    insertObject (insertObject (insertObject miniAfterDraw freeDraw24i2 me (.library me)) sacDef me (.library me))
      remDef me (.library me)
  let ccLib := (gCc0.player me).library
  let ccRemId := ccLib.back!
  let ccSacId := ccLib[ccLib.size - 2]!
  let ccDrawId := ccLib[ccLib.size - 3]!
  let gCcAsk : Game := gCc0.change (.pending (.resolutionChoice me (.castDuringResolution (.looked me #[ccRemId, ccSacId, ccDrawId] 10))))
  let cubeLegalityOk :=
    isErr24i2 (gCcAsk.apply me (.cast ccRemId)) &&
    isErr24i2 (gCcAsk.apply me (.cast ccSacId)) &&
    !isErr24i2 (gCcAsk.apply me (.cast ccDrawId))

  -- 3d. A proposal from the looked-at cards that is reversed (declining *Galadriel's
  --     Dismissal*'s kicker with no creature) restores `castDuringResolution (.looked ..)` with the cards
  --     still on top; declining afterwards bottoms them:
  let gCg0 : Game := insertObject (insertObject miniAfterDraw freeDraw24i2 me (.library me)) dismissal24i2 me (.library me)
  let cgLib := (gCg0.player me).library
  let cgGdId := cgLib.back!
  let cgDrawId := cgLib[cgLib.size - 2]!
  let cgIds := #[cgGdId, cgDrawId]
  let gCgAsk : Game := gCg0.change (.pending (.resolutionChoice me (.castDuringResolution (.looked me cgIds 10))))
  let gCgProp : Game := mustApply gCgAsk me (.cast cgGdId)
  let gCgRev : Game := mustApply gCgProp me (.announceKicker false)
  let gCgDec : Game := mustApply gCgRev me .decline
  let cubeCheckpointOk :=
    gCgProp.pending == .chooseKicker me &&
    gCgRev.pending == .resolutionChoice me (.castDuringResolution (.looked me cgIds 10)) &&
    gCgRev.proposedSpell.isNone &&
    gCgRev.stack.isEmpty &&
    gCgRev.postCastCleanup.isNone &&
    (gCgRev.player me).library.back? == some cgGdId &&
    (gCgRev.player me).library[(gCgRev.player me).library.size - 2]? == some cgDrawId &&
    gCgDec.pending == .none &&
    (gCgDec.player me).library.back? != some cgGdId &&
    (gCgDec.player me).library.back? != some cgDrawId
  mustHold "3a.topAdventureOk" topAdventureOk &&
  mustHold "3b.lifeAdventureOk" lifeAdventureOk &&
  mustHold "3c.cubeLegalityOk" cubeLegalityOk &&
  mustHold "3d.cubeCheckpointOk" cubeCheckpointOk &&
  mustHold "3.replay" (replayOk #[gLfProp, gLfPaid, gCgProp, gCgRev, gCgDec])

-- 4. CR 115.1a–d / 115.3 / 601.2c / 603.3c–d multi-slot legality, `targetCount` minimums, and
--    *Iron Hills Stalwart*'s mandatory Equipment slot.
#guard
  -- 4a. "Target artifact you control and a second target artifact you control" needs two
  --     different artifacts (CR 115.3):
  let trinket : CardDef := { name := "P24i2 Trinket", types := #[.artifact] }
  let gArt1 : Game := addPermanent miniAfterDraw trinket me me
  let gArt2 : Game := addPermanent gArt1 trinket me me
  let twoArtifactsOk :=
    (gArt1.legalTargetsForSpec me .twoArtifactsYouControl).isEmpty &&
    (gArt2.legalTargetsForSpec me .twoArtifactsYouControl).size == 4 &&
    (miniAfterDraw.legalTargetsForSpec me .twoPlayers).size == 2

  -- 4b. "Two target nonland permanents that share a card type" needs such a pair (CR 205.2a):
  let gSh1 : Game := addPermanent (addPermanent miniAfterDraw bear me me) trinket opp24i2 opp24i2
  let gSh2 : Game := addPermanent gSh1 hero opp24i2 opp24i2
  let sharingTypeOk :=
    (gSh1.legalTargetsForSpec me .twoNonlandsSharingType).isEmpty &&
    !(gSh2.legalTargetsForSpec me .twoNonlandsSharingType).isEmpty

  -- 4c. A single "target" announcing two targets needs two distinct legal targets unless it
  --     allows zero (spell modes and triggers alike):
  let twoEff : Effect := {
    targets := (.ofDomain .creature (.exact 2))
    body := Instruction.destroy (.target 0) }
  let twoTrig : TriggeredAbility := TriggeredAbility.mkTrigger .thisEnters twoEff
  let gTc1 : Game := addPermanent miniAfterDraw bear me me
  let gTc2 : Game := addPermanent gTc1 hero opp24i2 opp24i2
  let tcSrc := (gTc1.battlefield.filter (·.name == bear.name))[0]!.id
  let targetCountOk :=
    !gTc1.modeIsChoosable me twoEff &&
    gTc2.modeIsChoosable me twoEff &&
    gTc1.modeIsChoosable me { twoEff with targets := twoEff.targets.asUpTo 2 } &&
    gTc1.triggerHasNoLegalTarget me twoTrig tcSrc &&
    !gTc2.triggerHasNoLegalTarget me twoTrig tcSrc

  -- 4d. *Iron Hills Stalwart*: the Equipment slot is required, only the creature slot is
  --     "up to one", so the trigger has no legal target without an Equipment:
  let stalwartAb := stalwart24i2.triggeredAbilities[0]!
  let blade : CardDef := { name := "P24i2 Blade", types := #[.artifact], subtypes := #[.equipment] }
  let gSt0 : Game := addPermanent miniAfterDraw stalwart24i2 me me
  let stId := (gSt0.battlefield.filter (·.name == stalwart24i2.name))[0]!.id
  let gSt1 : Game := addPermanent gSt0 blade me me
  let stalwartOk :=
    !stalwartAb.allowsZeroTargets &&
    !TargetSpec.isOptionalSlot .equipmentYouControlThenCreatureYouControl 0 &&
    TargetSpec.isOptionalSlot .equipmentYouControlThenCreatureYouControl 1 &&
    gSt0.triggerHasNoLegalTarget me stalwartAb stId &&
    !gSt1.triggerHasNoLegalTarget me stalwartAb stId
  mustHold "4a.twoArtifactsOk" twoArtifactsOk &&
  mustHold "4b.sharingTypeOk" sharingTypeOk &&
  mustHold "4c.targetCountOk" targetCountOk &&
  mustHold "4d.stalwartOk" stalwartOk

end Phase24Item2EventAlignment

end Mtg.Engine.EventTests
