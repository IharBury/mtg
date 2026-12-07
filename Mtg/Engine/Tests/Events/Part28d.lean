import Mtg.Engine.Agent
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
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

/-! ### Phase 20: Static-Rule `.continuous` Scope Loss, Multiplayer `cantBeBlockedByPlayer`, Indefinite-Clone ETB, `.entersTappedAndAttacking`, & Multi-Slot Target Bucketing Regressions -/
section Phase20Regressions

-- Block 1: Koloth, Aura untap self-locking, multiplayer The Black Gate, and indefinite clone ETBs
namespace Part28dG1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g0__s3 := (emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain

private def g0 := g0__s3.change (.priority p0)

private def g3 := g0.change (.addPlayer { id := p2, name := "P20 Third" })

private def bear22 : CardDef := creature "P20 Bear" ManaCost.empty #[.bear] 2 2

-- 4. Live indefinite clone ETB cards:
--    (a) `Catalog.dominionSaboteur`: copies legendary permanent with counters -> non-legendary, keeps counters.
private def leg44Def : CardDef := {
  creature "P20 Legend" ManaCost.empty #[.warrior] 4 4 with supertypes := #[.legendary]
}

#guard
  let tribbleSub : CardSubtype := CardSubtype.ofOracleD "Tribble"
  let tribbleDef : CardDef := creature "P20 Tribble" ManaCost.empty #[tribbleSub] 1 1
  -- 1. Live `Catalog.kolothTribbleHunter`:
  --    Tribbles get +1/+0 and are goaded by Koloth's controller; Koloth and non-Tribbles are NOT goaded;
  --    in 3-player combat on p1's turn, p1's Tribble must attack p2 (not stay home, not attack p0).
  let gKol0 :=
    addPermanent (addPermanent (addPermanent (addPermanent g3 Catalog.kolothTribbleHunter p0 p0)
      tribbleDef p0 p0) tribbleDef p1 p1) bear22 p1 p1
  let kolId := (gKol0.permanentsOf p0).find? (·.name == Catalog.kolothTribbleHunter.name) |>.get!.id
  let p0TribId := (gKol0.permanentsOf p0).find? (·.name == "P20 Tribble") |>.get!.id
  let p1TribId := (gKol0.permanentsOf p1).find? (·.name == "P20 Tribble") |>.get!.id
  let p1BearId := (gKol0.permanentsOf p1).find? (·.name == "P20 Bear") |>.get!.id
  -- Make it p1's declare-attackers step (addPermanent already sets summoningSick := false).
  let gKolAtk0 := (readyControlledForTurn gKol0 p1).beginStep .declareAttackers
  let kolNoAtkErr :=
    match gKolAtk0.apply p1 (.declareAttackers #[]) with
    | .error _ => true
    | .ok _ => false
  let kolAtkGoaderErr :=
    match gKolAtk0.apply p1 (.declareAttackers #[p1TribId] (some p0)) with
    | .error _ => true
    | .ok _ => false
  let gKolAtkP2 := mustApply gKolAtk0 p1 (.declareAttackers #[p1TribId] (some p2))
  let kolothOk :=
    gKol0.power (gKol0.object! p0TribId) == 2 &&
    gKol0.toughness (gKol0.object! p0TribId) == 1 &&
    gKol0.power (gKol0.object! p1TribId) == 2 &&
    gKol0.toughness (gKol0.object! p1TribId) == 1 &&
    gKol0.power (gKol0.object! kolId) == 3 &&
    gKol0.effectiveGoadersOf (gKol0.object! kolId) == #[] &&
    gKol0.effectiveGoadersOf (gKol0.object! p1BearId) == #[] &&
    gKol0.effectiveGoadersOf (gKol0.object! p1TribId) == #[p0] &&
    kolNoAtkErr && kolAtkGoaderErr &&
    (gKolAtkP2.object! p1TribId).status.attackingTarget == some (.player p2)
  mustHold "p20_koloth" kolothOk &&
  mustHold "p20.block1.replay" (replayOk #[gKolAtkP2])

#guard
  -- 2. Aura untap self-locking (`Catalog.frozenInIce`, `Catalog.enchantedRiverSGrasp`, `Catalog.infiniteCoursework`):
  --    Enchanted creature is locked / skips untap step; the tapped Aura itself is NOT self-locked and untaps!
  let bearA : CardDef := creature "P20 BearA" ManaCost.empty #[.bear] 2 2
  let bearB : CardDef := creature "P20 BearB" ManaCost.empty #[.bear] 2 2
  let bearC : CardDef := creature "P20 BearC" ManaCost.empty #[.bear] 2 2
  let gAura0 :=
    addPermanent (addPermanent (addPermanent g0 bearA p0 p0) bearB p0 p0) bearC p0 p0
  let bearAId := (gAura0.permanentsOf p0).find? (·.name == "P20 BearA") |>.get!.id
  let bearBId := (gAura0.permanentsOf p0).find? (·.name == "P20 BearB") |>.get!.id
  let bearCId := (gAura0.permanentsOf p0).find? (·.name == "P20 BearC") |>.get!.id
  let gAura1 :=
    addPermanent (addPermanent (addPermanent gAura0 Catalog.frozenInIce p0 p0)
      Catalog.enchantedRiverSGrasp p0 p0) Catalog.infiniteCoursework p0 p0
  let frozenId := (gAura1.permanentsOf p0).find? (·.name == Catalog.frozenInIce.name) |>.get!.id
  let graspId := (gAura1.permanentsOf p0).find? (·.name == Catalog.enchantedRiverSGrasp.name) |>.get!.id
  let courseId := (gAura1.permanentsOf p0).find? (·.name == Catalog.infiniteCoursework.name) |>.get!.id
  let gAuraAtt :=
    ((gAura1.attachSourceTo (gAura1.object! frozenId) (gAura1.object! bearAId) (cause := some testCause)).attachSourceTo
      (gAura1.object! graspId) (gAura1.object! bearBId) (cause := some testCause)).attachSourceTo
      (gAura1.object! courseId) (gAura1.object! bearCId) (cause := some testCause)
  let gAura2 :=
    (((((gAuraAtt.becomeTapped (gAuraAtt.object! bearAId) (cause := some testCause)).becomeTapped
      (gAuraAtt.object! bearBId) (cause := some testCause)).becomeTapped
      (gAuraAtt.object! bearCId) (cause := some testCause)).becomeTapped
      (gAuraAtt.object! frozenId) (cause := some testCause)).becomeTapped
      (gAuraAtt.object! graspId) (cause := some testCause)).becomeTapped
      (gAuraAtt.object! courseId) (cause := some testCause)
  let gTryUntapBearA := gAura2.untapPermanent (gAura2.object! bearAId) (cause := some testCause)
  let gTryUntapFrozen := gAura2.untapPermanent (gAura2.object! frozenId) (cause := some testCause)
  let gUntapStep :=
    gAura2.untapStepPermanents #[bearAId, bearBId, bearCId, frozenId, graspId, courseId]
  let auraUntapOk :=
    gAura2.hostCantBecomeUntapped (gAura2.object! bearAId) &&
    !gAura2.hostCantBecomeUntapped (gAura2.object! frozenId) &&
    (gTryUntapBearA.object! bearAId).status.tapped &&
    !(gTryUntapFrozen.object! frozenId).status.tapped &&
    gAura2.hostSkipsUntapStep (gAura2.object! bearBId) &&
    !gAura2.hostSkipsUntapStep (gAura2.object! graspId) &&
    gAura2.hostSkipsUntapStep (gAura2.object! bearCId) &&
    !gAura2.hostSkipsUntapStep (gAura2.object! courseId) &&
    (gUntapStep.object! bearAId).status.tapped &&
    (gUntapStep.object! bearBId).status.tapped &&
    (gUntapStep.object! bearCId).status.tapped &&
    !(gUntapStep.object! frozenId).status.tapped &&
    !(gUntapStep.object! graspId).status.tapped &&
    !(gUntapStep.object! courseId).status.tapped
  mustHold "p20_auraUntap" auraUntapOk &&
  mustHold "p20.block1.replay" (replayOk #[gTryUntapBearA]) &&
  mustHold "p20.block1.replay" (replayOk #[gTryUntapFrozen]) &&
  mustHold "p20.block1.replay" (replayOk #[gUntapStep])

#guard
  -- 3. Multiplayer `Catalog.theBlackGate`:
  --    Two activations choosing tied players p1 and p2 keep BOTH restricted defenders on `cantBeBlockedByPlayer`,
  --    blocking creatures of both p1 and p2 in `canBlock`.
  let gBg0 :=
    ((addPermanent (addPermanent (addPermanent (addPermanent g3 Catalog.theBlackGate p0 p0)
      bear22 p0 p0) bear22 p1 p1) bear22 p2 p2).gainLife p1 5 (cause := some testCause)).gainLife p2 5 (cause := some testCause)
  let bgId := (gBg0.permanentsOf p0).find? (·.name == Catalog.theBlackGate.name) |>.get!.id
  let bgAtkId := (gBg0.permanentsOf p0).find? (·.name == "P20 Bear") |>.get!.id
  let bgP1BlkId := (gBg0.permanentsOf p1).find? (·.name == "P20 Bear") |>.get!.id
  let bgP2BlkId := (gBg0.permanentsOf p2).find? (·.name == "P20 Bear") |>.get!.id
  let bgAb := Catalog.theBlackGate.activatedAbilities[1]!
  let gBgPrompt1 := gBg0.applyAbilityEffect p0 bgAb.effect #[.permanent bgAtkId] (sourceId := some bgId)
  let gBgAfterP1 :=
    match gBgPrompt1.pending with
    | .resolutionChoice q (.chooseOption (.player players _ _)) =>
      match players.findIdx? (· == p1) with
      | some idx => mustApply gBgPrompt1 q (.chooseMode idx)
      | none => gBgPrompt1
    | _ => gBgPrompt1
  let gBgPrompt2 := gBgAfterP1.applyAbilityEffect p0 bgAb.effect #[.permanent bgAtkId] (sourceId := some bgId)
  let gBgBoth :=
    match gBgPrompt2.pending with
    | .resolutionChoice q (.chooseOption (.player players _ _)) =>
      match players.findIdx? (· == p2) with
      | some idx => mustApply gBgPrompt2 q (.chooseMode idx)
      | none => gBgPrompt2
    | _ => gBgPrompt2
  let bgRestricted := gBgBoth.cantBeBlockedByPlayer (gBgBoth.object! bgAtkId)
  let gBgAtkP1 := mustApply (gBgBoth.beginStep .declareAttackers) p0 (.declareAttackers #[bgAtkId] (some p1))
  let gBgAtkP2 := mustApply (gBgBoth.beginStep .declareAttackers) p0 (.declareAttackers #[bgAtkId] (some p2))
  let blackGateMultiOk :=
    bgRestricted.size == 2 &&
    bgRestricted.contains p1 &&
    bgRestricted.contains p2 &&
    !gBgAtkP1.canBlock (gBgAtkP1.object! bgP1BlkId) (gBgAtkP1.object! bgAtkId) &&
    !gBgAtkP2.canBlock (gBgAtkP2.object! bgP2BlkId) (gBgAtkP2.object! bgAtkId)
  let gSab0__s53 :=
    insertObject (addPermanent g0 leg44Def p0 p0) Catalog.dominionSaboteur p0 (.hand p0)
  let legId := (gSab0__s53.permanentsOf p0).find? (·.name == "P20 Legend") |>.get!.id
  let sabHandId := (gSab0__s53.player p0).hand.back!
  let gSab0 :=
    (gSab0__s53.putCountersCore legId .plusOnePlusOne 2 (cause := some testCause)).putCountersCore
      legId .charge 1 (cause := some testCause)
  let (gSabPrompt, _) := gSab0.move sabHandId .battlefield (some p0) (cause := some testCause)
  let gSabDone := (mustApply gSabPrompt p0 (.choosePermanents #[legId])).receivePriority p0
  let sabCopy? := (gSabDone.permanentsOf p0).find? (fun o => o.id != legId && gSabDone.name o == "P20 Legend")
  let dominionSaboteurOk :=
    (match gSabPrompt.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gSabDone.pending == .none &&
    (gSabDone.findObject? legId).any (·.isOnBattlefield) &&
    sabCopy?.any (fun c =>
      !gSabDone.hasSupertype c .legendary &&
      c.status.counterCount .plusOnePlusOne == 2 &&
      c.status.counterCount .charge == 1 &&
      gSabDone.power c == 6 && gSabDone.toughness c == 6)
  mustHold "p20_blackGateMulti" blackGateMultiOk &&
  mustHold "p20.block1.replay" (replayOk #[gBgAtkP1]) &&
  mustHold "p20.block1.replay" (replayOk #[gBgAtkP2]) &&
  mustHold "p20_dominionSaboteur" dominionSaboteurOk &&
  mustHold "p20.block1.replay" (replayOk #[gSabDone])

#guard
  let spySub : CardSubtype := CardSubtype.ofOracleD "Spy"
  --    (b) `Catalog.colossalCloneMaster`: copies legendary creature -> non-legendary + land-variety P/T CDA!
  let plainsDef : CardDef := { name := "P20 Plains", types := #[.land], subtypes := #[.plains] }
  let islandDef : CardDef := { name := "P20 Island", types := #[.land], subtypes := #[.island] }
  let swampDef : CardDef := { name := "P20 Swamp", types := #[.land], subtypes := #[.swamp] }
  let gCcm0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent (addPermanent g0 leg44Def p0 p0)
        plainsDef p0 p0) plainsDef p0 p0) islandDef p0 p0)
      Catalog.colossalCloneMaster p0 (.hand p0)
  let ccmLegId := (gCcm0.permanentsOf p0).find? (·.name == "P20 Legend") |>.get!.id
  let ccmHandId := (gCcm0.player p0).hand.back!
  let (gCcmPrompt, _) := gCcm0.move ccmHandId .battlefield (some p0) (cause := some testCause)
  let gCcmDone := (mustApply gCcmPrompt p0 (.choosePermanents #[ccmLegId])).receivePriority p0
  let ccmCopy? := (gCcmDone.permanentsOf p0).find? (fun o => o.id != ccmLegId && gCcmDone.name o == "P20 Legend")
  let gCcm3Lands := addPermanent gCcmDone swampDef p0 p0
  let colossalCloneOk :=
    gCcmDone.pending == .none &&
    (gCcmDone.findObject? ccmLegId).any (·.isOnBattlefield) &&
    ccmCopy?.any (fun c =>
      !gCcmDone.hasSupertype c .legendary &&
      gCcmDone.power c == 2 && gCcmDone.toughness c == 2 &&
      gCcm3Lands.power (gCcm3Lands.object! c.id) == 3 &&
      gCcm3Lands.toughness (gCcm3Lands.object! c.id) == 3)
  --    (c) `Catalog.voqTorchbearer`: offers creature cards in ANY graveyard (not battlefield), adds Klingon Spy + menace.
  let gyBeastDef : CardDef := creature "P20 GyBeast" ManaCost.empty #[.beast] 5 5
  let gVoq0 :=
    insertObject
      (insertObject (addPermanent g0 bear22 p0 p0) gyBeastDef p1 (.graveyard p1))
      Catalog.voqTorchbearer p0 (.hand p0)
  let voqBfBearId := (gVoq0.permanentsOf p0).find? (·.name == "P20 Bear") |>.get!.id
  let voqGyBeastId := (gVoq0.player p1).graveyard.back!
  let voqHandId := (gVoq0.player p0).hand.back!
  let (gVoqPrompt, _) := gVoq0.move voqHandId .battlefield (some p0) (cause := some testCause)
  let voqChoices : Array ReplacementId :=
    match gVoqPrompt.pending with
    | .chooseReplacement _ cs => cs
    | _ => #[]
  let gVoqDone := mustApply gVoqPrompt p0 (.choosePermanents #[voqGyBeastId])
  let voqCopy? := (gVoqDone.permanentsOf p0).find? (fun o => gVoqDone.name o == "P20 GyBeast")
  let voqOk :=
    voqChoices.any (fun r => r.kind == ReplacementEffectKind.entersAsCopy && r.grantor == some voqGyBeastId) &&
    !voqChoices.any (fun r => r.grantor == some voqBfBearId) &&
    gVoqDone.pending == Pending.none &&
    voqCopy?.any (fun c =>
      gVoqDone.power c == 5 && gVoqDone.toughness c == 5 &&
      gVoqDone.hasSubtype c .beast &&
      gVoqDone.hasSubtype c .klingon &&
      gVoqDone.hasSubtype c spySub &&
      gVoqDone.hasMenace c)
  mustHold "p20_colossalClone" colossalCloneOk &&
  mustHold "p20.block1.replay" (replayOk #[gCcm3Lands]) &&
  mustHold "p20_voq" voqOk &&
  mustHold "p20.block1.replay" (replayOk #[gVoqDone])

#guard
  let trillSub : CardSubtype := CardSubtype.ofOracleD "Trill"
  --    (d) `Catalog.ezriDaxNewlyJoined`: offers ONLY creature cards in YOUR graveyard put there from battlefield this turn;
  --        renames to "Ezri Dax, Newly Joined", adds legendary + Trill in addition to other types.
  let myDiedDef : CardDef := creature "P20 MyDied" ManaCost.empty #[.scout] 3 4
  let myMilledDef : CardDef := creature "P20 MyMilled" ManaCost.empty #[.elf] 2 2
  let oppDiedDef : CardDef := creature "P20 OppDied" ManaCost.empty #[.orc] 4 4
  let gEz0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent g0 bear22 p0 p0) myDiedDef p0 p0) oppDiedDef p1 p1)
      myMilledDef p0 (.graveyard p0)
  let ezBfBearId := (gEz0.permanentsOf p0).find? (·.name == "P20 Bear") |>.get!.id
  let ezMyMilledId := (gEz0.player p0).graveyard.back!
  let ezMyBfId := (gEz0.permanentsOf p0).find? (·.name == "P20 MyDied") |>.get!.id
  let ezOppBfId := (gEz0.permanentsOf p1).find? (·.name == "P20 OppDied") |>.get!.id
  let (gEz1, ezMyDiedId) := gEz0.move ezMyBfId (.graveyard p0) none (cause := some testCause)
  let (gEz2, ezOppDiedId) := gEz1.move ezOppBfId (.graveyard p1) none (cause := some testCause)
  let gEz3 := insertObject gEz2 Catalog.ezriDaxNewlyJoined p0 (.hand p0)
  let ezHandId := (gEz3.player p0).hand.back!
  let (gEzPrompt, _) := gEz3.move ezHandId .battlefield (some p0) (cause := some testCause)
  let ezChoices : Array ReplacementId :=
    match gEzPrompt.pending with
    | .chooseReplacement _ cs => cs
    | _ => #[]
  let gEzDone := mustApply gEzPrompt p0 (.choosePermanents #[ezMyDiedId])
  let ezCopy? := (gEzDone.permanentsOf p0).find? (fun o => gEzDone.name o == "Ezri Dax, Newly Joined")
  let ezriOk :=
    ezChoices.any (fun r => r.kind == ReplacementEffectKind.entersAsCopy && r.grantor == some ezMyDiedId) &&
    !ezChoices.any (fun r => r.grantor == some ezBfBearId) &&
    !ezChoices.any (fun r => r.grantor == some ezMyMilledId) &&
    !ezChoices.any (fun r => r.grantor == some ezOppDiedId) &&
    gEzDone.pending == Pending.none &&
    ezCopy?.any (fun c =>
      gEzDone.power c == 3 && gEzDone.toughness c == 4 &&
      gEzDone.hasSupertype c .legendary &&
      gEzDone.hasSubtype c trillSub &&
      gEzDone.hasSubtype c .scout)
  mustHold "p20_ezri" ezriOk &&
  mustHold "p20.block1.replay" (replayOk #[gEzDone])

end Part28dG1

-- Block 2: Kira Nerys ETB attacking, Common Goal, Thorin Mountain-king, Quarrel `sequenceAllTargetsIllegal` & cross-slot `legalTargetsForSpec`
namespace Part28dG2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g0__s3 := (emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain

private def g0 := g0__s3.change (.priority p0)

private def g3 := g0.change (.addPlayer { id := p2, name := "P20 Third" })

private def bear22 : CardDef := creature "P20 Bear" ManaCost.empty #[.bear] 2 2

#guard
  let atkDef : CardDef := creature "P20 Attacker" ManaCost.empty #[.soldier] 2 2
  let enterCreaDef : CardDef := creature "P20 FlashScout" ManaCost.empty #[.scout] 2 2
  -- 5. Live `Catalog.kiraNerysFirebrand`:
  --    (a) 2-player token ETB & creature move ETB during combat while controlling an attacker ->
  --        enters tapped and attacking p1 AND emits `CombatEvent.becameAttacking`.
  let gKira2_0 :=
    insertObject
      (addPermanent (addPermanent g0 Catalog.kiraNerysFirebrand p0 p0) atkDef p0 p0)
      enterCreaDef p0 (.hand p0)
  let k2AtkId := (gKira2_0.permanentsOf p0).find? (·.name == "P20 Attacker") |>.get!.id
  let k2HandId := (gKira2_0.player p0).hand.back!
  let gKira2Comb :=
    mustApply (gKira2_0.beginStep .declareAttackers) p0 (.declareAttackers #[k2AtkId] (some p1))
  let preTok2Ev := gKira2Comb.events.size
  let (gKira2Tok, tok2) := gKira2Comb.createOneToken p0 bear22 (cause := some testCause)
  let tok2BecameAtk :=
    (gKira2Tok.events.extract preTok2Ev gKira2Tok.events.size).any fun e =>
      match e.change with
      | .rules (.combat (.becameAttacking snap (.player q))) => snap.id == tok2.id && q == p1
      | _ => false
  let preMove2Ev := gKira2Comb.events.size
  let (gKira2Move, moved2Id) := gKira2Comb.move k2HandId .battlefield (some p0) (cause := some testCause)
  let move2BecameAtk :=
    (gKira2Move.events.extract preMove2Ev gKira2Move.events.size).any fun e =>
      match e.change with
      | .rules (.combat (.becameAttacking snap (.player q))) => snap.id == moved2Id && q == p1
      | _ => false
  --    (b) 3-player multiplayer choice: pauses on `Pending.chooseReplacement` offering p1 and p2;
  --        choosing p2 enters tapped and attacking p2 and emits `CombatEvent.becameAttacking` targeting p2!
  let gKira3_0 :=
    insertObject
      (addPermanent (addPermanent g3 Catalog.kiraNerysFirebrand p0 p0) atkDef p0 p0)
      enterCreaDef p0 (.hand p0)
  let k3AtkId := (gKira3_0.permanentsOf p0).find? (·.name == "P20 Attacker") |>.get!.id
  let k3HandId := (gKira3_0.player p0).hand.back!
  let gKira3Comb :=
    mustApply (gKira3_0.beginStep .declareAttackers) p0 (.declareAttackers #[k3AtkId] (some p1))
  let (gKira3TokPrompt, _) := gKira3Comb.createOneToken p0 bear22 (cause := some testCause)
  let k3TokChoices : Array ReplacementId :=
    match gKira3TokPrompt.pending with | .chooseReplacement _ cs => cs | _ => #[]
  let k3TokPickP2? := k3TokChoices.find? fun c => c.kind == .entersTappedAndAttacking (some (.player p2))
  let preTok3Ev := gKira3TokPrompt.events.size
  let gKira3TokDone := mustApply gKira3TokPrompt p0 (.chooseReplacement k3TokPickP2?.get!)
  let k3TokObj? := (gKira3TokDone.permanentsOf p0).find? (fun o => o.printed.isToken && o.name == "P20 Bear")
  let tok3BecameAtk :=
    (gKira3TokDone.events.extract preTok3Ev gKira3TokDone.events.size).any fun e =>
      match e.change with
      | .rules (.combat (.becameAttacking snap (.player q))) =>
        k3TokObj?.any (·.id == snap.id) && q == p2
      | _ => false
  let (gKira3MovePrompt, _) := gKira3Comb.move k3HandId .battlefield (some p0) (cause := some testCause)
  let k3MoveChoices : Array ReplacementId :=
    match gKira3MovePrompt.pending with | .chooseReplacement _ cs => cs | _ => #[]
  let k3MovePickP2? := k3MoveChoices.find? fun c => c.kind == .entersTappedAndAttacking (some (.player p2))
  let preMove3Ev := gKira3MovePrompt.events.size
  let gKira3MoveDone := mustApply gKira3MovePrompt p0 (.chooseReplacement k3MovePickP2?.get!)
  let k3MoveObj? := (gKira3MoveDone.permanentsOf p0).find? (fun o => o.name == "P20 FlashScout")
  let move3BecameAtk :=
    (gKira3MoveDone.events.extract preMove3Ev gKira3MoveDone.events.size).any fun e =>
      match e.change with
      | .rules (.combat (.becameAttacking snap (.player q))) =>
        k3MoveObj?.any (·.id == snap.id) && q == p2
      | _ => false
  let kiraOk :=
    (gKira2Tok.object! tok2.id).status.tapped &&
    (gKira2Tok.object! tok2.id).status.attackingTarget == some (.player p1) &&
    tok2BecameAtk &&
    (gKira2Move.object! moved2Id).status.tapped &&
    (gKira2Move.object! moved2Id).status.attackingTarget == some (.player p1) &&
    move2BecameAtk &&
    k3TokChoices.any (·.kind == .entersTappedAndAttacking (some (.player p1))) &&
    k3TokPickP2?.isSome &&
    gKira3TokDone.pending == .none &&
    k3TokObj?.any (fun o => o.status.tapped && o.status.attackingTarget == some (.player p2)) &&
    tok3BecameAtk &&
    k3MoveChoices.any (·.kind == .entersTappedAndAttacking (some (.player p1))) &&
    k3MovePickP2?.isSome &&
    gKira3MoveDone.pending == .none &&
    k3MoveObj?.any (fun o => o.status.tapped && o.status.attackingTarget == some (.player p2)) &&
    move3BecameAtk
  mustHold "p20_kiraNerys" kiraOk &&
  mustHold "p20.block2.replay" (replayOk #[gKira2Tok]) &&
  mustHold "p20.block2.replay" (replayOk #[gKira2Move]) &&
  mustHold "p20.block2.replay" (replayOk #[gKira3TokDone]) &&
  mustHold "p20.block2.replay" (replayOk #[gKira3MoveDone])

#guard
  -- 6. Live `Catalog.commonGoal`:
  --    (a) Partial variable-count live cast choosing 1 friendly creature + `.decline` (skipping flat pos 1) + 1 opponent creature -> 3 damage!
  --    (b) Full live cast choosing 2 friendly creatures + 1 opponent creature -> 7 damage!
  let c3Def : CardDef := creature "P20 Friendly3" ManaCost.empty #[.bear] 3 3
  let c4Def : CardDef := creature "P20 Friendly4" ManaCost.empty #[.bear] 4 4
  let oppBigDef : CardDef := creature "P20 OppTen" ManaCost.empty #[.giant] 10 10
  let gCg0 :=
    (insertObject (addPermanent (addPermanent (addPermanent g0 c3Def p0 p0) c4Def p0 p0) oppBigDef p1 p1)
      Catalog.commonGoal p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .green }, { mana := .colorless }])
  let cg3Id := (gCg0.permanentsOf p0).find? (·.name == "P20 Friendly3") |>.get!.id
  let cg4Id := (gCg0.permanentsOf p0).find? (·.name == "P20 Friendly4") |>.get!.id
  let cgOppId := (gCg0.permanentsOf p1).find? (·.name == "P20 OppTen") |>.get!.id
  let cgCardId := (gCg0.player p0).hand.back!
  let gCgOneCast :=
    mustApply (mustApply (mustApply (mustApply gCg0 p0 (.cast cgCardId))
      p0 (.target (.permanent cg3Id))) p0 (.target (.permanent cgOppId))) p0 .pay
  let gCgOneDone := mustApply (mustApply gCgOneCast p0 .pass) p1 .pass
  let gCgTwoCast :=
    mustApply (mustApply (mustApply (mustApply gCg0 p0 (.cast cgCardId))
      p0 (.targets #[.permanent cg3Id, .permanent cg4Id])) p0 (.target (.permanent cgOppId))) p0 .pay
  let gCgTwoDone := mustApply (mustApply gCgTwoCast p0 .pass) p1 .pass
  let commonGoalOk :=
    gCgOneDone.pending == .none &&
    (gCgOneDone.object! cgOppId).status.damage == 3 &&
    gCgTwoDone.pending == .none &&
    (gCgTwoDone.object! cgOppId).status.damage == 7
  -- 7. Live `Catalog.thorinMountainKing`:
  --    (a) Live ETB choosing 1 Equipment (auto-skipping flat pos 1..99) + 1 creature (pos 100):
  --        attaches eq1 to ally and fires reflexive damage trigger dealing 4 damage to opp5!
  --    (b) Live ETB declining slot 0 (`.decline` skipping pos 0..99) + 1 creature (pos 100):
  --        resolves cleanly without fizzling, attaches nothing, and fires NO reflexive trigger!
  let eq1Def : CardDef := { name := "P20 SwordA", types := #[.artifact], subtypes := #[.equipment] }
  let eq2Def : CardDef := { name := "P20 SwordB", types := #[.artifact], subtypes := #[.equipment] }
  let ally4Def : CardDef := creature "P20 AllyFour" ManaCost.empty #[.dwarf] 4 4
  let opp5Def : CardDef := creature "P20 OppFive" ManaCost.empty #[.orc] 5 5
  let gTh0 :=
    (insertObject
      (addPermanent (addPermanent (addPermanent (addPermanent g0 eq1Def p0 p0)
        eq2Def p0 p0) ally4Def p0 p0) opp5Def p1 p1)
      Catalog.thorinMountainKing p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[
        { mana := .colored .red }, { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let thEq1Id := (gTh0.permanentsOf p0).find? (·.name == "P20 SwordA") |>.get!.id
  let thEq2Id := (gTh0.permanentsOf p0).find? (·.name == "P20 SwordB") |>.get!.id
  let thAllyId := (gTh0.permanentsOf p0).find? (·.name == "P20 AllyFour") |>.get!.id
  let thOppId := (gTh0.permanentsOf p1).find? (·.name == "P20 OppFive") |>.get!.id
  let thCardId := (gTh0.player p0).hand.back!
  let gThCast := mustApply (mustApply gTh0 p0 (.cast thCardId)) p0 .pay
  let gThEtbPrompt := mustApply (mustApply gThCast p0 .pass) p1 .pass
  -- (a) 1 Equipment (auto-skips 1..99) + ally (pos 100) -> attaches eq1 -> reflexive trigger deals 4 damage to opp5
  let gThOneAnn :=
    mustApply (mustApply gThEtbPrompt p0 (.target (.permanent thEq1Id)))
      p0 (.target (.permanent thAllyId))
  let gThOneRefl := mustApply (mustApply gThOneAnn p0 .pass) p1 .pass
  let gThOneDone :=
    mustApply (mustApply (mustApply gThOneRefl p0 (.target (.permanent thOppId))) p0 .pass) p1 .pass
  -- (b) 0 Equipment (decline slot 0 skipping 0..99) + ally (pos 100) -> resolves cleanly, no attach, no reflexive trigger
  let gThZeroAnn :=
    mustApply (mustApply gThEtbPrompt p0 .decline) p0 (.target (.permanent thAllyId))
  let gThZeroDone := mustApply (mustApply gThZeroAnn p0 .pass) p1 .pass
  let thorinOk :=
    gThEtbPrompt.pending == .chooseTargets p0 &&
    (gThOneRefl.object! thEq1Id).attachedTo == some thAllyId &&
    (gThOneRefl.object! thEq2Id).attachedTo.isNone &&
    gThOneRefl.pending == .chooseTargets p0 &&
    gThOneDone.pending == .none &&
    (gThOneDone.object! thOppId).status.damage == 4 &&
    gThZeroDone.pending == .none &&
    gThZeroDone.stack.isEmpty &&
    (gThZeroDone.object! thEq1Id).attachedTo.isNone &&
    (gThZeroDone.object! thEq2Id).attachedTo.isNone &&
    !(gThZeroDone.log.any (fun s => (s.splitOn "all its targets are illegal").length > 1))
  mustHold "p20_commonGoal" commonGoalOk &&
  mustHold "p20.block2.replay" (replayOk #[gCgOneDone]) &&
  mustHold "p20.block2.replay" (replayOk #[gCgTwoDone]) &&
  mustHold "p20_thorin" thorinOk &&
  mustHold "p20.block2.replay" (replayOk #[gThOneDone]) &&
  mustHold "p20.block2.replay" (replayOk #[gThZeroDone])

#guard
  -- 8. Live `Catalog.quarrel` `sequenceAllTargetsIllegal` & cross-slot dependent `legalTargetsForSpec`:
  let gQ0 := addPermanent (addPermanent g0 bear22 p0 p0) bear22 p1 p1
  let qP0BearId := (gQ0.permanentsOf p0).find? (·.name == "P20 Bear") |>.get!.id
  let qP1BearId := (gQ0.permanentsOf p1).find? (·.name == "P20 Bear") |>.get!.id
  let qEff := Catalog.quarrel.spellAbility.get!.effect
  let qTargets := #[Target.permanent qP0BearId, Target.permanent qP1BearId]
  let gQHalf := gQ0.createEffect (.layered (.objects #[qP0BearId]) (.control p1) .indefinite) (cause := some testCause)
  let gQSwap := gQHalf.createEffect (.layered (.objects #[qP1BearId]) (.control p0) .indefinite) (cause := some testCause)
  -- Cross-slot dependent `legalTargetsForSpec`: slot 0 = opponent (mandatory), slot 1 = creature they control (mandatory).
  let depSpec : TargetSpec := {
    slots := #[
      { domain := .player .opponent, count := .exact 1 },
      { domain := .object .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.target 0))]),
        count := .exact 1 }
    ]
  }
  let gDepEmpty := g3
  let gDepP2Only := addPermanent g3 bear22 p2 p2
  let depP2BearId := (gDepP2Only.permanentsOf p2).find? (·.name == "P20 Bear") |>.get!.id
  let depCandsEmpty := gDepEmpty.legalTargetsForSpec p0 depSpec
  let depCandsP2 := gDepP2Only.legalTargetsForSpec p0 depSpec
  let quarrelAndDepOk :=
    !gQ0.sequenceAllTargetsIllegal p0 qEff qTargets &&
    !gQHalf.sequenceAllTargetsIllegal p0 qEff qTargets &&
    gQSwap.sequenceAllTargetsIllegal p0 qEff qTargets &&
    depCandsEmpty.isEmpty &&
    depCandsP2.contains (.player p2) &&
    depCandsP2.contains (.permanent depP2BearId)
  mustHold "p20_quarrelAndDep" quarrelAndDepOk &&
  mustHold "p20.block2.replay" (replayOk #[gQSwap])

end Part28dG2

end Phase20Regressions

end Mtg.Engine.EventTests
