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

/-! ### Phase 21: Live-Catalog Silent Parser Drops, `Effect.beneficialHint` Inversion & `CombatQueries` Delegation -/
section Phase21Regressions

-- Block 1: Live Hawkeye, Night Nurse, Commander Spock, Rules of Acquisition (Modes 1 & 2),
-- Jace Multiverse Architect, and Winter Tormented Loner.
namespace Part28dG3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def bear22 : CardDef := creature "P21 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def bearB : CardDef := creature "P21 BearB" (ManaCost.ofGeneric 2) #[.bear] 2 2

#guard
  -- 1. Live `Catalog.hawkeyeMasterMarksman`:
  --    (a) Declining `{1}` queues NO reflexive trigger.
  --    (b) Paying `{1}` twice queues the CR 603.12 reflexive modal trigger with `maxModes = 2`;
  --        choosing Net (mode 0) + Explosive (mode 1) stops oppBear blocking & deals 2 to p1.
  let gHawk0 :=
    (addPermanent (addPermanent g0 Catalog.hawkeyeMasterMarksman p0 p0) bear22 p1 p1).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .red }, { mana := .colored .red }])
  let hawkId := (gHawk0.permanentsOf p0).find? (·.name == Catalog.hawkeyeMasterMarksman.name) |>.get!.id
  let hawkOppBearId := (gHawk0.permanentsOf p1).find? (·.name == "P21 Bear") |>.get!.id
  let hawkAb := Catalog.hawkeyeMasterMarksman.triggeredAbilities[0]!
  let gHawkPrompt := gHawk0.applyTriggeredAbility p0 hawkAb (some hawkId)
  let gHawkDeclined := mustApply gHawkPrompt p0 .decline
  let gHawkPaid2 := mustApply gHawkPrompt p0 (.chooseMode 2)
  let gHawkModes := mustApply (mustApply gHawkPaid2 p0 (.chooseMode 0)) p0 (.chooseMode 1)
  let gHawkTgts := mustApply (mustApply gHawkModes p0 (.target (.permanent hawkOppBearId))) p0 (.target (.player p1))
  let gHawkDone := mustApply (mustApply gHawkTgts p0 .pass) p1 .pass
  let hawkeyeOk :=
    gHawkDeclined.pending == .none &&
    gHawkDeclined.stack.isEmpty &&
    (gHawkDeclined.player p0).manaPool.red == 2 &&
    (gHawkDone.player p0).manaPool.red == 0 &&
    gHawkDone.cantBlockUntilEot (gHawkDone.object! hawkOppBearId) &&
    (gHawkDone.player p1).life == (gHawk0.player p1).life - 2
  -- 2. Live `Catalog.nightNurseHealerOfHeroes`:
  --    Only permanent cards put into your graveyard from anywhere THIS turn are legal targets
  --    (card discarded/moved from hand this turn is legal; card put into graveyard on a prior turn is rejected).
  let gNnTurn1 := insertObject g0 bear22 p0 (.graveyard p0)
  let nnOldId := (gNnTurn1.player p0).graveyard.back!
  let gNnTurn2 := insertObject gNnTurn1.startNextTurnAndBegin.startNextTurnAndBegin bearB p0 (.hand p0)
  let nnHandId := (gNnTurn2.player p0).hand.back!
  let (gNnMoved, nnFreshId) := gNnTurn2.move nnHandId (.graveyard p0) none (cause := some testCause)
  let gNnEnter0 := insertObject gNnMoved Catalog.nightNurseHealerOfHeroes p0 (.hand p0)
  let nnHandCardId := (gNnEnter0.player p0).hand.back!
  let (gNnEntered, _) := gNnEnter0.move nnHandCardId .battlefield (some p0) (cause := some testCause)
  let gNnPrompt := gNnEntered.receivePriority p0
  let nnOldRejected :=
    match gNnPrompt.apply p0 (.target (.card nnOldId)) with
    | .error _ => true
    | .ok _ => false
  let gNnChosen := mustApply gNnPrompt p0 (.target (.card nnFreshId))
  let gNnDone := mustApply (mustApply gNnChosen p0 .pass) p1 .pass
  let nightNurseOk :=
    gNnPrompt.pending == .chooseTargets p0 &&
    nnOldRejected &&
    gNnDone.pending == .none &&
    (gNnDone.player p0).hand.any (fun id => (gNnDone.object! id).name == "P21 BearB") &&
    (gNnDone.player p0).graveyard.any (fun id => (gNnDone.object! id).name == "P21 Bear")
  -- 3. Live `Catalog.commanderSpock`:
  --    (a) Nonland revealed (MV 2, 0 lands controlled) stays on top -> final `ifCond` sees it on top -> draws it!
  --    (b) Land revealed and put onto battlefield tapped -> no longer on top -> does NOT draw a card!
  let spockAb := Catalog.commanderSpock.triggeredAbilities[0]!
  let gSpNon0 := insertObject (addPermanent g0 Catalog.commanderSpock p0 p0) bear22 p0 (.library p0)
  let spNonId := (gSpNon0.permanentsOf p0).find? (·.name == Catalog.commanderSpock.name) |>.get!.id
  let gSpNonDone := gSpNon0.applyTriggeredAbility p0 spockAb (some spNonId)
  let gSpLand0 := insertObject (addPermanent g0 Catalog.commanderSpock p0 p0) forest p0 (.library p0)
  let spLandId := (gSpLand0.permanentsOf p0).find? (·.name == Catalog.commanderSpock.name) |>.get!.id
  let gSpLandPrompt := gSpLand0.applyTriggeredAbility p0 spockAb (some spLandId)
  let gSpLandDone := mustApply gSpLandPrompt p0 .accept
  let spockOk :=
    gSpNonDone.pending == .none &&
    (gSpNonDone.player p0).hand.size == (gSpNon0.player p0).hand.size + 1 &&
    (gSpNonDone.player p0).hand.any (fun id => (gSpNonDone.object! id).name == "P21 Bear") &&
    gSpLandDone.pending == .none &&
    (gSpLandDone.permanentsOf p0).any (fun o => o.name == forest.name && o.status.tapped) &&
    (gSpLandDone.player p0).hand.size == (gSpLand0.player p0).hand.size
  mustHold "p21_hawkeye" hawkeyeOk &&
  mustHold "p21.block1.replay" (replayOk #[gHawkDeclined]) &&
  mustHold "p21.block1.replay" (replayOk #[gHawkDone]) &&
  mustHold "p21_nightNurse" nightNurseOk &&
  mustHold "p21.block1.replay" (replayOk #[gNnDone]) &&
  mustHold "p21_spock" spockOk &&
  mustHold "p21.block1.replay" (replayOk #[gSpNonDone]) &&
  mustHold "p21.block1.replay" (replayOk #[gSpLandDone])

#guard
  -- 4. Live `Catalog.rulesOfAcquisition`:
  --    (a) Mode 1: p0 steals p1's nonland permanent AND p1 (the prior controller) draws 3 cards, p0 draws 0!
  --    (b) Mode 2 (both legal): p1 steals p0's nonland permanent AND p0 draws 3 cards!
  --    (c) Mode 2 (permanent leaves before resolution -> illegal): p1 gains no control AND p0 draws 0 (Ruling 1171)!
  let gRoaBase :=
    (insertObject (addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1)
      Catalog.rulesOfAcquisition p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[
        { mana := .colored .blue }, { mana := .colored .blue },
        { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let roaMyBearId := (gRoaBase.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let roaOppBearId := (gRoaBase.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let roaCardId := (gRoaBase.player p0).hand.back!
  let roaP0Hand0 := (gRoaBase.player p0).hand.size - 1
  let roaP1Hand0 := (gRoaBase.player p1).hand.size
  -- Mode 1
  let gRoaM1Cast :=
    mustApply (mustApply (mustApply (mustApply gRoaBase p0 (.cast roaCardId))
      p0 (.chooseMode 0)) p0 (.target (.permanent roaOppBearId))) p0 .pay
  let gRoaM1Done := mustApply (mustApply gRoaM1Cast p0 .pass) p1 .pass
  -- Mode 2 (legal)
  let gRoaM2Cast :=
    mustApply (mustApply (mustApply (mustApply (mustApply gRoaBase p0 (.cast roaCardId))
      p0 (.chooseMode 1)) p0 (.target (.player p1))) p0 (.target (.permanent roaMyBearId))) p0 .pay
  let gRoaM2Done := mustApply (mustApply gRoaM2Cast p0 .pass) p1 .pass
  -- Mode 2 (permanent removed before resolution)
  let (gRoaM2Gone, _) := gRoaM2Cast.move roaMyBearId (.exile) none (cause := some testCause)
  let gRoaM2Fail := mustApply (mustApply gRoaM2Gone p0 .pass) p1 .pass
  let rulesOfAcqOk :=
    gRoaM1Done.controlledBy (gRoaM1Done.object! roaOppBearId) p0 &&
    (gRoaM1Done.player p1).hand.size == roaP1Hand0 + 3 &&
    (gRoaM1Done.player p0).hand.size == roaP0Hand0 &&
    gRoaM2Done.controlledBy (gRoaM2Done.object! roaMyBearId) p1 &&
    (gRoaM2Done.player p0).hand.size == roaP0Hand0 + 3 &&
    (gRoaM2Fail.player p0).hand.size == roaP0Hand0
  mustHold "p21_rulesOfAcq" rulesOfAcqOk &&
  mustHold "p21.block1.replay" (replayOk #[gRoaM1Done]) &&
  mustHold "p21.block1.replay" (replayOk #[gRoaM2Done]) &&
  mustHold "p21.block1.replay" (replayOk #[gRoaM2Fail])

#guard
  -- 5. Live `Catalog.jaceMultiverseArchitect`:
  --    Declining `{2}` stops p1's creatures from attacking Jaces p0 controls ONLY—NOT p0
  --    and NOT a non-Jace planeswalker p0 controls! Also verified for static & one-shot `.cantAttackPlayer ... false`.
  let nonJacePwDef : CardDef := {
    name := "P21 NonJace Walker", types := #[.planeswalker], subtypes := #[.chandra], loyalty := some 4
  }
  let gJace0 :=
    addPermanent
      (insertObject
        (insertObject g0.startNextTurnAndBegin Catalog.jaceMultiverseArchitect p0 .battlefield (some p0)
          { counters := #[(.loyalty, 4)] })
        nonJacePwDef p0 .battlefield (some p0) { counters := #[(.loyalty, 4)] })
      bear22 p1 p1
  let jaceId := (gJace0.permanentsOf p0).find? (·.name == Catalog.jaceMultiverseArchitect.name) |>.get!.id
  let otherPwId := (gJace0.permanentsOf p0).find? (·.name == "P21 NonJace Walker") |>.get!.id
  let jaceOppBearId := (gJace0.permanentsOf p1).find? (·.name == "P21 Bear") |>.get!.id
  let gJacePrompt := gJace0.applyTriggeredAbility p0 Catalog.jaceMultiverseArchitect.triggeredAbilities[0]! (some jaceId)
  let gJaceDecl := mustApply gJacePrompt p1 .decline
  let staticJaceGuardDef : CardDef := {
    name := "P21 Jace Ward", types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.combat (.cantAttackPlayer .anyObject .you
        (some (.all #[.hasSubtype (.literal .jace), .controlledBy .you])) false))
    ]
  }
  let gStaticJace := addPermanent gJace0 staticJaceGuardDef p0 p0
  let chandraOnlyEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer .anyObject .you
        (some (.all #[.hasSubtype (.literal .chandra), .hasType .planeswalker])) false)))
  }
  let jaceNounPhraseEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer
        (.all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .matchesExpr .activePlayer }])
        .you (some (.all #[.hasSubtype (.literal .jace), .controlledBy .you])) false)))
  }
  let youOrChandraEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer (.hasType .creature) .you
        (some (.all #[.hasSubtype (.literal .chandra), .controlledBy .you])) true)))
  }
  let gChandraRule0 := gJace0.applyUnified p0 chandraOnlyEff #[]
  let gChandraRule := addPermanent gChandraRule0 bearB p1 p1
  let chandraLateBearId := (gChandraRule.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let gJaceNpRule := gJace0.applyUnified p0 jaceNounPhraseEff #[]
  let gYouOrChandra0 := gJace0.applyUnified p0 youOrChandraEff #[]
  let gYouOrChandra := addPermanent gYouOrChandra0 bearB p1 p1
  let yocLateBearId := (gYouOrChandra.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let jaceOk :=
    !gJaceDecl.creatureCantAttackDest (gJaceDecl.object! jaceOppBearId) p0 false none &&
    !gJaceDecl.cantAttackJace p1 (gJaceDecl.object! otherPwId) &&
    gJaceDecl.cantAttackJace p1 (gJaceDecl.object! jaceId) &&
    gJaceNpRule.cantAttackJace p1 (gJaceNpRule.object! jaceId) &&
    !gJaceNpRule.cantAttackJace p1 (gJaceNpRule.object! otherPwId) &&
    !gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 false none &&
    !gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 true (some (gStaticJace.object! otherPwId)) &&
    gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 true (some (gStaticJace.object! jaceId)) &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 false none &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 true (some (gChandraRule.object! jaceId)) &&
    gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 true (some (gChandraRule.object! otherPwId)) &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 false none &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 true (some (gChandraRule.object! jaceId)) &&
    gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 true (some (gChandraRule.object! otherPwId)) &&
    gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 false none &&
    !gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 true (some (gYouOrChandra.object! jaceId)) &&
    gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 true (some (gYouOrChandra.object! otherPwId))
  mustHold "p21_jace" jaceOk &&
  mustHold "p21.block1.replay" (replayOk #[gJaceDecl]) &&
  mustHold "p21.block1.replay" (replayOk #[gJaceNpRule]) &&
  mustHold "p21.block1.replay" (replayOk #[gChandraRule]) &&
  mustHold "p21.block1.replay" (replayOk #[gYouOrChandra])

#guard
  -- 6. Live `Catalog.winterTormentedLoner`:
  --    Sacrificing a creature on ETB queues a CR 603.12 reflexive trigger onto the stack (leaving
  --    opponent's creature alive during the priority window) before resolving to force opponent sacrifice!
  let gWin0 := insertObject (addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1)
    Catalog.winterTormentedLoner p0 (.hand p0)
  let winHandId := (gWin0.player p0).hand.back!
  let winSacId := (gWin0.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let winOppSacId := (gWin0.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let (gWinEntered, _) := gWin0.move winHandId .battlefield (some p0) (cause := some testCause)
  let gWinStack := gWinEntered.receivePriority p0
  let gWinPrompt := mustApply (mustApply gWinStack p0 .pass) p1 .pass
  let gWinAfterSac := mustApply gWinPrompt p0 (.choosePermanents #[winSacId])
  let gWinReflRes := mustApply (mustApply gWinAfterSac p0 .pass) p1 .pass
  let gWinDone := mustApply gWinReflRes p1 (.choosePermanents #[winOppSacId])
  let winterOk :=
    gWinAfterSac.pending == .none &&
    gWinAfterSac.stack.size == 1 &&
    (gWinAfterSac.permanentsOf p1).any (·.name == "P21 BearB") &&
    gWinDone.pending == .none &&
    gWinDone.stack.isEmpty &&
    !(gWinDone.permanentsOf p1).any (·.name == "P21 BearB")
  mustHold "p21_winter" winterOk &&
  mustHold "p21.block1.replay" (replayOk #[gWinAfterSac]) &&
  mustHold "p21.block1.replay" (replayOk #[gWinDone])

end Part28dG3

-- Block 2: Live Ant-Man's Army, Super Hero Civil War Ch. III, Windcrag Siege stacking,
-- Extrapolate the Impossible (2p + 3p interactive opponent choice), `Effect.beneficialHint` / Agent
-- own-creature targeting on 4 live cards, and `isLandwalkUnblockable` via `EvalExpr`.
namespace Part28dG4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def bear22 : CardDef := creature "P21 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def bearB : CardDef := creature "P21 BearB" (ManaCost.ofGeneric 2) #[.bear] 2 2

#guard
  -- 7. Live `Catalog.antManSArmy`:
  --    ETB trigger stacks WITHOUT prompting at trigger announcement (CR 603.3c);
  --    mode choice happens ON RESOLUTION (CR 608.2d), creating the chosen Treasure token.
  let gAnt0 := insertObject g0 Catalog.antManSArmy p0 (.hand p0)
  let antHandId := (gAnt0.player p0).hand.back!
  let (gAntEntered, _) := gAnt0.move antHandId .battlefield (some p0) (cause := some testCause)
  let gAntStacked := gAntEntered.receivePriority p0
  let gAntResPrompt := mustApply (mustApply gAntStacked p0 .pass) p1 .pass
  let gAntDone := mustApply gAntResPrompt p0 (.chooseMode 1)
  let antManOk :=
    gAntStacked.pending == .none &&
    gAntStacked.stack.size == 1 &&
    (match gAntResPrompt.pending with
     | .resolutionChoice q (.chooseOption (.mode ..)) => q == p0
     | _ => false) &&
    gAntDone.pending == .none &&
    (gAntDone.permanentsOf p0).any (fun o => o.printed.isToken && gAntDone.hasSubtype o .treasure) &&
    !(gAntDone.permanentsOf p0).any (fun o => o.printed.isToken && gAntDone.hasSubtype o .food)
  -- 8. Live `Catalog.theSuperHeroCivilWar` Chapter III:
  --    `.distinct` cross-slot constraint rejects targeting the same creature twice and accepts two distinct creatures.
  let gCw0 :=
    addPermanent
      (addPermanent
        (insertObject g0 Catalog.theSuperHeroCivilWar p0 .battlefield (some p0) { counters := #[(.lore, 2)] })
        bear22 p0 p0)
      bearB p0 p0
  let cwSagaId := (gCw0.permanentsOf p0).find? (·.name == Catalog.theSuperHeroCivilWar.name) |>.get!.id
  let cwBear1Id := (gCw0.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let cwBear2Id := (gCw0.permanentsOf p0).find? (·.name == "P21 BearB") |>.get!.id
  let gCwLore3 := gCw0.withBatch (some testCause) fun g =>
    g.recordPutCounters cwSagaId .lore 1 (some p0) (cause := some testCause)
  let gCwTrigger := gCwLore3.receivePriority p0
  let gCwSlot0 := mustApply gCwTrigger p0 (.target (.permanent cwBear1Id))
  let cwSelfFightRejected :=
    match gCwSlot0.apply p0 (.target (.permanent cwBear1Id)) with
    | .error _ => true
    | .ok _ => false
  let gCwSlot1 := mustApply gCwSlot0 p0 (.target (.permanent cwBear2Id))
  let civilWarOk :=
    gCwTrigger.pending == .chooseTargets p0 &&
    cwSelfFightRejected &&
    gCwSlot1.pending == .none &&
    gCwSlot1.stack.size == 1
  -- 9. Live `Catalog.windcragSiege`:
  --    0 copies -> 1 attack trigger; 1 copy on Mardu -> 2 triggers;
  --    2 copies on Mardu -> 3 triggers (proving additive stacking rather than `.any` cap).
  let atkTrigDef : CardDef := {
    creature "P21 AttackHealer" ManaCost.empty #[.soldier] 2 2 with
    triggeredAbilities := #[TriggeredAbility.ofPattern .thisAttacks (Instruction.gainLifeFixed 1)]
  }
  let addMarduSiege (g : Game) : Game :=
    let g1 := insertObject g Catalog.windcragSiege p0 (.hand p0)
    let cid := (g1.player p0).hand.back!
    let (g2, _) := g1.putOntoBattlefield cid p0 (cause := some testCause)
    mustApply g2 p0 (.chooseMode 0)
  let runAttack (g : Game) : Nat :=
    let gComb := g.beginStep .declareAttackers
    let atkId := (gComb.permanentsOf p0).find? (·.name == "P21 AttackHealer") |>.get!.id
    let gAtk := mustApply gComb p0 (.declareAttackers #[atkId] (some p1))
    gAtk.stack.size
  let gWsBase := addPermanent g0 atkTrigDef p0 p0
  let gWsOne := addMarduSiege gWsBase
  let gWsTwo := addMarduSiege gWsOne
  let windcragOk :=
    runAttack gWsBase == 1 &&
    runAttack gWsOne == 2 &&
    runAttack gWsTwo == 3
  mustHold "p21_antMan" antManOk &&
  mustHold "p21.block2.replay" (replayOk #[gAntDone]) &&
  mustHold "p21_civilWar" civilWarOk &&
  mustHold "p21.block2.replay" (replayOk #[gCwSlot1]) &&
  mustHold "p21_windcrag" windcragOk &&
  mustHold "p21.block2.replay" (replayOk #[gWsTwo])

#guard
  let p2 : PlayerId := ⟨2⟩
  let g3 := (g0.change (.addPlayer { id := p2, name := "Liliana" }))
  -- 10. Live `Catalog.extrapolateTheImpossible`:
  --     (a) 2-player: prompts sole opponent `p1` directly.
  --     (b) 3-player: prompts `p0` to choose an opponent (`#[p1, p2]`), and picking `p2` prompts `p2`!
  let castExtrap (gBase : Game) : Game :=
    let g1 :=
      (insertObject (insertObject (insertObject gBase hillGiant p0 (.outside p0))
        crawWurm p0 (.outside p0)) Catalog.extrapolateTheImpossible p0 (.hand p0)).record
        (GameEvent.manaAdded gBase.turnNumber p0 #[{ mana := .colored .black }, { mana := .colorless }])
    let cid := (g1.player p0).hand.back!
    let gCast := mustApply (mustApply g1 p0 (.cast cid)) p0 .pay
    let gRes := mustApply (mustApply gCast p0 .pass) p1 .pass
    let gRes := if gRes.pending == .none && gRes.priority == p2 then mustApply gRes p2 .pass else gRes
    let outIds := (gRes.objects.filter (·.zone == .outside p0)).map (·.id)
    mustApply gRes p0 (.choosePermanents outIds)
  let gEx2OppPrompt := castExtrap g0
  let ex2Ids := match gEx2OppPrompt.pending with
    | .resolutionChoice q (.chooseObjects { candidates := ids, action := .extrapolatePick _, .. }) =>
      if q == p1 then ids else #[]
    | _ => #[]
  let gEx2Done := mustApply gEx2OppPrompt p1 (.choosePermanents (ex2Ids.extract 0 1))
  let gEx3PickOpp := castExtrap g3
  let gEx3P2Prompt := mustApply gEx3PickOpp p0 (.chooseMode 1)
  let ex3P2Ids := match gEx3P2Prompt.pending with
    | .resolutionChoice q (.chooseObjects { candidates := ids, action := .extrapolatePick _, .. }) =>
      if q == p2 then ids else #[]
    | _ => #[]
  let gEx3Done := mustApply gEx3P2Prompt p2 (.choosePermanents (ex3P2Ids.extract 1 2))
  let extrapolateOk :=
    ex2Ids.size == 2 &&
    (gEx2Done.player p0).hand.any (fun id => (gEx2Done.object! id).name == hillGiant.name) &&
    (match gEx3PickOpp.pending with
     | .resolutionChoice q (.chooseOption (.player ps ..)) => q == p0 && ps == #[p1, p2]
     | _ => false) &&
    ex3P2Ids.size == 2 &&
    (gEx3Done.player p0).hand.any (fun id => (gEx3Done.object! id).name == crawWurm.name)
  -- 11. Live `Effect.beneficialHint` & `Agent.choose` own-creature targeting on live
  --     `academicAscent`, `rampartHunter`, `tethermagesAdvantage`, and `smaugsFury`.
  let gAgentBoard := addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1
  let agMyBearId := (gAgentBoard.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let agentTargetsOwn (card : CardDef) (mana : Array ManaUnit) : Bool :=
    let g1 := (insertObject gAgentBoard card p0 (.hand p0)).record (GameEvent.manaAdded g0.turnNumber p0 mana)
    let cid := (g1.player p0).hand.back!
    let gCast := mustApply g1 p0 (.cast cid)
    match Agent.choose gCast p0 with
    | some (.target (.permanent oid)) => oid == agMyBearId
    | _ => false
  let gRhBoard := insertObject gAgentBoard Catalog.rampartHunter p0 (.hand p0)
  let rhHandId := (gRhBoard.player p0).hand.back!
  let (gRhEntered, _) := gRhBoard.move rhHandId .battlefield (some p0) (cause := some testCause)
  let gRhPrompt := gRhEntered.receivePriority p0
  let rhChoice := Agent.choose gRhPrompt p0
  let rhPicksOwn :=
    match rhChoice with
    | some (.target (.permanent oid)) => (gRhPrompt.findObject? oid).any (fun o => gRhPrompt.controlledBy o p0)
    | _ => false
  let beneficialAgentOk :=
    Catalog.academicAscent.spellEffect.any (·.targetPreference == .own) &&
    Catalog.rampartHunter.triggeredAbilities[0]!.effect.targetPreference == .own &&
    Catalog.tethermagesAdvantage.spellEffect.any (·.targetPreference == .own) &&
    Catalog.smaugsFury.spellEffect.any (·.targetPreference == .own) &&
    agentTargetsOwn Catalog.academicAscent #[{ mana := .colored .white }, { mana := .colorless }] &&
    agentTargetsOwn Catalog.tethermagesAdvantage #[{ mana := .colored .green }] &&
    agentTargetsOwn Catalog.smaugsFury #[{ mana := .colored .red }, { mana := .colorless }] &&
    rhPicksOwn
  mustHold "p21_extrapolate" extrapolateOk &&
  mustHold "p21.block2.replay" (replayOk #[gEx2Done]) &&
  mustHold "p21.block2.replay" (replayOk #[gEx3Done]) &&
  mustHold "p21_beneficialAgent" beneficialAgentOk

#guard
  -- 12. `Game.isLandwalkUnblockable` delegated to `EvalExpr`:
  --     evaluates arbitrary land predicates (nonbasic landwalk & tapped landwalk).
  let nonbasicWalkDef : CardDef := {
    creature "P21 NonbasicWalker" ManaCost.empty #[.scout] 2 2 with
    keywords := #[.landwalk (.all #[.hasType .land, .not (.hasSupertype .basic)])]
  }
  let tappedWalkDef : CardDef := {
    creature "P21 TappedWalker" ManaCost.empty #[.scout] 2 2 with
    keywords := #[.landwalk (.all #[.hasType .land, .tapped true])]
  }
  let nonbasicLandDef : CardDef := { name := "P21 NonbasicLand", types := #[.land] }
  let gLwBasic := addPermanent (addPermanent (addPermanent g0 nonbasicWalkDef p0 p0) tappedWalkDef p0 p0) forest p1 p1
  let lwNbId := (gLwBasic.permanentsOf p0).find? (·.name == "P21 NonbasicWalker") |>.get!.id
  let lwTapId := (gLwBasic.permanentsOf p0).find? (·.name == "P21 TappedWalker") |>.get!.id
  let lwForId := (gLwBasic.permanentsOf p1).find? (·.name == forest.name) |>.get!.id
  let gLwNonbasic := addPermanent gLwBasic nonbasicLandDef p1 p1
  let gLwTapped := gLwBasic.record (GameEvent.tapped gLwBasic.turnNumber (gLwBasic.snapshot (gLwBasic.object! lwForId)) (cause := testCause))
  let landwalkOk :=
    !gLwBasic.isLandwalkUnblockable (gLwBasic.object! lwNbId) p1 &&
    gLwNonbasic.isLandwalkUnblockable (gLwNonbasic.object! lwNbId) p1 &&
    !gLwBasic.isLandwalkUnblockable (gLwBasic.object! lwTapId) p1 &&
    gLwTapped.isLandwalkUnblockable (gLwTapped.object! lwTapId) p1
  mustHold "p21_landwalk" landwalkOk &&
  mustHold "p21.block2.replay" (replayOk #[gLwTapped])

end Part28dG4

end Phase21Regressions

/-! ### Phase 22: Live-catalog interpreter, resolution, retargeting, `ManaSolver`, and reversal fixes
(Mister Hyde Mode 2 untargeted + multi-kind counter removal, Sylvia Tilly compound `.optional` cost,
Khan Noonien Singh non-mana `.unlessPays`, A.I.M. Scientists self-connive LKI controller,
Cloak and Dagger cross-slot retargeting legality, Forsaken Monument reachability,
`ProposalReversal` `linkedObjects` remapping, Countersculpt interactive behold,
non-indestructible `.loseKeywords`, and `orderObjects` `onTop` library owner) -/
section Phase22Regressions

-- Block 1 (Tests 1–5): Mister Hyde Mode 2, Sylvia Tilly compound cost, Khan Noonien Singh
-- non-mana `.unlessPays`, A.I.M. Scientists self-connive LKI, and Cloak & Dagger cross-slot retargeting.
namespace Part28dG5

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand (emptyHand miniAfterDraw p0) p1

private def bearA : CardDef := creature "P22 BearA" ManaCost.empty #[.bear] 2 2

private def bearB : CardDef := creature "P22 BearB" ManaCost.empty #[.bear] 2 2

#guard
  -- 1. Live `Catalog.misterHydeMonsterWithin` Mode 2:
  --    (a) 1 creature with 1 counter kind -> auto-removes counter and draws a card;
  --    (b) 1 creature with 2 counter kinds (`+1/+1` + `shield`) -> opens `.counterModify`,
  --        rejects `.decline`, and choosing `.shield` removes only shield and draws;
  --    (c) 2 creatures -> opens `.chooseObjects`, rejects `.decline`, picking multi-kind creature
  --        opens `.counterModify`, choosing `.shield` removes only shield and draws.
  let runHydeMode2 (gBase : Game) : Game :=
    let gWithLib := insertObject gBase forest p0 (.library p0)
    let gUpk := gWithLib.beginStep .upkeep
    let gMode := mustApply gUpk p0 (.chooseMode 1)
    mustApply (mustApply gMode p0 .pass) p1 .pass
  let gHyde1Base :=
    addPermanent
      (addPermanent g0 Catalog.misterHydeMonsterWithin p0 p0)
      bearA p0 p0
  let hBear1Id := (gHyde1Base.permanentsOf p0).find? (·.name == "P22 BearA") |>.get!.id
  let gHyde1 := gHyde1Base.recordPutCounters hBear1Id .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  let gHyde1Done := runHydeMode2 gHyde1
  let gHydeMulti :=
    gHyde1.recordPutCounters hBear1Id .shield 1 (byPlayer := some p0) (cause := some testCause)
  let gHydeMultiPrompt := runHydeMode2 gHydeMulti
  let hydeMultiKinds :=
    match gHydeMultiPrompt.pending with
    | .resolutionChoice q (.chooseOption (.counterModify tid ks (.removeCounters 1 1 #[] _))) =>
      if q == p0 && tid == hBear1Id then ks else #[]
    | _ => #[]
  let hydeMultiDeclineErr :=
    match gHydeMultiPrompt.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let shieldIdx1 := (hydeMultiKinds.findIdx? (· == .shield)).getD 99
  let gHydeMultiDone := mustApply gHydeMultiPrompt p0 (.chooseMode shieldIdx1)
  let gHyde2Base := addPermanent gHydeMulti bearB p0 p0
  let hBear2Id := (gHyde2Base.permanentsOf p0).find? (·.name == "P22 BearB") |>.get!.id
  let gHyde2 := gHyde2Base.recordPutCounters hBear2Id .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  let gHyde2PickObj := runHydeMode2 gHyde2
  let hyde2DeclineErr :=
    match gHyde2PickObj.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let gHyde2PickKind := mustApply gHyde2PickObj p0 (.choosePermanents #[hBear1Id])
  let hyde2Kinds :=
    match gHyde2PickKind.pending with
    | .resolutionChoice q (.chooseOption (.counterModify tid ks (.removeCounters 1 1 #[] _))) =>
      if q == p0 && tid == hBear1Id then ks else #[]
    | _ => #[]
  let shieldIdx2 := (hyde2Kinds.findIdx? (· == .shield)).getD 99
  let gHyde2Done := mustApply gHyde2PickKind p0 (.chooseMode shieldIdx2)
  let hydeOk :=
    gHyde1Done.pending == .none &&
    (gHyde1Done.object! hBear1Id).status.plusOnePlusOne == 0 &&
    (gHyde1Done.player p0).hand.size == 1 &&
    hydeMultiKinds.size == 2 &&
    hydeMultiDeclineErr &&
    gHydeMultiDone.pending == .none &&
    (gHydeMultiDone.object! hBear1Id).status.counterCount .shield == 0 &&
    (gHydeMultiDone.object! hBear1Id).status.plusOnePlusOne == 1 &&
    (gHydeMultiDone.player p0).hand.size == 1 &&
    (match gHyde2PickObj.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, .. }) =>
       q == p0 && cs.contains hBear1Id && cs.contains hBear2Id
     | _ => false) &&
    hyde2DeclineErr &&
    hyde2Kinds.size == 2 &&
    gHyde2Done.pending == .none &&
    (gHyde2Done.object! hBear1Id).status.counterCount .shield == 0 &&
    (gHyde2Done.object! hBear1Id).status.plusOnePlusOne == 1 &&
    (gHyde2Done.object! hBear2Id).status.plusOnePlusOne == 1 &&
    (gHyde2Done.player p0).hand.size == 1
  mustHold "p22_hyde" hydeOk &&
  mustHold "p22.block1.replay" (replayOk #[gHyde1Done]) &&
  mustHold "p22.block1.replay" (replayOk #[gHydeMultiDone]) &&
  mustHold "p22.block1.replay" (replayOk #[gHyde2Done])

#guard
  -- 2. Live `Catalog.sylviaTillyJoyOfDiscovery` compound `.optional` (`{1}` + exile card from GY):
  --    (a) With `{1}` in pool and 0 GY cards: `.accept` errors and leaves `{1}` unspent; `.decline` resolves cleanly.
  --    (b) With `{1}` in pool and a GY card: `.accept` pays `{1}` and opens non-declinable `.chooseObjects`
  --        (rejects `.decline`), choosing the GY card exiles it and triggers reflexive `+1/+1` counter ability.
  let gSylBase :=
    (addPermanent (addPermanent g0 Catalog.sylviaTillyJoyOfDiscovery p0 p0) bearA p0 p0).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }])
  let sylBearId := (gSylBase.permanentsOf p0).find? (·.name == "P22 BearA") |>.get!.id
  let gSylEmptyPrompt :=
    let gComb := gSylBase.beginStep .beginningOfCombat
    mustApply (mustApply gComb p0 .pass) p1 .pass
  let sylEmptyAcceptErr :=
    match gSylEmptyPrompt.apply p0 .accept with
    | .error _ => true
    | .ok _ => false
  let gSylEmptyDeclined := mustApply gSylEmptyPrompt p0 .decline
  let gSylWithGy := insertObject gSylBase forest p0 (.graveyard p0)
  let sylGyId := (gSylWithGy.player p0).graveyard.back!
  let gSylGyPrompt :=
    let gComb := gSylWithGy.beginStep .beginningOfCombat
    mustApply (mustApply gComb p0 .pass) p1 .pass
  let gSylAfterMana := mustApply gSylGyPrompt p0 .accept
  let sylExileDeclineErr :=
    match gSylAfterMana.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let gSylExiled := mustApply gSylAfterMana p0 (.choosePermanents #[sylGyId])
  let gSylTargeted := mustApply gSylExiled p0 (.target (.permanent sylBearId))
  let gSylDone := mustApply (mustApply gSylTargeted p0 .pass) p1 .pass
  let sylviaOk :=
    (match gSylEmptyPrompt.pending with | .resolutionChoice q (.chooseBool ..) => q == p0 | _ => false) &&
    sylEmptyAcceptErr &&
    (gSylEmptyPrompt.player p0).manaPool.total == 1 &&
    gSylEmptyDeclined.pending == .none &&
    (gSylEmptyDeclined.player p0).manaPool.total == 1 &&
    (match gSylAfterMana.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, action := .payPickThen .., .. }) =>
       q == p0 && cs == #[sylGyId]
     | _ => false) &&
    (gSylAfterMana.player p0).manaPool.total == 0 &&
    sylExileDeclineErr &&
    (gSylExiled.player p0).graveyard.isEmpty &&
    gSylExiled.objects.any (fun o => o.zone == .exile && o.name == forest.name) &&
    gSylExiled.pending == .chooseTargets p0 &&
    gSylDone.pending == .none &&
    (gSylDone.object! sylBearId).status.plusOnePlusOne == 1
  mustHold "p22_sylvia" sylviaOk &&
  mustHold "p22.block1.replay" (replayOk #[gSylEmptyDeclined]) &&
  mustHold "p22.block1.replay" (replayOk #[gSylDone])

#guard
  -- 3. Live `Catalog.khanNoonienSingh` non-mana `.unlessPays` (`.or` sacrifice nonland or discard):
  --    (a) With a nonland permanent and hand card: opens `.chooseObjects` (not `.chooseBool`),
  --        sacrificing nonland prevents 3 life loss, discarding prevents 3 life loss, declining loses 3 life,
  --        and `Agent.choose` pays rather than declining.
  --    (b) With only a land and empty hand: resolves immediately and `p1` loses 3 life without prompting.
  let triggerKhan (gBase : Game) : Game :=
    let gH := insertObject gBase Catalog.khanNoonienSingh p0 (.hand p0)
    let kId := (gH.player p0).hand.back!
    let (gEnt, _) := gH.putOntoBattlefield kId p0 (cause := some testCause)
    let gTrig := gEnt.receivePriority p0
    mustApply (mustApply gTrig p0 .pass) p1 .pass
  let gKhanFullBase := insertObject (addPermanent g0 bearB p1 p1) forest p1 (.hand p1)
  let kBearId := (gKhanFullBase.permanentsOf p1).find? (·.name == "P22 BearB") |>.get!.id
  let kHandId := (gKhanFullBase.player p1).hand.back!
  let gKhanPrompt := triggerKhan gKhanFullBase
  let gKhanSac := mustApply gKhanPrompt p1 (.choosePermanents #[kBearId])
  let gKhanDisc := mustApply gKhanPrompt p1 (.choosePermanents #[kHandId])
  let gKhanDecl := mustApply gKhanPrompt p1 .decline
  let khanAgentPays :=
    match Agent.choose gKhanPrompt p1 with
    | some (.choosePermanents ids) => ids.size == 1 && (ids[0]! == kBearId || ids[0]! == kHandId)
    | _ => false
  let gKhanUnpayableBase := addPermanent g0 forest p1 p1
  let gKhanUnpayableDone := triggerKhan gKhanUnpayableBase
  let khanOk :=
    (match gKhanPrompt.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, action := .payPickThen .., .. }) =>
       q == p1 && cs.contains kBearId && cs.contains kHandId
     | _ => false) &&
    gKhanSac.pending == .none &&
    (gKhanSac.player p1).life == 20 &&
    (gKhanSac.permanentsOf p1).isEmpty &&
    gKhanDisc.pending == .none &&
    (gKhanDisc.player p1).life == 20 &&
    (gKhanDisc.player p1).hand.isEmpty &&
    gKhanDecl.pending == .none &&
    (gKhanDecl.player p1).life == 17 &&
    khanAgentPays &&
    gKhanUnpayableDone.pending == .none &&
    (gKhanUnpayableDone.player p1).life == 17
  -- 4. Live `Catalog.aIMScientists` self-connive LKI (CR 701.50a):
  --    `p0` enters `aIMScientists` (ETB trigger controlled by `p0`), `p1` gains control of it,
  --    then it dies before resolution -> `p1` (the LKI controller, not `p0`) draws 1 and discards 1.
  let gConn0 :=
    insertObject (insertObject (insertObject g0 forest p0 (.library p0)) forest p1 (.library p1))
      Catalog.aIMScientists p0 (.hand p0)
  let aimHandId := (gConn0.player p0).hand.back!
  let (gConnEnt, _) := gConn0.putOntoBattlefield aimHandId p0 (cause := some testCause)
  let aimBfId := (gConnEnt.permanentsOf p0).find? (·.name == Catalog.aIMScientists.name) |>.get!.id
  let gConnTrig := gConnEnt.receivePriority p0
  let gConnStolen := gConnTrig.createEffect
    (.layered (.objects #[aimBfId]) (.control p1) .indefinite) (cause := some testCause)
  let (gConnDied, _) := gConnStolen.move aimBfId (.graveyard p0) (cause := some testCause)
  let gConnRes := mustApply (mustApply gConnDied p0 .pass) p1 .pass
  let conniveLkiOk :=
    (gConnRes.player p0).hand.isEmpty &&
    (gConnRes.player p1).hand.size == 1 &&
    gConnRes.conniveSource.isSome &&
    (match gConnRes.pending with
     | .resolutionChoice q (.chooseObjects { action := .discardChain .., .. }) => q == p1
     | _ => false)
  mustHold "p22_khan" khanOk &&
  mustHold "p22.block1.replay" (replayOk #[gKhanSac]) &&
  mustHold "p22.block1.replay" (replayOk #[gKhanDisc]) &&
  mustHold "p22.block1.replay" (replayOk #[gKhanDecl]) &&
  mustHold "p22.block1.replay" (replayOk #[gKhanUnpayableDone]) &&
  mustHold "p22_conniveLki" conniveLkiOk &&
  mustHold "p22.block1.replay" (replayOk #[gConnRes])

#guard
  let p2 : PlayerId := ⟨2⟩
  let g3 := g0.change (.addPlayer { id := p2, name := "Liliana" })
  -- 5. Live `Catalog.cloakAndDaggerEntwined` cross-slot retargeting legality (CR 115.7d / 707.10c):
  --    3-player game: ETB trigger targets `(p1, p1Bear)`.
  --    `validTargetArrayForEntry (allowUnchangedIllegal := true)` rejects `(p2, p1Bear)` and accepts `(p2, p2Bear)`;
  --    interactive `offerSpellRetarget` changing slot 0 to `p2` rejects `p1Bear`, reverts to `(p1, p1Bear)` on
  --    declining slot 1, and updates to `(p2, p2Bear)` on choosing `p2Bear`.
  let gCd0 :=
    insertObject
      (addPermanent (addPermanent g3 bearA p1 p1) bearB p2 p2)
      Catalog.cloakAndDaggerEntwined p0 (.hand p0)
  let cdP1BearId := (gCd0.permanentsOf p1).find? (·.name == "P22 BearA") |>.get!.id
  let cdP2BearId := (gCd0.permanentsOf p2).find? (·.name == "P22 BearB") |>.get!.id
  let cdHandId := (gCd0.player p0).hand.back!
  let (gCdEnt, _) := gCd0.putOntoBattlefield cdHandId p0 (cause := some testCause)
  let gCdT0 := gCdEnt.receivePriority p0
  let gCdT1 := mustApply gCdT0 p0 (.target (.player p1))
  let gCdStacked := mustApply gCdT1 p0 (.target (.permanent cdP1BearId))
  let cdEntry := gCdStacked.stack[0]!
  let cdObj := gCdStacked.object! cdEntry.objectId
  let cdSpec := gCdStacked.targetSpecOf cdObj
  let cdOrigValid := gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p1, Target.permanent cdP1BearId] (allowUnchangedIllegal := true)
  let cdCrossSlotInvalid := !gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p2, Target.permanent cdP1BearId] (allowUnchangedIllegal := true)
  let cdNewPairValid := gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p2, Target.permanent cdP2BearId] (allowUnchangedIllegal := true)
  let gCdRetStrict0 := gCdStacked.beginResolutionChoice p0
    (.retargetStackObjects #[cdEntry.objectId] 0 cdEntry.targets (strictErrors := true))
    "Choose new targets for the copy"
  let gCdRetSlot1 := mustApply gCdRetStrict0 p0 (.chooseMode p2.idx)
  let cdRetRejectsP1Bear :=
    match gCdRetSlot1.apply p0 (.choosePermanents #[cdP1BearId]) with
    | .error _ => true
    | .ok _ => false
  let gCdRetDeclined := mustApply gCdRetSlot1 p0 .decline
  let gCdRetUpdated := mustApply gCdRetSlot1 p0 (.choosePermanents #[cdP2BearId])
  let gCdOffer0 := gCdStacked.offerSpellRetarget p0 cdEntry.objectId 0
  let gCdOfferUpdated := mustApply (mustApply gCdOffer0 p0 (.chooseMode p2.idx)) p0 (.choosePermanents #[cdP2BearId])
  let cloakRetargetOk :=
    cdOrigValid &&
    cdCrossSlotInvalid &&
    cdNewPairValid &&
    cdRetRejectsP1Bear &&
    gCdRetDeclined.pending == .none &&
    gCdRetDeclined.stack[0]!.targets == #[Target.player p1, Target.permanent cdP1BearId] &&
    gCdRetUpdated.pending == .none &&
    gCdRetUpdated.stack[0]!.targets == #[Target.player p2, Target.permanent cdP2BearId] &&
    gCdOfferUpdated.pending == .none &&
    gCdOfferUpdated.stack[0]!.targets == #[Target.player p2, Target.permanent cdP2BearId]
  mustHold "p22_cloakRetarget" cloakRetargetOk &&
  mustHold "p22.block1.replay" (replayOk #[gCdRetDeclined]) &&
  mustHold "p22.block1.replay" (replayOk #[gCdRetUpdated])

end Part28dG5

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
  -- Apply an `.untilEndOfCombat` -0/-2 debuff without an intervening SBA check.
  let gCReady := gC2.createEffect
    (.layered (.objects #[doomedId]) (.ptModify 0 (-2)) .untilEndOfCombat)
  let lifeBefore := (gCReady.player p0).life
  -- (a) Multi-instruction `.seq` with earlier queued work sitting at `g.tasks.back?`:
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
  -- (b) Multi-mode `runSpellModesAndEmpower` with earlier queued work sitting at `g.tasks.back?`:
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
  mustHold "acyclic_cr725_seq" seqOk &&
  mustHold "acyclic_cr725_modes" modeOk &&
  mustHold "acyclic_multiTurnFaceUp" multiTurnFaceUpOk &&
  mustHold "acyclic.replay" (replayOk #[gSeqDone]) &&
  mustHold "acyclic.replay" (replayOk #[gModeDone]) &&
  mustHold "acyclic.replay" (replayOk #[gTfuPaused]) &&
  mustHold "acyclic.replay" (replayOk #[gTfuDone])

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

#guard
  -- 5. Simultaneous `.whileTapped` expiry & pause-safe `untapStepPermanents` + `exertCleared`:
  --    (a) stacked `.whileTapped` copies collapse to one log and mid-list pause suspends
  --        remaining untaps and `exertCleared`;
  --    (b) last-permanent untap-expiry pause still runs `exertCleared` on resume (`ids = #[]`);
  --    (c) last-permanent stun-counter post-removal pause still runs `exertCleared` on resume.
  let mkUntapBoard :=
    let g1 := addPermanent (addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0)
      (creature "P28 Exerted" (ManaCost.ofGeneric 2) #[.bear] 2 2) p0 p0
    let srcId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
    let otherId := (g1.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
    let exertId := (g1.permanentsOf p0).find? (·.name == "P28 Exerted") |>.get!.id
    let g2a := g1.becomeTapped (g1.object! srcId) (cause := some testCause)
    let g2b := g2a.becomeTapped (g2a.object! otherId) (cause := some testCause)
    let g2 := g2b.record (GameEvent.exerted g2b.turnNumber (g2b.snapshot (g2b.object! exertId)) p0 (cause := testCause))
    (g2, srcId, otherId, exertId)
  -- (a) mid-list untap-expiry pause + simultaneous stacked `.whileTapped` copy collapse:
  let (gA0, srcA, otherA, exertA) := mkUntapBoard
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
  -- (b) last-permanent untap-expiry pause still clears exert on resume (`rest = #[]`):
  let (gB0, srcB, _, exertB) := mkUntapBoard
  let (gB1, _, ridB, _, _) := setupDepartedControlLinkedExile gB0 (.whileTapped srcB)
  let gBPaused := (gB1.untapStepPermanents #[srcB]).runUntilIdleOrPrompt 0
  let gBDone := mustApply gBPaused p0 (.chooseReplacement ridB)
  let okB :=
    (match gBPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    (gBPaused.object! exertB).status.exertedUntilNextUntapOf.contains p0 &&
    gBDone.pending == .none &&
    !(gBDone.object! exertB).status.exertedUntilNextUntapOf.contains p0
  -- (c) last-permanent stun-counter post-removal pause still clears exert on resume (`rest = #[]`):
  let (gC0, srcC, _, exertC) := mkUntapBoard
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
  mustHold "p28_whileTappedAndUntapMidPause" okA &&
  mustHold "p28_untapLastExpiryClearsExert" okB &&
  mustHold "p28_untapLastStunClearsExert" okC &&
  mustHold "p28_untap.replay" (replayOk #[gAPaused, gADone, gBPaused, gBDone, gCPaused, gCDone])

end Part28dG8

end Phase28Regressions

end Mtg.Engine.EventTests
