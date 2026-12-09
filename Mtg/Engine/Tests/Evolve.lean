import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Evolve (CR 702.100)

End-to-end parser, `ToOracle` round-trip, and runtime gameplay tests covering
every subrule of CR 702.100 (`702.100a–d`):
- Basic power/toughness comparisons (`>`, and/or, equal/lesser, negative P/T,
  single counter when both P and T are greater) and entry paths (cast spell,
  token creation, put onto battlefield, simultaneous entry, ETB counters,
  static anthem buffs, non-triggering opponent/noncreature/phasing-in/self ETB)
- Intervening-if recheck on resolution (CR 603.4), last known information when
  the entering creature leaves the battlefield, dies to 0-toughness SBA, or
  phases out (CR 608.2h / 702.26b), control changes, and Layer 6 ability
  granting and removal (CR 113.7a)
- `"Evolves"` triggers (`TriggerPattern.evolves`, `PermanentEvent.evolved`,
  CR 702.100b), including counter multipliers (still evolves once), counter
  prevention (does not evolve), interactive non-commuting CR 616.1 replacement
  choices (pause-safe), `-1 / -1` counter interaction before CR 704.5q SBA
  annihilation, non-evolve counters not triggering, and control change
- Noncreature permanents with Evolve or entering creatures becoming noncreatures
  (CR 702.100c / 208.3a)
- Multiple cumulative instances of Evolve triggering separately (CR 702.100d)
- Catalog integration (`Darwin, Adaptive Mutant`), ETB trigger doubling, and
  ETB trigger suppression
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def evolveMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

private def evolveNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "evolveNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def evolveRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Put `card` onto the battlefield under `ctrl` in a closed batch so ETB triggers fire. -/
private def enterCreatureFor (g : Game) (card : CardDef) (ctrl : PlayerId := ⟨0⟩) : Game :=
  let (g, obj) := g.allocObject card ctrl (.outside ctrl) none
  let (g, newId) := g.putOntoBattlefield obj.id ctrl (summoningSick := false)
  let g :=
    match g.findObject? newId with
    | some o => g.afterPermanentEnters o
    | none => g
  g.receivePriority g.activePlayer

/-- Count `PermanentEvent.evolved` events recorded in `g.events`. -/
private def evolvedEventCount (g : Game) : Nat :=
  g.events.foldl (fun acc e =>
    match e.change with
    | .rules (.permanent (.evolved _ _)) => acc + 1
    | _ => acc) 0

/-! ### 1. Parser & Canonical `ToOracle` Round-Trip (CR 702.100a–b) -/

private def evolveBase11 : CardDef :=
  fromOracle [
    "Experiment Test", "{G}", "Creature — Human Ooze", "1/1",
    "Evolve"
  ]

private def evolveBase22 : CardDef :=
  fromOracle [
    "Adaptive Test", "{1}{G}", "Creature — Mutant", "2/2",
    "Evolve"
  ]

private def evolveSelfWatcher : CardDef :=
  fromOracle [
    "Krasis Watcher", "{2}{G}", "Creature — Beast Mutant", "2/2",
    "Evolve",
    "Whenever Krasis Watcher evolves, draw a card."
  ]

private def evolveTeamWatcher : CardDef :=
  fromOracle [
    "Bio-Researcher", "{2}{G}", "Enchantment",
    "Whenever a creature you control evolves, you gain 2 life."
  ]

private def evolveBatchWatcher : CardDef :=
  fromOracle [
    "Simic Lab", "{2}{G}", "Enchantment",
    "Whenever one or more creatures you control evolve, draw a card."
  ]

private def evolveGranter : CardDef :=
  fromOracle [
    "Master Biomancer Lab", "{2}{G}", "Enchantment",
    "Creatures you control have evolve."
  ]

private def evolveDoublePrinted : CardDef :=
  fromOracle [
    "Double Evolve Test", "{1}{G}", "Creature — Ooze", "1/1",
    "Evolve",
    "Evolve"
  ]

private def evolveNoncreatureEnch : CardDef :=
  fromOracle [
    "Noncreature Evolve Test", "{1}{G}", "Enchantment",
    "Evolve"
  ]

private def evolveHardenedScales : CardDef :=
  fromOracle [
    "Scales Test", "{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

private def evolveDoublingSeason : CardDef :=
  fromOracle [
    "Doubler Test", "{4}{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on it instead."
  ]

private def evolvePanharmonicon : CardDef :=
  fromOracle [
    "Harmonicon Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def evolveTorporOrb : CardDef :=
  fromOracle [
    "Hush Orb Test", "{2}", "Artifact",
    "Artifacts and creatures entering the battlefield don't cause abilities to trigger."
  ]

private def creature31 : CardDef :=
  fromOracle ["Power Striker", "{1}{R}", "Creature — Warrior", "3/1"]

private def creature13 : CardDef :=
  fromOracle ["Tough Wall", "{1}{W}", "Creature — Soldier", "1/3"]

private def creature33 : CardDef :=
  fromOracle ["Hill Giant Test", "{2}{G}", "Creature — Beast", "3/3"]

private def creature22 : CardDef :=
  fromOracle ["Bear Test", "{1}{G}", "Creature — Bear", "2/2"]

private def creature21 : CardDef :=
  fromOracle ["Piker Test", "{1}{R}", "Creature — Goblin", "2/1"]

private def creature12 : CardDef :=
  fromOracle ["Squire Test", "{1}{W}", "Creature — Soldier", "1/2"]

private def creature01 : CardDef :=
  fromOracle ["Mite Test", "{W}", "Creature — Insect", "0/1"]

private def creature32 : CardDef :=
  fromOracle ["Brute Test", "{2}{R}", "Creature — Ogre", "3/2"]

private def creature30 : CardDef :=
  fromOracle ["Fragile Spark", "{R}", "Creature — Elemental", "3/0"]

private def creature00WithTwo : CardDef :=
  fromOracle [
    "Clockwork Sprout", "{2}", "Artifact Creature — Construct", "0/0",
    "This creature enters with two +1/+1 counters on it."
  ]

private def vehicle55 : CardDef :=
  fromOracle [
    "Skiff Test", "{3}", "Artifact — Vehicle", "5/5",
    "Crew 2"
  ]

#guard
  evolveRoundtripOk darwinAdaptiveMutant &&
  evolveRoundtripOk evolveBase11 &&
  evolveRoundtripOk evolveSelfWatcher &&
  evolveRoundtripOk evolveTeamWatcher &&
  evolveRoundtripOk evolveBatchWatcher &&
  evolveRoundtripOk evolveGranter &&
  evolveRoundtripOk evolveDoublePrinted &&
  evolveSelfWatcher.renderFullOracle.contains "Whenever this creature evolves, draw a card." &&
  evolveTeamWatcher.renderFullOracle.contains "Whenever a creature you control evolves, you gain 2 life." &&
  evolveBatchWatcher.renderFullOracle.contains "Whenever one or more creatures you control evolve, draw a card."

/-! ### 2. CR 702.100a: Basic Power/Toughness Comparisons & Entry Paths -/

#guard
  let g0 := addPermanent evolveMain evolveBase22 ⟨0⟩ ⟨0⟩
  let eid := (namedPermanent g0 "Adaptive Test").id
  -- Greater power only (3/1 > 2/2) -> triggers and evolves to 3/3
  let gP := Idle.settle (enterCreatureFor g0 creature31 ⟨0⟩) 20
  let powerOnlyOk := (gP.object! eid).status.plusOnePlusOne == 1 &&
    gP.power (gP.object! eid) == 3 && gP.toughness (gP.object! eid) == 3 &&
    evolvedEventCount gP == 1
  -- Greater toughness only (1/3 > 2/2) -> triggers and evolves to 3/3
  let gT := Idle.settle (enterCreatureFor g0 creature13 ⟨0⟩) 20
  let toughOnlyOk := (gT.object! eid).status.plusOnePlusOne == 1 &&
    evolvedEventCount gT == 1
  -- Both greater (3/3 > 2/2) -> triggers ONCE, puts only 1 +1/+1 counter
  let gBoth := Idle.settle (enterCreatureFor g0 creature33 ⟨0⟩) 20
  let bothOnceOk := (gBoth.object! eid).status.plusOnePlusOne == 1 &&
    evolvedEventCount gBoth == 1
  -- Equal / lesser stats (2/2, 2/1, 1/2) -> does NOT trigger at all
  let gEq := enterCreatureFor g0 creature22 ⟨0⟩
  let gLp := enterCreatureFor g0 creature21 ⟨0⟩
  let gLt := enterCreatureFor g0 creature12 ⟨0⟩
  let noTriggerSmall := gEq.stack.isEmpty && gLp.stack.isEmpty && gLt.stack.isEmpty &&
    evolvedEventCount gEq == 0
  -- Negative power comparison: 2/2 shrunk by -3/-0 -> -1/2; 0/1 enters -> 0 > -1 -> evolves!
  let gNeg0 := g0.createEffect (.pump eid (-3) 0)
  let gNeg := Idle.settle (enterCreatureFor gNeg0 creature01 ⟨0⟩) 20
  let negPtOk := (gNeg.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gNeg == 1
  -- Opponent creature entering -> does NOT trigger
  let gOpp := enterCreatureFor g0 creature33 ⟨1⟩
  let oppIgnored := gOpp.stack.isEmpty && (gOpp.object! eid).status.plusOnePlusOne == 0
  -- Noncreature permanent with printed 5/5 (Vehicle) entering -> does NOT trigger
  let gVeh := enterCreatureFor g0 vehicle55 ⟨0⟩
  let noncreatureIgnored := gVeh.stack.isEmpty && (gVeh.object! eid).status.plusOnePlusOne == 0
  -- Self-ETB -> does NOT trigger itself
  let gSelf := enterCreatureFor evolveMain evolveBase22 ⟨0⟩
  let selfIgnored := gSelf.stack.isEmpty && evolvedEventCount gSelf == 0
  -- Phasing in is NOT entering the battlefield (CR 702.26d) -> does NOT trigger
  let gPh0 := addPermanent g0 creature33 ⟨0⟩ ⟨0⟩
  let bigId := (namedPermanent gPh0 "Hill Giant Test").id
  let gPh1 := gPh0.phaseOut (gPh0.object! bigId)
  let gPh2 := evolveNextMainOf gPh1 ⟨0⟩
  let phaseInIgnored := !(gPh2.object! bigId).status.phasedOut &&
    (gPh2.object! eid).status.plusOnePlusOne == 0 && evolvedEventCount gPh2 == 0
  powerOnlyOk && toughOnlyOk && bothOnceOk && noTriggerSmall && negPtOk &&
    oppIgnored && noncreatureIgnored && selfIgnored && phaseInIgnored

/-! ### 3. CR 702.100a: Cast Spell, Tokens, ETB Counters, Anthem & Simultaneous Entry -/

#guard
  let g0 := addPermanent evolveMain evolveBase11 ⟨0⟩ ⟨0⟩
  let eid := (namedPermanent g0 "Experiment Test").id
  -- (a) Cast creature spell resolves -> triggers Evolve
  let gCast0 := addToHand (withGreenMana g0 ⟨0⟩ 4) creature22 ⟨0⟩
  let bearHandId := (handCardNamed gCast0 ⟨0⟩ "Bear Test").id
  let gCast := Idle.settle (mustApply (mustApply gCast0 ⟨0⟩ (.cast bearHandId)) ⟨0⟩ .pay) 24
  let castOk := (gCast.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gCast == 1
  -- (b) Token creation -> triggers Evolve
  let tokSpell := fromOracle ["Call Beast", "{G}", "Sorcery", "Create a 3/3 green Beast creature token."]
  let gTok0 := addToHand (withGreenMana g0 ⟨0⟩ 2) tokSpell ⟨0⟩
  let gTok := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast (handCardNamed gTok0 ⟨0⟩ "Call Beast").id)) ⟨0⟩ .pay) 24
  let tokenOk := (gTok.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gTok == 1
  -- (c) 0/0 entering with two +1/+1 counters (2/2 on entry) -> triggers 1/1 Evolve
  let gEtbC := Idle.settle (enterCreatureFor g0 creature00WithTwo ⟨0⟩) 20
  let etbCountersOk := (gEtbC.object! eid).status.plusOnePlusOne == 1
  -- (d) Anthem (+1/+1 to creatures you control): 1/1 entering (2/2) vs 1/1 Evolve (2/2) -> does NOT trigger
  let anthem := fromOracle ["Anthem Test", "{1}{W}", "Enchantment", "Creatures you control get +1/+1."]
  let gAnt0 := addPermanent g0 anthem ⟨0⟩ ⟨0⟩
  let oneOne := fromOracle ["Elf Test", "{G}", "Creature — Elf", "1/1"]
  let gAnt := enterCreatureFor gAnt0 oneOne ⟨0⟩
  let anthemEqualNoTrig := gAnt.stack.isEmpty && (gAnt.object! eid).status.plusOnePlusOne == 0
  -- (e) Two 2/2 tokens entering simultaneously while 1/1 has Evolve:
  -- both trigger, first resolves to 2/2, second fails intervening-if (2 is not > 2) -> only 1 counter!
  let twoBearsSpell := fromOracle ["Twin Bears", "{2}{G}", "Sorcery", "Create two 2/2 green Bear creature tokens."]
  let gSim0 := addToHand (withGreenMana g0 ⟨0⟩ 4) twoBearsSpell ⟨0⟩
  let gSimCast := mustApply (mustApply gSim0 ⟨0⟩ (.cast (handCardNamed gSim0 ⟨0⟩ "Twin Bears").id)) ⟨0⟩ .pay
  -- Resolve the sorcery so both evolve triggers are queued (may open trigger-ordering prompt)
  let gSimMid := mustApply (mustApply gSimCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let twoTriggersQueued := gSimMid.stack.size == 2 || gSimMid.waitingTriggers.size == 2
  let gSimEnd := Idle.settle gSimMid 24
  let secondFizzledOk := twoTriggersQueued && (gSimEnd.object! eid).status.plusOnePlusOne == 1 &&
    evolvedEventCount gSimEnd == 1
  -- (f) Evolve creature and 3/3 entering simultaneously in one batch -> Evolve sees the 3/3 enter!
  let (gBoth0, oE) := evolveMain.allocObject evolveBase11 ⟨0⟩ (.outside ⟨0⟩) none
  let (gBoth0, oB) := gBoth0.allocObject creature33 ⟨0⟩ (.outside ⟨0⟩) none
  let gBoth1 := gBoth0.withBatch none fun g =>
    let (g, _) := g.putOntoBattlefield oE.id ⟨0⟩ (summoningSick := false)
    let (g, _) := g.putOntoBattlefield oB.id ⟨0⟩ (summoningSick := false)
    g
  let gBoth1 := gBoth1.receivePriority ⟨0⟩
  let simSelfSawBig := gBoth1.stack.size == 1
  let gBothEnd := Idle.settle gBoth1 20
  let simSelfEvolved := simSelfSawBig &&
    (namedPermanent gBothEnd "Experiment Test").status.plusOnePlusOne == 1
  castOk && tokenOk && etbCountersOk && anthemEqualNoTrig && secondFizzledOk && simSelfEvolved

/-! ### 4. CR 702.100a / 603.4 / 608.2h: Intervening-If, LKI, Control Change & Layer 6 -/

#guard
  let g0 := addPermanent (addPermanent evolveMain evolveSelfWatcher ⟨0⟩ ⟨0⟩) evolveTeamWatcher ⟨0⟩ ⟨0⟩
  let eid := (namedPermanent g0 "Krasis Watcher").id
  -- Trigger Evolve with a 3/1 entering (stack has 1 evolve trigger, not yet resolved)
  let gTrig := enterCreatureFor g0 creature31 ⟨0⟩
  let cid := (namedPermanent gTrig "Power Striker").id
  let triggered := gTrig.stack.size == 1
  -- (a) Pump evolve creature +2/+2 in response (2/2 -> 4/4 vs 3/1): intervening-if fails!
  let gPumped := Idle.settle (gTrig.createEffect (.pump eid 2 2)) 20
  let pumpFizzled := (gPumped.object! eid).status.plusOnePlusOne == 0 && evolvedEventCount gPumped == 0
  -- (b) Shrink entering creature -2/-0 in response (3/1 -> 1/1 vs 2/2): intervening-if fails!
  let gShrunk := Idle.settle (gTrig.createEffect (.pump cid (-2) 0)) 20
  let shrinkFizzled := (gShrunk.object! eid).status.plusOnePlusOne == 0 && evolvedEventCount gShrunk == 0
  -- (c) Shift entering creature 3/1 -> 1/3 (-2/+2) in response: toughness 3 > 2 still holds!
  let gShift := Idle.settle (gTrig.createEffect (.pump cid (-2) 2)) 20
  let shiftStillEvolves := (gShift.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gShift == 1
  -- (d) Entering creature leaves battlefield (destroyed) in response: LKI (3/1) still > 2/2!
  let gKilled := Idle.settle (gTrig.destroyPermanent (gTrig.object! cid)) 20
  let lkiDestroyEvolves := (gKilled.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gKilled == 1
  -- (e) Entering creature with 0 toughness (3/0) dies immediately to SBA 704.5f: LKI power 3 > 2!
  let gZeroT := Idle.settle (enterCreatureFor g0 creature30 ⟨0⟩) 20
  let sbaZeroToughLkiOk := !onBattlefield gZeroT "Fragile Spark" &&
    (gZeroT.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gZeroT == 1
  -- (f) Entering creature phases out in response: pre-phase-out LKI (3/1) still > 2/2!
  let gPhased := Idle.settle (gTrig.phaseOut (gTrig.object! cid)) 20
  let phaseOutLkiOk := (gPhased.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gPhased == 1
  -- (g) Entering creature changes control to opponent in response: still evolves!
  let gOppSteal := Idle.settle (gTrig.createEffect (.layered (.objects #[cid]) (.control ⟨1⟩) .untilEndOfTurn)) 20
  let oppControlStillEvolves := (gOppSteal.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gOppSteal == 1
  -- (h) Evolve creature leaves battlefield before resolution: no counter, does NOT evolve!
  let lifeBefore := (gTrig.player ⟨0⟩).life
  let gSrcLeft := Idle.settle (gTrig.destroyPermanent (gTrig.object! eid)) 20
  let srcLeftNoEvolve := evolvedEventCount gSrcLeft == 0 && (gSrcLeft.player ⟨0⟩).life == lifeBefore
  -- (i) Evolve creature loses all abilities AFTER triggering (CR 113.7a): trigger still resolves and evolves!
  let gLostAfter := Idle.settle (gTrig.createEffect (.layered (.objects #[eid]) (.abilities {} .all) .untilEndOfTurn)) 20
  let loseAfterStillEvolves := (gLostAfter.object! eid).status.plusOnePlusOne == 1 &&
    evolvedEventCount gLostAfter == 1 && (gLostAfter.player ⟨0⟩).life == lifeBefore + 2
  -- (j) Evolve creature loses all abilities BEFORE creature enters: does NOT trigger!
  let gLostBefore := enterCreatureFor
    (g0.createEffect (.layered (.objects #[eid]) (.abilities {} .all) .untilEndOfTurn)) creature31 ⟨0⟩
  let loseBeforeNoTrig := gLostBefore.stack.isEmpty && (gLostBefore.object! eid).status.plusOnePlusOne == 0
  -- (k) Dynamically granted Evolve in Layer 6 triggers and evolves!
  let gGrant0 := addPermanent (addPermanent evolveMain grizzlyBears ⟨0⟩ ⟨0⟩) evolveGranter ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent gGrant0 "Grizzly Bears").id
  let gGrant := Idle.settle (enterCreatureFor gGrant0 creature33 ⟨0⟩) 20
  let dynamicGrantOk := (gGrant.object! bearId).status.plusOnePlusOne == 1 && evolvedEventCount gGrant == 1
  triggered && pumpFizzled && shrinkFizzled && shiftStillEvolves && lkiDestroyEvolves &&
    sbaZeroToughLkiOk && phaseOutLkiOk && oppControlStillEvolves && srcLeftNoEvolve &&
    loseAfterStillEvolves && loseBeforeNoTrig && dynamicGrantOk

/-! ### 5. CR 702.100b: `"Evolves"` Triggers, Replacements, Pause-Safety & `-1 / -1` Counters -/

#guard
  let g0 := addPermanent (addPermanent evolveMain evolveSelfWatcher ⟨0⟩ ⟨0⟩) evolveTeamWatcher ⟨0⟩ ⟨0⟩
  let eid := (namedPermanent g0 "Krasis Watcher").id
  let hand0 := (g0.handObjects ⟨0⟩).size
  let life0 := (g0.player ⟨0⟩).life
  -- (a) Normal evolve: triggers both self-evolve (draw 1) and team-evolve (+2 life)
  let gEv := Idle.settle (enterCreatureFor g0 creature33 ⟨0⟩) 24
  let normalTriggersOk := (gEv.object! eid).status.plusOnePlusOne == 1 &&
    (gEv.handObjects ⟨0⟩).size == hand0 + 1 &&
    (gEv.player ⟨0⟩).life == life0 + 2 &&
    evolvedEventCount gEv == 1
  -- (b) Non-evolve +1/+1 counter does NOT trigger `"evolves"`
  let gNonEv := Idle.settle (g0.addPlusOnePlusOneTo (g0.object! eid) 1 (byPlayer := some ⟨0⟩)) 20
  let nonEvolveSilent := (gNonEv.object! eid).status.plusOnePlusOne == 1 &&
    (gNonEv.handObjects ⟨0⟩).size == hand0 &&
    (gNonEv.player ⟨0⟩).life == life0 &&
    evolvedEventCount gNonEv == 0
  -- (c) Doubling Season: puts 2 +1/+1 counters, STILL evolves ONCE (CR 702.100b: "one or more")
  let gDbl0 := addPermanent g0 evolveDoublingSeason ⟨0⟩ ⟨0⟩
  let gDbl := Idle.settle (enterCreatureFor gDbl0 creature33 ⟨0⟩) 24
  let doublerEvolvesOnce := (gDbl.object! eid).status.plusOnePlusOne == 2 &&
    (gDbl.handObjects ⟨0⟩).size == hand0 + 1 &&
    (gDbl.player ⟨0⟩).life == life0 + 2 &&
    evolvedEventCount gDbl == 1
  -- (d) Counter prevention replacement (0 counters placed): does NOT evolve!
  let gPrev0 := g0.createEffect
    (.replacement {
      id := { kind := .multiplyCountersPut, object := some eid, counterKind := some .plusOnePlusOne }
      affectedPlayer := ⟨0⟩
      kind := .modifyCountersPut (some eid) (some .plusOnePlusOne) 0 0
    } .untilEndOfTurn)
  let gPrev := Idle.settle (enterCreatureFor gPrev0 creature33 ⟨0⟩) 24
  let preventedNoEvolve := (gPrev.object! eid).status.plusOnePlusOne == 0 &&
    (gPrev.handObjects ⟨0⟩).size == hand0 &&
    (gPrev.player ⟨0⟩).life == life0 &&
    evolvedEventCount gPrev == 0
  -- (e) Interactive non-commuting CR 616.1 replacement choice (Hardened Scales + Doubling Season):
  -- pauses on `Pending.chooseReplacement`, then after choosing an order puts 4 or 3 counters and evolves ONCE!
  let gPause0 := addPermanent (addPermanent g0 evolveHardenedScales ⟨0⟩ ⟨0⟩) evolveDoublingSeason ⟨0⟩ ⟨0⟩
  let gPauseTrig := enterCreatureFor gPause0 creature33 ⟨0⟩
  let gPaused := mustApply (mustApply gPauseTrig ⟨0⟩ .pass) ⟨1⟩ .pass
  let (pausedOk, order4Ok, order3Ok) :=
    match gPaused.pending with
    | .chooseReplacement p choices =>
      let scalesChoice? := choices.find? (·.kind == .extraPlusOneCounter)
      let doublerChoice? := choices.find? (·.kind == .multiplyCountersPut)
      match scalesChoice?, doublerChoice? with
      | some scId, some dbId =>
        let g4 := Idle.settle (mustApply gPaused p (.chooseReplacement scId)) 24
        let g3 := Idle.settle (mustApply gPaused p (.chooseReplacement dbId)) 24
        (true,
         (g4.object! eid).status.plusOnePlusOne == 4 &&
           (g4.handObjects ⟨0⟩).size == hand0 + 1 &&
           (g4.player ⟨0⟩).life == life0 + 2 &&
           evolvedEventCount g4 == 1,
         (g3.object! eid).status.plusOnePlusOne == 3 &&
           (g3.handObjects ⟨0⟩).size == hand0 + 1 &&
           (g3.player ⟨0⟩).life == life0 + 2 &&
           evolvedEventCount g3 == 1)
      | _, _ => (false, false, false)
    | _ => (false, false, false)
  -- (f) Evolve creature with a -1/-1 counter on it: evolve puts +1/+1 counter -> evolves,
  -- then CR 704.5q SBA annihilates the +1/+1 and -1/-1 pair!
  let gMin0 := g0.recordPutCounters eid .minusOneMinusOne 1 (byPlayer := some ⟨0⟩)
  let gMin := Idle.settle (enterCreatureFor gMin0 creature33 ⟨0⟩) 24
  let minusCounterEvolves := (gMin.object! eid).status.plusOnePlusOne == 0 &&
    (gMin.object! eid).status.minusOneMinusOne == 0 &&
    (gMin.handObjects ⟨0⟩).size == hand0 + 1 &&
    (gMin.player ⟨0⟩).life == life0 + 2 &&
    evolvedEventCount gMin == 1
  -- (g) Control change of evolve creature before resolution: evolves under new controller (P1),
  -- so P1's `"Whenever a creature you control evolves"` triggers and P0's does NOT!
  let gCtrl0 := addPermanent g0 evolveTeamWatcher ⟨1⟩ ⟨1⟩
  let p0Life0 := (gCtrl0.player ⟨0⟩).life
  let p1Life0 := (gCtrl0.player ⟨1⟩).life
  let gCtrlTrig := enterCreatureFor gCtrl0 creature33 ⟨0⟩
  let gCtrlStolen := gCtrlTrig.createEffect (.layered (.objects #[eid]) (.control ⟨1⟩) .untilEndOfTurn)
  let gCtrlEnd := Idle.settle gCtrlStolen 24
  let ctrlSwitchOk := (gCtrlEnd.object! eid).status.plusOnePlusOne == 1 &&
    (gCtrlEnd.player ⟨0⟩).life == p0Life0 &&
    (gCtrlEnd.player ⟨1⟩).life == p1Life0 + 2 &&
    evolvedEventCount gCtrlEnd == 1
  normalTriggersOk && nonEvolveSilent && doublerEvolvesOnce && preventedNoEvolve &&
    pausedOk && order4Ok && order3Ok && minusCounterEvolves && ctrlSwitchOk

/-! ### 6. CR 702.100c: Noncreature Permanents -/

#guard
  -- (a) Noncreature permanent with printed Evolve: does NOT trigger when a 3/3 creature enters
  let gNc0 := addPermanent evolveMain evolveNoncreatureEnch ⟨0⟩ ⟨0⟩
  let ncId := (namedPermanent gNc0 "Noncreature Evolve Test").id
  let gNc1 := enterCreatureFor gNc0 creature33 ⟨0⟩
  let noncreatureNoTrigger := gNc1.stack.isEmpty && (gNc1.object! ncId).status.plusOnePlusOne == 0
  -- (b) Creature with Evolve becomes a noncreature enchantment in response: intervening-if fails!
  let g0 := addPermanent (addPermanent evolveMain evolveBase11 ⟨0⟩ ⟨0⟩) evolveTeamWatcher ⟨0⟩ ⟨0⟩
  let eid := (namedPermanent g0 "Experiment Test").id
  let life0 := (g0.player ⟨0⟩).life
  let gTrig := enterCreatureFor g0 creature33 ⟨0⟩
  let cid := (namedPermanent gTrig "Hill Giant Test").id
  let gSrcNoncreature := Idle.settle
    (gTrig.createEffect (.layered (.objects #[eid]) (.types .set #[.enchantment] #[] #[]) .untilEndOfTurn)) 20
  let srcNoncreatureFizzles := (gSrcNoncreature.object! eid).status.plusOnePlusOne == 0 &&
    evolvedEventCount gSrcNoncreature == 0 && (gSrcNoncreature.player ⟨0⟩).life == life0
  -- (c) Entering creature becomes a noncreature enchantment in response (even when Evolve
  -- creature has negative power -1/1!): noncreature permanent has no P/T -> intervening-if fails!
  let gNegTrig := gTrig.createEffect (.pump eid (-2) 0)
  let gEntNoncreature := Idle.settle
    (gNegTrig.createEffect (.layered (.objects #[cid]) (.types .set #[.enchantment] #[] #[]) .untilEndOfTurn)) 20
  let enteringNoncreatureFizzles := (gEntNoncreature.object! eid).status.plusOnePlusOne == 0 &&
    evolvedEventCount gEntNoncreature == 0 && (gEntNoncreature.player ⟨0⟩).life == life0
  noncreatureNoTrigger && srcNoncreatureFizzles && enteringNoncreatureFizzles

/-! ### 7. CR 702.100d: Multiple Instances of Evolve Trigger Separately -/

#guard
  let g0 := addPermanent (addPermanent evolveMain evolveDoublePrinted ⟨0⟩ ⟨0⟩) evolveTeamWatcher ⟨0⟩ ⟨0⟩
  let eid := (namedPermanent g0 "Double Evolve Test").id
  let life0 := (g0.player ⟨0⟩).life
  -- (a) 2/2 enters while 1/1 has Evolve + Evolve: 2 triggers stack; first makes it 2/2, second fizzles!
  let g2Trig := enterCreatureFor g0 creature22 ⟨0⟩
  let twoStackedA := g2Trig.stack.size == 2
  let g2End := Idle.settle g2Trig 24
  let doubleVs22Ok := twoStackedA && (g2End.object! eid).status.plusOnePlusOne == 1 &&
    evolvedEventCount g2End == 1 && (g2End.player ⟨0⟩).life == life0 + 2
  -- (b) 3/3 enters while 1/1 has Evolve + Evolve: both resolve -> 2 counters, evolves twice!
  let g3Trig := enterCreatureFor g0 creature33 ⟨0⟩
  let twoStackedB := g3Trig.stack.size == 2
  let g3End := Idle.settle g3Trig 24
  let doubleVs33Ok := twoStackedB && (g3End.object! eid).status.plusOnePlusOne == 2 &&
    evolvedEventCount g3End == 2 && (g3End.player ⟨0⟩).life == life0 + 4
  -- (c) 3/2 enters while 1/1 has Evolve + Evolve: first makes it 2/2, second still sees power 3 > 2 -> 2 counters!
  let g32End := Idle.settle (enterCreatureFor g0 creature32 ⟨0⟩) 24
  let doubleVs32Ok := (g32End.object! eid).status.plusOnePlusOne == 2 &&
    evolvedEventCount g32End == 2
  -- (d) Printed Evolve + Layer 6 granted Evolve also stack cumulatively (CR 702.100d)!
  let gMix0 := addPermanent (addPermanent evolveMain evolveBase11 ⟨0⟩ ⟨0⟩) evolveGranter ⟨0⟩ ⟨0⟩
  let mid := (namedPermanent gMix0 "Experiment Test").id
  let gMixTrig := enterCreatureFor gMix0 creature33 ⟨0⟩
  let mixStacked := gMixTrig.stack.size == 2
  let gMixEnd := Idle.settle gMixTrig 24
  let mixCumulativeOk := mixStacked && (gMixEnd.object! mid).status.plusOnePlusOne == 2 &&
    evolvedEventCount gMixEnd == 2
  doubleVs22Ok && doubleVs33Ok && doubleVs32Ok && mixCumulativeOk

/-! ### 8. Catalog (`Darwin, Adaptive Mutant`), Panharmonicon & Torpor Orb -/

#guard
  -- (a) Catalog card `Darwin, Adaptive Mutant` (2/1 Evolve; remove two +1/+1 counters -> indestructible)
  let g0 := addPermanent evolveMain darwinAdaptiveMutant ⟨0⟩ ⟨0⟩
  let did := (namedPermanent g0 "Darwin, Adaptive Mutant").id
  let g1 := Idle.settle (enterCreatureFor g0 creature33 ⟨0⟩) 20
  let darwinStep1 := (g1.object! did).status.plusOnePlusOne == 1 &&
    g1.power (g1.object! did) == 3 && g1.toughness (g1.object! did) == 2
  -- 2/2 entering while Darwin is 3/2 -> neither 2 > 3 nor 2 > 2 -> does not trigger
  let g2 := enterCreatureFor g1 creature22 ⟨0⟩
  let darwinStep2 := g2.stack.isEmpty && (g2.object! did).status.plusOnePlusOne == 1
  -- 1/3 entering while Darwin is 3/2 -> toughness 3 > 2 -> evolves to 4/3 (2 counters)
  let g3 := Idle.settle (enterCreatureFor g2 creature13 ⟨0⟩) 20
  let darwinStep3 := (g3.object! did).status.plusOnePlusOne == 2 &&
    g3.power (g3.object! did) == 4 && g3.toughness (g3.object! did) == 3
  -- Activate Darwin's remove-two-counters ability -> gains indestructible
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.activate did 0)) 20
  let darwinActivated := (g4.object! did).status.plusOnePlusOne == 0 &&
    g4.hasIndestructible (g4.object! did)
  -- (b) Panharmonicon doubles Evolve triggers (1/1 + 3/3 -> 2 triggers -> 2 counters)
  let gPan0 := addPermanent (addPermanent evolveMain evolveBase11 ⟨0⟩ ⟨0⟩) evolvePanharmonicon ⟨0⟩ ⟨0⟩
  let pid := (namedPermanent gPan0 "Experiment Test").id
  let gPanTrig := enterCreatureFor gPan0 creature33 ⟨0⟩
  let panDoubled := gPanTrig.stack.size == 2
  let gPanEnd := Idle.settle gPanTrig 24
  let panResolved := panDoubled && (gPanEnd.object! pid).status.plusOnePlusOne == 2 &&
    evolvedEventCount gPanEnd == 2
  -- (c) Torpor Orb prevents Evolve from triggering
  let gOrb0 := addPermanent (addPermanent evolveMain evolveBase11 ⟨0⟩ ⟨0⟩) evolveTorporOrb ⟨0⟩ ⟨0⟩
  let oid := (namedPermanent gOrb0 "Experiment Test").id
  let gOrb := enterCreatureFor gOrb0 creature33 ⟨0⟩
  let orbSuppressed := gOrb.stack.isEmpty && (gOrb.object! oid).status.plusOnePlusOne == 0
  darwinStep1 && darwinStep2 && darwinStep3 && darwinActivated && panResolved && orbSuppressed

/-! ### 9. Extra Edge Cases: *Renegade Krasis*, Aura `"evolves"`, Trigger Subject & Face-Down -/

private def renegadeKrasisTest : CardDef :=
  fromOracle [
    "Renegade Krasis Test", "{1}{G}{G}", "Creature — Beast Mutant", "3/2",
    "Evolve",
    "Whenever Renegade Krasis Test evolves, put a +1/+1 counter on each other creature you control with a +1/+1 counter on it."
  ]

private def evolveAuraWatcher : CardDef :=
  fromOracle [
    "Evolution Aura Test", "{1}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Whenever enchanted creature evolves, draw a card."
  ]

private def evolveTriggerSubjectBooster : CardDef :=
  fromOracle [
    "Bio-Catalyst Test", "{2}{G}", "Enchantment",
    "Whenever a creature you control evolves, put a +1/+1 counter on it."
  ]

#guard
  evolveRoundtripOk renegadeKrasisTest &&
  evolveRoundtripOk evolveAuraWatcher &&
  evolveRoundtripOk evolveTriggerSubjectBooster &&
  -- (a) Renegade Krasis: evolves when 4/4 enters -> boosts other creature with a +1/+1 counter,
  -- leaves creature without a +1/+1 counter untouched!
  let giant44 := fromOracle ["Giant 4/4", "{3}{G}", "Creature — Giant", "4/4"]
  let gK0 := addPermanent (addPermanent (addPermanent evolveMain renegadeKrasisTest ⟨0⟩ ⟨0⟩)
    creature22 ⟨0⟩ ⟨0⟩) creature12 ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent gK0 "Bear Test").id
  let squireId := (namedPermanent gK0 "Squire Test").id
  let krasisId := (namedPermanent gK0 "Renegade Krasis Test").id
  let gK0 := gK0.addPlusOnePlusOneTo (gK0.object! bearId) 1 (byPlayer := some ⟨0⟩)
  let gK1 := Idle.settle (enterCreatureFor gK0 giant44 ⟨0⟩) 24
  let krasisOk := (gK1.object! krasisId).status.plusOnePlusOne == 1 &&
    (gK1.object! bearId).status.plusOnePlusOne == 2 &&
    (gK1.object! squireId).status.plusOnePlusOne == 0
  -- (b) Aura `"Whenever enchanted creature evolves, draw a card."` + `.triggerSubject` booster
  let gA0 := addPermanent (addPermanent evolveMain evolveBase11 ⟨0⟩ ⟨0⟩) evolveTriggerSubjectBooster ⟨0⟩ ⟨0⟩
  let eid := (namedPermanent gA0 "Experiment Test").id
  let gA0 := addAttachedAura gA0 evolveAuraWatcher (gA0.object! eid) ⟨0⟩ ⟨0⟩
  let hand0 := (gA0.handObjects ⟨0⟩).size
  let gA1 := Idle.settle (enterCreatureFor gA0 creature33 ⟨0⟩) 24
  let auraAndSubjOk := (gA1.handObjects ⟨0⟩).size == hand0 + 1 &&
    (gA1.object! eid).status.plusOnePlusOne == 2 &&
    evolvedEventCount gA1 == 1
  -- (c) Entering creature turns into a noncreature AND THEN dies before Evolve resolves:
  -- LKI has no `.creature` type (CR 702.100c / 608.2h) -> intervening-if fails!
  let gNc0 := addPermanent evolveMain evolveBase11 ⟨0⟩ ⟨0⟩
  let neId := (namedPermanent gNc0 "Experiment Test").id
  let gNcTrig := enterCreatureFor gNc0 creature33 ⟨0⟩
  let ncCid := (namedPermanent gNcTrig "Hill Giant Test").id
  let gNcTurn := gNcTrig.createEffect (.layered (.objects #[ncCid]) (.types .set #[.enchantment] #[] #[]) .untilEndOfTurn)
  let gNcDie := Idle.settle (gNcTurn.destroyPermanent (gNcTurn.object! ncCid)) 20
  let noncreatureLkiFizzles := !onBattlefield gNcDie "Hill Giant Test" &&
    (gNcDie.object! neId).status.plusOnePlusOne == 0 && evolvedEventCount gNcDie == 0
  -- (d) Face-down 2/2 with printed Evolve does NOT trigger (Layer 1 masking removes printed abilities)
  let (gFd0, fdObj) := evolveMain.allocObject evolveBase11 ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { faceDown := true, summoningSick := false })
  let gFd1 := enterCreatureFor gFd0 creature33 ⟨0⟩
  let faceDownNoEvolve := gFd1.stack.isEmpty && (gFd1.object! fdObj.id).status.plusOnePlusOne == 0
  krasisOk && auraAndSubjOk && noncreatureLkiFizzles && faceDownNoEvolve

end Mtg.Engine.Tests
