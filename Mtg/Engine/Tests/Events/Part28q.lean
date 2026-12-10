import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 37 Regressions — Part B (Defect #44):
- `Leaving/Redirect.lean`:
  - `chooseRandomTriggerTarget` empty-candidates removal (CR 603.3d) + trigger advancement
  - multi-flip `.flipCoin` stale `.afterRandomIndex` frame pop & `landsOnly = true` `.cardName`
    departure cleanup
  - `chooseCasualtySacrifice`, `chooseEscalateTap` (`requireUntapped := true`), and
    `choosePreUnattach` departed-permanent pruning and advance/reversal
  - `finishSearch` *Opposition Agent* external-controller transfer vs searcher/libOwner departure
  - `.searchHandOrGraveyard` & `.tapOrUntap` leave-redirect parity
- `Layers/ReplacementLoop.lean` `replacementPairCommutes` non-commutativity for side-effecting
  and partial preventions (*Comeuppance*, *Nine Lives*, *Panther Habit*, *Hyperion*)
- APNAP pause-safe multi-player `.populate` (`execPopulateLoopStep` / `afterPopulateLoop`)
- Chained *Comeuppance* creature deal-backs across CR 616.1 replacement pauses in both
  `Damage.dealDamageToPlayer` and `Combat.dealAssignedCombatDamageWith` -/
section Phase37RegressionsB

namespace Part37B

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩

private def g2Base : Game :=
  ((emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain).change (.priority p0)

private def g3Base : Game :=
  ((emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2).beginStep .precombatMain).change (.priority p0)

private def bearA : CardDef := creature "P37B Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P37B Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def balothA : CardDef := creature "P37B Baloth A" (ManaCost.ofGeneric 4) #[.beast] 4 4
private def balothB : CardDef := creature "P37B Baloth B" (ManaCost.ofGeneric 4) #[.beast] 4 4
private def landA : CardDef := { name := "P37B Plains A", supertypes := #[.basic], types := #[.land], subtypes := #[.plains] }
private def landB : CardDef := { name := "P37B Island B", supertypes := #[.basic], types := #[.land], subtypes := #[.island] }

private def tokenBearA : CardDef := { bearA with isToken := true, name := "P37B Token Bear A" }
private def tokenBearB : CardDef := { bearB with isToken := true, name := "P37B Token Bear B" }

private def oppAgentDef : CardDef := {
  creature "P37B Opposition Agent" (ManaCost.ofGeneric 3) #[.human, .rogue] 3 2 with
  staticAbilities := #[
    .ruleModifying none (.player (.controlWhileSearching .opponent)),
    .replacement none (.exileFoundWhileSearching .opponent true true)
  ]
}

private def casualtySpell : CardDef := {
  name := "P37B Casualty Spell"
  manaCost := ManaCost.ofGeneric 1
  types := #[.sorcery]
  keywords := #[.counted .casualty 2]
  spellAbility := some { effect := { body := .life (.gain .you (.const 2)) } }
}

private def escalateTapSpell : CardDef := {
  name := "P37B Escalate Spell"
  manaCost := ManaCost.ofGeneric 1
  types := #[.sorcery]
  keywords := #[.escalate { items := #[.tapObjects (.count (.const 1)) (.hasType .creature)] }]
  spellAbility := some {
    effect := {
      body := .chooseModes {
        modes := #[
          { body := .life (.gain .you (.const 1)) },
          { body := .life (.gain .you (.const 2)) },
          { body := .life (.gain .you (.const 3)) }
        ]
        minModes := .const 1
        maxModes := .const 3
      }
    }
  }
}

private def equipA : CardDef := {
  name := "P37B Shield A"
  manaCost := ManaCost.ofGeneric 2
  types := #[.artifact]
  subtypes := #[.equipment]
}

private def equipB : CardDef := {
  name := "P37B Shield B"
  manaCost := ManaCost.ofGeneric 2
  types := #[.artifact]
  subtypes := #[.equipment]
}

private def unattachHero : CardDef := {
  creature "P37B Thrower" (ManaCost.ofGeneric 3) #[.human, .soldier] 4 4 with
  activatedAbilities := #[{
    cost := { items := #[.unattach (.count (.const 1)) (.hasSubtype (.literal .equipment)) .self] }
    effect := {
      targets := {
        slots := #[{
          domain := .anyTarget
          count := .upTo 3
          division? := some (.damage, .objectStat .manaValue .costPaidObjects)
        }]
      }
      body := .damage (.deal .this (.targetSlot 0) (.objectStat .manaValue .costPaidObjects) { divided := true })
    }
  }]
}

private def mustApplyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Part37B apply failed: {e}"

private def settle (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || (g.pending == .none && g.stack.isEmpty) then g
    else settle (applyIdle g) n

private def withColorlessMana (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p .colorless n (cause := some testCause)

private def mustSupplyIndex (g : Game) (i : Nat) : Game :=
  match g.supplyIndex i with
  | .ok g' => g'
  | .error e => panic! s!"Part37B supplyIndex {i} failed: {e}"

private def withTurnOf (g : Game) (p : PlayerId) : Game :=
  g.record (GameEvent.turnBegan (g.turnNumber + 1) p false (cause := some (.gameRule .stepAdvance)))

private def pushOnTopOfLibrary (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
  cards.foldl (fun g c => insertObject g c p (.library p)) g

private def putPendingTrigger (g : Game) (ctrl : PlayerId) (srcId : ObjectId)
    (eff : Effect) (announced : Bool := false) : Game × ObjectId :=
  let trigAb : TriggeredAbility := {
    word := .whenever
    pattern := .zoneChange (.sameAs .this) .any .battlefield
    effect := eff
  }
  let (g, trigObj) := g.allocObject { name := "P37B Trigger", types := #[] } ctrl .stack
    (controller := some ctrl) (abilityEffect := some eff)
    (triggeredAbility := some trigAb) (sourceId := some srcId)
  let tid := trigObj.id
  let g := g.change (.pushStack {
    objectId := tid, controller := ctrl, targets := #[], targetsAnnounced := announced })
  (g, tid)

#guard
  -- 1. `Leaving/Redirect.lean` `chooseRandomTriggerTarget` empty-candidates removal (CR 603.3d):
  --    When `p1`'s departure removes the sole candidate of an `atRandom`-targeted trigger `tid1`,
  --    `tid1` ceases to exist and the next trigger `tid2` needing targets opens `.chooseTargets p0`.
  let g0 := addPermanent (addPermanent (addPermanent g3Base bearA p0 p0) bearB p1 p1) balothA p2 p2
  let src0 := (g0.permanentsOf p0)[0]!.id
  let p1Bear := (g0.permanentsOf p1)[0]!.id
  let eff1 : Effect := {
    targets := { slots := #[{ domain := .object .battlefield (.hasType .creature), count := .exact 1, atRandom := true }] }
    body := .life (.gain .you (.const 1))
  }
  let eff2 : Effect := {
    targets := { slots := #[{ domain := .object .battlefield (.hasType .creature), count := .exact 1 }] }
    body := .life (.gain .you (.const 2))
  }
  let (g1, tid1) := putPendingTrigger g0 p0 src0 eff1
  let (g2, tid2) := putPendingTrigger g1 p0 src0 eff2
  let g3 := g2.changes #[
    .pushContinuationFrame {},
    .afterRandom (.chooseRandomTriggerTarget p0 tid1 none),
    .pending (.resolveRandom (.chooseObject #[p1Bear]))
  ]
  let gAfter := mustApplyRaw g3 p1 .concede
  let ok :=
    (gAfter.findObject? tid1).isNone &&
    !gAfter.stack.any (·.objectId == tid1) &&
    gAfter.stack.any (·.objectId == tid2) &&
    gAfter.afterRandom == .none &&
    gAfter.pending == .chooseTargets p0
  mustHold "p37_redirectChooseRandomTriggerTargetEmpty" ok &&
  mustHold "p37_redirectChooseRandomTriggerTargetEmpty.replay" (replayOk #[g3, gAfter])

#guard
  -- 2. `Leaving/Redirect.lean` multi-flip `.flipCoin` stale frame pop & `landsOnly = true` `.cardName`:
  --    (a) When `p1` departs mid-multi-coin flip (`remaining > 0 || headsAcc > 0`),
  --        `redirectResolveRandomAfterLeaveWith` clears `.pending`/`.afterRandom` AND pops the
  --        stale `.afterRandomIndex (.flipCoin ..)` frame off `st.stack`.
  --    (b) When `p1` departs while prompted for `OptionChoiceKind.cardName` with `landsOnly = true`,
  --        `g.pending` is cleared rather than stranded on departed `p1`.
  let ctxFlip : InterpCtx := { controller := p0, oneShotEffectId := ⟨981⟩ }
  let gF0 := ((g3Base.change (.pending .none)).runInstruction ctxFlip
    (.player (.flipCoin (.matching .opponent .any) (.const 3)))).runUntilIdleOrPrompt 0
  let gF1 := mustSupplyIndex gF0 0
  let midFlipOk :=
    gF1.pending == .resolveRandom (.chooseIndex 2) &&
    gF1.topInterp?.any fun st =>
      match st.stack.back? with
      | some (.afterRandomIndex (.flipCoin q _ _ _ rem acc) _) => q == p1 && rem == 1 && acc == 1
      | _ => false
  let gF2 := mustApplyRaw gF1 p1 .concede
  let afterFlipOk :=
    !gF2.tasks.any fun tf =>
      match tf with
      | .interp st =>
        st.stack.any fun
          | .afterRandomIndex (.flipCoin q ..) _ => q == p1
          | _ => false
      | _ => false
  let gCardName0 := g3Base.beginResolutionChoice p1
    (.chooseOption (.cardName none "choose a land card name" true))
    "Bob chooses a land card name"
  let gCardName1 := mustApplyRaw gCardName0 p1 .concede
  let cardNameOk :=
    match gCardName1.pending with
    | .resolutionChoice q (.chooseOption (.cardName ..)) => q != p1
    | _ => true
  mustHold "p37_redirectMultiFlipCoinAndLandsOnlyCardName" (midFlipOk && afterFlipOk && cardNameOk) &&
  mustHold "p37_redirectMultiFlipCoinAndLandsOnlyCardName.replay"
    (replayOk #[gF0, gF1, gF2, gCardName0, gCardName1])

#guard
  -- 3. `Leaving/Redirect.lean` `chooseCasualtySacrifice`, `chooseEscalateTap`, & `choosePreUnattach`:
  --    (a) `.chooseCasualtySacrifice`: prunes stolen departed creature owned by `p1`; when no
  --        legal candidate survives, advances `casualtyAnnounced` and resumes the proposal.
  --    (b) `.chooseEscalateTap`: `ProposalResume` sets `requireUntapped := true`; departing `p1`
  --        narrows candidates & updates `autoResolveOnSingle`, or reverses the proposal when
  --        surviving candidates fall below `extra`.
  --    (c) `.choosePreUnattach`: departing `p1` narrows attached Equipment candidates, or
  --        reverses the proposal when no attached Equipment survives.
  let g0 := addPermanent (addPermanent g3Base bearA p0 p0) bearB p1 p0
  let p0Bear := (g0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let stolenBear := (g0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  -- (a1) Casualty with 2 creatures (1 own + 1 stolen from p1) -> p1 leaves -> narrows to `[p0Bear]`:
  let gCasA0 := withColorlessMana (insertObject g0 casualtySpell p0 (.hand p0)) p0 2
  let casIdA := (gCasA0.player p0).hand.back!
  let gCasA1 := mustApplyRaw gCasA0 p0 (.cast casIdA)
  let gCasA2 := mustApplyRaw gCasA1 p1 .concede
  let casNarrowOk :=
    match gCasA2.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 && spec.candidates == #[p0Bear] &&
      (match spec.action with | .chooseCasualtySacrifice _ 2 => true | _ => false)
    | _ => false
  -- (a2) Casualty with ONLY stolen creature owned by p1 -> p1 leaves -> advances past casualty:
  let gCasB0 := addPermanent g3Base bearB p1 p0
  let gCasB0 := withColorlessMana (insertObject gCasB0 casualtySpell p0 (.hand p0)) p0 2
  let casIdB := (gCasB0.player p0).hand.back!
  let gCasB1 := mustApplyRaw gCasB0 p0 (.cast casIdB)
  let casStackIdB? := gCasB1.proposedSpell.map (·.spellId)
  let gCasB2 := mustApplyRaw gCasB1 p1 .concede
  let casAdvanceOk :=
    (match casStackIdB? with
     | some sid =>
       gCasB2.proposedSpell.any (fun prop => prop.casualtyAnnounced && prop.spellId == sid) ||
       (gCasB2.proposedSpell.isNone && gCasB2.stack.any (·.objectId == sid))
     | none => false) &&
    (match gCasB2.pending with
     | .resolutionChoice _ (.chooseObjects { action := .chooseCasualtySacrifice .., .. }) => false
     | _ => true)
  -- (b1) Escalate tap (`extra = 1`) with 1 own + 1 stolen -> p1 leaves -> narrows & sets `autoResolveOnSingle`:
  let gEscA0 := withColorlessMana (insertObject g0 escalateTapSpell p0 (.hand p0)) p0 2
  let escIdA := (gEscA0.player p0).hand.back!
  let gEscA1 := mustApplyRaw (mustApplyRaw (mustApplyRaw gEscA0 p0 (.cast escIdA)) p0 (.chooseMode 0)) p0 (.chooseMode 1)
  let gEscA2 := mustApplyRaw gEscA1 p0 .decline
  let escReqUntappedOk :=
    match gEscA2.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 && spec.requireUntapped && spec.candidates.size == 2 && !spec.autoResolveOnSingle
    | _ => false
  let gEscA3 := mustApplyRaw gEscA2 p1 .concede
  let escNarrowOk :=
    match gEscA3.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 && spec.requireUntapped && spec.candidates == #[p0Bear] && spec.autoResolveOnSingle
    | _ => false
  -- (b2) Escalate tap (`extra = 2`) with 1 own + 1 stolen -> p1 leaves -> reverses proposal cleanly:
  let gEscB1 := mustApplyRaw gEscA1 p0 (.chooseMode 2)
  let gEscB2 := mustApplyRaw gEscB1 p1 .concede
  let escReverseOk :=
    gEscB2.proposedSpell.isNone &&
    (gEscB2.player p0).hand.any (fun id => (gEscB2.findObject? id).any (·.name == escalateTapSpell.name))
  -- (c1) Pre-unattach with 1 own + 1 stolen Equipment -> p1 leaves -> narrows to `[ownEq]`:
  let gUn0 := addPermanent (addPermanent (addPermanent g3Base unattachHero p0 p0) equipA p0 p0) equipB p1 p0
  let heroId := (gUn0.permanentsOf p0).find? (·.name == unattachHero.name) |>.get!.id
  let ownEq := (gUn0.permanentsOf p0).find? (·.name == equipA.name) |>.get!.id
  let stolenEq := (gUn0.permanentsOf p0).find? (·.name == equipB.name) |>.get!.id
  let gUn0 := (gUn0.attachSourceTo (gUn0.object! ownEq) (gUn0.object! heroId) (cause := some testCause)).attachSourceTo
    (gUn0.object! stolenEq) (gUn0.object! heroId) (cause := some testCause)
  let gUn1 := mustApplyRaw gUn0 p0 (.activate heroId 0)
  let gUn2 := mustApplyRaw gUn1 p1 .concede
  let unattachNarrowOk :=
    match gUn2.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 && spec.candidates == #[ownEq] &&
      (match spec.action with | .choosePreUnattach _ => true | _ => false)
    | _ => false
  -- (c2) Pre-unattach with 2 stolen Equipment owned by p1 -> p1 leaves -> reverses proposal:
  let gUnR0 := addPermanent (addPermanent (addPermanent g3Base unattachHero p0 p0) equipA p1 p0) equipB p1 p0
  let heroIdR := (gUnR0.permanentsOf p0).find? (·.name == unattachHero.name) |>.get!.id
  let stEqA := (gUnR0.permanentsOf p0).find? (·.name == equipA.name) |>.get!.id
  let stEqB := (gUnR0.permanentsOf p0).find? (·.name == equipB.name) |>.get!.id
  let gUnR0 := (gUnR0.attachSourceTo (gUnR0.object! stEqA) (gUnR0.object! heroIdR) (cause := some testCause)).attachSourceTo
    (gUnR0.object! stEqB) (gUnR0.object! heroIdR) (cause := some testCause)
  let gUnR1 := mustApplyRaw gUnR0 p0 (.activate heroIdR 0)
  let gUnR2 := mustApplyRaw gUnR1 p1 .concede
  let unattachReverseOk :=
    gUnR2.proposedSpell.isNone &&
    gUnR2.pending == .none
  let _ := stolenBear
  mustHold "p37_redirectCasualty.narrow" casNarrowOk &&
  mustHold "p37_redirectCasualty.advance" casAdvanceOk &&
  mustHold "p37_redirectEscalate.reqUntapped" escReqUntappedOk &&
  mustHold "p37_redirectEscalate.narrow" escNarrowOk &&
  mustHold "p37_redirectEscalate.reverse" escReverseOk &&
  mustHold "p37_redirectPreUnattach.narrow" unattachNarrowOk &&
  mustHold "p37_redirectPreUnattach.reverse" unattachReverseOk &&
  mustHold "p37_redirectCasualtyEscalatePreUnattach.replay"
    (replayOk #[gCasA1, gCasA2, gCasB1, gCasB2, gEscA2, gEscA3, gEscB1, gEscB2,
      gUn1, gUn2, gUnR1, gUnR2])

#guard
  -- 4. `Leaving/Redirect.lean` `finishSearch` *Opposition Agent* searcher vs external controller
  --    and library-owner departures:
  --    (a) External controller (`p1`) leaves while `p0` searches `p0`'s library -> control transfers
  --        back to `p0` with `exileForController? := none`, so `p0` puts the found card into hand.
  --    (b) Searcher (`p0`) leaves while `p1` controls the search -> prompt clears cleanly.
  --    (c) Library owner (`p2`) leaves during cross-library search by `p0` -> prompt clears cleanly.
  let g0 := addPermanent (pushOnTopOfLibrary g3Base p0 #[landA, landB, bearA]) oppAgentDef p1 p1
  let bearLibId := (g0.objects.find? (·.name == bearA.name)).get!.id
  let gSearch := (g0.change (.pending .none)).beginLibrarySearchObj p0 (·.name == bearA.name) "creature" .hand 1
  let startOppAgentOk :=
    match gSearch.pending with
    | .resolutionChoice q (.chooseObjects {
        action := .finishSearch _ _ _ _ _ _ _ _ (some (ec, true)) (some s), .. }) =>
      q == p1 && ec == p1 && s == p0
    | _ => false
  -- (a) External controller `p1` concedes -> transfers to `p0` with no exile override:
  let gAfterP1 := mustApplyRaw gSearch p1 .concede
  let transferredOk :=
    match gAfterP1.pending with
    | .resolutionChoice q (.chooseObjects {
        candidates := cands,
        action := .finishSearch _ _ _ _ _ _ _ _ none none, .. }) =>
      q == p0 && cands.contains bearLibId
    | _ => false
  let gP0Picked := mustApplyRaw gAfterP1 p0 (.choosePermanents #[bearLibId])
  let p0GotCardOk :=
    (gP0Picked.player p0).hand.any (fun id => (gP0Picked.findObject? id).any (·.name == bearA.name))
  -- (b) Searcher `p0` concedes while `p1` is answering -> prompt clears cleanly:
  let gAfterP0 := mustApplyRaw gSearch p0 .concede
  let searcherLeftOk :=
    match gAfterP0.pending with
    | .resolutionChoice _ (.chooseObjects { action := .finishSearch .., .. }) => false
    | _ => true
  -- (c) Library owner `p2` concedes while `p0` searches `p2`'s library -> prompt clears cleanly:
  let gCross0 := pushOnTopOfLibrary g3Base p2 #[landA, landB, bearB]
  let gCross1 := (gCross0.change (.pending .none)).beginLibrarySearchObj p0 (·.name == bearB.name) "creature" .hand 1
    (libraryOwner? := some p2)
  let gCross2 := mustApplyRaw gCross1 p2 .concede
  let libOwnerLeftOk :=
    match gCross2.pending with
    | .resolutionChoice _ (.chooseObjects { action := .finishSearch .., .. }) => false
    | _ => true
  mustHold "p37_redirectFinishSearchOppositionAgent"
    (startOppAgentOk && transferredOk && p0GotCardOk && searcherLeftOk && libOwnerLeftOk) &&
  mustHold "p37_redirectFinishSearchOppositionAgent.replay"
    (replayOk #[gSearch, gAfterP1, gP0Picked, gAfterP0, gCross1, gCross2])

#guard
  -- 5. `Leaving/Redirect.lean` `.searchHandOrGraveyard` and `.tapOrUntap` departures:
  --    (a) When `q == p1` leaves during `.searchHandOrGraveyard` over living `libOwner = p0`
  --        (`shufflesLibrary = true`), `p0`'s library still shuffles.
  --    (b) When `libOwner = p1` leaves during `p0`'s `.searchHandOrGraveyard`, prompt clears.
  --    (c) When `p1` leaves during `p0`'s `.tapOrUntap`: partial list narrows to surviving `p2`
  --        permanents; all-departed list clears prompt cleanly.
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary g3Base p0 #[landA, landB, bearA]) p1 #[landA, bearB]
  let p0Bear := (g0.objects.find? (·.name == bearA.name)).get!.id
  let p1Bear := (g0.objects.find? (·.name == bearB.name)).get!.id
  let gHg1 := g0.beginResolutionChoice p1
    (.chooseOption (.searchHandOrGraveyard #[p0Bear] p0 true none testCause))
  let gHg1After := mustApplyRaw gHg1 p1 .concede
  let hgShuffleOk :=
    match gHg1After.pending with
    | .resolveRandom (.shuffleLibrary q) => q == p0
    | _ => false
  let gHg2 := g0.beginResolutionChoice p0
    (.chooseOption (.searchHandOrGraveyard #[p1Bear] p1 true none testCause))
  let gHg2After := mustApplyRaw gHg2 p1 .concede
  let hgOwnerLeftOk :=
    match gHg2After.pending with
    | .resolutionChoice _ (.chooseOption (.searchHandOrGraveyard ..)) => false
    | _ => true
  let gTap0 := addPermanent (addPermanent g3Base bearA p1 p1) bearB p2 p2
  let t1 := (gTap0.permanentsOf p1)[0]!.id
  let t2 := (gTap0.permanentsOf p2)[0]!.id
  let gTapPartial := gTap0.beginResolutionChoice p0
    (.chooseOption (.tapOrUntap #[t1, t2] testCause))
  let gTapPartialAfter := mustApplyRaw gTapPartial p1 .concede
  let tapNarrowOk :=
    match gTapPartialAfter.pending with
    | .resolutionChoice q (.chooseOption (.tapOrUntap ids _ _)) => q == p0 && ids == #[t2]
    | _ => false
  let gTapAllGone := gTap0.beginResolutionChoice p0
    (.chooseOption (.tapOrUntap #[t1] testCause))
  let gTapAllGoneAfter := mustApplyRaw gTapAllGone p1 .concede
  let tapClearOk :=
    match gTapAllGoneAfter.pending with
    | .resolutionChoice _ (.chooseOption (.tapOrUntap ..)) => false
    | _ => true
  mustHold "p37_redirectSearchHandOrGraveyardAndTapOrUntap"
    (hgShuffleOk && hgOwnerLeftOk && tapNarrowOk && tapClearOk) &&
  mustHold "p37_redirectSearchHandOrGraveyardAndTapOrUntap.replay"
    (replayOk #[gHg1, gHg1After, gHg2, gHg2After, gTapPartial, gTapPartialAfter, gTapAllGone, gTapAllGoneAfter])

#guard
  -- 6. CR 616.1 `replacementPairCommutes` non-commutativity for side-effecting & partial preventions
  --    (*Comeuppance*, *Nine Lives*, *Panther Habit*, *Hyperion*) and live `Pending.chooseReplacement`:
  let mkPrev (k : PreventionKind) : ReplacementOrPrevention :=
    .prevention { id := { kind := .preventAllDamageToPlayer, object := none }, affectedPlayer := p0, kind := k }
  let mkRepl (k : ReplacementKind) : ReplacementOrPrevention :=
    .replacement { id := { kind := .multiplyDamage, object := none }, affectedPlayer := p0, kind := k }
  let mult := mkRepl (.multiplyDamage none 2)
  let add1 := mkRepl (.addNoncombatDamage none 1)
  let plainPrev := mkPrev (.preventAllDamageToPlayer p0)
  let panther := mkPrev (.preventDamagePutCounters ⟨10⟩ .plusOnePlusOne)
  let comeuppancePl := mkPrev (.preventDamageToPlayerWith p0 none true none)
  let comeuppancePerm := mkPrev (.preventDamageToMatchingDealBack { zones := .battlefield, pred := .anyObject } none p0 true)
  let nineLives := mkPrev (.preventDamageToPlayerWith p0 none false (some .incarnation))
  let hyperionPerm := mkPrev (.preventAllButDamageToPermanent ⟨10⟩ 1)
  let hyperionPl := mkPrev (.preventAllButDamageToPlayer p0 1)
  let nonCommutingAll := #[panther, comeuppancePl, comeuppancePerm, nineLives, hyperionPerm, hyperionPl]
  let pureMatrixOk :=
    nonCommutingAll.all (fun pr =>
      !replacementPairCommutes pr mult &&
      !replacementPairCommutes mult pr &&
      !replacementPairCommutes pr add1 &&
      !replacementPairCommutes add1 pr &&
      !replacementPairCommutes pr plainPrev &&
      !replacementPairCommutes plainPrev pr) &&
    replacementPairCommutes plainPrev mult &&
    replacementPairCommutes mult plainPrev
  -- Live gameplay check: *Comeuppance* + damage doubler (`multiplyDamage`) pauses on `chooseReplacement p0`:
  let g0 := addPermanent g2Base balothA p1 p1
  let comId : ReplacementId := { kind := .preventDamageDealBack, object := none }
  let dblId : ReplacementId := { kind := .multiplyDamage, object := none }
  let g1 := g0.createEffect (.prevention {
      id := comId, source := none, controller := some p0, affectedPlayer := p0,
      kind := .preventDamageToPlayerWith p0 none true none }) (cause := some testCause)
  let g1 := g1.createEffect (.replacement {
      id := dblId, source := none, controller := some p1, affectedPlayer := p0,
      kind := .multiplyDamage none 2 }) (cause := some testCause)
  let balothObj := (g1.permanentsOf p1)[0]!
  let gPaused := (g1.change (.pending .none)).dealDamageToPlayer p0 3
    (source := some balothObj) (cause := some testCause)
  let livePausedOk :=
    match gPaused.pending with
    | .chooseReplacement q cs => q == p0 && cs.contains comId && cs.contains dblId
    | _ => false
  -- Choosing `dblId` first doubles 3 -> 6, then Comeuppance prevents 6 and chains 6 deal-back
  -- to `balothA` (which the global doubler doubles to 12); SBAs then destroy `balothA`.
  let gAfter := mustApplyRaw gPaused p0 (.chooseReplacement dblId)
  let gAfterSba := gAfter.checkSBA
  let liveResolvedOk :=
    (gAfter.player p0).life == (g1.player p0).life &&
    (gAfter.permanentsOf p1).any (fun o => o.name == balothA.name && o.status.damage == 12) &&
    !(gAfterSba.permanentsOf p1).any (·.name == balothA.name)
  mustHold "p37_replacementPairCommutesPreventions" (pureMatrixOk && livePausedOk && liveResolvedOk) &&
  mustHold "p37_replacementPairCommutesPreventions.replay" (replayOk #[gPaused, gAfter, gAfterSba])

#guard
  -- 7. APNAP-ordered, pause-safe multi-player `.populate`:
  --    (a) Active player is `p1` (APNAP = `[p1, p2, p0]`). `p1` has 2 creature tokens and `p0` has 1.
  --        `p1` is prompted first (before `p0` populates); after `p1` picks, `p0` populates too.
  --    (b) Single-token populate for `p0` pauses on CR 616.1 ETB replacement before `p1` populates;
  --        after `p0` resolves the replacement choice, `p1` populates cleanly.
  let gA0 := addPermanent (addPermanent (addPermanent (withTurnOf g3Base p1) tokenBearA p1 p1) tokenBearB p1 p1) tokenBearA p0 p0
  let p1TokA := (gA0.permanentsOf p1).find? (·.name == tokenBearA.name) |>.get!.id
  let ctxA : InterpCtx := { controller := p0, oneShotEffectId := ⟨982⟩ }
  let popAll : Instruction := .create (.populate (.matching .anyPlayer .any))
  let gA1 := ((gA0.change (.pending .none)).runInstruction ctxA popAll).runUntilIdleOrPrompt 0
  let apnapFirstOk :=
    (match gA1.pending with
     | .resolutionChoice q (.chooseObjects { action := .createTokenCopy .., .. }) => q == p1
     | _ => false) &&
    (gA1.permanentsOf p0).size == 1
  let gA2 := mustApplyRaw gA1 p1 (.choosePermanents #[p1TokA])
  let apnapDoneOk :=
    (gA2.permanentsOf p1).size == 3 &&
    (gA2.permanentsOf p0).size == 2
  -- (b) Single-token CR 616.1 replacement pause:
  let shockTokenA : CardDef := {
    tokenBearA with
    staticAbilities := #[.replacement none (.entersTappedUnlessPay { items := #[.payLife (.const 2)] })]
  }
  let gB0 := addPermanent (addPermanent g2Base shockTokenA p0 p0) tokenBearB p1 p1
  let gB1 := ((gB0.change (.pending .none)).runInstruction ctxA popAll).runUntilIdleOrPrompt 0
  let declId? :=
    match gB1.pending with
    | .chooseReplacement q cs =>
      if q == p0 then cs.find? (fun (r : ReplacementId) => r.kind == ReplacementEffectKind.entersTappedDeclinePayLife) else none
    | _ => none
  let pauseFirstOk :=
    gB1.sbaPaused &&
    declId?.isSome &&
    (gB1.permanentsOf p1).size == 1
  let gB2 := mustApplyRaw gB1 p0 (.chooseReplacement declId?.get!)
  let pauseDoneOk :=
    !gB2.sbaPaused &&
    (gB2.permanentsOf p0).size == 2 &&
    (gB2.permanentsOf p1).size == 2
  mustHold "p37_populateApnapAndPauseSafe" (apnapFirstOk && apnapDoneOk && pauseFirstOk && pauseDoneOk) &&
  mustHold "p37_populateApnapAndPauseSafe.replay" (replayOk #[gA1, gA2, gB1, gB2])

#guard
  -- 8. Chained *Comeuppance* creature deal-back across a CR 616.1 replacement pause
  --    (both `Damage.dealDamageToPlayer` and `Combat.dealAssignedCombatDamageWith`):
  --    Two 4/4 attackers (`balothA`, `balothB`) of `p1` attack `p0` under *Comeuppance*, while
  --    `balothA` has a non-commuting damage-prevention pair (`preventDamagePutCounters` +
  --    `preventAllButDamageToPermanent`, both scoped strictly to `balothA`).
  --    Both deal-backs are queued via `WorkStep.dealDamageFrom`; `balothA`'s deal-back pauses on
  --    `Pending.chooseReplacement p1` without clobbering `balothB`'s deal-back, and after `p1`
  --    answers, `balothA` gets +1/+1 counters while `balothB` takes 4 lethal deal-back damage.
  let g0 := addPermanent (addPermanent g2Base balothA p1 p1) balothB p1 p1
  let gOppTurn := skipTo g0 .beginningOfCombat 120
  let gOppTurn :=
    if gOppTurn.activePlayer == p0 then skipTo (passBoth gOppTurn) .beginningOfCombat 120
    else gOppTurn
  let bA := (gOppTurn.permanentsOf p1).find? (·.name == balothA.name) |>.get!.id
  let bB := (gOppTurn.permanentsOf p1).find? (·.name == balothB.name) |>.get!.id
  let comId : ReplacementId := { kind := .preventDamageDealBack, object := none }
  let phId : ReplacementId := { kind := .preventDamagePutCounters, object := some bA }
  let hypId : ReplacementId := { kind := .preventAllButDamage, object := some bA }
  let g1 := gOppTurn.createEffect (.prevention {
      id := comId, source := none, controller := some p0, affectedPlayer := p0,
      kind := .preventDamageToPlayerWith p0 none true none }) (cause := some testCause)
  let g1 := g1.createEffect (.prevention {
      id := phId, source := some bA, controller := some p1, affectedPlayer := p1,
      kind := .preventDamagePutCounters bA .plusOnePlusOne }) (cause := some testCause)
  let g1 := g1.createEffect (.prevention {
      id := hypId, source := some bA, controller := some p1, affectedPlayer := p1,
      kind := .preventAllButDamageToPermanent bA 1 }) (cause := some testCause)
  -- (a) Noncombat `dealDamageToPlayer` creature deal-back chains `.dealDamageFrom`:
  let gNc0 := (g1.change (.pending .none)).dealDamageToPlayer p0 4
    (source := g1.findObject? bA) (cause := some testCause)
  let ncChainedOk :=
    gNc0.tasks.any fun
      | .work (.dealDamageFrom _ _ tid 4 ..) => tid == bA
      | _ => false
  let gNc1 := gNc0.runUntilIdleOrPrompt 0
  let ncPausedOk :=
    match gNc1.pending with
    | .chooseReplacement q cs => q == p1 && cs.contains phId && cs.contains hypId
    | _ => false
  let gNc2 := mustApplyRaw gNc1 p1 (.chooseReplacement phId)
  let ncDoneOk :=
    (gNc2.findObject? bA).any (fun o => o.isOnBattlefield && o.status.counterCount .plusOnePlusOne == 4)
  -- (b) Simultaneous combat damage (`dealAssignedCombatDamageWith`) with both `bA` and `bB`:
  let life0 := (g1.player p0).life
  let gC1 := passBoth g1
  let gC2 := mustApplyRaw gC1 p1 (.declareAttackers #[bA, bB])
  let gC3 := passBoth gC2
  let gC4 := mustApplyRaw gC3 p0 (.declareBlockers #[])
  let gCPaused := passBoth gC4
  let combatPausedOk :=
    (gCPaused.player p0).life == life0 &&
    (match gCPaused.pending with
     | .chooseReplacement q cs => q == p1 && cs.contains phId && cs.contains hypId
     | _ => false) &&
    (gCPaused.findObject? bB).any (·.isOnBattlefield)
  let gCRes := settle (mustApplyRaw gCPaused p1 (.chooseReplacement phId)) 20
  let combatDoneOk :=
    (gCRes.player p0).life == life0 &&
    (gCRes.findObject? bA).any (fun o => o.isOnBattlefield && o.status.counterCount .plusOnePlusOne == 4) &&
    !(gCRes.permanentsOf p1).any (·.name == balothB.name)
  mustHold "p37_comeuppanceChainedDealBackAcrossPause"
    (ncChainedOk && ncPausedOk && ncDoneOk && combatPausedOk && combatDoneOk) &&
  mustHold "p37_comeuppanceChainedDealBackAcrossPause.replay"
    (replayOk #[gNc0, gNc1, gNc2, gCPaused, gCRes])

end Part37B

end Phase37RegressionsB

end Mtg.Engine.EventTests
