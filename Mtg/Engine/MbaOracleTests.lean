import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBoosterCommanderAcorn
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Mystery Booster Commander Edition (Acorn) (MBA) judge rulings (part 1)

Table invariants for the 45 unique official Gatherer judge rulings for
*Mystery Booster Commander Edition (Acorn)* (MBA), plus live `Game` checks for
shared rulings `383–387` and new rulings `1924–1945` (general conjure rules,
`Case of the Lost Witness`, `Emerald Collector`, and `Oracle of the Alpha`),
tagged with their ids in `uniqueOracleRulings`.

Rulings `1946–1963` (`Pearl Collector`, `Overcooked`, `Sapphire Collector`,
`Jet Collector`, and `Euru, Acorn Scrounger`) live in `Mtg.Engine.MbaOracleTests2`.
-/

namespace Mtg.Engine.MbaRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mbaMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-- Advance strictly past the current step until `p`'s next `precombatMain` with empty stack. -/
private def nextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "nextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

/-!
## Table invariants
-/

#guard uniqueOracleRulingCount == 2321
#guard uniqueMbaOracleRulingCount == 45
#guard uniqueMbaOracleRulings.all (fun r => (mbaRuling r.id).id == r.id)
#guard uniqueMbaOracleRulings.all (fun r => r.sets.any (· == "mba"))
#guard (uniqueMbaOracleRulings.filter (fun r => r.id ≥ 1924)).size == 40

/-!
## 383–385, 387 — Finality counters (`Jet Collector`)
-/

#guard (mbaRuling 383).comment.contains "Finality counters aren't keyword counters"
#guard (mbaRuling 384).comment.contains "zones other than the graveyard from the battlefield"
#guard (mbaRuling 385).comment.contains "Finality counters work on any permanent"
#guard (mbaRuling 387).comment.contains "Multiple finality counters on a single permanent are redundant"

/- Rulings 383, 384, 385, 387:
- 383: Jet Collector returns Grizzly Bears with a finality counter; even after
  Bears loses all abilities, dying exiles it instead of going to the graveyard.
- 384: Returning a permanent with a finality counter from battlefield to hand
  puts it into hand normally (not exile).
- 385: A noncreature permanent (artifact) with a finality counter is exiled
  when destroyed instead of going to the graveyard.
- 387: Multiple finality counters on one permanent are redundant (still exiled
  once when it would die). -/
#guard
  let destroyCreat := fromOracle ["Murder Bear", "{B}", "Instant", "Destroy target creature."]
  let loseAb := fromOracle ["Strip Abilities", "{U}", "Instant", "Target creature loses all abilities until end of turn."]
  let bounceCreat := fromOracle ["Bounce Bear", "{U}", "Instant", "Return target creature to its owner's hand."]
  let destroyArt := fromOracle ["Smash Relic", "{G}", "Instant", "Destroy target artifact."]
  let simpleRelic := fromOracle ["Relic Box", "{1}", "Artifact"]
  -- Jet Collector returns Grizzly Bears (MV 2) with a finality counter using X = 2 ({2}{B}).
  let g0 := addPermanent mbaMain jetCollector ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard g0 grizzlyBears ⟨0⟩
  let g0 := withBlackMana g0 ⟨0⟩ 3
  let jc := namedPermanent g0 "Jet Collector"
  let bearGy := graveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.activate jc.id 0)
  let g1 := mustApply g1 ⟨0⟩ (.chooseX 2)
  let g1 := mustApply g1 ⟨0⟩ (.target (.card bearGy.id))
  let g1 := passBoth (mustApply g1 ⟨0⟩ .pay)
  let bear1 := namedPermanent g1 "Grizzly Bears"
  let hasFinality := bear1.status.counterCount .finality == 1
  -- Ruling 383: strip all abilities from Bears, then destroy it -> exiled!
  let g383 := addToHand (addToHand (withBlueMana (withBlackMana g1 ⟨0⟩ 1) ⟨0⟩ 1) loseAb ⟨0⟩) destroyCreat ⟨0⟩
  let g383 := proposeTargeted g383 ⟨0⟩ (handCardNamed g383 ⟨0⟩ "Strip Abilities").id (.permanent bear1.id)
  let g383 := passBoth (mustApply g383 ⟨0⟩ .pay)
  let g383 := proposeTargeted g383 ⟨0⟩ (handCardNamed g383 ⟨0⟩ "Murder Bear").id (.permanent bear1.id)
  let g383 := passBoth (mustApply g383 ⟨0⟩ .pay)
  let exiledAfterLoseAb := !(exiledCopies g383 "Grizzly Bears").isEmpty &&
    !((g383.player ⟨0⟩).graveyard.any fun id => (g383.object! id).name == "Grizzly Bears")
  -- Ruling 384: bounce Bears with finality counter -> goes to hand, NOT exile!
  let g384 := addToHand (withBlueMana g1 ⟨0⟩ 1) bounceCreat ⟨0⟩
  let g384 := proposeTargeted g384 ⟨0⟩ (handCardNamed g384 ⟨0⟩ "Bounce Bear").id (.permanent bear1.id)
  let g384 := passBoth (mustApply g384 ⟨0⟩ .pay)
  let bouncedToHand := inHand g384 ⟨0⟩ "Grizzly Bears" && (exiledCopies g384 "Grizzly Bears").isEmpty
  -- Ruling 385: noncreature artifact with a finality counter -> exiled when destroyed!
  let g385 := addPermanent mbaMain simpleRelic ⟨0⟩ ⟨0⟩
  let relic := namedPermanent g385 "Relic Box"
  let g385 := g385.recordPutCounters relic.id .finality 1 (byPlayer := some ⟨0⟩)
  let g385 := addToHand (withGreenMana g385 ⟨0⟩ 1) destroyArt ⟨0⟩
  let g385 := proposeTargeted g385 ⟨0⟩ (handCardNamed g385 ⟨0⟩ "Smash Relic").id (.permanent relic.id)
  let g385 := passBoth (mustApply g385 ⟨0⟩ .pay)
  let artifactExiled := !(exiledCopies g385 "Relic Box").isEmpty
  -- Ruling 387: two finality counters on Bears -> redundant, still exiled once.
  let g387 := g1.recordPutCounters bear1.id .finality 1 (byPlayer := some ⟨0⟩)
  let twoCounters := (namedPermanent g387 "Grizzly Bears").status.counterCount .finality == 2
  let g387 := addToHand (withBlackMana g387 ⟨0⟩ 1) destroyCreat ⟨0⟩
  let g387 := proposeTargeted g387 ⟨0⟩ (handCardNamed g387 ⟨0⟩ "Murder Bear").id (.permanent bear1.id)
  let g387 := passBoth (mustApply g387 ⟨0⟩ .pay)
  let redundantOk := twoCounters && (exiledCopies g387 "Grizzly Bears").size == 1
  hasFinality && exiledAfterLoseAb && bouncedToHand && artifactExiled && redundantOk

/-!
## 1924–1928 — General Conjure rules
-/

#guard (mbaRuling 1924).comment.contains "Gatherer.Wizards.com"
#guard (mbaRuling 1925).comment.contains "owner is the player who was instructed to conjure it"
#guard (mbaRuling 1926).comment.contains "Overcooked can conjure Food Fight"
#guard (mbaRuling 1927).comment.contains "Conjured cards are not tokens"
#guard (mbaRuling 1928).comment.contains "indistinguishable from other cards in your deck"

/- Rulings 1924, 1925, 1926, 1927, 1928:
- 1924 & 1926: Overcooked conjures Food Fight onto the battlefield with its
  official Gatherer characteristics even though Food Fight wasn't in either deck.
- 1925: The player instructed to conjure a card is its owner — when Player 1
  controls a Perforator Crocodile (even one owned by Player 0), Player 1 owns
  the conjured Stab Wound!
- 1927 & 1928: Conjured cards are NOT tokens (`isToken == false`) and persist
  across zone changes (battlefield -> graveyard -> hand -> library) without
  ceasing to exist to state-based actions. -/
#guard
  let destroyEnch := fromOracle ["Disenchant Test", "{W}", "Instant", "Destroy target enchantment."]
  let regrow := fromOracle ["Regrow Test", "{G}", "Sorcery", "Return target card from your graveyard to your hand."]
  let hillGiant := fromOracle ["Hill Giant Test", "{3}{R}", "Creature — Giant", "4/4"]
  -- 1924, 1926, 1927: Overcooked celebration conjures non-token Food Fight
  let g0 := addPermanent mbaMain overcooked ⟨0⟩ ⟨0⟩
  let g0 := enterPermanent g0 grizzlyBears ⟨0⟩
  let g0 := enterPermanent g0 grizzlyBears ⟨0⟩
  let g1 := passBoth (skipTo g0 .end 40)
  let ff := namedPermanent g1 "Food Fight"
  let ffNotToken := !ff.printed.isToken && ff.owner == ⟨0⟩ && g1.isEnchantment ff
  -- Move conjured Food Fight battlefield -> graveyard -> hand: persists as a real card!
  let g2 := nextMainOf g1 ⟨0⟩
  let g2 := addToHand (withWhiteMana g2 ⟨0⟩ 1) destroyEnch ⟨0⟩
  let g2 := proposeTargeted g2 ⟨0⟩ (handCardNamed g2 ⟨0⟩ "Disenchant Test").id (.permanent ff.id)
  let g2 := passBoth (mustApply g2 ⟨0⟩ .pay)
  let ffInGy := (g2.player ⟨0⟩).graveyard.any fun id =>
    let o := g2.object! id; o.name == "Food Fight" && !o.printed.isToken
  let ffGyObj := graveyardCard g2 ⟨0⟩ "Food Fight"
  let g3 := addToHand (withGreenMana g2 ⟨0⟩ 1) regrow ⟨0⟩
  let g3 := proposeTargeted g3 ⟨0⟩ (handCardNamed g3 ⟨0⟩ "Regrow Test").id (.card ffGyObj.id)
  let g3 := passBoth (mustApply g3 ⟨0⟩ .pay)
  let ffInHand := inHand g3 ⟨0⟩ "Food Fight" && !(handCardNamed g3 ⟨0⟩ "Food Fight").printed.isToken
  -- 1925: Player 1 controls a Perforator Crocodile owned by Player 0 -> Stab Wound is owned by Player 1!
  let gOwn := addPermanent mbaMain hillGiant ⟨0⟩ ⟨0⟩
  let (gOwn, crocObj) := gOwn.allocObject perforatorCrocodile ⟨0⟩ (.outside ⟨0⟩) none
  let (gOwn, newCrocId) := gOwn.putOntoBattlefield crocObj.id ⟨1⟩ (summoningSick := false)
  let gOwn := Idle.settle (gOwn.afterPermanentEnters (gOwn.object! newCrocId)) 20
  let stab := namedPermanent gOwn "Stab Wound"
  let ownerIsConjurer := stab.owner == ⟨1⟩ && gOwn.controllerOf stab == some ⟨1⟩ && !stab.printed.isToken
  -- 1928: Case of the Lost Witness conjures 4 Fblthps into hidden library zone as regular non-token cards.
  let gLib := mbaMain
  let libBefore := (gLib.player ⟨0⟩).library.size
  let gLib := Idle.settle (enterPermanent gLib caseOfTheLostWitness ⟨0⟩) 20
  let fblthpsInLib := ((gLib.player ⟨0⟩).library.filter fun id =>
    let o := gLib.object! id; o.name == "Fblthp, the Lost" && !o.printed.isToken && o.owner == ⟨0⟩).size
  let fblthpInHand := if inHand gLib ⟨0⟩ "Fblthp, the Lost" then 1 else 0
  let hiddenZoneOk := fblthpsInLib + fblthpInHand == 4 &&
    (gLib.player ⟨0⟩).library.size == libBefore + 3
  ffNotToken && ffInGy && ffInHand && ownerIsConjurer && hiddenZoneOk

/-!
## 386, 1929–1936 — Case of the Lost Witness
-/

#guard (mbaRuling 386).comment.contains "you can't look at the next one until you're done paying"
#guard (mbaRuling 1929).comment.contains "if [condition] and this Case is not solved, it becomes solved"
#guard (mbaRuling 1930).comment.contains "As long as this Case is solved"
#guard (mbaRuling 1931).comment.contains "check for their condition twice"
#guard (mbaRuling 1932).comment.contains "stays solved until it leaves the battlefield"
#guard (mbaRuling 1933).comment.contains "don't lose their other abilities when they become solved"
#guard (mbaRuling 1934).comment.contains "not part of a permanent's copiable values"
#guard (mbaRuling 1935).comment.contains "look at the top card of your library whenever you want"
#guard (mbaRuling 1936).comment.contains "pay all costs and follow all timing restrictions"

/- Rulings 1929, 1930, 1931, 1932, 1933, 1934:
- 1929 & 1931: Without a legendary Homunculus at end step, To Solve doesn't trigger.
  With Fblthp on battlefield at end step, To Solve triggers; if Fblthp is removed
  in response, intervening-if fails on resolution and the Case stays unsolved.
  If Fblthp stays on battlefield, Case becomes solved, and on the next end step
  To Solve does NOT trigger again because it is already solved.
- 1930 & 1932: Once solved, Case stays solved even after Fblthp leaves, until the
  Case itself leaves the battlefield (bouncing and re-entering resets `solved`).
- 1933: A solved Case retains its other abilities (static + ETB on fresh copy).
- 1934: Solved is NOT copiable — a permanent copying a solved Case is unsolved,
  while a solved Case becoming a copy of another Case stays solved. -/
#guard
  let fblthp := NamedConjuredCard.fblthpTheLost.toCardDef
  let destroyCreat := fromOracle ["Kill Homunculus", "{B}", "Instant", "Destroy target creature."]
  let bounceEnch := fromOracle ["Bounce Case", "{U}", "Instant", "Return target enchantment to its owner's hand."]
  let otherCase := fromOracle ["Other Case", "{1}{W}", "Enchantment — Case",
    "To solve — You control a legendary Homunculus.",
    "Solved — Creatures you control get +1/+1."]
  -- 1931 (trigger check): no legendary Homunculus -> does not trigger at end step
  let gNo := addPermanent mbaMain caseOfTheLostWitness ⟨0⟩ ⟨0⟩
  let gNoEnd := skipTo gNo .end 40
  let noTriggerWithoutHom := gNoEnd.stack.isEmpty && !(namedPermanent gNoEnd "Case of the Lost Witness").status.solved &&
    !gNoEnd.canLookAtLibraryTop ⟨0⟩
  -- 1931 (resolution check): Fblthp present at end step -> triggers; remove Fblthp in response -> does NOT solve!
  let gKill := addToHand (addPermanent (addPermanent mbaMain caseOfTheLostWitness ⟨0⟩ ⟨0⟩) fblthp ⟨0⟩ ⟨0⟩) destroyCreat ⟨0⟩
  let gKill := skipTo gKill .end 40
  let triggeredAtEnd := gKill.stack.size == 1
  let gKill := withBlackMana gKill ⟨0⟩ 1
  let fblId := (namedPermanent gKill "Fblthp, the Lost").id
  let gKill := proposeTargeted gKill ⟨0⟩ (handCardNamed gKill ⟨0⟩ "Kill Homunculus").id (.permanent fblId)
  let gKill := mustApply gKill ⟨0⟩ .pay
  let gKill := Idle.settle gKill 20
  let fizzledOnRes := triggeredAtEnd && !(namedPermanent gKill "Case of the Lost Witness").status.solved
  -- 1929 & 1930: Fblthp survives -> Case becomes solved and enables lookAtLibraryTop!
  let gSol := addPermanent (addPermanent mbaMain caseOfTheLostWitness ⟨0⟩ ⟨0⟩) fblthp ⟨0⟩ ⟨0⟩
  let gSol := Idle.settle (skipTo gSol .end 40) 20
  let caseSol := namedPermanent gSol "Case of the Lost Witness"
  let becameSolved := caseSol.status.solved && gSol.canLookAtLibraryTop ⟨0⟩
  -- 1932: Kill Fblthp after solving -> Case STAYS solved!
  let gStill := addToHand (withBlackMana gSol ⟨0⟩ 1) destroyCreat ⟨0⟩
  let gStill := proposeTargeted gStill ⟨0⟩ (handCardNamed gStill ⟨0⟩ "Kill Homunculus").id
    (.permanent (namedPermanent gStill "Fblthp, the Lost").id)
  let gStill := Idle.settle (mustApply gStill ⟨0⟩ .pay) 20
  let staysSolvedAfterFblLeaves := (namedPermanent gStill "Case of the Lost Witness").status.solved &&
    !onBattlefield gStill "Fblthp, the Lost"
  -- 1929: Already solved Case does NOT trigger To Solve again on your next end step!
  let gNextEnd := skipTo (nextMainOf gSol ⟨0⟩) .end 40
  let noRetriggerWhenSolved := gNextEnd.stack.isEmpty &&
    (namedPermanent gNextEnd "Case of the Lost Witness").status.solved
  -- 1932 & 1933: Bounce solved Case and re-enter -> no longer solved, and ETB triggers again!
  let gBounce := nextMainOf gSol ⟨0⟩
  let gBounce := addToHand (withBlueMana gBounce ⟨0⟩ 3) bounceEnch ⟨0⟩
  let gBounce := proposeTargeted gBounce ⟨0⟩ (handCardNamed gBounce ⟨0⟩ "Bounce Case").id
    (.permanent (namedPermanent gBounce "Case of the Lost Witness").id)
  let gBounce := Idle.settle (mustApply gBounce ⟨0⟩ .pay) 20
  let libBeforeRe := (gBounce.player ⟨0⟩).library.size
  let gBounce := mustApply gBounce ⟨0⟩ (.cast (handCardNamed gBounce ⟨0⟩ "Case of the Lost Witness").id)
  let gBounce := Idle.settle (mustApply gBounce ⟨0⟩ .pay) 20
  let resetAndEtbOk := !(namedPermanent gBounce "Case of the Lost Witness").status.solved &&
    (gBounce.player ⟨0⟩).library.size == libBeforeRe + 3
  -- 1934: Copy of a solved Case is NOT solved; solved Case copying another Case STAYS solved (and grants +1/+1)!
  let gCopy := addPermanent gSol grizzlyBears ⟨0⟩ ⟨0⟩
  let copyTarget := namedPermanent gCopy "Grizzly Bears"
  let gCopy1 := gCopy.createEffect (.copy copyTarget.id caseOfTheLostWitness)
  let copyNotSolved := !(gCopy1.object! copyTarget.id).status.solved
  let gCopy2 := gCopy.createEffect (.copy caseSol.id otherCase)
  let solvedCopyStaysSolved := (gCopy2.object! caseSol.id).status.solved &&
    gCopy2.power (namedPermanent gCopy2 "Grizzly Bears") == 3
  noTriggerWithoutHom && fizzledOnRes && becameSolved && staysSolvedAfterFblLeaves &&
    noRetriggerWhenSolved && resetAndEtbOk && copyNotSolved && solvedCopyStaysSolved

/- Rulings 386, 1935, 1936:
- 1935: Solved Case of the Lost Witness lets you look at the top card of your
  library even while your opponent has priority (doesn't use the stack).
- 386: While casting the top card of your library (before paying), you cannot
  look at the new top card (`canLookAtLibraryTop == false`); once paid, you can.
- 1936: You pay all costs and obey normal timing restrictions when playing lands
  or casting spells from top of library (can play a land during main with empty
  stack, counts as your land play; can't play a 2nd land or play a land on
  opponent's turn; can cast noncreature sorcery on own main, NOT on opponent's
  turn; CAN cast instant from top on opponent's turn). -/
#guard
  let fblthp := NamedConjuredCard.fblthpTheLost.toCardDef
  let topSorcery := fromOracle ["Top Sorcery", "{U}", "Sorcery", "Draw a card."]
  let topInstant := fromOracle ["Top Instant", "{U}", "Instant", "Draw a card."]
  -- Set up a solved Case on Player 0's main phase
  let g0 := addPermanent (addPermanent mbaMain caseOfTheLostWitness ⟨0⟩ ⟨0⟩) fblthp ⟨0⟩ ⟨0⟩
  let g0 := Idle.settle (skipTo g0 .end 40) 20
  let g0 := nextMainOf g0 ⟨0⟩
  -- 1935: Can look at top card even when Player 1 has priority!
  let gOppPrio := mustApply g0 ⟨0⟩ .pass
  let canLookWithoutPriority := gOppPrio.priority == ⟨1⟩ && gOppPrio.canLookAtLibraryTop ⟨0⟩
  -- 386: Casting top card hides the next top card until paying finishes!
  let gCast := addToLibraryTop (addToLibraryTop (withBlueMana g0 ⟨0⟩ 2) plains ⟨0⟩) topSorcery ⟨0⟩
  let topId := (gCast.player ⟨0⟩).library.back!
  let gProposed := mustApply gCast ⟨0⟩ (.cast topId)
  let hiddenWhileCasting := gProposed.castingFromTop && !gProposed.canLookAtLibraryTop ⟨0⟩
  let gPaid := mustApply gProposed ⟨0⟩ .pay
  let visibleAfterPaying := !gPaid.castingFromTop && gPaid.canLookAtLibraryTop ⟨0⟩
  let gResolved := passBoth gPaid
  let noncreatureCastWorked := !((gResolved.player ⟨0⟩).graveyard.filter fun id => (gResolved.object! id).name == "Top Sorcery").isEmpty
  -- 1936 (lands): Can play land from top of library once on main phase, NOT a second land!
  let gLand := addToLibraryTop (addToLibraryTop g0 island ⟨0⟩) plains ⟨0⟩
  let topLand1 := (gLand.player ⟨0⟩).library.back!
  let gLand1 := mustApply gLand ⟨0⟩ (.playLand topLand1)
  let playedTopLand := onBattlefield gLand1 "Plains"
  let topLand2 := (gLand1.player ⟨0⟩).library.back!
  let secondLandBlocked := (gLand1.apply ⟨0⟩ (.playLand topLand2)).isOk == false
  -- 1936 (timing on opponent's turn): Sorcery from top rejected, Instant from top legal!
  let gOppTurn := nextMainOf g0 ⟨1⟩
  let gOppTurn := mustApply gOppTurn ⟨1⟩ .pass -- Player 0 gets priority on Player 1's turn
  let gOppTurn := withBlueMana gOppTurn ⟨0⟩ 2
  let gOppSorc := addToLibraryTop gOppTurn topSorcery ⟨0⟩
  let sorcBlockedOnOppTurn := (gOppSorc.apply ⟨0⟩ (.cast (gOppSorc.player ⟨0⟩).library.back!)).isOk == false
  let gOppInst := addToLibraryTop gOppTurn topInstant ⟨0⟩
  let instId := (gOppInst.player ⟨0⟩).library.back!
  let gOppInst := passBoth (mustApply (mustApply gOppInst ⟨0⟩ (.cast instId)) ⟨0⟩ .pay)
  let instAllowedOnOppTurn := (gOppInst.player ⟨0⟩).graveyard.any fun id => (gOppInst.object! id).name == "Top Instant"
  canLookWithoutPriority && hiddenWhileCasting && visibleAfterPaying && noncreatureCastWorked &&
    playedTopLand && secondLandBlocked && sorcBlockedOnOppTurn && instAllowedOnOppTurn

/-!
## 1937–1941 — Emerald Collector
-/

#guard (mbaRuling 1937).comment.contains "doesn't matter whether Emerald Collector was on the battlefield when the first or second card was drawn"
#guard (mbaRuling 1938).comment.contains "after you've drawn and looked at all the cards and finished resolving"
#guard (mbaRuling 1939).comment.contains "without specifically using the word \"draw,\" it's not a card drawn"
#guard (mbaRuling 1940).comment.contains "overwrites all previous effects that set its power or toughness"
#guard (mbaRuling 1941).comment.contains "modify Emerald Collector's power and/or toughness without setting those values"

/- Rulings 1937, 1938, 1939:
- 1937: Draw 2 cards BEFORE Emerald Collector enters, then enter Emerald Collector,
  then draw 3rd card -> triggers and conjures Mox Emerald! Conversely, if Emerald
  Collector enters AFTER 3 cards were already drawn, drawing a 4th does NOT trigger.
  Also triggers only once ever (3rd draw next turn does not trigger again).
- 1938: Ancestral Recall (draw 3 cards at once) triggers Emerald Collector after
  the 3rd draw, and the trigger goes on the stack AFTER Ancestral Recall finishes
  resolving (all 3 cards already in hand).
- 1939: Putting a card into hand without "draw" (e.g. bounce/regrowth) does NOT
  count as a drawn card. -/
#guard
  let draw1 := fromOracle ["Cantrip Test", "{U}", "Sorcery", "Draw a card."]
  let regrow := fromOracle ["Regrow Hand", "{G}", "Sorcery", "Return target card from your graveyard to your hand."]
  let ancRecall := NamedConjuredCard.ancestralRecall.toCardDef
  -- 1937a: Draw 2 cards BEFORE Emerald Collector enters, then enter Emerald Collector, then draw 3rd -> Mox Emerald!
  let g1 := addToHand (addToHand (addToHand (withBlueMana mbaMain ⟨0⟩ 4) draw1 ⟨0⟩) draw1 ⟨0⟩) draw1 ⟨0⟩
  let g1 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) -- draw 1
  let g1 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) -- draw 2
  let g1 := addPermanent g1 emeraldCollector ⟨0⟩ ⟨0⟩
  let g1 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) -- draw 3 -> trigger on stack
  let g1 := Idle.settle g1 20
  let triggeredLateEntry := inHand g1 ⟨0⟩ "Mox Emerald"
  -- Once-ever check: on Player 0's next turn, draw 2 more (total 3 with draw step) -> still only 1 Mox Emerald!
  let gOnce := nextMainOf g1 ⟨0⟩
  let gOnce := addToHand (addToHand (withBlueMana gOnce ⟨0⟩ 3) draw1 ⟨0⟩) draw1 ⟨0⟩
  let gOnce := Idle.settle (mustApply (mustApply gOnce ⟨0⟩ (.cast (handCardNamed gOnce ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20
  let gOnce := Idle.settle (mustApply (mustApply gOnce ⟨0⟩ (.cast (handCardNamed gOnce ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20
  let onlyOnceEver := ((gOnce.handObjects ⟨0⟩).filter (·.name == "Mox Emerald")).size == 1
  -- 1937b: Draw 3 cards BEFORE Emerald Collector enters, then draw 4th -> does NOT trigger!
  let gLate := addToHand (addToHand (withBlueMana mbaMain ⟨0⟩ 4) ancRecall ⟨0⟩) draw1 ⟨0⟩
  let gLate := proposeTargeted gLate ⟨0⟩ (handCardNamed gLate ⟨0⟩ "Ancestral Recall").id (.player ⟨0⟩)
  let gLate := passBoth (mustApply gLate ⟨0⟩ .pay) -- 3 cards drawn without Emerald Collector
  let gLate := addPermanent gLate emeraldCollector ⟨0⟩ ⟨0⟩
  let gLate := Idle.settle (mustApply (mustApply gLate ⟨0⟩ (.cast (handCardNamed gLate ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20
  let missedThirdNoTrigger := !inHand gLate ⟨0⟩ "Mox Emerald"
  -- 1938: Multi-draw (Ancestral Recall) -> all 3 cards drawn before trigger resolves!
  let gMulti := addPermanent mbaMain emeraldCollector ⟨0⟩ ⟨0⟩
  let gMulti := addToHand (withBlueMana gMulti ⟨0⟩ 2) ancRecall ⟨0⟩
  let handBefore := handSize gMulti ⟨0⟩
  let gMulti := proposeTargeted gMulti ⟨0⟩ (handCardNamed gMulti ⟨0⟩ "Ancestral Recall").id (.player ⟨0⟩)
  let gMulti := passBoth (mustApply gMulti ⟨0⟩ .pay) -- Recall resolves; Emerald Collector trigger now on stack!
  let afterRecallHand := handSize gMulti ⟨0⟩ == handBefore - 1 + 3 && gMulti.stack.size == 1 && !inHand gMulti ⟨0⟩ "Mox Emerald"
  let gMulti := passBoth gMulti -- trigger resolves -> Mox Emerald conjured!
  let multiDrawOk := afterRecallHand && inHand gMulti ⟨0⟩ "Mox Emerald"
  -- 1939: Putting a card into hand without "draw" does NOT count as the 3rd draw!
  let gNoDraw := addPermanent mbaMain emeraldCollector ⟨0⟩ ⟨0⟩
  let gNoDraw := addToGraveyard gNoDraw grizzlyBears ⟨0⟩
  let gNoDraw := addToHand (addToHand (addToHand (withMana (withBlueMana gNoDraw ⟨0⟩ 2) ⟨0⟩ .green 2) draw1 ⟨0⟩) draw1 ⟨0⟩) regrow ⟨0⟩
  let gNoDraw := Idle.settle (mustApply (mustApply gNoDraw ⟨0⟩ (.cast (handCardNamed gNoDraw ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20 -- draw 1
  let gNoDraw := Idle.settle (mustApply (mustApply gNoDraw ⟨0⟩ (.cast (handCardNamed gNoDraw ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20 -- draw 2
  let bearGy := graveyardCard gNoDraw ⟨0⟩ "Grizzly Bears"
  let gNoDraw := proposeTargeted gNoDraw ⟨0⟩ (handCardNamed gNoDraw ⟨0⟩ "Regrow Hand").id (.card bearGy.id)
  let gNoDraw := Idle.settle (mustApply gNoDraw ⟨0⟩ .pay) 20 -- puts into hand, NOT a draw!
  let putToHandNotDraw := inHand gNoDraw ⟨0⟩ "Grizzly Bears" && !inHand gNoDraw ⟨0⟩ "Mox Emerald"
  triggeredLateEntry && onlyOnceEver && missedThirdNoTrigger && multiDrawOk && putToHandNotDraw

/- Rulings 1940, 1941:
- 1940: Emerald Collector's `{2}{G}` (base P/T 4/4) overwrites an earlier base
  P/T setter (1/1), and is overwritten by a later base P/T setter (2/2).
- 1941: +3/+3 modifiers and +1/+1 counters apply in Layers 7c regardless of
  whether they were applied before or after activating `{2}{G}`. -/
#guard
  let g0 := addPermanent mbaMain emeraldCollector ⟨0⟩ ⟨0⟩
  let ec := namedPermanent g0 "Emerald Collector"
  -- Apply earlier 1/1 setter, +3/+3 modifier, and a +1/+1 counter BEFORE activating {2}{G}:
  let g1 := g0.createEffect (.setBasePTUntilEot ec.id (1, 1))
  let g1 := g1.createEffect (.pump ec.id 3 3)
  let g1 := g1.recordPutCounters ec.id .plusOnePlusOne 1 (byPlayer := some ⟨0⟩)
  -- Before {2}{G}: base 1/1 + 3/3 + 1/1 = 5/5
  let beforeOk := g1.power (namedPermanent g1 "Emerald Collector") == 5 &&
    g1.toughness (namedPermanent g1 "Emerald Collector") == 5
  -- Activate {2}{G}: base becomes 4/4 (overwriting 1/1), while +3/+3 and +1/+1 still apply -> 8/8!
  let g2 := withGreenMana g1 ⟨0⟩ 3
  let g2 := passBoth (mustApply (mustApply g2 ⟨0⟩ (.activate ec.id 0)) ⟨0⟩ .pay)
  let afterActOk := g2.power (namedPermanent g2 "Emerald Collector") == 8 &&
    g2.toughness (namedPermanent g2 "Emerald Collector") == 8
  -- Apply a LATER base P/T 2/2 setter -> overwrites 4/4 to 2/2, plus +3/+3 and +1/+1 -> 6/6!
  let g3 := g2.createEffect (.setBasePTUntilEot ec.id (2, 2))
  let afterLaterSetOk := g3.power (namedPermanent g3 "Emerald Collector") == 6 &&
    g3.toughness (namedPermanent g3 "Emerald Collector") == 6
  beforeOk && afterActOk && afterLaterSetOk

/-!
## 1942–1945 — Oracle of the Alpha
-/

#guard (mbaRuling 1942).comment.contains "Ancestral Recall, Black Lotus, Mox Emerald, Mox Jet, Mox Pearl, Mox Ruby, Mox Sapphire, Timetwister, and Time Walk"
#guard (mbaRuling 1943).comment.contains "Yargle, Glutton of Urborg"
#guard (mbaRuling 1944).comment.contains "does not need to obey format legality"
#guard (mbaRuling 1945).comment.contains "objects from outside the game"

/- Rulings 1942, 1943, 1944, 1945:
When Oracle of the Alpha enters, it conjures all 9 Power Nine cards (and NOT
Yargle, Glutton of Urborg) as non-token cards owned by its controller into their
library and shuffles. Also verifies its attack scry 1 trigger. -/
#guard
  let libBefore := (mbaMain.player ⟨0⟩).library.size
  let g := Idle.settle (enterPermanent mbaMain oracleOfTheAlpha ⟨0⟩) 20
  let libObjs := (g.player ⟨0⟩).library.map g.object!
  let expected := #[
    "Ancestral Recall", "Black Lotus", "Mox Emerald", "Mox Jet",
    "Mox Pearl", "Mox Ruby", "Mox Sapphire", "Timetwister", "Time Walk"
  ]
  let allNinePresent := expected.all fun nm =>
    libObjs.any fun o => o.name == nm && !o.printed.isToken && o.owner == ⟨0⟩
  let noYargle := !libObjs.any (·.name == "Yargle, Glutton of Urborg")
  let sizeIncreasedBy9 := (g.player ⟨0⟩).library.size == libBefore + 9
  -- Attack trigger: scry 1
  let ora := namedPermanent g "Oracle of the Alpha"
  let gAtk := skipToPending g .declareAttackers 40
  let gAtk := mustApply gAtk ⟨0⟩ (.declareAttackers #[ora.id] (some ⟨1⟩))
  let gAtk := passBoth gAtk -- scry 1 trigger resolves
  let scryPending := match gAtk.pending with | .scry ⟨0⟩ 1 _ => true | _ => false
  let gAtk := keepScry gAtk
  allNinePresent && noYargle && sizeIncreasedBy9 && scryPending && gAtk.pending == .none

end Mtg.Engine.MbaRulingTests
