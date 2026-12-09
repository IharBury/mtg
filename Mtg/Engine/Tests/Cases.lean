import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Case Cards (CR 720) & Solved (CR 702.169)

End-to-end parser, `ToOracle` round-trip, and runtime gameplay tests covering
every subrule of CR 720 (`720.1–720.3c`) and CR 702.169 (`702.169a–d`):
- `To solve — [Condition]` end-step intervening-if trigger (CR 720.3a / 603.4)
- `Solved` designation persistence across control change and phasing, Layer 6
  independence from abilities, non-copiability, and reset on leaving the
  battlefield (CR 720.3b / 702.26d / 113.7a)
- `Solved — [Static]` abilities including continuous buffs, cost reductions,
  replacements, conditional statics, and bare keyword lines (CR 702.169b / 720.3c)
- `Solved — [Triggered]` abilities including regular triggers, non-intervening-if
  destruction-in-response resolution, look-back dies triggers (`EventObject.solved`,
  CR 603.10a), intervening-if and modal triggers, state-triggered abilities
  (CR 603.8), triggered mana abilities (CR 605.1b), and explicit
  `"This ability triggers only if this Case is solved."` wording (CR 702.169c / 720.3c)
- `Solved — [Activated]` abilities including sacrifice/sorcery abilities, extra
  activation conditions, activated mana abilities with `ManaSolver` integration
  (CR 605.1a), and explicit `"Activate only if this Case is solved."` wording
  (CR 702.169d / 720.3c)
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def caseMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

private def caseNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "caseNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def caseNextUpkeepOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "caseNextUpkeepOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .upkeep && g.activePlayer == p && g.pending == .none then g
      else
        let left' := left || g.step != .upkeep || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def caseRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-! ### 1. Parser & Canonical `ToOracle` Round-Trip Across All CR 720 / 702.169 Forms -/

private def caseActivatedSacCard : CardDef :=
  fromOracle [
    "Case of the Stashed Clue", "{1}{B}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — {1}{B}, Sacrifice this Case: Draw two cards. Activate only as a sorcery."
  ]

private def caseActivatedExtraCondCard : CardDef :=
  fromOracle [
    "Case of the Timed Key", "{1}{U}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — {1}: Draw a card. Activate only during your turn."
  ]

private def caseActivatedManaCard : CardDef :=
  fromOracle [
    "Case of the Hidden Grove", "{1}{G}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — {T}: Add {G}."
  ]

private def caseActivatedManaExplicitCard : CardDef :=
  fromOracle [
    "Case of the Hidden Grove", "{1}{G}", "Enchantment — Case",
    "To solve — You control a creature.",
    "{T}: Add {G}. Activate only if this Case is solved."
  ]

private def caseTriggeredCastCard : CardDef :=
  fromOracle [
    "Case of the Ransacked Scroll", "{2}{U}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Whenever you cast an instant or sorcery spell, draw a card."
  ]

private def caseTriggeredCastExplicitCard : CardDef :=
  fromOracle [
    "Case of the Ransacked Scroll", "{2}{U}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Whenever you cast an instant or sorcery spell, draw a card. This ability triggers only if this Case is solved."
  ]

private def caseTriggeredIntervCard : CardDef :=
  fromOracle [
    "Case of the Watchful Dawn", "{1}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — At the beginning of your upkeep, if you control a creature, draw a card."
  ]

private def caseTriggeredModalCard : CardDef :=
  fromOracle [
    "Case of the Twin Leads", "{2}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — At the beginning of your upkeep, choose one —",
    "• Draw a card.",
    "• You gain 2 life."
  ]

private def caseTriggeredDiesCard : CardDef :=
  fromOracle [
    "Case of the Final Testament", "{1}{B}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — When this Case is put into a graveyard from the battlefield, draw two cards."
  ]

private def caseTriggeredManaCard : CardDef :=
  fromOracle [
    "Case of the Verdant Spring", "{2}{G}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Whenever you tap a land for mana, add an additional {G}."
  ]

private def caseStateTriggerCard : CardDef :=
  fromOracle [
    "Case of the Empty Room", "{1}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — When you control no creatures, sacrifice this Case."
  ]

private def caseStateCounterCard : CardDef :=
  fromOracle [
    "Case of the Charged Sigil", "{1}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — When there are two or more charge counters on this enchantment, exile it."
  ]

private def caseStaticCostCard : CardDef :=
  fromOracle [
    "Case of the Arcane Ledger", "{1}{U}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Instant and sorcery spells you cast cost {1} less to cast."
  ]

private def caseStaticReplCard : CardDef :=
  fromOracle [
    "Case of the Growing Garden", "{1}{G}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on that creature instead."
  ]

private def caseStaticKeywordCard : CardDef :=
  fromOracle [
    "Case of the Iron Vault", "{2}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Indestructible"
  ]

private def caseStaticCondCard : CardDef :=
  fromOracle [
    "Case of the Sunlit Hall", "{2}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — During your turn, creatures you control get +1/+1."
  ]

private def caseDirectManaLine? : Option ActivatedAbility :=
  Parser.parseManaAbilityLine "Solved — {T}: Add {G}." "Case of the Hidden Grove"

private def caseDirectManaExtraLine? : Option ActivatedAbility :=
  Parser.parseManaAbilityLine "Solved — {T}: Add {G}. Activate only during your turn." "Case of the Hidden Grove"

#guard
  let solvedCond := Condition.thisMatches (.hasDesignation .solved)
  caseRoundtripOk caseActivatedSacCard &&
  caseRoundtripOk caseActivatedExtraCondCard &&
  caseRoundtripOk caseActivatedManaCard &&
  caseActivatedManaCard == caseActivatedManaExplicitCard &&
  caseRoundtripOk caseTriggeredCastCard &&
  caseTriggeredCastCard == caseTriggeredCastExplicitCard &&
  caseRoundtripOk caseTriggeredIntervCard &&
  caseRoundtripOk caseTriggeredModalCard &&
  caseRoundtripOk caseTriggeredDiesCard &&
  caseRoundtripOk caseTriggeredManaCard &&
  caseRoundtripOk caseStateCounterCard &&
  caseRoundtripOk caseStaticCostCard &&
  caseRoundtripOk caseStaticReplCard &&
  caseRoundtripOk caseStaticKeywordCard &&
  caseRoundtripOk caseStaticCondCard &&
  caseStaticKeywordCard.keywords.isEmpty &&
  (caseDirectManaLine?.map (·.condition?) == some (some solvedCond)) &&
  (caseDirectManaExtraLine?.map (·.condition?) == some (some (.all #[.isYourTurn, solvedCond])))

/-! ### 2. CR 702.169d: `Solved — [Activated]` Abilities & Activated Mana Abilities -/

-- Regular sacrifice + sorcery activated ability and extra `"Activate only during your turn."` condition.
#guard
  let g0 := addPermanent (addPermanent caseMain caseActivatedSacCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana g0 ⟨0⟩ 4
  let cid := (namedPermanent g0 "Case of the Stashed Clue").id
  -- Unsolved: cannot activate even at sorcery speed with mana available.
  let blockedUnsolved := !(g0.applyAction ⟨0⟩ (.activate cid 0)).isOk
  -- Solve at end step, then advance to opponent's main phase: sorcery timing still blocks it.
  let gSol := Idle.settle (skipTo g0 .end 40) 20
  let cidSol := (namedPermanent gSol "Case of the Stashed Clue").id
  let isSolved := (gSol.object! cidSol).status.solved
  let gOpp := caseNextMainOf gSol ⟨1⟩
  let gOpp := withBlackMana gOpp ⟨0⟩ 4
  let gOppPass := mustApply gOpp ⟨1⟩ .pass
  let blockedOppTurn := !(gOppPass.applyAction ⟨0⟩ (.activate cidSol 0)).isOk
  -- Back on player 0's main phase: activation succeeds, sacrifices the Case, and draws 2 cards.
  let gMine := withBlackMana (caseNextMainOf gSol ⟨0⟩) ⟨0⟩ 4
  let handBefore := (gMine.player ⟨0⟩).hand.size
  let gAct := Idle.settle (mustApply (mustApply gMine ⟨0⟩ (.activate cidSol 0)) ⟨0⟩ .pay) 20
  let activatedOk := !onBattlefield gAct "Case of the Stashed Clue" &&
    (gAct.player ⟨0⟩).hand.size == handBefore + 2
  -- Extra condition `"Activate only during your turn."` conjoined with Solved.
  let gE0 := withBlueMana (addPermanent (addPermanent caseMain caseActivatedExtraCondCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let eid := (namedPermanent gE0 "Case of the Timed Key").id
  let extraBlockedUnsolved := !(gE0.applyAction ⟨0⟩ (.activate eid 0)).isOk
  let gESol := Idle.settle (skipTo gE0 .end 40) 20
  let gEOpp := mustApply (withBlueMana (caseNextMainOf gESol ⟨1⟩) ⟨0⟩ 2) ⟨1⟩ .pass
  let extraBlockedOppTurn := !(gEOpp.applyAction ⟨0⟩ (.activate eid 0)).isOk
  let gEMine := withBlueMana (caseNextMainOf gESol ⟨0⟩) ⟨0⟩ 2
  let eHandBefore := (gEMine.player ⟨0⟩).hand.size
  let gEAct := Idle.settle (mustApply (mustApply gEMine ⟨0⟩ (.activate eid 0)) ⟨0⟩ .pay) 20
  let extraOk := (gEAct.player ⟨0⟩).hand.size == eHandBefore + 1
  blockedUnsolved && isSolved && blockedOppTurn && activatedOk &&
    extraBlockedUnsolved && extraBlockedOppTurn && extraOk

-- CR 702.169d + CR 605.1a: `Solved —` activated mana ability & `ManaSolver` reachability.
#guard
  let greenSpell := fromOracle ["Tiny Growth", "{G}", "Instant", "You gain 1 life."]
  let g0 := addToHand (addPermanent (addPermanent caseMain caseActivatedManaCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) greenSpell ⟨0⟩
  let mid := (namedPermanent g0 "Case of the Hidden Grove").id
  let spId := (handCardNamed g0 ⟨0⟩ "Tiny Growth").id
  -- Unsolved: cannot activate mana ability and ManaSolver cannot afford {G} using it.
  let manaBlockedUnsolved := !(g0.applyAction ⟨0⟩ (.activateManaAbility mid 0 #[.colored .green])).isOk
  let sp0 := g0.object! spId
  let solverBlockedUnsolved := !g0.canPaySpellCostFromSources ⟨0⟩ sp0 (g0.playManaCost sp0 sp0.printed)
  -- Solve at end step, advance to next main: mana ability works stacklessly and ManaSolver sees {G}!
  let gSol := caseNextMainOf (Idle.settle (skipTo g0 .end 40) 20) ⟨0⟩
  let spSol := gSol.object! spId
  let solverReadySolved := gSol.canPaySpellCostFromSources ⟨0⟩ spSol (gSol.playManaCost spSol spSol.printed)
  let gTap := mustApply gSol ⟨0⟩ (.activateManaAbility mid 0 #[.colored .green])
  let stacklessManaOk := gTap.stack.isEmpty && (gTap.player ⟨0⟩).manaPool.green == 1
  let lifeBefore := (gTap.player ⟨0⟩).life
  let gCast := Idle.settle (mustApply (mustApply gTap ⟨0⟩ (.cast spId)) ⟨0⟩ .pay) 20
  let castWithCaseManaOk := (gCast.player ⟨0⟩).life == lifeBefore + 1 &&
    (gCast.object! mid).status.tapped
  manaBlockedUnsolved && solverBlockedUnsolved && solverReadySolved && stacklessManaOk && castWithCaseManaOk

/-! ### 3. CR 702.169c: `Solved — [Triggered]` Abilities (Regular, Destroy-in-Response, LKI Dies, Intervening-If, State, Mana) -/

-- Spell-cast trigger: does not fire while unsolved; fires when solved; STILL resolves if Case is destroyed in response (CR 702.169c / 113.7a).
#guard
  let pingInstant := fromOracle ["Quick Note", "{U}", "Instant", "You gain 1 life."]
  let destroyEnch := fromOracle ["Disenchant Test", "{W}", "Instant", "Destroy target enchantment."]
  let g0 := addToHand (addPermanent (addPermanent caseMain caseTriggeredCastCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) pingInstant ⟨0⟩
  let g0 := withBlueMana g0 ⟨0⟩ 2
  -- Unsolved: casting an instant does not trigger the Case.
  let gCastUnsol := mustApply (mustApply g0 ⟨0⟩ (.cast (handCardNamed g0 ⟨0⟩ "Quick Note").id)) ⟨0⟩ .pay
  let noTrigUnsolved := gCastUnsol.stack.size == 1
  -- Solve at end step, then cast Quick Note on next main -> trigger goes on stack!
  let gSol := caseNextMainOf (Idle.settle (skipTo g0 .end 40) 20) ⟨0⟩
  let gSol := addToHand (withWhiteMana (withBlueMana gSol ⟨0⟩ 2) ⟨1⟩ 2) destroyEnch ⟨1⟩
  let cid := (namedPermanent gSol "Case of the Ransacked Scroll").id
  let handBefore := (gSol.player ⟨0⟩).hand.size
  let gCastSol := mustApply (mustApply gSol ⟨0⟩ (.cast (handCardNamed gSol ⟨0⟩ "Quick Note").id)) ⟨0⟩ .pay
  let trigOnStack := gCastSol.stack.size == 2
  -- Opponent destroys the Case in response to its Solved trigger -> trigger STILL resolves and draws a card!
  let gPass := mustApply gCastSol ⟨0⟩ .pass
  let gResp := proposeTargeted gPass ⟨1⟩ (handCardNamed gPass ⟨1⟩ "Disenchant Test").id (.permanent cid)
  let gResp := Idle.settle (mustApply gResp ⟨1⟩ .pay) 20
  let resolvedAfterDestroy := !onBattlefield gResp "Case of the Ransacked Scroll" &&
    (gResp.player ⟨0⟩).hand.size == handBefore - 1 + 1
  noTrigUnsolved && trigOnStack && resolvedAfterDestroy

-- CR 702.169c + CR 603.10a: `Solved —` look-back dies trigger (`EventObject.solved` LKI).
#guard
  let destroyEnch := fromOracle ["Break Case", "{W}", "Instant", "Destroy target enchantment."]
  -- Unsolved Case destroyed -> dies trigger does NOT fire.
  let gU := addToHand (withWhiteMana (addPermanent (addPermanent caseMain caseTriggeredDiesCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) destroyEnch ⟨0⟩
  let uId := (namedPermanent gU "Case of the Final Testament").id
  let uHand := (gU.player ⟨0⟩).hand.size
  let gU := proposeTargeted gU ⟨0⟩ (handCardNamed gU ⟨0⟩ "Break Case").id (.permanent uId)
  let gU := Idle.settle (mustApply gU ⟨0⟩ .pay) 20
  let noDiesUnsolved := !onBattlefield gU "Case of the Final Testament" &&
    (gU.player ⟨0⟩).hand.size == uHand - 1
  -- Solved Case destroyed -> dies trigger DOES fire via LKI and draws 2 cards.
  let gS := addPermanent (addPermanent caseMain caseTriggeredDiesCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gS := caseNextMainOf (Idle.settle (skipTo gS .end 40) 20) ⟨0⟩
  let gS := addToHand (withWhiteMana gS ⟨0⟩ 2) destroyEnch ⟨0⟩
  let sId := (namedPermanent gS "Case of the Final Testament").id
  let sHand := (gS.player ⟨0⟩).hand.size
  let gS := proposeTargeted gS ⟨0⟩ (handCardNamed gS ⟨0⟩ "Break Case").id (.permanent sId)
  let gS := Idle.settle (mustApply gS ⟨0⟩ .pay) 20
  let diesSolvedDrewTwo := !onBattlefield gS "Case of the Final Testament" &&
    (gS.player ⟨0⟩).hand.size == sHand - 1 + 2
  noDiesUnsolved && diesSolvedDrewTwo

-- CR 702.169c + CR 605.1b: `Solved —` triggered mana ability & `ManaSolver` integration.
#guard
  let twoGreenSpell := fromOracle ["Double Leaf", "{G}{G}", "Instant", "You gain 2 life."]
  let g0 := addToHand (addForests (addPermanent (addPermanent caseMain caseTriggeredManaCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) twoGreenSpell ⟨0⟩
  let fid := (namedPermanent g0 "Forest").id
  let spId := (handCardNamed g0 ⟨0⟩ "Double Leaf").id
  -- Unsolved: tapping the Forest yields only 1 {G} and ManaSolver cannot afford {G}{G}.
  let gTapU := mustApply g0 ⟨0⟩ (.tapForMana fid (.colored .green))
  let unsolOneGreen := gTapU.stack.isEmpty && (gTapU.player ⟨0⟩).manaPool.green == 1
  let sp0 := g0.object! spId
  let unsolCantAfford := !g0.canPaySpellCostFromSources ⟨0⟩ sp0 (g0.playManaCost sp0 sp0.printed)
  -- Solved: tapping the Forest yields 2 {G} without using the stack, and ManaSolver affords {G}{G}!
  let gSol := caseNextMainOf (Idle.settle (skipTo g0 .end 40) 20) ⟨0⟩
  let spSol := gSol.object! spId
  let solCanAfford := gSol.canPaySpellCostFromSources ⟨0⟩ spSol (gSol.playManaCost spSol spSol.printed)
  let gTapS := mustApply gSol ⟨0⟩ (.tapForMana fid (.colored .green))
  let solTwoGreen := gTapS.stack.isEmpty && (gTapS.player ⟨0⟩).manaPool.green == 2
  let lifeBefore := (gTapS.player ⟨0⟩).life
  let gCastS := Idle.settle (mustApply (mustApply gTapS ⟨0⟩ (.cast spId)) ⟨0⟩ .pay) 20
  let castWithBonusMana := (gCastS.player ⟨0⟩).life == lifeBefore + 2
  unsolOneGreen && unsolCantAfford && solCanAfford && solTwoGreen && castWithBonusMana

-- CR 702.169c + CR 603.8 & CR 603.4: `Solved —` state-triggered ability and intervening-if upkeep trigger.
#guard
  let killCreat := fromOracle ["Doom Test", "{B}", "Instant", "Destroy target creature."]
  -- State trigger: unsolved with no creatures does NOT trigger.
  let gStU := Idle.settle (addPermanent caseMain caseStateTriggerCard ⟨0⟩ ⟨0⟩) 10
  let stateNoFireUnsolved := onBattlefield gStU "Case of the Empty Room"
  -- Solve with a creature, then destroy the creature -> state trigger fires and sacrifices the Case!
  let gStS := addPermanent (addPermanent caseMain caseStateTriggerCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gStS := caseNextMainOf (Idle.settle (skipTo gStS .end 40) 20) ⟨0⟩
  let gStS := addToHand (withBlackMana gStS ⟨0⟩ 2) killCreat ⟨0⟩
  let stayedWithBear := onBattlefield gStS "Case of the Empty Room"
  let gStS := proposeTargeted gStS ⟨0⟩ (handCardNamed gStS ⟨0⟩ "Doom Test").id
    (.permanent (namedPermanent gStS "Grizzly Bears").id)
  let gStS := Idle.settle (mustApply gStS ⟨0⟩ .pay) 20
  let stateFiredWhenEmpty := !onBattlefield gStS "Case of the Empty Room"
  -- Intervening-if upkeep trigger: unsolved w/ creature -> no trigger; solved w/o creature -> no trigger; solved w/ creature -> triggers!
  let gI0 := addPermanent (addPermanent caseMain caseTriggeredIntervCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gIUnsolUpk := caseNextUpkeepOf (addPermanent caseMain caseTriggeredIntervCard ⟨0⟩ ⟨0⟩) ⟨0⟩
  let intervNoFireUnsol := gIUnsolUpk.stack.isEmpty
  let gISol := Idle.settle (skipTo gI0 .end 40) 20
  let gISolUpk := caseNextUpkeepOf gISol ⟨0⟩
  let intervFiredWithBear := gISolUpk.stack.size == 1
  let gIKill := addToHand (withBlackMana (caseNextMainOf gISol ⟨0⟩) ⟨0⟩ 2) killCreat ⟨0⟩
  let gIKill := proposeTargeted gIKill ⟨0⟩ (handCardNamed gIKill ⟨0⟩ "Doom Test").id
    (.permanent (namedPermanent gIKill "Grizzly Bears").id)
  let gIKill := Idle.settle (mustApply gIKill ⟨0⟩ .pay) 20
  let gINoBearUpk := caseNextUpkeepOf gIKill ⟨0⟩
  let intervNoFireNoBear := gINoBearUpk.stack.isEmpty
  stateNoFireUnsolved && stayedWithBear && stateFiredWhenEmpty &&
    intervNoFireUnsol && intervFiredWithBear && intervNoFireNoBear

/-! ### 4. CR 702.169b: `Solved — [Static]` Cost Reduction, Bare Keyword & Conditional Static -/

#guard
  let redSpell := fromOracle ["Arcane Spark", "{1}{R}", "Instant", "You gain 1 life."]
  let destroyEnch := fromOracle ["Naturalize Test", "{G}", "Instant", "Destroy target enchantment."]
  -- Cost reduction (`Solved — Instant and sorcery spells you cast cost {1} less to cast.`)
  let gC0 := addToHand (withRedMana (addPermanent (addPermanent caseMain caseStaticCostCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) redSpell ⟨0⟩
  let spId := (handCardNamed gC0 ⟨0⟩ "Arcane Spark").id
  let sp0 := gC0.object! spId
  let unsolNeedsTwo := !gC0.canPaySpellCostFromSources ⟨0⟩ sp0 (gC0.playManaCost sp0 sp0.printed)
  let gCSol := withRedMana (caseNextMainOf (Idle.settle (skipTo gC0 .end 40) 20) ⟨0⟩) ⟨0⟩ 1
  let spSol := gCSol.object! spId
  let solCanAffordOne := gCSol.canPaySpellCostFromSources ⟨0⟩ spSol (gCSol.playManaCost spSol spSol.printed)
  let lifeBefore := (gCSol.player ⟨0⟩).life
  let gCCast := Idle.settle (mustApply (mustApply gCSol ⟨0⟩ (.cast spId)) ⟨0⟩ .pay) 20
  let solCostsOne := solCanAffordOne && (gCCast.player ⟨0⟩).life == lifeBefore + 1
  -- Replacement (`Solved — If one or more +1/+1 counters would be put on a creature you control, twice that many ...`)
  let putCounterSpell := fromOracle ["Grow Bear", "{G}", "Instant", "Put a +1/+1 counter on target creature."]
  let gR0 := addToHand (withGreenMana (addPermanent (addPermanent caseMain caseStaticReplCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) putCounterSpell ⟨0⟩
  let rBearU := (namedPermanent gR0 "Grizzly Bears").id
  let gRUnsol := Idle.settle (mustApply (proposeTargeted gR0 ⟨0⟩ (handCardNamed gR0 ⟨0⟩ "Grow Bear").id (.permanent rBearU)) ⟨0⟩ .pay) 20
  let unsolOneCounter := (gRUnsol.object! rBearU).status.plusOnePlusOne == 1
  let gRSol := withGreenMana (caseNextMainOf (Idle.settle (skipTo gR0 .end 40) 20) ⟨0⟩) ⟨0⟩ 2
  let gRSol := Idle.settle (mustApply (proposeTargeted gRSol ⟨0⟩ (handCardNamed gRSol ⟨0⟩ "Grow Bear").id (.permanent rBearU)) ⟨0⟩ .pay) 20
  let solTwoCounters := (gRSol.object! rBearU).status.plusOnePlusOne == 2
  -- Bare keyword (`Solved — Indestructible`)
  let gK0 := addToHand (withGreenMana (addPermanent (addPermanent caseMain caseStaticKeywordCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) destroyEnch ⟨0⟩
  let kid := (namedPermanent gK0 "Case of the Iron Vault").id
  let unsolNotIndestr := !gK0.hasIndestructible (gK0.object! kid)
  let gKSol := caseNextMainOf (Idle.settle (skipTo gK0 .end 40) 20) ⟨0⟩
  let solHasIndestr := gKSol.hasIndestructible (gKSol.object! kid)
  let gKTryKill := proposeTargeted (withGreenMana gKSol ⟨0⟩ 2) ⟨0⟩ (handCardNamed gKSol ⟨0⟩ "Naturalize Test").id (.permanent kid)
  let gKTryKill := Idle.settle (mustApply gKTryKill ⟨0⟩ .pay) 20
  let solSurvivesDestroy := onBattlefield gKTryKill "Case of the Iron Vault"
  -- Conditional static (`Solved — During your turn, creatures you control get +1/+1.`)
  let gD0 := addPermanent (addPermanent caseMain caseStaticCondCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let unsolNoBuff := gD0.power (namedPermanent gD0 "Grizzly Bears") == 2
  let gDSol := caseNextMainOf (Idle.settle (skipTo gD0 .end 40) 20) ⟨0⟩
  let solBuffOnMyTurn := gDSol.power (namedPermanent gDSol "Grizzly Bears") == 3
  let gDOpp := caseNextMainOf gDSol ⟨1⟩
  let solNoBuffOnOppTurn := gDOpp.power (namedPermanent gDOpp "Grizzly Bears") == 2
  unsolNeedsTwo && solCostsOne && unsolOneCounter && solTwoCounters && unsolNotIndestr && solHasIndestr &&
    solSurvivesDestroy && unsolNoBuff && solBuffOnMyTurn && solNoBuffOnOppTurn

/-! ### 5. CR 720.3a–b: Control Change, Phasing, Layer 6 Ability Loss & Copyability -/

#guard
  let pingInstant := fromOracle ["Quick Ping", "{U}", "Instant", "You gain 1 life."]
  -- Start with a solved Case having an activated ability (`Solved — {T}: Add {G}.`)
  let g0 := addPermanent (addPermanent caseMain caseActivatedManaCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gSol := caseNextMainOf (Idle.settle (skipTo g0 .end 40) 20) ⟨0⟩
  let cid := (namedPermanent gSol "Case of the Hidden Grove").id
  -- (a) Control change: Player 1 gains control -> stays solved, Player 1 can activate it!
  let gStolen := gSol.createEffect (.layered (.objects #[cid]) (.control ⟨1⟩) .indefinite)
  let staysSolvedOnSteal := (gStolen.object! cid).status.solved && gStolen.controllerOf (gStolen.object! cid) == some ⟨1⟩
  let gP1Turn := caseNextMainOf gStolen ⟨1⟩
  let gP1Tap := mustApply gP1Turn ⟨1⟩ (.activateManaAbility cid 0 #[.colored .green])
  let newCtrlCanActivate := (gP1Tap.player ⟨1⟩).manaPool.green == 1
  -- (b) Phasing (CR 720.3b / 702.26d): phases out and back in -> stays solved!
  let gPhased := gSol.phaseOut (gSol.object! cid)
  let phasedOutStillSolved := (gPhased.object! cid).status.phasedOut && (gPhased.object! cid).status.solved
  let gPhasedIn := caseNextMainOf gPhased ⟨0⟩
  let phasedInStillSolved := !(gPhasedIn.object! cid).status.phasedOut &&
    (gPhasedIn.object! cid).status.solved &&
    ((gPhasedIn.applyAction ⟨0⟩ (.activateManaAbility cid 0 #[.colored .green])).isOk)
  -- (c) Layer 6 `loseAllAbilities` until end of turn: solved designation is NOT an ability!
  let gLost := gSol.createEffect (.layered (.objects #[cid]) (.abilities {} .all) .untilEndOfTurn)
  let solvedSurvivesLoseAll := (gLost.object! cid).status.solved &&
    !(gLost.applyAction ⟨0⟩ (.activateManaAbility cid 0 #[.colored .green])).isOk
  let gRecovered := caseNextMainOf gLost ⟨0⟩
  let abilitiesResumeAfterLoseAll := (gRecovered.object! cid).status.solved &&
    ((gRecovered.applyAction ⟨0⟩ (.activateManaAbility cid 0 #[.colored .green])).isOk)
  -- (d) `To solve —` trigger on the stack while Case loses all abilities (CR 113.7a / 720.3a): still solves!
  let gEnd := skipTo g0 .end 40
  let endTriggered := gEnd.stack.size == 1
  let gEndLost := gEnd.createEffect (.layered (.objects #[cid]) (.abilities {} .all) .untilEndOfTurn)
  let gEndSolved := Idle.settle gEndLost 20
  let solvedDespiteLoseAllOnStack := endTriggered && (gEndSolved.object! cid).status.solved
  -- (e) Copyability (CR 720.3b): copying a solved Case is unsolved; solved Case copying a triggered Case stays solved and triggers!
  let bearId := (namedPermanent gSol "Grizzly Bears").id
  let gCopy1 := gSol.createEffect (.copy bearId caseActivatedManaCard)
  let copyUnsolvedBlocked := !(gCopy1.object! bearId).status.solved &&
    !(gCopy1.applyAction ⟨0⟩ (.activateManaAbility bearId 0 #[.colored .green])).isOk
  let gCopy2 := addToHand (withBlueMana (gSol.createEffect (.copy cid caseTriggeredCastCard)) ⟨0⟩ 2) pingInstant ⟨0⟩
  let gCopy2Cast := mustApply (mustApply gCopy2 ⟨0⟩ (.cast (handCardNamed gCopy2 ⟨0⟩ "Quick Ping").id)) ⟨0⟩ .pay
  let solvedCopyTriggers := (gCopy2Cast.object! cid).status.solved && gCopy2Cast.stack.size == 2
  staysSolvedOnSteal && newCtrlCanActivate &&
    phasedOutStillSolved && phasedInStillSolved &&
    solvedSurvivesLoseAll && abilitiesResumeAfterLoseAll &&
    solvedDespiteLoseAllOnStack && copyUnsolvedBlocked && solvedCopyTriggers

end Mtg.Engine.Tests
