import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Catalog.TarkirDragonstorm

/-! ## Consolidated from `TdcOracleTests.lean` -/

/-!
# Tarkir: Dragonstorm Commander (TDC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Tarkir: Dragonstorm Commander* (TDC)
is recorded in `uniqueOracleRulings`. Full TDC catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TDC rulings and mechanics live in
`Mtg.Engine.TdcOracleTests2`, `Mtg.Engine.TdcOracleTests3`,
`Mtg.Engine.TdcOracleTests4`, and `Mtg.Engine.Tests.TarkirDragonstormCommander`.
-/

namespace Mtg.Engine.TdcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6654
#guard uniqueTdcOracleRulingCount == 675
#guard uniqueTdcOracleRulings.all (fun r => (tdcRuling r.id).id == r.id)
#guard uniqueTdcOracleRulings.all (fun r => r.sets.any (· == "tdc"))
#guard (uniqueTdcOracleRulings.filter (fun r => r.id ≥ 6358)).size == 297

end Mtg.Engine.TdcRulingTests.Part1

/-! ## Consolidated from `TdcOracleTests2.lean` -/

/-!
# Engine behavior for Tarkir: Dragonstorm Commander (TDC) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for TDC's face/backup commanders
and signature cycles:
- `Felothar the Steadfast` (`6440`): toughness-based combat damage without
  changing power, attacking despite defender, and toughness-draw / power-discard
  sacrifice activation.
- `Betor, Ancestor's Voice` (`145`): end-step life-gained `+1/+1` counters and
  life-lost graveyard reanimation (with `{X}` = 0 in graveyard).
- `Shiko and Narset, Unified` (`413`, `646`, `1402`, `6216`, `6557–6559`):
  Flurry mandatory spell copy on targeting second spells (including Auras),
  resolving before the original without being cast, and draw fallback on
  non-targeting second spells.
- `Elsha, Threefold Master`: prowess pump into Monk token creation on combat
  damage.
- `Teval, the Balanced Scale` (`6600`): attack mill + tapped land return, and
  once-per-batch graveyard-leave Zombie Druid creation.
- `Kotis, Sibsig Champion`: once-per-turn graveyard creature casting with
  exile-3 additional cost and graveyard-entry `+1/+1` counters.
- `Zurgo Stormrender` (`6203`, `6205`, `6654`): Mobilize 1 attacking token
  draw vs. non-attacking life loss, plus simultaneous LTB look-back trigger.
- `Neriv, Crackling Vanguard` (`6516`, `6517`): differently named token count
  on attack exile.
- `Will of the Jeskai` (`1404`, `1406`, `6643`, `6644`): commander-gated dual
  mode choice (including stolen commander) and empty-hand wheel legality.
- `Frontier Siege` (`6442–6446`): `Khans` main-phase mana vs. `Dragons`
  flying-ETB optional fight anchor gating.
-/

namespace Mtg.Engine.TdcRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def tdcMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTdc2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyBfTdc2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def everyColorTdc2 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPendingTdc2 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingTdc2 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingTdc2 (applyIdle g) pred n

private def resolveUntilTdc2 (g : Game) (pred : Game → Bool) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || pred g then g
    else resolveUntilTdc2 (applyIdle g) pred n

/-! ## `Felothar the Steadfast` (`6440`) -/

#guard
  -- 6440: Felothar (0/5) + Wall of Roots (0/5 Defender) keep power 0, can both attack
  -- despite defender, and assign combat damage equal to toughness (5 + 5 = 10)!
  -- Also sacrificing Wall of Roots to Felothar draws 5 (toughness) and discards 0 (power).
  let g0 := readyBfTdc2 (addPermanent (addPermanent tdcMain2 felotharTheSteadfast ⟨0⟩ ⟨0⟩) wallOfRoots ⟨0⟩ ⟨0⟩)
  let fel0 := namedPermanent g0 "Felothar the Steadfast"
  let wall0 := namedPermanent g0 "Wall of Roots"
  let powerUnchanged := g0.power fel0 == 0 && g0.toughness fel0 == 5 && g0.power wall0 == 0 && g0.toughness wall0 == 5
  let gAtk := skipToPending g0 .declareAttackers 40
  let fel := namedPermanent gAtk "Felothar the Steadfast"
  let wall := namedPermanent gAtk "Wall of Roots"
  let gAfterAtk := mustApply gAtk ⟨0⟩ (.declareAttackers #[fel.id, wall.id])
  let gPost := skipTo gAfterAtk .postcombatMain 60
  let dealtTen := (gPost.player ⟨1⟩).life == 10
  -- Untap Felothar and activate {3}, {T}, Sacrifice Wall of Roots -> draw 5, discard 0
  let gUntap := everyColorTdc2 ({ gPost with objects := gPost.objects.map fun o =>
    if o.printed.name == "Felothar the Steadfast" then { o with status := { o.status with tapped := false } } else o }) ⟨0⟩ 4
  let gUntap := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gUntap plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let felPost := namedPermanent gUntap "Felothar the Steadfast"
  let wallPost := namedPermanent gUntap "Wall of Roots"
  let gAct0 := mustApply gUntap ⟨0⟩ (.activate felPost.id 0)
  let gAct1 := if gAct0.pending == .activateManaAbilities ⟨0⟩ then mustApply gAct0 ⟨0⟩ .pay else gAct0
  let gAct2 :=
    match gAct1.pending with
    | .resolutionChoice _ _ => mustApply gAct1 ⟨0⟩ (.choosePermanents #[wallPost.id])
    | _ => gAct1
  let gActDone := Idle.settle gAct2 60
  powerUnchanged && dealtTen && !onBattlefield gActDone "Wall of Roots" &&
    (gActDone.player ⟨0⟩).hand.size == 5

/-! ## `Betor, Ancestor's Voice` (`145`) -/

#guard
  -- 145: Betor end-step trigger puts +1/+1 counters equal to life gained (3) on Grizzly Bears
  -- and returns a graveyard {X}{G} creature card (MV = 1 <= 1 life lost) to the battlefield,
  -- while rejecting a 4-MV creature card (Hill Giant).
  let hydraCard := fromOracle [
    "Test X Creature",
    "{X}{G}",
    "Creature — Hydra",
    "1/1"
  ]
  let g0 := readyBfTdc2 (addPermanent (addPermanent tdcMain2 betorAncestorsVoice ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard (addToGraveyard g0 hydraCard ⟨0⟩) hillGiant ⟨0⟩
  -- Gain 3 life via Betor's lifelink in combat, and lose 2 life via Shock targeting self!
  let g0 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g0 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 40
  let gAtk := skipToPending g0 .declareAttackers 40
  let betor := namedPermanent gAtk "Betor, Ancestor's Voice"
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[betor.id])) .postcombatMain 60
  let gEnd := skipUntilPendingTdc2 gPost (fun | .chooseTargets .. => true | _ => false) 60
  let bears := namedPermanent gEnd "Grizzly Bears"
  let hydraGy := graveyardCard gEnd ⟨0⟩ "Test X Creature"
  let giantGy := graveyardCard gEnd ⟨0⟩ "Hill Giant"
  -- Slot 0: Grizzly Bears; Slot 1: Hill Giant (MV 4 > 2) rejected, Test X Creature (MV 1 <= 2) accepted!
  let gSlot1 := mustApply gEnd ⟨0⟩ (.target (.permanent bears.id))
  let giantRejected := isErrTdc2 (gSlot1.apply ⟨0⟩ (.target (.card giantGy.id)))
  let gDone := Idle.settle (mustApply gSlot1 ⟨0⟩ (.target (.card hydraGy.id))) 60
  giantRejected &&
    (namedPermanent gDone "Grizzly Bears").status.counters.count .plusOnePlusOne == 3 &&
    onBattlefield gDone "Test X Creature"

/-! ## `Shiko and Narset, Unified` (`413`, `646`, `1402`, `6216`, `6557–6559`) -/

#guard
  -- 6557, 6558, 413: Shiko and Narset, Unified:
  -- 1st spell: Grizzly Bears; 2nd spell: Lightning Bolt targeting P1.
  -- Flurry triggers, copies Lightning Bolt (mandatory, no draw), copy resolves before original
  -- -> P1 takes 3 + 3 = 6 damage (20 -> 14) and P0 draws 0 cards!
  let g0 := everyColorTdc2 (addPermanent tdcMain2 shikoAndNarsetUnified ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop (addToHand (addToHand g0 grizzlyBears ⟨0⟩) lightningBolt ⟨0⟩) plains ⟨0⟩
  let gb := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gb.id)) ⟨0⟩ .pay) 40
  let bolt := handCardNamed g1 ⟨0⟩ "Lightning Bolt"
  let gCast2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  -- Flurry trigger is on stack above Lightning Bolt!
  let gRet := skipUntilPendingTdc2 gCast2 (fun | .resolutionChoice _ (.retargetStackObjects ..) => true | _ => false) 30
  let gKept := mustApply gRet ⟨0⟩ .decline
  let gAfterCopy := passBoth gKept
  let copyResolvedFirst := (gAfterCopy.player ⟨1⟩).life == 17 && !gAfterCopy.stack.isEmpty
  let gDone := Idle.settle gAfterCopy 40
  let bothResolved := (gDone.player ⟨1⟩).life == 14 && (gDone.player ⟨0⟩).hand.isEmpty
  -- Non-targeting 2nd spell (two Grizzly Bears): draws a card instead!
  let gB0 := everyColorTdc2 (addPermanent tdcMain2 shikoAndNarsetUnified ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let gB0 := addToLibraryTop (addToHand (addToHand gB0 grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) plains ⟨0⟩
  let b1 := handCardNamed gB0 ⟨0⟩ "Grizzly Bears"
  let gB1 := Idle.settle (mustApply (mustApply gB0 ⟨0⟩ (.cast b1.id)) ⟨0⟩ .pay) 40
  let b2 := handCardNamed gB1 ⟨0⟩ "Hill Giant"
  let gB2 := Idle.settle (mustApply (mustApply gB1 ⟨0⟩ (.cast b2.id)) ⟨0⟩ .pay) 40
  copyResolvedFirst && bothResolved && (gB2.player ⟨0⟩).hand.size == 1

/-! ## `Elsha, Threefold Master` -/

#guard
  -- Elsha (1/1 Trample Prowess): cast Shock (noncreature -> Prowess makes Elsha 2/2),
  -- deal 2 combat damage to P1 -> creates two 1/1 white Monk tokens with prowess!
  let g0 := withRedMana (addToHand (readyBfTdc2 (addPermanent tdcMain2 elshaThreefoldMaster ⟨0⟩ ⟨0⟩)) shock ⟨0⟩) ⟨0⟩ 2
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let elshaPumped := g1.power (namedPermanent g1 "Elsha, Threefold Master") == 2
  let gAtk := skipToPending g1 .declareAttackers 40
  let elsha := namedPermanent gAtk "Elsha, Threefold Master"
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[elsha.id])) .postcombatMain 60
  let monks := (gPost.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .monk
  elshaPumped && monks.size == 2 && monks.all (fun m => gPost.hasSimpleKeyword m .prowess)

/-! ## `Teval, the Balanced Scale` (`6600`) -/

#guard
  -- 6600: Exiling TWO land cards from graveyard simultaneously (via Steward of the Harvest)
  -- triggers Teval's last ability ONLY ONCE -> creates exactly 1 Zombie Druid token!
  let g0 := everyColorTdc2 (addPermanent (addToHand tdcMain2 stewardOfTheHarvest ⟨0⟩) tevalTheBalancedScale ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let g0 := addToGraveyard (addToGraveyard g0 mountain ⟨0⟩) forest ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Steward of the Harvest"
  let gCast0 := mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPendingTdc2 gCast0 (fun | .chooseTargets .. => true | _ => false) 40
  let mtn := graveyardCard gTgt ⟨0⟩ "Mountain"
  let fst := graveyardCard gTgt ⟨0⟩ "Forest"
  let gDone := Idle.settle (mustApply gTgt ⟨0⟩ (.targets #[.card mtn.id, .card fst.id])) 60
  let zombies := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .zombie
  zombies.size == 1 && zombies.all (fun z => gDone.power z == 2 && gDone.toughness z == 2)

/-! ## `Kotis, Sibsig Champion` -/

#guard
  -- Kotis, Sibsig Champion: cast Grizzly Bears from graveyard by exiling 3 other graveyard cards
  -- -> Grizzly Bears enters from graveyard -> Kotis gets two +1/+1 counters (becomes 5/5)!
  let g0 := everyColorTdc2 (addPermanent tdcMain2 kotisSibsigChampion ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let gb := graveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let p1 := graveyardCard g0 ⟨0⟩ "Plains"
  let p2 := graveyardCard g0 ⟨0⟩ "Island"
  let p3 := graveyardCard g0 ⟨0⟩ "Swamp"
  let gProp0 := mustApply g0 ⟨0⟩ (.cast gb.id)
  let gProp1 := if gProp0.pending == .activateManaAbilities ⟨0⟩ then mustApply gProp0 ⟨0⟩ .pay else gProp0
  let gProp2 :=
    match gProp1.pending with
    | .resolutionChoice _ _ => mustApply gProp1 ⟨0⟩ (.choosePermanents #[p1.id, p2.id, p3.id])
    | _ => gProp1
  let gDone := Idle.settle gProp2 60
  onBattlefield gDone "Grizzly Bears" &&
    (namedPermanent gDone "Kotis, Sibsig Champion").status.counters.count .plusOnePlusOne == 2 &&
    gDone.power (namedPermanent gDone "Kotis, Sibsig Champion") == 5

/-! ## `Zurgo Stormrender` (`6203`, `6205`, `6654`) -/

#guard
  -- 6203, 6654: Zurgo Stormrender:
  -- 1) Attacking Mobilize 1 Warrior token killed in combat -> P0 draws a card!
  -- 2) Simultaneous destruction of Zurgo + a non-attacking creature token -> P1 loses 1 life!
  let g0 := withRedMana (addToHand (readyBfTdc2 (addPermanent tdcMain2 zurgoStormrender ⟨0⟩ ⟨0⟩)) lightningBolt ⟨0⟩) ⟨0⟩ 2
  let g0 := addToLibraryTop g0 plains ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let zurgo := namedPermanent gAtk "Zurgo Stormrender"
  let gAfterMob := resolveUntilTdc2 (mustApply gAtk ⟨0⟩ (.declareAttackers #[zurgo.id]))
    (fun g => g.pending == .none && g.priority == ⟨0⟩ && g.stack.isEmpty && (g.permanentsOf ⟨0⟩).any (·.printed.isToken)) 40
  let tok := ((gAfterMob.permanentsOf ⟨0⟩).find? (·.printed.isToken)).getD zurgo
  let bolt := handCardNamed gAfterMob ⟨0⟩ "Lightning Bolt"
  let gKillAtk := Idle.settle (mustApply (mustApply (mustApply gAfterMob ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent tok.id))) ⟨0⟩ .pay) 40
  let drewOnAttackingToken := (gKillAtk.player ⟨0⟩).hand.size == 1
  -- Simultaneous destruction (6654): Zurgo + non-attacking creature token destroyed by Necromantic Selection!
  let gS0 := withBlackMana (addToHand (addPermanent tdcMain2 zurgoStormrender ⟨0⟩ ⟨0⟩) necromanticSelection ⟨0⟩) ⟨0⟩ 8
  let tokCard := fromOracle ["Warrior Token", "Creature — Warrior", "1/1", "Token"]
  let (gS1, _) := gS0.createOneToken ⟨0⟩ tokCard
  let ns := handCardNamed gS1 ⟨0⟩ "Necromantic Selection"
  let gS4 := Idle.settle (mustApply (mustApply gS1 ⟨0⟩ (.cast ns.id)) ⟨0⟩ .pay) 60
  drewOnAttackingToken && (gS4.player ⟨1⟩).life == 19

/-! ## `Neriv, Crackling Vanguard` (`6516`, `6517`) -/

#guard
  -- 6516, 6517: Two "Goblin Token"s + one "Elf Token" = 2 differently named tokens -> exiles 2 cards!
  let g0 := readyBfTdc2 (addPermanent tdcMain2 nerivCracklingVanguard ⟨0⟩ ⟨0⟩)
  let gobCard := fromOracle ["Goblin Token", "Creature — Goblin", "1/1", "Token"]
  let elfCard := fromOracle ["Elf Token", "Creature — Elf", "1/1", "Token"]
  let (g0, _) := g0.createOneToken ⟨0⟩ gobCard
  let (g0, _) := g0.createOneToken ⟨0⟩ gobCard
  let (g0, _) := g0.createOneToken ⟨0⟩ elfCard
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let neriv := namedPermanent gAtk "Neriv, Crackling Vanguard"
  let gAfter := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[neriv.id])) .postcombatMain 60
  let exiledCnt := (gAfter.objects.filter fun o => o.zone == .exile).size
  exiledCnt == 2

/-! ## `Will of the Jeskai` (`1404`, `1406`, `6643`, `6644`) -/

#guard
  -- 6644, 1404: Will of the Jeskai:
  -- 1) Without commander: choosing both modes is rejected; mode 0 with an EMPTY hand still
  --    lets P0 discard their 0-card hand and draw 5 cards!
  -- 2) Controlling an opponent's commander (1404): choosing BOTH modes #[0, 1] succeeds,
  --    drawing 5 cards AND giving Shock in graveyard flashback until end of turn!
  let gNoCmd := withRedMana (addToHand tdcMain2 willOfTheJeskai ⟨0⟩) ⟨0⟩ 6
  let gNoCmd := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gNoCmd plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let wj0 := handCardNamed gNoCmd ⟨0⟩ "Will of the Jeskai"
  let gProp0 := mustApply (mustApply gNoCmd ⟨0⟩ (.cast wj0.id)) ⟨0⟩ (.chooseMode 0)
  let singleModeOnly := gProp0.pending != .chooseMode ⟨0⟩
  let gMode0 := mustApply gProp0 ⟨0⟩ .pay
  let gWheelChoice := skipUntilPendingTdc2 gMode0 (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 30
  let gWheel1 := mustApply gWheelChoice ⟨0⟩ .accept
  let gWheel2 :=
    match gWheel1.pending with
    | .resolutionChoice ⟨1⟩ (.chooseBool ..) => mustApply gWheel1 ⟨1⟩ .decline
    | _ => gWheel1
  let gWheelDone := Idle.settle gWheel2 40
  let emptyHandDrew5 := (gWheelDone.player ⟨0⟩).hand.size == 5
  -- With an opponent-owned commander controlled by P0 (1404):
  let (gCmd0, _) := tdcMain2.allocObject shikoAndNarsetUnified ⟨1⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  let gCmd0 := withRedMana (addToGraveyard (addToHand gCmd0 willOfTheJeskai ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 6
  let gCmd0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gCmd0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let wj1 := handCardNamed gCmd0 ⟨0⟩ "Will of the Jeskai"
  let gBoth0 := mustApply (mustApply (mustApply (mustApply gCmd0 ⟨0⟩ (.cast wj1.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay
  let gBothC := skipUntilPendingTdc2 gBoth0 (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 30
  let gBoth1 := mustApply gBothC ⟨0⟩ .accept
  let gBoth2 :=
    match gBoth1.pending with
    | .resolutionChoice ⟨1⟩ (.chooseBool ..) => mustApply gBoth1 ⟨1⟩ .decline
    | _ => gBoth1
  let gBothDone := Idle.settle gBoth2 40
  let shGy := graveyardCard gBothDone ⟨0⟩ "Shock"
  let canFlashbackShock := (gBothDone.apply ⟨0⟩ (.cast shGy.id)).isOk
  singleModeOnly && emptyHandDrew5 && (gBothDone.player ⟨0⟩).hand.size == 5 && canFlashbackShock

/-! ## `Frontier Siege` (`6442–6446`) -/

#guard
  -- 6442–6445: Frontier Siege:
  -- 1) Khans chosen: adds {G}{G} at beginning of postcombat main phase, and flying creature ETB does NOT trigger fight!
  -- 2) Dragons chosen: flying creature ETB triggers optional fight, and postcombat main phase does NOT add {G}{G}!
  let gK0 := everyColorTdc2 (addPermanent (addToHand (addToHand tdcMain2 frontierSiege ⟨0⟩) leylineTyrant ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let fsK := handCardNamed gK0 ⟨0⟩ "Frontier Siege"
  let gK1 := mustApply (mustApply gK0 ⟨0⟩ (.cast fsK.id)) ⟨0⟩ .pay
  let gKChoice := skipUntilPendingTdc2 gK1 (fun | .chooseReplacement .. => true | _ => false) 30
  let gKhans := Idle.settle (mustApply gKChoice ⟨0⟩ (.chooseMode 0)) 30
  -- Cast Leyline Tyrant (4/4 flying) under Khans: should NOT trigger fight!
  let sdK := handCardNamed gKhans ⟨0⟩ "Leyline Tyrant"
  let gKAfterFly := Idle.settle (mustApply (mustApply gKhans ⟨0⟩ (.cast sdK.id)) ⟨0⟩ .pay) 40
  let bearsAliveUnderKhans := onBattlefield gKAfterFly "Grizzly Bears"
  -- Advance to postcombat main phase -> Khans adds {G}{G}!
  let gKPost := skipTo gKAfterFly .postcombatMain 60
  let gKPostSettled := Idle.settle gKPost 30
  let khansAddedGG := (gKPostSettled.player ⟨0⟩).manaPool.green ≥ 2
  -- Now choose Dragons (option 1):
  let gD0 := everyColorTdc2 (addPermanent (addToHand (addToHand tdcMain2 frontierSiege ⟨0⟩) leylineTyrant ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let fsD := handCardNamed gD0 ⟨0⟩ "Frontier Siege"
  let gD1 := mustApply (mustApply gD0 ⟨0⟩ (.cast fsD.id)) ⟨0⟩ .pay
  let gDChoice := skipUntilPendingTdc2 gD1 (fun | .chooseReplacement .. => true | _ => false) 30
  let gDragons := Idle.settle (mustApply gDChoice ⟨0⟩ (.chooseMode 1)) 30
  let sdD := handCardNamed gDragons ⟨0⟩ "Leyline Tyrant"
  let gDCast := mustApply (mustApply gDragons ⟨0⟩ (.cast sdD.id)) ⟨0⟩ .pay
  let gDTgt := skipUntilPendingTdc2 gDCast (fun | .chooseTargets .. => true | _ => false) 40
  let bearsD := namedPermanent gDTgt "Grizzly Bears"
  let gDOpt := skipUntilPendingTdc2 (mustApply gDTgt ⟨0⟩ (.target (.permanent bearsD.id)))
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gDAfterFight := Idle.settle (mustApply gDOpt ⟨0⟩ .accept) 40
  let bearsKilledByDragons := !onBattlefield gDAfterFight "Grizzly Bears"
  -- Advance to postcombat main phase -> Dragons does NOT add {G}{G}!
  let gDPost := Idle.settle (skipTo gDAfterFight .postcombatMain 60) 30
  let dragonsNoGG := (gDPost.player ⟨0⟩).manaPool.green == 0
  bearsAliveUnderKhans && khansAddedGG && bearsKilledByDragons && dragonsNoGG


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (6440, "Felothar's first ability doesn't actually change any creature's power"),
  (145, "If a card in a graveyard has {X} in its mana cost, X is 0 for the purpose of determining its mana value"),
  (413, "The copy is created on the stack, so it's not \"cast.\""),
  (646, "The copy will have the same targets unless you choose new ones"),
  (1402, "A resolving copy of a permanent spell becomes a token. That token isn't \"created\""),
  (6216, "Spells that were cast before a permanent with flurry count"),
  (6557, "you must copy that spell"),
  (6558, "resolve before the spell it's copying"),
  (6559, "An Aura spell requires a target, as defined by its enchant ability"),
  (6600, "If multiple cards leave your graveyard at the same time, Teval's last ability will trigger only once"),
  (6203, "Although the Warrior tokens enter as attacking creatures, they were never declared as attacking creatures"),
  (6205, "You choose the player, planeswalker, or battle each Warrior token is attacking"),
  (6654, "If Zurgo Stormrender leaves the battlefield at the same time as one or more creature tokens you control, its last ability will trigger once for each"),
  (6516, "All other tokens have a name that matches the subtypes of the token that was created plus the word \"Token.\""),
  (6517, "To determine the number of differently named tokens you control, count each token you control once"),
  (1404, "The commander you control doesn't have to be your commander"),
  (1406, "Whether or not you control a commander is determined only once, as you choose the modes for this spell"),
  (6643, "opponents can't try to remove your commander to change how many modes you may choose"),
  (6644, "A player may discard their hand even if their hand contains zero cards"),
  (6442, "triggers at the beginning of both your precombat main phase and your postcombat main phase"),
  (6443, "you decide whether the creature with flying will fight"),
  (6444, "Each Siege will have one of the two listed abilities, depending on your choice"),
  (6445, "The words \"Khans\" and \"Dragons\" are anchor words"),
  (6446, "Each of the last two abilities is linked to the first ability")
] == none

end Mtg.Engine.TdcRulingTests.Part2

/-! ## Consolidated from `TdcOracleTests3.lean` -/

/-!
# Engine behavior for Tarkir: Dragonstorm Commander (TDC) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for new TDC mechanics and rules:
- `Steward of the Harvest` (`6577–6580`): copying intrinsic basic-land mana
  abilities from exiled land cards onto controlled creatures while excluding
  non-activated abilities.
- `Reunion of the House` (`6529–6531`): total-power-10 targeting constraint
  (with unlimited 0-power targets) and resolution-time CDA power growth making
  the entire target selection illegal.
- `Leyline Tyrant` (`6488–6491`): unspent red mana retention across steps and
  phases, emptying after departure, and death-triggered `payAnyMana` CR 603.12
  reflexive damage trigger.
- `Myr Battlesphere` (`6511–6513`): tapping summoning-sick Myr on attack,
  and tapping Myr via LKI even after `Myr Battlesphere` leaves the battlefield.
- `Tempt with Vengeance` (`6588–6589`): 3-player turn-order tempting offer
  with simultaneous accepting-opponent tokens and controller bonus tokens.
- `Timeless Witness` (`6608–6611`): Eternalize (CR 702.129) graveyard sorcery
  activation exiling as cost and creating a `4/4` black Zombie Human Shaman
  token with mana value 0 and its ETB trigger.
- `Transcendent Dragon` (`153`, `6218`, `6617`): Flash counter-exile with
  immediate resolution-time free casting ignoring sorcery timing.
- `Thundermane Dragon` (`386`, `6604`, `6605`): casting power 4+ creature
  spells from the top of the library with until-end-of-turn haste.
-/

namespace Mtg.Engine.TdcRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def tdcMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def tdcThreeMain3 : Game :=
  emptyHand (emptyHand (emptyHand (skipTo threeStarted .precombatMain 40) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def isErrTdc3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyBfTdc3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def everyColorTdc3 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPendingTdc3 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingTdc3 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingTdc3 (applyIdle g) pred n

/-! ## `Steward of the Harvest` (`6577–6580`) -/

#guard
  -- 6580: Exiling a basic Mountain with Steward of the Harvest grants `{T}: Add {R}`
  -- to Grizzly Bears, which can tap to add {R}!
  let g0 := withGreenMana (addToGraveyard (addPermanent (addToHand tdcMain3 stewardOfTheHarvest ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 4
  let g0 := readyBfTdc3 g0
  let stw := handCardNamed g0 ⟨0⟩ "Steward of the Harvest"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast stw.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPendingTdc3 gCast (fun | .chooseTargets .. => true | _ => false) 40
  let mtnGy := graveyardCard gTgt ⟨0⟩ "Mountain"
  let gDone := Idle.settle (mustApply gTgt ⟨0⟩ (.targets #[.card mtnGy.id])) 40
  let bears := namedPermanent gDone "Grizzly Bears"
  let gTapped := mustApply gDone ⟨0⟩ (.activateManaAbility bears.id 0 #[.colored .red] #[])
  inExile gDone "Mountain" && (gTapped.player ⟨0⟩).manaPool.red == 1 &&
    (namedPermanent gTapped "Grizzly Bears").status.tapped

/-! ## `Reunion of the House` (`6529–6531`) -/

#guard
  -- 6529, 6530, 6531:
  -- 1) Total power 8 (Wall of Roots 0 + Hill Giant 3 + Broodcaller Scourge 5) <= 10 succeeds and exiles Reunion!
  -- 2) Total power 12 (Broodcaller Scourge 5 + Broodcaller Scourge 5 + Grizzly Bears 2 = 12 > 10) is rejected!
  -- 3) Resolution-time CDA growth (`Consuming Aberration` grows from 3/3 to 7/7 while on stack,
  --    raising total power from 8 to 12 > 10): entire selection becomes illegal, spell fizzles to graveyard!
  let g0 := withWhiteMana (addToHand tdcMain3 reunionOfTheHouse ⟨0⟩) ⟨0⟩ 8
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 wallOfRoots ⟨0⟩) hillGiant ⟨0⟩) broodcallerScourge ⟨0⟩
  let g0 := addToGraveyard g0 consumingAberration ⟨0⟩
  let rh := handCardNamed g0 ⟨0⟩ "Reunion of the House"
  let wGy := graveyardCard g0 ⟨0⟩ "Wall of Roots"
  let hgGy := graveyardCard g0 ⟨0⟩ "Hill Giant"
  let sdGy := graveyardCard g0 ⟨0⟩ "Broodcaller Scourge"
  let caGy := graveyardCard g0 ⟨0⟩ "Consuming Aberration"
  -- Case 1: 0 + 3 + 5 + 0 = 8 <= 10 -> all 4 return, Reunion exiled!
  let gOk := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rh.id)) ⟨0⟩
    (.targets #[.card wGy.id, .card hgGy.id, .card sdGy.id, .card caGy.id])) ⟨0⟩ .pay) 40
  let returnedAll4 := onBattlefield gOk "Wall of Roots" && onBattlefield gOk "Hill Giant" &&
    onBattlefield gOk "Broodcaller Scourge" && inExile gOk "Reunion of the House"
  -- Case 2: two Broodcaller Scourges (5+5) + Grizzly Bears (2) = 12 > 10 -> rejected!
  let gOver := addToGraveyard (addToGraveyard g0 broodcallerScourge ⟨0⟩) grizzlyBears ⟨0⟩
  let rhOver := handCardNamed gOver ⟨0⟩ "Reunion of the House"
  let sds := gOver.objects.filter fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Broodcaller Scourge"
  let gbOver := graveyardCard gOver ⟨0⟩ "Grizzly Bears"
  let gOverProp := mustApply gOver ⟨0⟩ (.cast rhOver.id)
  let overRejected := isErrTdc3 (gOverProp.apply ⟨0⟩ (.targets #[
    .card (sds[0]?.map (·.id) |>.getD ⟨0⟩),
    .card (sds[1]?.map (·.id) |>.getD ⟨0⟩),
    .card gbOver.id]))
  -- Case 3 (6531): Cast targeting Broodcaller Scourge (5) + Consuming Aberration (3 -> total 8 <= 10),
  -- then put 4 more cards in P1's graveyard so Consuming Aberration is 7/7 (total 12 > 10) -> fizzles!
  let gFz0 := addToGraveyard (addToGraveyard (addToGraveyard g0 plains ⟨1⟩) island ⟨1⟩) swamp ⟨1⟩
  let rhFz := handCardNamed gFz0 ⟨0⟩ "Reunion of the House"
  let sdFz := graveyardCard gFz0 ⟨0⟩ "Broodcaller Scourge"
  let caFz := graveyardCard gFz0 ⟨0⟩ "Consuming Aberration"
  let gFzCast := mustApply (mustApply (mustApply gFz0 ⟨0⟩ (.cast rhFz.id)) ⟨0⟩
    (.targets #[.card sdFz.id, .card caFz.id])) ⟨0⟩ .pay
  let gFzGrown := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gFzCast forest ⟨1⟩) mountain ⟨1⟩) plains ⟨1⟩) island ⟨1⟩
  let gFzDone := Idle.settle gFzGrown 40
  let fizzledCleanly := !onBattlefield gFzDone "Broodcaller Scourge" && !onBattlefield gFzDone "Consuming Aberration" &&
    inGraveyard gFzDone ⟨0⟩ "Reunion of the House" && !inExile gFzDone "Reunion of the House"
  returnedAll4 && overRejected && fizzledCleanly

/-! ## `Leyline Tyrant` (`6488–6491`) -/

#guard
  -- 6488, 6490, 6491:
  -- 1) Unspent {R} persists into declare attackers while {G} empties at end of precombat main (6488).
  -- 2) Killing Leyline Tyrant triggers `payAnyMana .red`; paying 3 {R} fires the CR 603.12 reflexive
  --    damage trigger targeting P1 -> deals 3 damage (20 -> 17) (6491).
  -- 3) Remaining 1 {R} empties once we leave the phase after Leyline Tyrant died (6490).
  let g0 := addPermanent tdcMain3 leylineTyrant ⟨0⟩ ⟨0⟩
  let g0 := (g0.addMana ⟨0⟩ (.colored .red) 4).addMana ⟨0⟩ (.colored .green) 2
  let gCombat := skipToPending g0 .declareAttackers 40
  let redKeptGreenLost := (gCombat.player ⟨0⟩).manaPool.red == 4 &&
    (gCombat.player ⟨0⟩).manaPool.green == 0
  -- In postcombat main, destroy Leyline Tyrant with two Lightning Bolts (or a 4-damage instant)
  let kill4 := fromOracle [
    "Test Kill",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]
  let gKill0 := withBlackMana (addToHand (skipTo gCombat .postcombatMain 60) kill4 ⟨0⟩) ⟨0⟩ 1
  let kCard := handCardNamed gKill0 ⟨0⟩ "Test Kill"
  let lt := namedPermanent gKill0 "Leyline Tyrant"
  let gKillCast := mustApply (mustApply (mustApply gKill0 ⟨0⟩ (.cast kCard.id)) ⟨0⟩ (.target (.permanent lt.id))) ⟨0⟩ .pay
  let gPayPrompt := skipUntilPendingTdc3 gKillCast (fun | .resolutionChoice ⟨0⟩ (.chooseOption (.payManaX ..)) => true | _ => false) 40
  let gPaid3 := mustApply gPayPrompt ⟨0⟩ (.chooseX 3)
  let gRefTgt := skipUntilPendingTdc3 gPaid3 (fun | .chooseTargets .. => true | _ => false) 30
  let gAfterRef := Idle.settle (mustApply gRefTgt ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let dealt3 := (gAfterRef.player ⟨1⟩).life == 17 && (gAfterRef.player ⟨0⟩).manaPool.red == 1
  -- Advancing past postcombat main empties the remaining 1 {R} now that Leyline Tyrant is gone (6490)!
  let gEnd := skipTo gAfterRef .end 40
  let emptiedAfterGone := (gEnd.player ⟨0⟩).manaPool.red == 0
  redKeptGreenLost && dealt3 && emptiedAfterGone

/-! ## `Myr Battlesphere` (`6511–6513`) -/

#guard
  -- 6511, 6512, 6513:
  -- 1) Attacking with Myr Battlesphere lets P0 tap 3 summoning-sick Myr tokens (6512) ->
  --    Myr Battlesphere gets +3/+0 (power 7) and deals 3 damage to P1!
  -- 2) Destroying Myr Battlesphere while its attack trigger is on the stack still lets P0 tap 2 Myr
  --    and deal 2 damage to P1 via LKI (6513)!
  let g0 := readyBfTdc3 (addPermanent tdcMain3 myrBattlesphere ⟨0⟩ ⟨0⟩)
  let myrCard := fromOracle ["Myr Token", "Artifact Creature — Myr", "1/1", "Token"]
  let (g0, m1) := g0.createOneToken ⟨0⟩ myrCard
  let (g0, m2) := g0.createOneToken ⟨0⟩ myrCard
  let (g0, m3) := g0.createOneToken ⟨0⟩ myrCard
  -- Keep the 3 Myr summoning-sick (created this turn)!
  let gAtk := skipToPending g0 .declareAttackers 40
  let bs := namedPermanent gAtk "Myr Battlesphere"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[bs.id])
  let gTapPrompt := skipUntilPendingTdc3 gDecl (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  let gTapped3 := Idle.settle (mustApply gTapPrompt ⟨0⟩ (.choosePermanents #[m1.id, m2.id, m3.id])) 20
  let pumpedAndPinged := gTapped3.power (namedPermanent gTapped3 "Myr Battlesphere") == 7 &&
    (gTapped3.player ⟨1⟩).life == 17
  -- Case 2 (6513): Kill Myr Battlesphere in response to its attack trigger!
  let killSpell := fromOracle ["Test Doom", "{B}", "Instant", "Destroy target creature."]
  let gK0 := withBlackMana (addToHand gDecl killSpell ⟨0⟩) ⟨0⟩ 1
  let kd := handCardNamed gK0 ⟨0⟩ "Test Doom"
  let bsK := namedPermanent gK0 "Myr Battlesphere"
  let gKillCast := mustApply (mustApply (mustApply gK0 ⟨0⟩ (.cast kd.id)) ⟨0⟩ (.target (.permanent bsK.id))) ⟨0⟩ .pay
  let gTapLki := skipUntilPendingTdc3 gKillCast (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  let bsAlreadyGone := !onBattlefield gTapLki "Myr Battlesphere"
  let gLkiDone := Idle.settle (mustApply gTapLki ⟨0⟩ (.choosePermanents #[m1.id, m2.id])) 20
  let lkiDealt2 := (gLkiDone.player ⟨1⟩).life == 18
  pumpedAndPinged && bsAlreadyGone && lkiDealt2

/-! ## `Tempt with Vengeance` (`6588–6589`) -/

#guard
  -- 6588, 6589: 3-player game, P0 casts Tempt with Vengeance with X = 2:
  -- P0 creates 2 Elemental tokens with haste; P1 accepts (asked first), P2 declines (asked second) ->
  -- P1 gets 2 tokens, P2 gets 0, and P0 gets 2 + 2 = 4 total Elemental tokens with haste!
  let g0 := withRedMana (addToHand tdcThreeMain3 temptWithVengeance ⟨0⟩) ⟨0⟩ 4
  let tv := handCardNamed g0 ⟨0⟩ "Tempt with Vengeance"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast tv.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gP1Choice := skipUntilPendingTdc3 gCast (fun | .resolutionChoice ⟨1⟩ (.chooseBool ..) => true | _ => false) 40
  let gP2Choice := mustApply gP1Choice ⟨1⟩ .accept
  let p2AskedNext := match gP2Choice.pending with | .resolutionChoice ⟨2⟩ (.chooseBool ..) => true | _ => false
  let gDone := Idle.settle (mustApply gP2Choice ⟨2⟩ .decline) 40
  let p0Elems := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  let p1Elems := (gDone.permanentsOf ⟨1⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  let p2Elems := (gDone.permanentsOf ⟨2⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  p2AskedNext && p0Elems.size == 4 && p1Elems.size == 2 && p2Elems.isEmpty &&
    p0Elems.all (fun e => gDone.hasSimpleKeyword e .haste)

#guard
  -- 6589 (two accepting opponents): Tempt with Vengeance with X = 2 repeats the controller's
  -- "create X tokens" once PER accepting opponent (2 separate creation events, NOT one creation
  -- of 2 * 2 = 4). With Tippy-Toe (+1 Food per creation event) and a batch token-ETB watcher
  -- ("Whenever one or more tokens you control enter, you gain 1 life"):
  --   initial create 2 (+1 Food, +1 life) + 2 separate bonus create-2 events (+2 Food, +2 life)
  -- -> 6 Elementals, 3 Foods (NOT 2), and 23 life (NOT 22)!
  let batchWatcher := fromOracle [
    "Test Token Watcher",
    "{1}{W}",
    "Enchantment",
    "Whenever one or more tokens you control enter, you gain 1 life."
  ]
  let g0 := withRedMana (addToHand (addPermanent (addPermanent tdcThreeMain3
    tippyToeTerrificPartner ⟨0⟩ ⟨0⟩) batchWatcher ⟨0⟩ ⟨0⟩) temptWithVengeance ⟨0⟩) ⟨0⟩ 4
  let tv := handCardNamed g0 ⟨0⟩ "Tempt with Vengeance"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast tv.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gP1 := skipUntilPendingTdc3 gCast (fun | .resolutionChoice ⟨1⟩ (.chooseBool ..) => true | _ => false) 40
  let gP2 := mustApply gP1 ⟨1⟩ .accept
  let gDone := Idle.settle (mustApply gP2 ⟨2⟩ .accept) 60
  let p0Elems := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  let p0Foods := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .food
  let p1Elems := (gDone.permanentsOf ⟨1⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  let p2Elems := (gDone.permanentsOf ⟨2⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  p0Elems.size == 6 && p0Foods.size == 3 && (gDone.player ⟨0⟩).life == 23 &&
    p1Elems.size == 2 && p2Elems.size == 2

/-! ## `Timeless Witness` — Eternalize (`CR 702.129`, `6608–6611`) -/

#guard
  -- 6609, 6611: Activate Timeless Witness's Eternalize {5}{G}{G} from graveyard:
  -- 1) Timeless Witness is immediately exiled as a cost before the ability resolves (6609).
  -- 2) Resolving creates a 4/4 black Zombie Human Shaman token copy with mana value 0 (6611),
  --    whose ETB trigger returns Lightning Bolt from graveyard to hand!
  let g0 := withGreenMana (addToGraveyard (addToGraveyard tdcMain3 timelessWitness ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 7
  let tw := graveyardCard g0 ⟨0⟩ "Timeless Witness"
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate tw.id 0)) ⟨0⟩ .pay
  let exiledImmediately := inExile gAct "Timeless Witness" && !inGraveyard gAct ⟨0⟩ "Timeless Witness"
  let gTgt := skipUntilPendingTdc3 gAct (fun | .chooseTargets .. => true | _ => false) 40
  let boltGy := graveyardCard gTgt ⟨0⟩ "Lightning Bolt"
  let gDone := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.card boltGy.id))) 40
  let tok := namedPermanent gDone "Timeless Witness"
  let tokOk := tok.printed.isToken && gDone.power tok == 4 && gDone.toughness tok == 4 &&
    gDone.colors tok == ColorSet.singleton .black &&
    gDone.hasSubtype tok .zombie && gDone.hasSubtype tok .human && gDone.hasSubtype tok .shaman &&
    gDone.objectManaValue tok == 0
  exiledImmediately && tokOk && inHand gDone ⟨0⟩ "Lightning Bolt"

/-! ## `Transcendent Dragon` (`153`, `6218`, `6617`) -/

#guard
  -- 6617: P0 casts Hill Giant (sorcery speed), P1 flashes in Transcendent Dragon in response:
  -- Transcendent Dragon's ETB counters and exiles Hill Giant and lets P1 immediately cast it
  -- without paying its mana cost during P0's turn (ignoring sorcery timing)!
  let g0 := withRedMana (withBlueMana (addToHand (addToHand tdcMain3 hillGiant ⟨0⟩) transcendentDragon ⟨1⟩) ⟨1⟩ 6) ⟨0⟩ 4
  let hg := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let gP0Cast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let td := handCardNamed gP0Cast ⟨1⟩ "Transcendent Dragon"
  let gP1Flash := mustApply (mustApply gP0Cast ⟨1⟩ (.cast td.id)) ⟨1⟩ .pay
  let gTgt := skipUntilPendingTdc3 gP1Flash (fun | .chooseTargets .. => true | _ => false) 40
  let hgStackId := (gTgt.stack.find? fun s => (gTgt.findObject? s.objectId).any (·.printed.name == "Hill Giant")).map (·.objectId) |>.getD ⟨0⟩
  let gCastFree := skipUntilPendingTdc3 (mustApply gTgt ⟨1⟩ (.target (.card hgStackId)))
    (fun | .resolutionChoice ⟨1⟩ (.castDuringResolution ..) => true | _ => false) 40
  let hgExId := (gCastFree.objects.find? fun o => o.zone == .exile && o.printed.name == "Hill Giant").map (·.id) |>.getD ⟨0⟩
  let gDone := Idle.settle (mustApply gCastFree ⟨1⟩ (.cast hgExId)) 60
  onBattlefield gDone "Transcendent Dragon" && onBattlefield gDone "Hill Giant" &&
    (namedPermanent gDone "Hill Giant").controller == some ⟨1⟩

/-! ## `Thundermane Dragon` (`386`, `6604`, `6605`) -/

#guard
  -- 6605: Thundermane Dragon:
  -- 1) Top card Grizzly Bears (power 2 < 4) CANNOT be cast from top of library.
  -- 2) Top card Leyline Tyrant (power 4 >= 4) CAN be cast from top of library AND gains haste
  --    until end of turn so it can attack immediately!
  let gLow := everyColorTdc3 (addToLibraryTop (addPermanent tdcMain3 thundermaneDragon ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 8
  let topLow := (gLow.player ⟨0⟩).library.back?.getD ⟨0⟩
  let lowRejected := isErrTdc3 (gLow.apply ⟨0⟩ (.cast topLow))
  let gHigh := everyColorTdc3 (addToLibraryTop (addPermanent tdcMain3 thundermaneDragon ⟨0⟩ ⟨0⟩) leylineTyrant ⟨0⟩) ⟨0⟩ 8
  let topHigh := (gHigh.player ⟨0⟩).library.back?.getD ⟨0⟩
  let gRes := Idle.settle (mustApply (mustApply gHigh ⟨0⟩ (.cast topHigh)) ⟨0⟩ .pay) 40
  let sd := namedPermanent gRes "Leyline Tyrant"
  let hasHaste := gRes.hasSimpleKeyword sd .haste
  let gAtk := skipToPending gRes .declareAttackers 40
  let sdAtk := namedPermanent gAtk "Leyline Tyrant"
  let canAttackNow := (gAtk.apply ⟨0⟩ (.declareAttackers #[sdAtk.id])).isOk
  lowRejected && hasHaste && canAttackNow


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (6577, "Creatures you control gain only activated abilities of the exiled land cards"),
  (6578, "Activated abilities contain a colon"),
  (6579, "treat the version of that ability on each creature you control as though it referenced the creature that has it by name instead"),
  (6580, "Land cards with one or more basic land types have the intrinsic activated ability"),
  (6529, "can return any combination of creature cards whose powers total 10 or less"),
  (6530, "Use the power of the creature cards as they exist in your graveyard"),
  (6531, "the total power of the creature cards may become greater than 10. If this happens, the entire selection of targets is illegal"),
  (6488, "You can keep unspent red mana indefinitely while Leyline Tyrant is on the battlefield"),
  (6489, "restrictions or riders associated with it"),
  (6490, "Once Leyline Tyrant leaves the battlefield, you have until the end of the current step or phase"),
  (6491, "While that ability is resolving, you may pay any amount of red mana"),
  (6511, "You choose the value for X as the last ability resolves"),
  (6512, "This includes Myr that haven't been under your control since your most recent turn began"),
  (6513, "you can tap untapped Myr you control even if Myr Battlesphere is no longer on the battlefield"),
  (6588, "Your opponents decide in turn order whether or not they accept the offer"),
  (6589, "Then, the effect happens again for you a number of times equal to the number of opponents who accepted"),
  (6608, "If a creature card with eternalize is put into your graveyard during your main phase"),
  (6609, "Once you've activated an eternalize ability, the card is immediately exiled"),
  (6610, "The token copies exactly what was printed on the original card and nothing else, except the characteristics specifically modified by eternalize"),
  (6611, "Its base power and toughness are 4/4. It has no mana cost, and thus its mana value is 0"),
  (153, "you must choose 0 as the value of X when casting it without paying its mana cost"),
  (6218, "you can't choose to cast it for any alternative costs"),
  (6617, "you do so as part of the resolution of Transcendent Dragon's last ability"),
  (386, "If the top card of your library changes while you're casting a spell"),
  (6604, "Thundermane Dragon lets you look at the top card of your library whenever you want"),
  (6605, "allows you to cast the top card of your library if the resulting spell is a creature spell with power 4 or greater")
] == none

end Mtg.Engine.TdcRulingTests.Part3

/-! ## Consolidated from `TdcOracleTests4.lean` -/

/-!
# Engine behavior for Tarkir: Dragonstorm Commander (TDC) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for additional TDC cards and edge
cases:
- `Territorial Hellkite` (`6593–6597`): last-combat opponent exclusion and tap
  fallback when no unattacked opponent exists.
- `Thalisse, Reverent Medium` (`6601–6602`): created-token count (including
  noncreature Treasure tokens) while excluding resolving permanent spell copies.
- `Curse of Opulence` (`6409–6413`): tap-free Gold token creation (CR 111.10c),
  once-per-combat batching, and planeswalker-only attack exclusion.
- `Lier, Disciple of the Drowned` (`32`, `6492`): uncounterable spells and
  graveyard flashback including casting an Omen card (`Dirgur Island Dragon //
  Skimming Strike`) as an Omen with flashback exile precedence.
- `Voracious Bibliophile` (`6559`): drawing cards equal to target count
  (including Auras) while ignoring non-targeting spells.
- `Necromantic Selection` (`6514–6515`): mass destroy + returning a creature as
  an additional black Zombie (making a colorless creature purely black).
- `Wall of Roots` (`6640`): `-0 / -1` counter toughness reduction and once-per-turn
  green mana ability.
- `Weathered Sentinels`: conditional defender override allowing attacks only
  against opponents who attacked you during their last turn.
- `Temple of the Dragon Queen` (`6587`): enters untapped when controlling a
  Dragon or revealing a Dragon from hand, tapped otherwise.
- `Expel the Interlopers` (`6439`): number-range `0..10` choice destroying
  creatures with power ≥ chosen number.
- `Hellkite Courser` (`6465–6466`): putting commander from command zone onto
  battlefield with haste without commander tax and returning to command zone at
  next end step.
- `Legion Warboss` (`6484–6487`): beginning-of-combat hasty Goblin token that
  must attack this combat if able.
- `Colossal Grave-Reaver` (`6401`): batch library-to-graveyard creature trigger
  firing only once when multiple creatures are milled simultaneously.
- `Consuming Aberration` (`6405–6407`): all-zones star/star CDA and reveal-until-
  land milling ALL revealed cards (including whole library if no lands).
- `Welcome the Dead`: counting cards put into graveyard from hand or library
  this turn for tapped Zombie Druid tokens.
-/

namespace Mtg.Engine.TdcRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests3

private def tdcMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTdc4 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyBfTdc4 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def everyColorTdc4 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPendingTdc4 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingTdc4 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingTdc4 (applyIdle g) pred n

/-! ## `Territorial Hellkite` (`6593–6597`) -/

#guard
  -- 6593: In a 2-player game, Territorial Hellkite attacks P1 on combat 1; on P0's next turn's
  -- beginning of combat, no opponent wasn't attacked during P0's last combat -> taps Territorial Hellkite!
  let g0 := addPermanent tdcMain4 territorialHellkite ⟨0⟩ ⟨0⟩
  let gAtk1 := skipToPending g0 .declareAttackers 40
  let th1 := namedPermanent gAtk1 "Territorial Hellkite"
  let gAfter1 := mustApply gAtk1 ⟨0⟩ (.declareAttackers #[th1.id])
  -- Advance through P1's turn to P0's next turn's declareAttackers (past beginning of combat trigger!)
  let gP1Turn := skipTo gAfter1 .precombatMain 80
  let gP0Turn2 := skipTo gP1Turn .precombatMain 80
  let gAtk2 := skipToPending gP0Turn2 .declareAttackers 40
  (namedPermanent gAtk2 "Territorial Hellkite").status.tapped

#guard
  -- CR 508.1d / 511.2 (extra combat same turn): Territorial Hellkite's attack requirement lasts
  -- only "this combat" (.untilEndOfCombat), NOT until end of turn. In a 3-player game:
  -- 1) Combat 1 chooses one opponent (chosen1) -> must attack chosen1 (attacking otherOpp rejected).
  -- 2) After combat 1 ends, the mustAttackPlayer effect has expired.
  -- 3) Casting Relentless Assault grants an extra combat this same turn -> combat 2 excludes chosen1,
  --    chooses otherOpp, and Territorial Hellkite attacks otherOpp without any stale combat-1 requirement!
  let gThreeMain := emptyHand (emptyHand (emptyHand (skipTo threeStarted .precombatMain 40) ⟨0⟩) ⟨1⟩) ⟨2⟩
  let g0 := withRedMana (addToHand (addPermanent gThreeMain territorialHellkite ⟨0⟩ ⟨0⟩) relentlessAssault ⟨0⟩) ⟨0⟩ 4
  let gAtk1 := skipToPending g0 .declareAttackers 40
  let th1 := namedPermanent gAtk1 "Territorial Hellkite"
  let chosen1 := (gAtk1.activeEffects.findSome? fun (_, e) =>
    match e with | .gameRule (.mustAttackPlayer _ p) _ => some p | _ => none).getD ⟨1⟩
  let otherOpp : PlayerId := if chosen1 == ⟨1⟩ then ⟨2⟩ else ⟨1⟩
  let wrongDefRejected1 := isErrTdc4 (gAtk1.apply ⟨0⟩ (.declareAttackers #[th1.id] (some otherOpp)))
  let gPost1 := skipTo (mustApply gAtk1 ⟨0⟩ (.declareAttackers #[th1.id] (some chosen1))) .postcombatMain 60
  let expiredAfterCombat1 := !gPost1.activeEffects.any fun (_, e) =>
    match e with | .gameRule (.mustAttackPlayer ..) _ => true | _ => false
  -- Cast Relentless Assault in postcombat main for an additional combat phase this same turn!
  let gPost1Mana := withRedMana gPost1 ⟨0⟩ 4
  let ra := handCardNamed gPost1Mana ⟨0⟩ "Relentless Assault"
  let gAfterRa := Idle.settle (mustApply (mustApply gPost1Mana ⟨0⟩ (.cast ra.id)) ⟨0⟩ .pay) 40
  let gAtk2 := skipToPending gAfterRa .declareAttackers 60
  let th2 := namedPermanent gAtk2 "Territorial Hellkite"
  let chosen1Rejected2 := isErrTdc4 (gAtk2.apply ⟨0⟩ (.declareAttackers #[th2.id] (some chosen1)))
  let otherAccepted2 := (gAtk2.apply ⟨0⟩ (.declareAttackers #[th2.id] (some otherOpp))).isOk
  wrongDefRejected1 && expiredAfterCombat1 && chosen1Rejected2 && otherAccepted2

/-! ## `Thalisse, Reverent Medium` (`6601–6602`) -/

#guard
  -- 6601, 6602: Create 2 Treasure tokens (noncreature!) AND resolve a copied Aura spell via
  -- Shiko and Narset, Unified (becomes a token on battlefield, NOT "created" per 6602) ->
  -- Thalisse creates exactly 2 Spirit tokens at end step (NOT 3)!
  let testAura := fromOracle [
    "Test Boon",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]
  let g0 := everyColorTdc4 (addPermanent (addPermanent (addPermanent tdcMain4 thalisseReverentMedium ⟨0⟩ ⟨0⟩)
    shikoAndNarsetUnified ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let (g0, _) := g0.createOneToken ⟨0⟩ treasureToken
  let (g0, _) := g0.createOneToken ⟨0⟩ treasureToken
  let g0 := addToHand (addToHand g0 shock ⟨0⟩) testAura ⟨0⟩
  -- 1st spell: Shock targeting P1; 2nd spell: Test Boon (Aura) targeting Grizzly Bears -> Shiko copies Test Boon!
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let auraCard := handCardNamed g1 ⟨0⟩ "Test Boon"
  let bears := namedPermanent g1 "Grizzly Bears"
  let gCastAura := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast auraCard.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay
  let gRet := skipUntilPendingTdc4 gCastAura (fun | .resolutionChoice _ (.retargetStackObjects ..) => true | _ => false) 30
  let gResolved := Idle.settle (mustApply gRet ⟨0⟩ .decline) 60
  -- Confirm the Aura copy token is on the battlefield (2 Auras attached: original + copy token)
  let auraCopyTokens := (gResolved.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.name == "Test Boon"
  let gEnd := Idle.settle (skipTo gResolved .end 60) 40
  let spirits := (gEnd.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .spirit
  auraCopyTokens.size == 1 && spirits.size == 2

/-! ## `Curse of Opulence` — Gold token (`CR 111.10c`, `6409–6413`) -/

#guard
  -- 6410 & CR 111.10c: Enchanting P1 with Curse of Opulence and attacking P1 with TWO creatures
  -- creates exactly ONE Gold token (which can be sacrificed WITHOUT tapping to add any color)!
  let g0 := readyBfTdc4 (addPermanent (addPermanent tdcMain4 grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := withRedMana (addToHand g0 curseOfOpulence ⟨0⟩) ⟨0⟩ 2
  let co := handCardNamed g0 ⟨0⟩ "Curse of Opulence"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast co.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gAtk := skipToPending g1 .declareAttackers 40
  let b := namedPermanent gAtk "Grizzly Bears"
  let h := namedPermanent gAtk "Hill Giant"
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[b.id, h.id])) .postcombatMain 60
  let golds := (gPost.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.name == "Gold"
  -- Tap the Gold first, then sacrifice it for mana anyway (no {T} in Gold's cost per CR 111.10c!)
  let goldId := (golds[0]?.map (·.id)).getD ⟨0⟩
  let gGoldTapped := { gPost with objects := gPost.objects.map fun o =>
    if o.id == goldId then { o with status := { o.status with tapped := true } } else o }
  let gSacGold := mustApply gGoldTapped ⟨0⟩ (.activateManaAbility goldId 0 #[.colored .blue] #[])
  golds.size == 1 && !onBattlefield gSacGold "Gold" &&
    (gSacGold.player ⟨0⟩).manaPool.blue == 1

/-! ## `Lier, Disciple of the Drowned` (`32`, `6492`) -/

#guard
  -- 6492, 32: With Lier on battlefield and Dirgur Island Dragon // Skimming Strike in graveyard:
  -- 1) Cannot cast Dirgur Island Dragon normally from graveyard (creature, not instant/sorcery).
  -- 2) CAN cast its Omen (`Skimming Strike`, {1}{U}) from graveyard via Lier's flashback!
  -- 3) On resolution, taps target creature, draws a card, and EXILES the card (flashback exile
  --    replaces Omen's shuffle, ruling 32)!
  let g0 := withBlueMana (addPermanent (addPermanent (addToGraveyard tdcMain4 dirgurIslandDragon ⟨0⟩)
    lierDiscipleOfTheDrowned ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop g0 plains ⟨0⟩
  let did := graveyardCard g0 ⟨0⟩ "Dirgur Island Dragon"
  let bears := namedPermanent g0 "Grizzly Bears"
  let normalRejected := isErrTdc4 (g0.apply ⟨0⟩ (.cast did.id))
  let gOmen := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castOmen did.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  normalRejected && (namedPermanent gOmen "Grizzly Bears").status.tapped &&
    (gOmen.player ⟨0⟩).hand.size == 1 && inExile gOmen "Dirgur Island Dragon"

/-! ## `Voracious Bibliophile` (`6559`) -/

#guard
  -- 6559: Voracious Bibliophile:
  -- 1) Casting Grizzly Bears (0 targets) -> draws 0 cards.
  -- 2) Casting an Aura (1 target) -> draws 1 card!
  -- 3) Casting a 2-target spell -> draws 2 cards!
  let testAura := fromOracle ["Test Aura", "{W}", "Enchantment — Aura", "Enchant creature", "Enchanted creature gets +1/+1."]
  let twoTarget := fromOracle ["Test Twin Ping", "{R}", "Instant", "Test Twin Ping deals 1 damage to each of two target creatures."]
  let g0 := everyColorTdc4 (addPermanent (addPermanent tdcMain4 voraciousBibliophile ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let g0 := addToHand (addToHand (addToHand g0 hillGiant ⟨0⟩) testAura ⟨0⟩) twoTarget ⟨0⟩
  let hg := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) 40
  let noDrawOn0 := (g1.player ⟨0⟩).hand.size == 2
  let au := handCardNamed g1 ⟨0⟩ "Test Aura"
  let vb := namedPermanent g1 "Voracious Bibliophile"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast au.id)) ⟨0⟩ (.target (.permanent vb.id))) ⟨0⟩ .pay) 40
  let drew1OnAura := (g2.player ⟨0⟩).hand.size == 2 -- spent Test Aura (-1), drew 1 (+1) -> 2
  let tp := handCardNamed g2 ⟨0⟩ "Test Twin Ping"
  let bears2 := namedPermanent g2 "Grizzly Bears"
  let vb2 := namedPermanent g2 "Voracious Bibliophile"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast tp.id)) ⟨0⟩
    (.targets #[.permanent bears2.id, .permanent vb2.id])) ⟨0⟩ .pay) 40
  let drew2OnTwin := (g3.player ⟨0⟩).hand.size == 3 -- spent Test Twin Ping (-1), drew 2 (+2) -> 3
  noDrawOn0 && drew1OnAura && drew2OnTwin

/-! ## `Necromantic Selection` (`6514–6515`) -/

#guard
  -- 6514, 6515: Necromantic Selection destroys Grizzly Bears (green Bear) and Weathered Sentinels
  -- (colorless Artifact Creature Wall); returning Weathered Sentinels makes it a black Artifact
  -- Creature — Wall Zombie (purely black, not colorless), and exiles Necromantic Selection!
  let g0 := withBlackMana (addPermanent (addPermanent (addToHand tdcMain4 necromanticSelection ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) weatheredSentinels ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let ns := handCardNamed g0 ⟨0⟩ "Necromantic Selection"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast ns.id)) ⟨0⟩ .pay
  let gPick := skipUntilPendingTdc4 g1 (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  let wsGy := graveyardCard gPick ⟨1⟩ "Weathered Sentinels"
  let gDone := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[wsGy.id])) 40
  let ws := namedPermanent gDone "Weathered Sentinels"
  !onBattlefield gDone "Grizzly Bears" && ws.controller == some ⟨0⟩ &&
    gDone.colors ws == ColorSet.singleton .black &&
    gDone.hasType ws .artifact && gDone.hasSubtype ws .wall && gDone.hasSubtype ws .zombie &&
    inExile gDone "Necromantic Selection"

/-! ## `Wall of Roots` — `-0 / -1` counter (`CR 122.1a`, `6640`) -/

#guard
  -- 6640: Activating Wall of Roots's mana ability puts a -0/-1 counter on it (0/5 -> 0/4),
  -- adds {G}, and cannot be activated a second time in the same turn!
  let g0 := addPermanent tdcMain4 wallOfRoots ⟨0⟩ ⟨0⟩
  let wr := namedPermanent g0 "Wall of Roots"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility wr.id 0 #[.colored .green] #[])
  let wr1 := namedPermanent g1 "Wall of Roots"
  let secondRejected := isErrTdc4 (g1.apply ⟨0⟩ (.activateManaAbility wr1.id 0 #[.colored .green] #[]))
  (g1.player ⟨0⟩).manaPool.green == 1 &&
    wr1.status.counters.count .minusZeroMinusOne == 1 &&
    g1.power wr1 == 0 && g1.toughness wr1 == 4 && secondRejected

/-! ## `Weathered Sentinels` -/

#guard
  -- Weathered Sentinels (2/5 Defender):
  -- 1) Cannot attack P1 when P1 did NOT attack P0 during P1's last turn.
  -- 2) After P1 attacks P0 during P1's turn, on P0's next turn Weathered Sentinels CAN attack P1
  --    (getting +3/+3 -> 5/8 and indestructible)!
  let g0 := readyBfTdc4 (addPermanent (addPermanent tdcMain4 weatheredSentinels ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let gAtk0 := skipToPending g0 .declareAttackers 40
  let ws0 := namedPermanent gAtk0 "Weathered Sentinels"
  let cantAttackUnprovoked := isErrTdc4 (gAtk0.apply ⟨0⟩ (.declareAttackers #[ws0.id]))
  -- Advance to P1's declareAttackers and have P1 attack P0 with Grizzly Bears!
  let gP1Atk := skipToPending (mustApply gAtk0 ⟨0⟩ (.declareAttackers #[])) .declareAttackers 80
  let p1Bear := namedPermanent gP1Atk "Grizzly Bears"
  let gP1Attacked := mustApply gP1Atk ⟨1⟩ (.declareAttackers #[p1Bear.id])
  -- Advance to P0's next declareAttackers -> now Weathered Sentinels CAN attack P1!
  let gP0Atk2 := skipToPending gP1Attacked .declareAttackers 80
  let ws2 := namedPermanent gP0Atk2 "Weathered Sentinels"
  let gWsAttacked := Idle.settle (mustApply gP0Atk2 ⟨0⟩ (.declareAttackers #[ws2.id])) 20
  let wsAfter := namedPermanent gWsAttacked "Weathered Sentinels"
  cantAttackUnprovoked && gWsAttacked.power wsAfter == 5 && gWsAttacked.toughness wsAfter == 8 &&
    gWsAttacked.hasSimpleKeyword wsAfter .indestructible

/-! ## `Temple of the Dragon Queen` (`6587`) -/

#guard
  -- 6587:
  -- 1) Playing Temple of the Dragon Queen with NO Dragon in hand or on battlefield: enters TAPPED.
  -- 2) Playing it while controlling a Dragon (Leyline Tyrant): enters UNTAPPED without reveal prompt!
  let gNoDrg := addToHand tdcMain4 templeOfTheDragonQueen ⟨0⟩
  let tdq1 := handCardNamed gNoDrg ⟨0⟩ "Temple of the Dragon Queen"
  let gTap0 := mustApply gNoDrg ⟨0⟩ (.playLand tdq1.id)
  let gTap1 := match gTap0.pending with
    | .chooseReplacement .. => mustApply gTap0 ⟨0⟩ (.chooseMode 0)
    | _ => gTap0
  let enteredTapped := (namedPermanent gTap1 "Temple of the Dragon Queen").status.tapped
  let gWithDrg := addToHand (addPermanent tdcMain4 leylineTyrant ⟨0⟩ ⟨0⟩) templeOfTheDragonQueen ⟨0⟩
  let tdq2 := handCardNamed gWithDrg ⟨0⟩ "Temple of the Dragon Queen"
  let gUntap0 := mustApply gWithDrg ⟨0⟩ (.playLand tdq2.id)
  let gUntap1 := match gUntap0.pending with
    | .chooseReplacement .. => mustApply gUntap0 ⟨0⟩ (.chooseMode 0)
    | _ => gUntap0
  let enteredUntapped := !(namedPermanent gUntap1 "Temple of the Dragon Queen").status.tapped
  enteredTapped && enteredUntapped

/-! ## `Expel the Interlopers` (`6439`) -/

#guard
  -- 6439: Choosing 3 destroys Hill Giant (power 3) and Broodcaller Scourge (power 5) while sparing
  -- Grizzly Bears (power 2), and choosing 11 is rejected!
  let g0 := withWhiteMana (addToHand (addPermanent (addPermanent (addPermanent tdcMain4
    grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) broodcallerScourge ⟨1⟩ ⟨1⟩) expelTheInterlopers ⟨0⟩) ⟨0⟩ 6
  let exp := handCardNamed g0 ⟨0⟩ "Expel the Interlopers"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast exp.id)) ⟨0⟩ .pay
  let gNum := skipUntilPendingTdc4 gCast (fun | .resolutionChoice ⟨0⟩ (.chooseOption (.numberRange 0 10 _)) => true | _ => false) 30
  let elevenRejected := isErrTdc4 (gNum.apply ⟨0⟩ (.chooseMode 11))
  let gDone := Idle.settle (mustApply gNum ⟨0⟩ (.chooseMode 3)) 40
  elevenRejected && onBattlefield gDone "Grizzly Bears" &&
    !onBattlefield gDone "Hill Giant" && !onBattlefield gDone "Broodcaller Scourge"

/-! ## `Hellkite Courser` (`6465–6466`) -/

#guard
  -- 6465, 6466: Hellkite Courser puts P0's commander from the command zone onto the battlefield
  -- with haste (without increasing commander tax) and returns it to the command zone at end step!
  let (g0, cmdObj) := tdcMain4.allocObject shikoAndNarsetUnified ⟨0⟩ .command none (isCommander := true)
  let g0 := withRedMana (addToHand g0 hellkiteCourser ⟨0⟩) ⟨0⟩ 6
  let hc := handCardNamed g0 ⟨0⟩ "Hellkite Courser"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast hc.id)) ⟨0⟩ .pay
  let gOpt := skipUntilPendingTdc4 gCast (fun | .resolutionChoice ⟨0⟩ _ => true | _ => false) 40
  let gAfter :=
    match gOpt.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) =>
      let gA := mustApply gOpt ⟨0⟩ .accept
      match gA.pending with
      | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => Idle.settle (mustApply gA ⟨0⟩ (.choosePermanents #[cmdObj.id])) 40
      | _ => Idle.settle gA 40
    | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => Idle.settle (mustApply gOpt ⟨0⟩ (.choosePermanents #[cmdObj.id])) 40
    | _ => Idle.settle gOpt 40
  let onBfWithHaste := onBattlefield gAfter "Shiko and Narset, Unified" &&
    gAfter.hasSimpleKeyword (namedPermanent gAfter "Shiko and Narset, Unified") .haste
  let gEnd := Idle.settle (skipTo gAfter .end 60) 40
  let backInCommand := !onBattlefield gEnd "Shiko and Narset, Unified" &&
    gEnd.objects.any (fun o => o.zone == .command && o.printed.name == "Shiko and Narset, Unified")
  onBfWithHaste && backInCommand

/-! ## `Legion Warboss` (`6484–6487`) -/

#guard
  -- 6484: Legion Warboss creates a 1/1 red Goblin token with haste at beginning of combat
  -- that MUST attack this combat if able -> declaring 0 attackers is rejected, declaring the Goblin succeeds!
  let g0 := addPermanent tdcMain4 legionWarboss ⟨0⟩ ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let gob := ((gAtk.permanentsOf ⟨0⟩).find? fun o => o.printed.isToken && o.printed.hasSubtype .goblin).getD (namedPermanent gAtk "Legion Warboss")
  let skipRejected := isErrTdc4 (gAtk.apply ⟨0⟩ (.declareAttackers #[]))
  let atkOk := (gAtk.apply ⟨0⟩ (.declareAttackers #[gob.id])).isOk
  gob.printed.isToken && gAtk.hasSimpleKeyword gob .haste && skipRejected && atkOk

/-! ## `Colossal Grave-Reaver` (`6401`) -/

#guard
  -- 6401: Colossal Grave-Reaver enters, mills 3 cards (Grizzly Bears, Hill Giant, Plains) at once ->
  -- second ability triggers ONLY ONCE and puts exactly ONE of the two milled creatures onto the battlefield!
  let g0 := everyColorTdc4 (addToHand tdcMain4 colossalGraveReaver ⟨0⟩) ⟨0⟩ 8
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) hillGiant ⟨0⟩) grizzlyBears ⟨0⟩
  let cgr := handCardNamed g0 ⟨0⟩ "Colossal Grave-Reaver"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast cgr.id)) ⟨0⟩ .pay
  let gPick := skipUntilPendingTdc4 gCast (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 60
  let hgGy := graveyardCard gPick ⟨0⟩ "Hill Giant"
  let gDone := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[hgGy.id])) 40
  onBattlefield gDone "Hill Giant" && !onBattlefield gDone "Grizzly Bears" &&
    inGraveyard gDone ⟨0⟩ "Grizzly Bears"

/-! ## `Consuming Aberration` (`6405–6407`) -/

#guard
  -- 6405, 6407:
  -- 1) In P0's hand with 3 cards in P1's graveyard, Consuming Aberration's power/toughness is 3/3 (6405).
  -- 2) Casting Shock with Consuming Aberration on battlefield makes P1 reveal Shock, Grizzly Bears,
  --    then Mountain -> ALL THREE revealed cards (both nonlands AND the land!) go to P1's graveyard!
  let g0 := addToHand (addToGraveyard (addToGraveyard (addToGraveyard tdcMain4 plains ⟨1⟩) island ⟨1⟩) swamp ⟨1⟩) consumingAberration ⟨0⟩
  let caHand := handCardNamed g0 ⟨0⟩ "Consuming Aberration"
  let cdaInHand := g0.power caHand == 3 && g0.toughness caHand == 3
  let g1 := withRedMana (addToHand (addPermanent (addToGraveyard tdcMain4 forest ⟨1⟩) consumingAberration ⟨0⟩ ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2
  let g1 := addToLibraryTop (addToLibraryTop (addToLibraryTop g1 mountain ⟨1⟩) grizzlyBears ⟨1⟩) shock ⟨1⟩
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let gDone := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let all3Milled := inGraveyard gDone ⟨1⟩ "Shock" && inGraveyard gDone ⟨1⟩ "Grizzly Bears" && inGraveyard gDone ⟨1⟩ "Mountain"
  cdaInHand && all3Milled && gDone.power (namedPermanent gDone "Consuming Aberration") == 4

/-! ## `Welcome the Dead` -/

#guard
  -- Welcome the Dead: mill 2 earlier this turn, then cast Welcome the Dead (draw 2, discard 1,
  -- lose 2 life) -> 3 cards put into graveyard from hand/library this turn -> creates 3 tapped 2/2 Zombie Druids!
  let g0 := withBlackMana (addToHand tdcMain4 welcomeTheDead ⟨0⟩) ⟨0⟩ 5
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩
  let g0 := g0.mill ⟨0⟩ 2
  let wd := handCardNamed g0 ⟨0⟩ "Welcome the Dead"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast wd.id)) ⟨0⟩ .pay
  let gDisc := skipUntilPendingTdc4 gCast (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  let handCard := (gDisc.handObjects ⟨0⟩)[0]?.map (·.id) |>.getD ⟨0⟩
  let gDone := Idle.settle (mustApply gDisc ⟨0⟩ (.discard handCard)) 40
  let zombies := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .zombie
  (gDone.player ⟨0⟩).life == 18 && zombies.size == 3 && zombies.all (·.status.tapped)


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (6593, "If Territorial Hellkite didn't attack during your last combat"),
  (6595, "Territorial Hellkite must attack the chosen player if able, not a planeswalker"),
  (6596, "after a player is chosen at random for Territorial Hellkite but before it attacks"),
  (6601, "counts all tokens you created that turn prior to the ability resolving, including both noncreature tokens and creature tokens"),
  (6602, "that token has not been \"created.\" It won't count for Thalisse's ability"),
  (6409, "Curse of Opulence's triggered ability resolves after attackers have been declared"),
  (6410, "Each Curse's ability triggers only once, no matter how many creatures are attacking"),
  (6411, "A player is attacking another player if they control a creature that's attacking that player"),
  (6412, "won't trigger if only a planeswalker controlled by the enchanted player is attacked"),
  (6413, "If you enchant yourself with one of these Curses"),
  (32, "A spell cast using flashback will always be exiled afterward"),
  (6492, "allows you to cast adventurer cards in your graveyard as Adventures and omen cards in your graveyard as Omens using the flashback it grants"),
  (6559, "An Aura spell requires a target, as defined by its enchant ability"),
  (6514, "Necromantic Selection doesn't overwrite any of the creature's colors or types"),
  (6515, "If the creature is normally colorless, it will simply become black"),
  (6640, "you may put a -0/-1 counter on Wall of Roots to make its toughness 0"),
  (6587, "A Dragon card is a card with the creature type Dragon in its type line"),
  (6439, "The numbers you may choose include 0 and 10"),
  (6465, "Putting your commander onto the battlefield this way isn't the same as casting that commander"),
  (6466, "You'll return the commander to the command zone only if it's still on the battlefield"),
  (6484, "If the token can't attack for any reason"),
  (6485, "Mentor compares the power of the creature with mentor with that of the target creature"),
  (6401, "All three of the milled cards are put into your graveyard at the same time. If there is more than one creature card among those cards, the last ability triggers only once"),
  (6405, "The ability that defines Consuming Aberration's power and toughness works in all zones"),
  (6406, "resolves before the spell that caused it to trigger"),
  (6407, "If an opponent has no land cards in their library, all the cards from that library will be revealed and put into their graveyard")
] == none

end Mtg.Engine.TdcRulingTests.Part4
