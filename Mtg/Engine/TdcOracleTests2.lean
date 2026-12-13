import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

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

namespace Mtg.Engine.TdcRulingTests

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

#guard (tdcRuling 6440).comment.contains "Felothar's first ability doesn't actually change any creature's power"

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

#guard (tdcRuling 145).comment.contains "If a card in a graveyard has {X} in its mana cost, X is 0 for the purpose of determining its mana value"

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

#guard (tdcRuling 413).comment.contains "The copy is created on the stack, so it's not \"cast.\""
#guard (tdcRuling 646).comment.contains "The copy will have the same targets unless you choose new ones"
#guard (tdcRuling 1402).comment.contains "A resolving copy of a permanent spell becomes a token. That token isn't \"created\""
#guard (tdcRuling 6216).comment.contains "Spells that were cast before a permanent with flurry count"
#guard (tdcRuling 6557).comment.contains "you must copy that spell"
#guard (tdcRuling 6558).comment.contains "resolve before the spell it's copying"
#guard (tdcRuling 6559).comment.contains "An Aura spell requires a target, as defined by its enchant ability"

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

#guard (tdcRuling 6600).comment.contains "If multiple cards leave your graveyard at the same time, Teval's last ability will trigger only once"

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

#guard (tdcRuling 6203).comment.contains "Although the Warrior tokens enter as attacking creatures, they were never declared as attacking creatures"
#guard (tdcRuling 6205).comment.contains "You choose the player, planeswalker, or battle each Warrior token is attacking"
#guard (tdcRuling 6654).comment.contains "If Zurgo Stormrender leaves the battlefield at the same time as one or more creature tokens you control, its last ability will trigger once for each"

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

#guard (tdcRuling 6516).comment.contains "All other tokens have a name that matches the subtypes of the token that was created plus the word \"Token.\""
#guard (tdcRuling 6517).comment.contains "To determine the number of differently named tokens you control, count each token you control once"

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

#guard (tdcRuling 1404).comment.contains "The commander you control doesn't have to be your commander"
#guard (tdcRuling 1406).comment.contains "Whether or not you control a commander is determined only once, as you choose the modes for this spell"
#guard (tdcRuling 6643).comment.contains "opponents can't try to remove your commander to change how many modes you may choose"
#guard (tdcRuling 6644).comment.contains "A player may discard their hand even if their hand contains zero cards"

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

#guard (tdcRuling 6442).comment.contains "triggers at the beginning of both your precombat main phase and your postcombat main phase"
#guard (tdcRuling 6443).comment.contains "you decide whether the creature with flying will fight"
#guard (tdcRuling 6444).comment.contains "Each Siege will have one of the two listed abilities, depending on your choice"
#guard (tdcRuling 6445).comment.contains "The words \"Khans\" and \"Dragons\" are anchor words"
#guard (tdcRuling 6446).comment.contains "Each of the last two abilities is linked to the first ability"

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

end Mtg.Engine.TdcRulingTests
