import Mtg.Engine.Agent
import Mtg.Engine.Catalog
import Mtg.Engine.Agent
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for FINAL FANTASY: Through the Ages (FCA) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for timing locks, mana doubling /
triggered mana abilities, top-of-library life casting, and library-inspection
flagships:
- **`Teferi, Mage of Zhalfir`** (`6106`, `6107`, `6110`, `6148`, `6174`):
  creature cards you own not on the battlefield have flash (including suspending
  creature cards at instant speed, blocked by Split Second); opponents can cast
  spells only at sorcery speed — overriding instants, flash, opponent's Teferi,
  and resolution-cast spells like Suspend / Rebound.
- **`Nyxbloom Ancient` & `Kinnan, Bonder Prodigy`** (`6109`, `6133`, `6134`,
  `6141`, `6151`, `6155`, `6191`): Nyxbloom triples `{T}` mana abilities
  (cumulatively 9× with two), preserves restrictions/riders, and ignores
  non-`{T}` mana abilities (Urza) and triggered mana abilities (Kinnan);
  Kinnan's triggered mana ability does not use the stack, is produced by Kinnan,
  and drops spend restrictions/riders.
- **`Bolas's Citadel`** (`6088`, `6089`, `6119`, `6127`, `6186`): play lands
  from top of library obeying normal timing/land-play limits, cast spells from
  top paying life equal to mana value without combining with alternative costs,
  sacrifice Bolas's Citadel itself as one of the ten nonland permanents, and
  cause 20 total life loss to the opposing team in Two-Headed Giant.
- **`Atraxa, Grand Unifier`** (`6104`): multi-type card (artifact creature) can
  be chosen for one type while taking another card of the second type.
- **`Jodah, the Unifier`** (`6090`, `6118`, `6120`, `6123`, `6156`, `6157`):
  resolves before the triggering spell even if countered; includes `{X}` in
  mana value; MDFC legendary front / nonlegendary nonland back allows casting
  the back face; declining leaves the hit in exile while randomizing the rest to
  bottom; missing all hits randomizes library without looping.
-/

namespace Mtg.Engine.FcaRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def fcaMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFca3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearLib3 (g : Game) (p : PlayerId) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

/-! ## `Teferi, Mage of Zhalfir` (`6106`, `6107`, `6110`, `6148`, `6174`) -/

#guard (fcaRuling 6106).comment.contains "split second stops you from casting them, even though suspending them is a special action"
#guard (fcaRuling 6107).comment.contains "opponent can't cast that spell since the resolving ability is still on the stack"
#guard (fcaRuling 6110).comment.contains "restriction of Teferi's last ability takes precedence over that permission"
#guard (fcaRuling 6148).comment.contains "must be that opponent's turn, during a main phase, and the stack must be empty"
#guard (fcaRuling 6174).comment.contains "exile creature cards in your hand with suspend any time you could cast an instant"

#guard
  -- 6174 / 6106 / 6110 / 6148:
  -- (a) With Teferi on battlefield, ⟨0⟩'s creature card in hand gains flash -> can cast on opp's turn AND
  --     can suspend a creature card with suspend on opp's turn (6174).
  -- (b) With a Split Second spell on the stack, ⟨0⟩ CANNOT suspend that creature card (6106).
  -- (c) Opponent ⟨1⟩ CANNOT cast an Instant (Lightning Bolt) or a creature with Flash (even while ⟨1⟩
  --     also controls a Teferi!) on ⟨0⟩'s turn or while the stack is nonempty (6110 / 6148).
  let suspCreature := fromOracle [
    "Suspend Bear",
    "{3}{G}",
    "Creature — Bear",
    "4/4",
    "Suspend 2—{G}"
  ]
  let splitSpell := fromOracle [
    "Split Pause",
    "{W}",
    "Instant",
    "Split second",
    "You gain 1 life."
  ]
  -- (a) On opponent's turn with Teferi controlled by ⟨0⟩: ⟨0⟩ suspends Suspend Bear & casts Grizzly Bears!
  let gOpp := skipTo (skipTo (addPermanent fcaMain3 teferiMageOfZhalfir ⟨0⟩ ⟨0⟩) .end 80) .precombatMain 80
  let gOpp := withGreenMana (addToHand (addToHand gOpp suspCreature ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 4
  let gOppPrio := mustApply gOpp ⟨1⟩ .pass
  let sbH := handCardNamed gOppPrio ⟨0⟩ "Suspend Bear"
  let gSusp := mustApply gOppPrio ⟨0⟩ (.suspend sbH.id)
  let suspendedOnOppTurn := gOppPrio.activePlayer == ⟨1⟩ && inExile gSusp "Suspend Bear"
  let bearH := handCardNamed gSusp ⟨0⟩ "Grizzly Bears"
  let gCastBear := Idle.settle (mustApply (mustApply gSusp ⟨0⟩ (.cast bearH.id)) ⟨0⟩ .pay) 40
  let castBearOnOppTurn := onBattlefield gCastBear "Grizzly Bears"
  -- (b) Split second on stack blocks suspending creature card even with Teferi (6106):
  let gSs0 := everyColor (addToHand (addToHand (addPermanent fcaMain3 teferiMageOfZhalfir ⟨0⟩ ⟨0⟩) splitSpell ⟨0⟩) suspCreature ⟨0⟩) ⟨0⟩ 4
  let ssH := handCardNamed gSs0 ⟨0⟩ "Split Pause"
  let gSs1 := mustApply (mustApply gSs0 ⟨0⟩ (.cast ssH.id)) ⟨0⟩ .pay
  let sbSs := handCardNamed gSs1 ⟨0⟩ "Suspend Bear"
  let splitBlocksSuspend := isErrFca3 (gSs1.apply ⟨0⟩ (.suspend sbSs.id))
  -- (c) Opponent ⟨1⟩ has Lightning Bolt + own Teferi + Grizzly Bears:
  --     cannot cast Bolt on ⟨0⟩'s turn, cannot cast Bolt in response to a spell on ⟨1⟩'s turn,
  --     and cannot cast Grizzly Bears at instant speed even with ⟨1⟩'s own Teferi (6110 / 6148)!
  let gLock0 := withRedMana (withGreenMana (addToHand (addToHand (addPermanent (addPermanent fcaMain3 teferiMageOfZhalfir ⟨0⟩ ⟨0⟩) teferiMageOfZhalfir ⟨1⟩ ⟨1⟩) lightningBolt ⟨1⟩) grizzlyBears ⟨1⟩) ⟨1⟩ 4) ⟨1⟩ 4
  let gLockPrio := mustApply gLock0 ⟨0⟩ .pass
  let oppBolt := handCardNamed gLockPrio ⟨1⟩ "Lightning Bolt"
  let oppBear := handCardNamed gLockPrio ⟨1⟩ "Grizzly Bears"
  let cantBoltOnMyTurn := isErrFca3 (gLockPrio.apply ⟨1⟩ (.cast oppBolt.id))
  let cantBearWithOwnTeferi := isErrFca3 (gLockPrio.apply ⟨1⟩ (.cast oppBear.id))
  -- On ⟨1⟩'s own main phase with empty stack, ⟨1⟩ CAN cast Bolt; with stack nonempty, ⟨1⟩ CANNOT cast second Bolt!
  let gOppMain := skipTo (skipTo gLock0 .end 80) .precombatMain 80
  let gOppMain := withRedMana (addToHand gOppMain lightningBolt ⟨1⟩) ⟨1⟩ 4
  let b1 := handCardNamed gOppMain ⟨1⟩ "Lightning Bolt"
  let gOppStacked := mustApply (mustApply (mustApply gOppMain ⟨1⟩ (.cast b1.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let b2 := handCardNamed gOppStacked ⟨1⟩ "Lightning Bolt"
  let cantRespondOnOwnTurn := isErrFca3 (gOppStacked.apply ⟨1⟩ (.cast b2.id))
  suspendedOnOppTurn && castBearOnOppTurn && splitBlocksSuspend &&
    cantBoltOnMyTurn && cantBearWithOwnTeferi && cantRespondOnOwnTurn

#guard
  -- 6107: Opponent's suspended instant coming off its last time counter on their upkeep CANNOT be cast
  -- while ⟨0⟩ controls Teferi (since the suspend trigger is still on the stack!).
  let suspInst := fromOracle [
    "Suspended Ping",
    "{R}",
    "Instant",
    "Suspended Ping deals 3 damage to any target.",
    "Suspend 1—{R}"
  ]
  let g0 := addPermanent fcaMain3 teferiMageOfZhalfir ⟨0⟩ ⟨0⟩
  -- Put Suspended Ping exiled with 1 time counter owned by ⟨1⟩, then advance to ⟨1⟩'s upkeep!
  let (g0, exObj) := g0.allocObject suspInst ⟨1⟩ .exile none
  let g0 := g0.recordPutCounters exObj.id .time 1
  let gOppUpk := Idle.settle (skipTo (skipTo g0 .end 80) .precombatMain 80) 40
  -- Last time counter was removed, trigger tried to cast Suspended Ping, Teferi blocked it -> remains in exile & ⟨0⟩ still at 20 life!
  gOppUpk.activePlayer == ⟨1⟩ && (gOppUpk.player ⟨0⟩).life == 20 && inExile gOppUpk "Suspended Ping"

/-! ## `Nyxbloom Ancient` & `Kinnan, Bonder Prodigy` (`6109`, `6133`, `6134`, `6141`, `6151`, `6155`, `6191`) -/

#guard (fcaRuling 6109).comment.contains "triggered mana ability won't be affected by Nyxbloom Ancient"
#guard (fcaRuling 6133).comment.contains "additional mana Kinnan produces won't have any restrictions or riders"
#guard (fcaRuling 6134).comment.contains "triggered mana ability. It doesn't use the stack and can't be responded to"
#guard (fcaRuling 6141).comment.contains "restrictions or riders on the mana it produces, that will apply to all the mana"
#guard (fcaRuling 6151).comment.contains "additional mana is produced by Kinnan, not by the nonland permanent"
#guard (fcaRuling 6155).comment.contains "two Nyxbloom Ancients on the battlefield, you'll get nine times"
#guard (fcaRuling 6191).comment.contains "includes the {T} symbol in its cost"

#guard
  -- 6155 / 6141 / 6191:
  -- (a) One Nyxbloom Ancient triples Forest ({G} -> 3 {G}); two Nyxbloom Ancients produce 9 {G} (6155).
  -- (b) Spend restriction on a tapped mana rock applies to all 3 mana produced with Nyxbloom (6141).
  -- (c) Non-{T} mana ability (Urza tapping an artifact) is NOT tripled by Nyxbloom (6191).
  let restrictedRock := fromOracle [
    "Creature Rock",
    "{2}",
    "Artifact",
    "{T}: Add {G}. Spend this mana only to cast a creature spell."
  ]
  let g1 := addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let f1 := namedPermanent g1 "Forest"
  let g1Tap := mustApply g1 ⟨0⟩ (.tapForMana f1.id (.colored .green))
  let oneNyxThree := (g1Tap.player ⟨0⟩).manaPool.green == 3
  -- Two Nyxbloom Ancients -> 9 {G}!
  let g2 := addPermanent (addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) nyxbloomAncient ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let f2 := namedPermanent g2 "Forest"
  let g2Tap := mustApply g2 ⟨0⟩ (.tapForMana f2.id (.colored .green))
  let twoNyxNine := (g2Tap.player ⟨0⟩).manaPool.green == 9
  -- Restricted mana rock with Nyxbloom: all 3 mana keep the creature-only restriction!
  let g3 := addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) restrictedRock ⟨0⟩ ⟨0⟩
  let rock := namedPermanent g3 "Creature Rock"
  let g3Tap := mustApply g3 ⟨0⟩ (.tapForMana rock.id (.colored .green))
  let pool3 := (g3Tap.player ⟨0⟩).manaPool
  let allThreeRestricted :=
    pool3.green == 3 &&
    pool3.units.all (fun u => u.restriction.isSome)
  -- Urza's non-{T} mana ability with Nyxbloom: produces only 1 {U}, NOT 3 (6191)!
  let g4 := addPermanent (addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) urzaLordHighArtificer ⟨0⟩ ⟨0⟩) restrictedRock ⟨0⟩ ⟨0⟩
  let urzaP := namedPermanent g4 "Urza, Lord High Artificer"
  let rock4 := namedPermanent g4 "Creature Rock"
  let g4Act := mustApply g4 ⟨0⟩ (.activateManaAbility urzaP.id 0 #[.colored .blue] #[rock4.id])
  let urzaNotTripled := (g4Act.player ⟨0⟩).manaPool.blue == 1
  oneNyxThree && twoNyxNine && allThreeRestricted && urzaNotTripled

#guard
  -- CR 106.12b: Nyxbloom Ancient with a mixed `.combination` tap mana ability (`{T}: Add two mana
  -- in any combination of {R} and/or {G}.`):
  -- (a) Direct `.activateManaAbility` with unscaled `#[.colored .red, .colored .green]` adds 3 {R} + 3 {G} (6 total).
  -- (b) `Agent.chooseManaPayment` (via `TapManaChoice.actionMana`) taps the single mixed `.combination` source
  --     once with the unscaled pair, producing the exact 6 mana planned by `ManaSolver` to pay a `{4}{R}{G}` spell!
  let comboRock := fromOracle [
    "Combo Rock",
    "{2}",
    "Artifact",
    "{T}: Add two mana in any combination of {R} and/or {G}."
  ]
  let g0 := addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) comboRock ⟨0⟩ ⟨0⟩
  let cr0 := namedPermanent g0 "Combo Rock"
  let gManual := mustApply g0 ⟨0⟩ (.activateManaAbility cr0.id 0 #[.colored .red, .colored .green] #[])
  let manualSixOk :=
    (gManual.player ⟨0⟩).manaPool.red == 3 &&
    (gManual.player ⟨0⟩).manaPool.green == 3 &&
    (gManual.player ⟨0⟩).manaPool.total == 6
  -- Now cast Exact Six Spell ({4}{R}{G} = 6 mana!) using ONLY Combo Rock + Nyxbloom via Agent!
  let exactSixSpell := fromOracle [
    "Exact Six Spell",
    "{4}{R}{G}",
    "Sorcery",
    "Scry 1."
  ]
  let gS0 := addToHand g0 exactSixSpell ⟨0⟩
  let spH := handCardNamed gS0 ⟨0⟩ "Exact Six Spell"
  let gS1 := mustApply gS0 ⟨0⟩ (.cast spH.id)
  let act1 := Agent.chooseManaPayment gS1 ⟨0⟩
  let gS2 := match act1 with | some a => mustApply gS1 ⟨0⟩ a | none => gS1
  let pool2 := (gS2.player ⟨0⟩).manaPool
  let agentTappedForSix := pool2.total == 6 && pool2.red ≥ 1 && pool2.green ≥ 1
  let act2 := Agent.chooseManaPayment gS2 ⟨0⟩
  let gS3 := match act2 with | some a => Idle.settle (passBoth (mustApply gS2 ⟨0⟩ a)) 40 | none => gS2
  let agentPaidAndResolved := inGraveyard gS3 ⟨0⟩ "Exact Six Spell"
  manualSixOk && agentTappedForSix && agentPaidAndResolved

#guard
  -- 6109 / 6133 / 6134 / 6151 / 6191:
  -- With BOTH Kinnan and Nyxbloom Ancient on battlefield, tapping Creature Rock ({T}: Add {G}, creature-only):
  -- - Nyxbloom triples Creature Rock's output to 3 restricted {G} (source = Creature Rock).
  -- - Kinnan triggers immediately without using the stack (6134) and adds 1 UNRESTRICTED {G}
  --   whose source is Kinnan (6151, 6133) — NOT tripled by Nyxbloom (6109), total = 4 {G}!
  -- - Tapping a Forest (a land) does NOT trigger Kinnan (still 3 {G}).
  let restrictedRock := fromOracle [
    "Creature Rock",
    "{2}",
    "Artifact",
    "{T}: Add {G}. Spend this mana only to cast a creature spell."
  ]
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent fcaMain3 kinnanBonderProdigy ⟨0⟩ ⟨0⟩) nyxbloomAncient ⟨0⟩ ⟨0⟩) restrictedRock ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let kinnanId := (namedPermanent g0 "Kinnan, Bonder Prodigy").id
  let rock := namedPermanent g0 "Creature Rock"
  let gTapRock := mustApply g0 ⟨0⟩ (.tapForMana rock.id (.colored .green))
  let pool := (gTapRock.player ⟨0⟩).manaPool
  let stackEmpty := gTapRock.stack.isEmpty
  let totalFour := pool.green == 4
  let threeRestricted := (pool.units.filter fun u => u.restriction.isSome && u.source == some rock.id).size == 3
  let oneUnrestrictedFromKinnan := (pool.units.filter fun u => u.restriction.isNone && u.source == some kinnanId).size == 1
  -- Tapping Forest (land) gives only 3 {G} (Kinnan ignores lands).
  let gTapLand := mustApply g0 ⟨0⟩ (.tapForMana (namedPermanent g0 "Forest").id (.colored .green))
  let landOnlyThree := (gTapLand.player ⟨0⟩).manaPool.green == 3
  stackEmpty && totalFour && threeRestricted && oneUnrestrictedFromKinnan && landOnlyThree

/-! ## `Bolas's Citadel` (`6088`, `6089`, `6119`, `6127`, `6186`) -/

#guard (fcaRuling 6088).comment.contains "look at the top card of your library whenever you want"
#guard (fcaRuling 6089).comment.contains "Bolas's Citadel may be one of the permanents you sacrifice to activate its last ability"
#guard (fcaRuling 6119).comment.contains "can't choose to cast it for any alternative costs"
#guard (fcaRuling 6127).comment.contains "Two-Headed Giant game, the last ability of Bolas's Citadel causes the opposing team to lose 20 life"
#guard (fcaRuling 6186).comment.contains "must follow the normal timing permissions and restrictions of the cards you play from your library"

#guard
  -- 6088 / 6119 / 6186:
  -- (a) Play a land (Forest) from top of library for 0 life, obeying land-play limit (second land blocked, 6186).
  -- (b) Cast a spell (Ragavan, MV 1) from top of library paying 1 life instead of mana,
  --     and CANNOT choose Dash (alternative cost) while casting with Citadel's life-payment alternative cost (6119).
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addPermanent fcaMain3 bolassCitadel ⟨0⟩ ⟨0⟩) ragavanNimblePilferer ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let top1 := ((g0.player ⟨0⟩).library.back?).get!
  let g1 := mustApply g0 ⟨0⟩ (.playLand top1)
  let playedFirstFree := onBattlefield g1 "Forest" && (g1.player ⟨0⟩).life == 20
  let top2 := ((g1.player ⟨0⟩).library.back?).get!
  let secondLandBlocked := isErrFca3 (g1.apply ⟨0⟩ (.playLand top2))
  -- Now put Ragavan on top and cast it paying 1 life (0 mana!) -> no Dash alternative cost offered!
  let g2 := addToLibraryTop g1 ragavanNimblePilferer ⟨0⟩
  let ragTop := ((g2.player ⟨0⟩).library.back?).get!
  let g3 := mustApply g2 ⟨0⟩ (.cast ragTop)
  let noDashAltOffered := g3.pending != .chooseAlternativeCast ⟨0⟩ .dash
  let g3Paid := if g3.pending == .activateManaAbilities ⟨0⟩ then mustApply g3 ⟨0⟩ .pay else g3
  let g4 := Idle.settle (passBoth g3Paid) 40
  let ragEnteredPaid1Life := onBattlefield g4 "Ragavan, Nimble Pilferer" && (g4.player ⟨0⟩).life == 19
  playedFirstFree && secondLandBlocked && noDashAltOffered && ragEnteredPaid1Life

#guard
  -- 6089 / 6127:
  -- (a) Bolas's Citadel can be sacrificed as one of the 10 nonland permanents to activate its last ability (6089).
  -- (b) In a Two-Headed Giant game, each opponent losing 10 life causes the opposing team to lose 20 total life (6127).
  let g2h := emptyHand (skipTo miniTwoHeadedGiant .precombatMain 40) ⟨0⟩
  let g2h := addPermanent g2h bolassCitadel ⟨0⟩ ⟨0⟩
  -- Add 9 more nonland permanents (total 10 including Bolas's Citadel itself!).
  let g2h := (List.range 9).foldl (fun acc _ => addPermanent acc grizzlyBears ⟨0⟩ ⟨0⟩) g2h
  let cit := namedPermanent g2h "Bolas's Citadel"
  let sacIds := (g2h.permanentsOf ⟨0⟩).filter (fun o => !g2h.isLand o) |>.map (·.id)
  let tenIncludingCit := sacIds.size == 10 && sacIds.contains cit.id
  let gAct := mustApply g2h ⟨0⟩ (.activate cit.id 0)
  let gSac := mustApply gAct ⟨0⟩ (.choosePermanents sacIds)
  let gRes := Idle.settle gSac 40
  let oppTeam := gRes.livingPlayers.filter fun pl => pl.id != ⟨0⟩ && !gRes.areTeammates ⟨0⟩ pl.id
  let oppTeamLife := oppTeam[0]?.map (fun pl => (gRes.player pl.id).life)
  let citInGy := inGraveyard gRes ⟨0⟩ "Bolas's Citadel"
  tenIncludingCit && citInGy && oppTeamLife == some 10 -- 30 starting 2HG life - 20 = 10!

/-! ## `Atraxa, Grand Unifier` (`6104`) -/

#guard (fcaRuling 6104).comment.contains "artifact creature card could be put into your hand as the artifact card you choose or as the creature card"

#guard
  -- 6104: Reveal top 10 including an Artifact Creature (Traxos, Scourge of Kroog), a Creature (Grizzly Bears),
  -- and an Instant (Lightning Bolt): choosing Traxos as the Artifact AND Grizzly Bears as the Creature
  -- AND Lightning Bolt as the Instant puts all 3 into hand and the remaining 7 on bottom!
  let g0 := addToHand fcaMain3 atraxaGrandUnifier ⟨0⟩
  -- Build a 10-card library: 7 Forests + Traxos (Artifact Creature) + Grizzly Bears (Creature) + Lightning Bolt (Instant).
  let g0 := clearLib3 g0 ⟨0⟩
  let g0 := (List.range 7).foldl (fun acc _ => addToLibraryTop acc forest ⟨0⟩) g0
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 traxosScourgeOfKroog ⟨0⟩) grizzlyBears ⟨0⟩) lightningBolt ⟨0⟩
  let g0 := everyColor g0 ⟨0⟩ 7
  let atrH := handCardNamed g0 ⟨0⟩ "Atraxa, Grand Unifier"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast atrH.id)) ⟨0⟩ .pay))
  -- Resolve Atraxa ETB -> prompts for each available card type in order: artifact, creature, instant, land!
  -- Step 1 (artifact): pick Traxos!
  let lib0 := (g1.player ⟨0⟩).library.filterMap (g1.findObject? ·)
  let traxId := (lib0.find? (·.name == "Traxos, Scourge of Kroog")).get!.id
  let bearId := (lib0.find? (·.name == "Grizzly Bears")).get!.id
  let boltId := (lib0.find? (·.name == "Lightning Bolt")).get!.id
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[traxId]) -- chosen as Artifact!
  -- Step 2 (creature): pick Grizzly Bears (still eligible because Traxos was taken as Artifact)!
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[bearId])
  -- Step 3 (instant): pick Lightning Bolt!
  let g4 := mustApply g3 ⟨0⟩ (.choosePermanents #[boltId])
  -- Step 4 (land): decline Forest to verify optionality!
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .decline) 40
  inHand g5 ⟨0⟩ "Traxos, Scourge of Kroog" &&
    inHand g5 ⟨0⟩ "Grizzly Bears" &&
    inHand g5 ⟨0⟩ "Lightning Bolt" &&
    (g5.handObjects ⟨0⟩).size == 3 &&
    (g5.player ⟨0⟩).library.size == 7

/-! ## `Jodah, the Unifier` (`6090`, `6118`, `6120`, `6123`, `6156`, `6157`) -/

#guard (fcaRuling 6090).comment.contains "resolve before the spell that caused the ability to trigger, even if the original spell was countered"
#guard (fcaRuling 6118).comment.contains "back face is also a nonland card face, you may cast either face, even if the back face isn't legendary"
#guard (fcaRuling 6120).comment.contains "If you choose not to cast the card, it remains in exile. The rest of the cards will be put on the bottom"
#guard (fcaRuling 6123).comment.contains "exile your entire library without exiling a legendary nonland card"
#guard (fcaRuling 6156).comment.contains "If you do not cast it immediately, you don't get to cast it at a later time"
#guard (fcaRuling 6157).comment.contains "If that spell had an {X} in its cost, include the chosen value for X"

#guard
  -- 6090 / 6157 / 6120 / 6156:
  -- (a) Casting a legendary spell with {X} (MV 2 + X = 4) triggers Jodah; even when opponent counters
  --     the original spell, Jodah's trigger resolves first and hits a MV 3 legendary card (Adeline, MV 3 < 4)!
  -- (b) Declining to cast the exiled legendary hit leaves it in exile permanently (not castable later)
  --     and puts the rest of the exiled cards on the bottom of library (6120 / 6156).
  let legX := fromOracle [
    "X Legend",
    "{X}{W}{W}",
    "Legendary Creature — Human",
    "2/2"
  ]
  let g0 := everyColor (addToHand (addToHand (addPermanent fcaMain3 jodahTheUnifier ⟨0⟩ ⟨0⟩) legX ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 6
  let g0 := withBlueMana g0 ⟨1⟩ 2
  -- Set library top: Forest, then Adeline (MV 3 < 4).
  let g0 := clearLib3 g0 ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 adelineResplendentCathar ⟨0⟩) forest ⟨0⟩
  let xCard := handCardNamed g0 ⟨0⟩ "X Legend"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast xCard.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  -- Opponent counters X Legend in response; Jodah's trigger is on stack and resolves!
  let gP1 := mustApply g1 ⟨0⟩ .pass
  let csH := handCardNamed gP1 ⟨1⟩ "Counterspell"
  let xStackId := (gP1.stack.find? (fun e => (gP1.findObject? e.objectId).any (·.name == "X Legend"))).get!.objectId
  let gCounter := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast csH.id)) ⟨1⟩ (.target (.card xStackId))) ⟨1⟩ .pay
  -- Resolve Counterspell (counters X Legend), then Jodah trigger resolves and offers Adeline!
  let gTrig := passBoth (passBoth gCounter)
  let offeredAdeline :=
    match gTrig.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      spec.eligible.any fun id => (gTrig.findObject? id).any (·.name == "Adeline, Resplendent Cathar")
    | _ => false
  -- Branch A: accept casting Adeline free!
  let adId := (gTrig.zoneObjects .exile).find? (·.name == "Adeline, Resplendent Cathar") |>.get! |>.id
  let gCastAd := Idle.settle (mustApply gTrig ⟨0⟩ (.cast adId)) 40
  let adEntered := onBattlefield gCastAd "Adeline, Resplendent Cathar" && inGraveyard gCastAd ⟨0⟩ "X Legend"
  -- Branch B: decline casting Adeline -> Adeline stays in exile (6120), Forest returns to bottom of library,
  -- and Adeline cannot be cast later (6156)!
  let gDecl := Idle.settle (mustApply gTrig ⟨0⟩ .decline) 40
  let adStaysExiled := inExile gDecl "Adeline, Resplendent Cathar" && (gDecl.player ⟨0⟩).library.size == 1
  let adCantCastLater :=
    match (gDecl.zoneObjects .exile).find? (·.name == "Adeline, Resplendent Cathar") with
    | some o => isErrFca3 (gDecl.apply ⟨0⟩ (.cast o.id))
    | none => false
  offeredAdeline && adEntered && adStaysExiled && adCantCastLater

#guard
  -- 6118 / 6123:
  -- (a) Exiling an MDFC whose front face is legendary MV 2 and back face is a nonlegendary nonland sorcery:
  --     Jodah lets you cast the back face free (6118)!
  -- (b) Library with NO matching legendary nonland card randomizes the whole library back without looping (6123).
  let mdfcCard := fromOracle [
    "Front Legend",
    "{1}{W}",
    "Legendary Creature — Human",
    "2/2",
    "//",
    "Back Bolt",
    "{3}{R}",
    "Sorcery",
    "Back Bolt deals 4 damage to target player."
  ]
  let leg4 := fromOracle ["Four Legend", "{3}{W}", "Legendary Creature — Human", "3/3"]
  let g0 := everyColor (addToHand (addPermanent fcaMain3 jodahTheUnifier ⟨0⟩ ⟨0⟩) leg4 ⟨0⟩) ⟨0⟩ 6
  let g0 := clearLib3 g0 ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 mdfcCard ⟨0⟩) forest ⟨0⟩
  let l4H := handCardNamed g0 ⟨0⟩ "Four Legend"
  let gTrig := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast l4H.id)) ⟨0⟩ .pay)
  let mdfcEx := ((gTrig.zoneObjects .exile).find? (·.name == "Front Legend")).get!
  let gCastBack0 := mustApply gTrig ⟨0⟩ (.castBackFace mdfcEx.id)
  let gCastBack1 := mustApply gCastBack0 ⟨0⟩ (.target (.player ⟨1⟩))
  let gDone := Idle.settle gCastBack1 40
  let backFaceResolved := (gDone.player ⟨1⟩).life == 16 && onBattlefield gDone "Four Legend"
  -- (b) No match in library (3 Forests) -> library restored to size 3, nothing left in exile (6123)!
  let gMiss := everyColor (addToHand (addPermanent fcaMain3 jodahTheUnifier ⟨0⟩ ⟨0⟩) leg4 ⟨0⟩) ⟨0⟩ 6
  let gMiss := clearLib3 gMiss ⟨0⟩
  let gMiss := addToLibraryTop (addToLibraryTop (addToLibraryTop gMiss forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let l4M := handCardNamed gMiss ⟨0⟩ "Four Legend"
  let gMissDone := Idle.settle (mustApply (mustApply gMiss ⟨0⟩ (.cast l4M.id)) ⟨0⟩ .pay) 40
  let libraryRestored := (gMissDone.player ⟨0⟩).library.size == 3 && (gMissDone.zoneObjects .exile).isEmpty
  backFaceResolved && libraryRestored

end Mtg.Engine.FcaRulingTests
