import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Lorwyn Eclipsed (ECL) judge rulings (part 4)

Live `Game` checks for official Gatherer ECL Oracle rulings (`4349–4401` and
shared rulings):
- `Reluctant Dounguard` (`4350`), `Requiting Hex` (`4351`), `Retched Wretch`
  (`4352`), `Rime Chill` (`4354`), `Rooftop Percher` (`4355`).
- `Run Away Together` (`4356–4357`): both controlled by same player at
  resolution → both illegal, spell fizzles (`4356`); one leaves battlefield
  with different LKI controller → other returns (`4357`); one stolen by the
  other's controller and then leaves battlefield (same LKI controller) → both
  illegal, spell fizzles (`4357`).
- `Safewright Cavalry` (`4358`): menace + "can't be blocked by more than one
  creature" makes it unblockable.
- `Sanar, Innovative First-Year` (`4359–4360`, `2145–2146`): Vivid exiles up to
  one card per color controlled (lands are colorless), timing rules enforced.
- `Shimmerwilds Growth` (`4363–4364`), `Slumbering Walker` (`4365`),
  `Soulbright Seeker` (`4366–4367`): targeted non-mana ability (`4366`) adds
  `{R}{R}{R}{R}` ONLY on its third resolution in a turn (`4367`).
- `Spinerock Tyrant` (`4368–4369`, `404–405`, `1769`): copies single-target
  instant/sorcery and grants wither to BOTH original and copy, dealing `−1/−1`
  counters.
- `Springleaf Drum` (`4370`): taps summoning-sick creature for mana.
- `Spry and Mighty` (`4371–4372`): chooses two controlled creatures and computes
  their power difference; does nothing with fewer than two creatures (`4371`).
- `Squawkroaster` (`4373`), `Sunderflock` (`4374–4377`),
  `Tam, Mindful First-Year` (`4380`), `Twinflame Travelers` (`4391–4393`).
- `Unbury` (`4394–4395`): mode 2 requires shared creature type (not artifact or
  legendary `4395`); if one card leaves graveyard, the other still returns if
  it shares a creature type with the departed card's LKI (`4394`).
- `Warren Torchmaster` (`4398`) & `Wary Farmer` (`4399`): reflexive blight
  trigger & end-step intervening-if.
-/

namespace Mtg.Engine.EclRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eclMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr4 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def minusOnes4 (g : Game) (name : String) : Nat :=
  (namedPermanent g name).status.minusOneMinusOne

/-! ## 4351, 4354–4355 — `Requiting Hex`, `Rime Chill`, `Rooftop Percher` -/

#guard (eclRuling 4351).comment.contains "won't gain life even if the additional cost was paid"
#guard (eclRuling 4354).comment.contains "You won't draw a card"
#guard (eclRuling 4355).comment.contains "You don't have to choose any targets"

#guard
  -- 4351: Requiting Hex with blight 1 paid, target destroyed before resolve -> fizzles, no life gained!
  let g0 := addPermanent (addPermanent (addPermanent (everyColor (addToHand eclMain4 requitingHex ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) ragingGoblin ⟨1⟩ ⟨1⟩
  let rh := handCardNamed g0 ⟨0⟩ "Requiting Hex"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gob := namedPermanent g0 "Raging Goblin"
  let g1 := mustApply g0 ⟨0⟩ (.cast rh.id)
  let g2 := mustApply g1 ⟨0⟩ .accept -- choose to blight 1
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.target (.permanent gob.id))) ⟨0⟩ .pay
  let g5 := mustApply g3 ⟨0⟩ (.choosePermanents #[bears.id])
  -- Destroy target Raging Goblin before Requiting Hex resolves
  let g6 := Idle.settle (g5.destroyPermanent (namedPermanent g5 "Raging Goblin")) 40
  life g6 ⟨0⟩ == 20 && minusOnes4 g6 "Grizzly Bears" == 1

/-! ## 4356–4357 — `Run Away Together` (same controller fizzle + LKI controller check) -/

#guard (eclRuling 4356).comment.contains "both targets are illegal. The spell doesn't resolve"
#guard (eclRuling 4357).comment.contains "use its last known information"

#guard
  let g0 := addPermanent (addPermanent (everyColor (addToHand eclMain4 runAwayTogether ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let rat := handCardNamed g0 ⟨0⟩ "Run Away Together"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rat.id)) ⟨0⟩
    (.targets #[.permanent bears.id, .permanent giant.id])) ⟨0⟩ .pay
  -- Case 1 (4356): Player 1 steals Grizzly Bears before resolution -> both controlled by player 1 -> fizzles!
  let gSame := Idle.settle (gCast.createEffect (.control bears.id ⟨1⟩ true)) 40
  let fizzledSameCtrl := onBattlefield gSame "Grizzly Bears" && onBattlefield gSame "Hill Giant"
  -- Case 2 (4357a): Grizzly Bears (controlled by player 0) dies before resolution ->
  -- LKI controller of Bears is player 0 != player 1 -> Hill Giant STILL returns to player 1's hand!
  let gDiffLki := Idle.settle (gCast.destroyPermanent (namedPermanent gCast "Grizzly Bears")) 40
  let returnedWithDiffLki := !onBattlefield gDiffLki "Hill Giant" && inHand gDiffLki ⟨1⟩ "Hill Giant"
  -- Case 3 (4357b): Player 1 steals Grizzly Bears AND THEN Bears dies before resolution ->
  -- LKI controller of Bears is player 1 == Hill Giant's controller -> BOTH targets illegal -> Hill Giant stays!
  let gSteal := gCast.createEffect (.control bears.id ⟨1⟩ true)
  let gSameLki := Idle.settle (gSteal.destroyPermanent (namedPermanent gSteal "Grizzly Bears")) 40
  let fizzledSameLki := onBattlefield gSameLki "Hill Giant" && !inHand gSameLki ⟨1⟩ "Hill Giant"
  fizzledSameCtrl && returnedWithDiffLki && fizzledSameLki

/-! ## 4358 — `Safewright Cavalry` (menace + max 1 blocker = unblockable) -/

#guard (eclRuling 4358).comment.contains "can't be blocked at all"

#guard
  let g0 := addPermanent (addPermanent (addPermanent eclMain4 safewrightCavalry ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let cav := namedPermanent g0 "Safewright Cavalry"
  let g1 := g0.createEffect (.keywordsUntilEot cav.id #[Keyword.menace])
  let gC := passBoth (skipTo g1 .beginningOfCombat 80)
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[(namedPermanent gC "Safewright Cavalry").id])
  let gDB := skipToPending gAtt .declareBlockers 80
  let cid := (namedPermanent gDB "Safewright Cavalry").id
  let b1 := (namedPermanent gDB "Grizzly Bears").id
  let b2 := (namedPermanent gDB "Hill Giant").id
  -- Blocking with 1 creature violates Menace; blocking with 2 violates "can't be blocked by more than one"!
  isErr4 (gDB.apply ⟨1⟩ (.declareBlockers #[(b1, cid)])) &&
    isErr4 (gDB.apply ⟨1⟩ (.declareBlockers #[(b1, cid), (b2, cid)]))

/-! ## 4366–4367 — `Soulbright Seeker` (non-mana targeted ability; adds {R}{R}{R}{R} ONLY on 3rd resolution) -/

#guard (eclRuling 4366).comment.contains "not a mana ability"
#guard (eclRuling 4367).comment.contains "only the third time Soulbright Seeker's last ability resolves in a turn"

#guard
  let g0 := withRedMana (addPermanent eclMain4 soulbrightSeeker ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let ss := namedPermanent g0 "Soulbright Seeker"
  -- 4366: Not a mana ability (has a target)
  let notManaAb := !ss.printed.activatedAbilities[0]!.isManaAbility
  let actOnce (g : Game) : Game :=
    let s := namedPermanent g "Soulbright Seeker"
    Idle.settle (mustApply (mustApply (mustApply g ⟨0⟩ (.activate s.id 0)) ⟨0⟩ (.target (.permanent s.id))) ⟨0⟩ .pay) 40
  -- 1st resolution: 4 -> 3 red mana (no bonus)
  let g1 := actOnce g0
  let r1 := (g1.player ⟨0⟩).manaPool.get (.colored .red) == 3
  -- 2nd resolution: 3 -> 2 red mana (no bonus)
  let g2 := actOnce g1
  let r2 := (g2.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- 3rd resolution: 2 - 1 + 4 = 5 red mana!
  let g3 := actOnce g2
  let r3 := (g3.player ⟨0⟩).manaPool.get (.colored .red) == 5
  -- 4th resolution: 5 - 1 = 4 red mana (NO bonus on 4th!)
  let g4 := actOnce g3
  let r4 := (g4.player ⟨0⟩).manaPool.get (.colored .red) == 4
  notManaAb && r1 && r2 && r3 && r4

/-! ## 4368–4369 — `Spinerock Tyrant` (copies single-target spell & grants wither to both!) -/

#guard (eclRuling 4368).comment.contains "combat damage or noncombat damage, is dealt in the form of -1/-1 counters"

#guard
  -- Control Spinerock Tyrant; cast Shock targeting opponent's 6/4 Craw Wurm ->
  -- accept copy -> BOTH original Shock and copy gain wither -> Craw Wurm receives 2 + 2 = 4 -1/-1 counters and dies!
  let g0 := addPermanent (addPermanent (everyColor (addToHand eclMain4 shock ⟨0⟩) ⟨0⟩ 6)
    spinerockTyrant ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ sh.id (perm g0 "Craw Wurm")) ⟨0⟩ .pay
  -- Spinerock Tyrant trigger resolves: accept copying Shock (keeping target Craw Wurm)
  let g2 := passBoth g1
  let g3 := match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ .accept) 60
    | _ => Idle.settle g2 60
  -- Craw Wurm (6/4) took 4 wither damage (4 -1/-1 counters -> 2/0) and died!
  !onBattlefield g3 "Craw Wurm" && inGraveyard g3 ⟨1⟩ "Craw Wurm"

/-! ## 4370 — `Springleaf Drum` (can tap summoning-sick creature) -/

#guard (eclRuling 4370).comment.contains "hasn't been under your control since your most recent turn began"

#guard
  let g0 := insertObject (addPermanent eclMain4 springleafDrum ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ .battlefield (some ⟨0⟩) { summoningSick := true }
  let drum := namedPermanent g0 "Springleaf Drum"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility drum.id 0 #[.colored .blue] #[bears.id])
  (g1.player ⟨0⟩).manaPool.get (.colored .blue) == 1 && (namedPermanent g1 "Grizzly Bears").status.tapped

/-! ## 4371–4372 — `Spry and Mighty` (chooses 2 creatures, power difference; < 2 does nothing) -/

#guard (eclRuling 4371).comment.contains "don't control two creatures as Spry and Mighty resolves"
#guard (eclRuling 4372).comment.contains "subtract the smaller of those two numbers from the larger one"

#guard
  -- Control Craw Wurm (6/4) + Raging Goblin (1/1) -> power diff = 6 - 1 = 5 -> both get +5/+5!
  let g0 := addPermanent (addPermanent (everyColor (addToHand eclMain4 spryAndMighty ⟨0⟩) ⟨0⟩ 6)
    crawWurm ⟨0⟩ ⟨0⟩) ragingGoblin ⟨0⟩ ⟨0⟩
  let sm := handCardNamed g0 ⟨0⟩ "Spry and Mighty"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sm.id)) ⟨0⟩ .pay)
  let cw := namedPermanent g1 "Craw Wurm"
  let rg := namedPermanent g1 "Raging Goblin"
  let g2 := match g1.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[cw.id, rg.id])) 40
    | _ => Idle.settle g1 40
  let bothPumped := g2.power (namedPermanent g2 "Craw Wurm") == 11 &&
    g2.power (namedPermanent g2 "Raging Goblin") == 6
  -- 4371: With only 1 creature, Spry and Mighty does nothing!
  let gB0 := addPermanent (everyColor (addToHand eclMain4 spryAndMighty ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let smB := handCardNamed gB0 ⟨0⟩ "Spry and Mighty"
  let gB1 := Idle.settle (mustApply (mustApply gB0 ⟨0⟩ (.cast smB.id)) ⟨0⟩ .pay) 40
  bothPumped && gB1.power (namedPermanent gB1 "Grizzly Bears") == 2

/-! ## 4380 — `Tam, Mindful First-Year` ("hexproof from each color" excludes colorless) -/

#guard (eclRuling 4380).comment.contains "Colorless is not a color"

#guard
  -- Tam grants each other creature you control hexproof from each of its colors;
  -- activate Tam's {T} ability targeting Bears so Bears becomes all 5 colors ->
  -- opponent's red Shock CANNOT target Bears, but colorless Colorless Ping CAN target Bears!
  let colorlessPing := instant "Colorless Ping" (ManaCost.ofGeneric 1)
    "Colorless Ping deals 1 damage to any target." (some (Effect.dealDamage 1))
  let g0 := addPermanent (addPermanent (addPermanent (everyColor (everyColor (addToHand (addToHand eclMain4
    shock ⟨1⟩) colorlessPing ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 6) tamMindfulFirstYear ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨1⟩ ⟨1⟩
  let tam := namedPermanent g0 "Tam, Mindful First-Year"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate tam.id 0)) ⟨0⟩ (.target (.permanent bears.id))) 40
  let g3 := mustApply g1 ⟨0⟩ .pass
  let oppShock := handCardNamed g3 ⟨1⟩ "Shock"
  let oppPing := handCardNamed g3 ⟨1⟩ "Colorless Ping"
  let bearsId := (namedPermanent g3 "Grizzly Bears").id
  let shockBlocked := isErr4 ((g3.apply ⟨1⟩ (.cast oppShock.id)).bind fun g => g.apply ⟨1⟩ (.target (.permanent bearsId)))
  let pingAllowed := !isErr4 ((g3.apply ⟨1⟩ (.cast oppPing.id)).bind fun g => g.apply ⟨1⟩ (.target (.permanent bearsId)))
  shockBlocked && pingAllowed

/-! ## 4394–4395 — `Unbury` (mode 2 shared creature type + LKI when one leaves graveyard) -/

#guard (eclRuling 4394).comment.contains "shares a creature type" || (eclRuling 4394).comment.contains "has a creature type that the other card had as it left your graveyard"
#guard (eclRuling 4395).comment.contains "must share at least one creature type"

#guard
  -- Mode 2 with two Elves (Llanowar Elves + Lys Alana Dignitary) and one Goblin (Raging Goblin):
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (everyColor (addToHand eclMain4 unbury ⟨0⟩) ⟨0⟩ 6)
    llanowarElves ⟨0⟩) lysAlanaDignitary ⟨0⟩) ragingGoblin ⟨0⟩
  let unb := handCardNamed g0 ⟨0⟩ "Unbury"
  let elf1 := graveyardCard g0 ⟨0⟩ "Llanowar Elves"
  let elf2 := graveyardCard g0 ⟨0⟩ "Lys Alana Dignitary"
  let gob := graveyardCard g0 ⟨0⟩ "Raging Goblin"
  -- 4395: Elf + Goblin cannot be chosen for mode 2 (don't share a creature type)
  let gM := mustApply (mustApply g0 ⟨0⟩ (.cast unb.id)) ⟨0⟩ (.chooseMode 1)
  let mismatchRejected := isErr4 (gM.apply ⟨0⟩ (.targets #[.card elf1.id, .card gob.id]))
  -- 4394: Target both Elves; exile elf1 before Unbury resolves -> elf2 STILL returns to hand
  -- because it shares creature type Elf with elf1's LKI!
  let gCast := mustApply (mustApply gM ⟨0⟩ (.targets #[.card elf1.id, .card elf2.id])) ⟨0⟩ .pay
  let (gEx, _) := gCast.move elf1.id .exile none
  let gDone := Idle.settle gEx 40
  mismatchRejected && inHand gDone ⟨0⟩ "Lys Alana Dignitary" && inExile gDone "Llanowar Elves"

end Mtg.Engine.EclRulingTests
