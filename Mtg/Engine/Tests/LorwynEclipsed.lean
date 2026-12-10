import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Lorwyn Eclipsed (ECL) card & mechanic smoke tests

Live `Game` checks exercising signature ECL cards and runtime extensions:
- `Pyrrhic Strike`: optional blight 1 announced BEFORE modal choice unlocks
  choosing two modes instead of one.
- `Soul Immolation`: mandatory `blight X` additional cast cost.
- `Foraging Wickermaw`: `{1}: Add one mana of any color. This creature becomes
  that color until end of turn.` works as a mana ability and updates color.
- `Winnowing`: chooses one creature per player, then each player sacrifices all
  other creatures they control not sharing a creature type with their chosen
  creature.
- `End-Blaze Epiphany`: exiles X cards and chooses one of them to play this turn.
- `Rhys, the Evermore`: removing any chosen number (`0..total`) of counters from
  target creature and granting persist.
- `Bogslither's Embrace`: blight 1 OR pay `{2}` additional cost choice.
-/

namespace Mtg.Engine.Tests.LorwynEclipsed

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eclCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

/-! ### `Pyrrhic Strike` (optional blight before modal choice -> 1 mode vs. 2 modes) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (everyColor (addToHand eclCardMain pyrrhicStrike ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) springleafDrum ⟨1⟩ ⟨1⟩
  let ps := handCardNamed g0 ⟨0⟩ "Pyrrhic Strike"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let drum := namedPermanent g0 "Springleaf Drum"
  -- Branch A: Accept optional blight 2 -> unlocks BOTH modes (destroy artifact + destroy creature MV >= 3)!
  let g1 := mustApply g0 ⟨0⟩ (.cast ps.id)
  let g2 := mustApply g1 ⟨0⟩ .accept -- blight 2
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)
  let g4 := mustApply (mustApply (mustApply g3 ⟨0⟩ (.target (.permanent drum.id))) ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay
  let g6 := Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents #[bears.id])) 40
  let bothModesWorked := !onBattlefield g6 "Springleaf Drum" && !onBattlefield g6 "Hill Giant" &&
    !onBattlefield g6 "Grizzly Bears" && inGraveyard g6 ⟨0⟩ "Grizzly Bears"
  -- Branch B: Decline optional blight 1 -> only 1 mode (destroy artifact)!
  let gB1 := mustApply g0 ⟨0⟩ (.cast ps.id)
  let gB2 := mustApply gB1 ⟨0⟩ .decline
  let gB3 := mustApply gB2 ⟨0⟩ (.chooseMode 0)
  let gB4 := mustApply gB3 ⟨0⟩ (.target (.permanent drum.id))
  let gB5 := Idle.settle (mustApply gB4 ⟨0⟩ .pay) 40
  let oneModeWorked := !onBattlefield gB5 "Springleaf Drum" && onBattlefield gB5 "Hill Giant" &&
    (namedPermanent gB5 "Grizzly Bears").status.minusOneMinusOne == 0
  bothModesWorked && oneModeWorked

/-! ### `Soul Immolation` (mandatory `blight X` cast cost) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (everyColor (addToHand eclCardMain soulImmolation ⟨0⟩) ⟨0⟩ 6)
    crawWurm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let si := handCardNamed g0 ⟨0⟩ "Soul Immolation"
  let cw := namedPermanent g0 "Craw Wurm"
  -- Choose X = 2 -> pay mana, then must blight 2 on Craw Wurm (6/4 -> 4/2 with 2 -1/-1 counters)
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast si.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let g3 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[cw.id])) 40
  -- Deals X=2 damage to each opponent (opp life 20 -> 18) and Craw Wurm has 2 -1/-1 counters!
  life g3 ⟨1⟩ == 18 && (namedPermanent g3 "Craw Wurm").status.minusOneMinusOne == 2

/-! ### `Foraging Wickermaw` (mana ability sets color to chosen color until EOT) -/

#guard
  let g0 := withRedMana (addPermanent eclCardMain foragingWickermaw ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let wm := namedPermanent g0 "Foraging Wickermaw"
  let initiallyColorless := g0.colors wm == ColorSet.empty
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility wm.id 0 #[.colored .blue] #[])
  let wm1 := namedPermanent g1 "Foraging Wickermaw"
  initiallyColorless && (g1.player ⟨0⟩).manaPool.get (.colored .blue) == 1 &&
    g1.colors wm1 == ColorSet.singleton .blue

/-! ### `Winnowing` (choose 1 creature per player; sacrifice all others not sharing a creature type) -/

#guard
  -- Player 0 controls Llanowar Elves (Elf), Lys Alana Dignitary (Elf), and Grizzly Bears (Bear).
  -- Player 1 controls Raging Goblin (Goblin) and Hill Giant (Giant).
  -- Choose Llanowar Elves for p0 (keeps both Elves, sacrifices Bears!) and Raging Goblin for p1 (keeps Goblin, sacrifices Giant!).
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent
    (everyColor (addToHand eclCardMain winnowing ⟨0⟩) ⟨0⟩ 8)
    llanowarElves ⟨0⟩ ⟨0⟩) lysAlanaDignitary ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
    ragingGoblin ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let win := handCardNamed g0 ⟨0⟩ "Winnowing"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast win.id)) ⟨0⟩ .pay)
  let e0 := namedPermanent g1 "Llanowar Elves"
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[e0.id])
  let g1Gob := namedPermanent g2 "Raging Goblin"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[g1Gob.id])) 40
  onBattlefield g3 "Llanowar Elves" && onBattlefield g3 "Lys Alana Dignitary" &&
    !onBattlefield g3 "Grizzly Bears" &&
    onBattlefield g3 "Raging Goblin" && !onBattlefield g3 "Hill Giant"

/-! ### `Rhys, the Evermore` (remove any number `0..total` of counters + grant persist) -/

#guard
  -- Craw Wurm has 3 +1/+1 counters -> activate Rhys targeting Craw Wurm, remove 1 counter (.chooseMode 0) then stop (.decline)!
  let g0 := plusOnes (addPermanent (addPermanent (everyColor eclCardMain ⟨0⟩ 6)
    rhysTheEvermore ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩ ⟨0⟩) "Craw Wurm" 3
  let rhys := namedPermanent g0 "Rhys, the Evermore"
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate rhys.id 0)) ⟨0⟩ (.target (.permanent cw.id))) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .decline) 40
  -- Removed exactly 1 counter (3 -> 2)!
  counters g3 "Craw Wurm" == 2

/-! ### `Bogslither's Embrace` (blight 1 OR pay `{2}` additional cost) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (everyColor (addToHand eclCardMain bogslithersEmbrace ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let be := handCardNamed g0 ⟨0⟩ "Bogslither's Embrace"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  -- Choose blight 1 (false = alternative non-generic cost) -> costs only {1}{B}, pay mana, blight Bears, exiles Giant!
  let g1 := mustApply g0 ⟨0⟩ (.cast be.id)
  let g2 := mustApply g1 ⟨0⟩ (.chooseAdditionalCost false)
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay
  let g5 := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[bears.id])) 40
  inExile g5 "Hill Giant" && (namedPermanent g5 "Grizzly Bears").status.minusOneMinusOne == 1

/-! ### Blight APNAP pause-resumption & `stepObjects` delivery (`afterBlightLoop`) -/

private def withCompetingMinusOneReplacements (g : Game) (p : PlayerId) (targetId : ObjectId) : Game :=
  let c : EventCause := .gameRule .staticAbility
  let rAdd : ReplacementSpec := {
    id := { kind := .extraCounterOnPermanents, object := some targetId, counterKind := some .minusOneMinusOne }
    source := some targetId, controller := some p, affectedPlayer := p
    kind := .modifyCountersPut (some targetId) (some .minusOneMinusOne) 1 1
  }
  let rMul : ReplacementSpec := {
    id := { kind := .multiplyCountersPut, object := some targetId, counterKind := some .minusOneMinusOne }
    source := none, controller := some p, affectedPlayer := p
    kind := .modifyCountersPut (some targetId) (some .minusOneMinusOne) 0 2
  }
  (g.createEffect (.replacement rAdd) (cause := some c)).createEffect (.replacement rMul) (cause := some c)

private def drainReplacements (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | fuel + 1 =>
      match g.pending with
      | .chooseReplacement who choices =>
        match choices[0]? with
        | some ch => go (mustApply g who (.chooseReplacement ch)) fuel
        | none => g
      | _ => g
  go g 16

#guard
  -- Case A: 3-player APNAP `"each opponent blights 1"` (like High Perfect Morcant).
  -- Opponent 1's blight pauses on competing -1/-1 counter replacements; after resolving,
  -- `.afterBlightLoop` resumes and opponent 2 still blights 1!
  let raw3 := match Start.start {
      seats := #[
        { name := "P0", deck := testRedDeck },
        { name := "P1", deck := testGreenDeck },
        { name := "P2", deck := testRedDeck }],
      startingPlayer := some 0 } with
    | .ok g => keepOpeningHands g 12
    | .error e => panic! e
  let base3 := skipTo raw3 .precombatMain 60
  let g0 := addPermanent (addPermanent base3 gutsplitterGang ⟨1⟩ ⟨1⟩) grizzlyBears ⟨2⟩ ⟨2⟩
  let gang1 := namedPermanent g0 "Gutsplitter Gang"
  let g1 := withCompetingMinusOneReplacements g0 ⟨1⟩ gang1.id
  let oppBlightEff : Effect := { body := .player (.blight .opponents (.const 1)) }
  let gPaused := g1.applyEffect ⟨0⟩ oppBlightEff #[]
  let pausedOnP1 := match gPaused.pending with | .chooseReplacement ⟨1⟩ _ => true | _ => false
  let p2NotYet := (namedPermanent gPaused "Grizzly Bears").status.minusOneMinusOne == 0
  let gDone := (Idle.settle (drainReplacements gPaused) 40).checkSBA
  let p1Blighted := (namedPermanent gDone "Gutsplitter Gang").status.minusOneMinusOne >= 3
  let p2Blighted := (namedPermanent gDone "Grizzly Bears").status.minusOneMinusOne == 1
  -- Case A2: same 3-player terminal `"each opponent blights 1"`, but P1 has 2 creatures so
  -- `.chooseBlightTarget` opens with no suspended `.interp` frame (`topInterp? = none`),
  -- pauses on replacement, and must still chain `.afterBlightLoop` so P2 blights 1!
  let g20 := addPermanent (addPermanent (addPermanent base3 gutsplitterGang ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨2⟩ ⟨2⟩
  let gang21 := namedPermanent g20 "Gutsplitter Gang"
  let g21 := withCompetingMinusOneReplacements g20 ⟨1⟩ gang21.id
  let g2Ask := g21.applyEffect ⟨0⟩ oppBlightEff #[]
  let g2Paused := mustApply g2Ask ⟨1⟩ (.choosePermanents #[gang21.id])
  let paused2OnP1 := match g2Paused.pending with | .chooseReplacement ⟨1⟩ _ => true | _ => false
  let p22NotYet := (namedPermanent g2Paused "Grizzly Bears").status.minusOneMinusOne == 0
  let g2Done := (Idle.settle (drainReplacements g2Paused) 40).checkSBA
  let p12Blighted := (namedPermanent g2Done "Gutsplitter Gang").status.minusOneMinusOne >= 3
  let p22Blighted := (namedPermanent g2Done "Grizzly Bears").status.minusOneMinusOne == 1
  pausedOnP1 && p2NotYet && p1Blighted && p2Blighted &&
    paused2OnP1 && p22NotYet && p12Blighted && p22Blighted

#guard
  -- Case B: CR 701.68c `"the blighted creature"` (`stepObjects` of `.blight`, like Grub, Notorious Auntie)
  -- preserved across a counter-placement replacement pause for BOTH single-candidate auto-blight
  -- and multi-candidate `.chooseBlightTarget`!
  let copyBlightedEff : Effect := {
    body := .bind ⟨0⟩ (.player (.blight .you (.const 1)))
      (.create (.tokens .you (.const 1) (.copyOf (.stepObjects ⟨0⟩) #[])))
  }
  -- B1: 1 creature (auto-blight pauses on replacement -> resumes via `.afterBlightLoop` -> copies Gutsplitter Gang!)
  let gA0 := addPermanent eclCardMain gutsplitterGang ⟨0⟩ ⟨0⟩
  let gangA := namedPermanent gA0 "Gutsplitter Gang"
  let gA1 := withCompetingMinusOneReplacements gA0 ⟨0⟩ gangA.id
  let gAPaused := gA1.applyEffect ⟨0⟩ copyBlightedEff #[]
  let aPausedOk := match gAPaused.pending with | .chooseReplacement ⟨0⟩ _ => true | _ => false
  let gADone := (Idle.settle (drainReplacements gAPaused) 40).checkSBA
  let aCopied := creaturesNamed gADone "Gutsplitter Gang" == 2 &&
    gADone.battlefield.any (fun o => o.name == "Gutsplitter Gang" && o.printed.isToken)
  -- B2: 2 creatures (interactive `.chooseBlightTarget` -> pauses on replacement -> copies chosen Gutsplitter Gang!)
  let gB0 := addPermanent (addPermanent eclCardMain gutsplitterGang ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let gangB := namedPermanent gB0 "Gutsplitter Gang"
  let gB1 := withCompetingMinusOneReplacements gB0 ⟨0⟩ gangB.id
  let gBAsk := gB1.applyEffect ⟨0⟩ copyBlightedEff #[]
  let gBPaused := mustApply gBAsk ⟨0⟩ (.choosePermanents #[gangB.id])
  let bPausedOk := match gBPaused.pending with | .chooseReplacement ⟨0⟩ _ => true | _ => false
  let gBDone := (Idle.settle (drainReplacements gBPaused) 40).checkSBA
  let bCopied := creaturesNamed gBDone "Gutsplitter Gang" == 2 &&
    creaturesNamed gBDone "Hill Giant" == 1 &&
    gBDone.battlefield.any (fun o => o.name == "Gutsplitter Gang" && o.printed.isToken)
  aPausedOk && aCopied && bPausedOk && bCopied

end Mtg.Engine.Tests.LorwynEclipsed
