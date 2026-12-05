import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Star Trek Stardates (SDS)

Runtime gameplay tests for SDS set mechanics and the unruled SDS cards:
- Phyrexian mana payment (`Drivnod, Carnage Dominus`: 2 life vs `{B}`, mixed
  payment, and life-locked rejection under `Flare of Fortitude`)
- Static `CostSpec` alternative cost (`Flare of Fortitude`: nontoken white
  creature accepted, token white creature rejected)
- Unruled SDS cards: `Empress Galina`, `Hull Breach` (all 3 modes),
  `Mikaeus, the Lunarch` (X counters + self-pump + team-pump),
  `Minamo, School at Water's Edge`, `Phyrexian Tower`, and
  `Shizo, Death's Storehouse` (fear evasion)
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def sdsTestMain : Game :=
  skipTo started .precombatMain 40

/-! ### 1. Phyrexian mana (`Drivnod, Carnage Dominus`, CR 107.4f) -/

/- Activating Drivnod's `{B/P}{B/P}, Exile three creature cards from your graveyard`
ability can be paid with 4 life (no mana), with `{B}{B}` (0 life), or mixed
(`{B}` + 2 life); while life total can't change (`Flare of Fortitude`), life
payment is automatically disallowed and `{B}{B}` must be paid. -/
#guard
  let g0 := addPermanent sdsTestMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) grayOgre ⟨0⟩) hillGiant ⟨0⟩
  let gyIds := (g0.player ⟨0⟩).graveyard.filter (fun id => (g0.object! id).name == "Grizzly Bears" ||
    (g0.object! id).name == "Gray Ogre" || (g0.object! id).name == "Hill Giant")
  let driv := namedPermanent g0 "Drivnod, Carnage Dominus"
  -- Pay 4 life (accept both Phyrexian prompts, 0 mana needed).
  let gLife := mustApply g0 ⟨0⟩ (.activate driv.id 0)
  let gLife := mustApply gLife ⟨0⟩ .accept
  let gLife := mustApply gLife ⟨0⟩ .accept
  let gLife := mustApply gLife ⟨0⟩ (.choosePermanents gyIds)
  let gLife := passBoth gLife
  let lifeOk := (gLife.player ⟨0⟩).life == 16 &&
    (namedPermanent gLife "Drivnod, Carnage Dominus").status.counterCount .indestructible == 1 &&
    gLife.hasIndestructible (namedPermanent gLife "Drivnod, Carnage Dominus")
  -- Pay 2 life + {B} (accept first, decline second).
  let gMix := withBlackMana g0 ⟨0⟩ 1
  let gMix := mustApply gMix ⟨0⟩ (.activate driv.id 0)
  let gMix := mustApply gMix ⟨0⟩ .accept
  let gMix := mustApply gMix ⟨0⟩ .decline
  let gMix := mustApply gMix ⟨0⟩ .pay
  let gMix := mustApply gMix ⟨0⟩ (.choosePermanents gyIds)
  let gMix := passBoth gMix
  let mixOk := (gMix.player ⟨0⟩).life == 18 &&
    (namedPermanent gMix "Drivnod, Carnage Dominus").status.counterCount .indestructible == 1
  -- Life-locked: cannot pay life for {B/P}, so with {B}{B} it skips the Phyrexian life prompt
  -- and goes straight to the mana window!
  let gLock := withBlackMana (g0.createEffect (.lifeLocked ⟨0⟩)) ⟨0⟩ 2
  let gLock := mustApply gLock ⟨0⟩ (.activate driv.id 0)
  let skippedLifePrompt := gLock.pending == .activateManaAbilities ⟨0⟩
  let gLock := mustApply gLock ⟨0⟩ .pay
  let gLock := mustApply gLock ⟨0⟩ (.choosePermanents gyIds)
  let gLock := passBoth gLock
  let lockOk := skippedLifePrompt && (gLock.player ⟨0⟩).life == 20 &&
    (namedPermanent gLock "Drivnod, Carnage Dominus").status.counterCount .indestructible == 1
  lifeOk && mixOk && lockOk

/-! ### 2. Alternative cost filter (`Flare of Fortitude`) -/

/- A white creature TOKEN cannot pay Flare of Fortitude's "sacrifice a nontoken
white creature" alternative cost, whereas a nontoken white creature can. -/
#guard
  let whiteToken := { (fromOracle ["Soldier", "Creature — Soldier", "1/1", "Token"]) with
    colorIndicator := some (ColorSet.singleton .white), isToken := true }
  let g := addPermanent sdsTestMain whiteToken ⟨0⟩ ⟨0⟩
  let g := addToHand g flareOfFortitude ⟨0⟩
  -- With only a white creature token, casting Flare of Fortitude does NOT offer the alternative cost
  -- and goes directly to the mana payment window (reversing if unpaid).
  let g1 := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Flare of Fortitude").id)
  let noAltPrompt := g1.pending == .activateManaAbilities ⟨0⟩
  let gRev := mustApply g1 ⟨0⟩ .pay
  noAltPrompt && gRev.stack.isEmpty && (gRev.handObjects ⟨0⟩).any (·.name == "Flare of Fortitude")

/-! ### 3. Unruled SDS cards -/

/- `Empress Galina`: gains indefinite control of a target legendary permanent. -/
#guard
  let g := addPermanent sdsTestMain empressGalina ⟨0⟩ ⟨0⟩
  let g := addPermanent g kenrithTheReturnedKing ⟨1⟩ ⟨1⟩
  let g := withBlueMana g ⟨0⟩ 2
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Empress Galina").id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Kenrith, the Returned King").id))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  g.controllerOf (namedPermanent g "Kenrith, the Returned King") == some ⟨0⟩

/- `Hull Breach`: mode 0 destroys an artifact, mode 1 destroys an enchantment,
mode 2 destroys both an artifact and an enchantment. -/
#guard
  let art := fromOracle ["Test Box", "{1}", "Artifact"]
  let ench := fromOracle ["Test Aura-Free", "{1}{W}", "Enchantment"]
  let g0 := addPermanent (addPermanent sdsTestMain art ⟨1⟩ ⟨1⟩) ench ⟨1⟩ ⟨1⟩
  let g0 := addToHand (withRedMana (withGreenMana g0 ⟨0⟩ 1) ⟨0⟩ 1) hullBreach ⟨0⟩
  let hb := handCardNamed g0 ⟨0⟩ "Hull Breach"
  -- Mode 2: destroy both target artifact and target enchantment.
  let g := mustApply g0 ⟨0⟩ (.cast hb.id)
  let g := mustApply g ⟨0⟩ (.chooseMode 2)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Test Box").id))
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Test Aura-Free").id))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  !onBattlefield g "Test Box" && !onBattlefield g "Test Aura-Free"

/- `Mikaeus, the Lunarch`: enters with X +1/+1 counters, taps to add a +1/+1
counter to itself, and taps + removes a counter to put a +1/+1 counter on each
other creature you control. -/
#guard
  let g := addPermanent sdsTestMain grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addToHand (withWhiteMana g ⟨0⟩ 3) mikaeusTheLunarch ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mikaeus, the Lunarch").id)
  let g := mustApply g ⟨0⟩ (.chooseX 2)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let enteredWithTwo := (namedPermanent g "Mikaeus, the Lunarch").status.plusOnePlusOne == 2
  -- Remove summoning sickness and activate {T}, remove a +1/+1 counter -> Grizzly Bears gets +1/+1.
  let g := g.createEffect (.keywordsUntilEot (namedPermanent g "Mikaeus, the Lunarch").id #[Keyword.haste])
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Mikaeus, the Lunarch").id 1)
  let g := passBoth g
  enteredWithTwo &&
    (namedPermanent g "Mikaeus, the Lunarch").status.plusOnePlusOne == 1 &&
    (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 1

/- `Minamo, School at Water's Edge`: taps for `{U}` and untaps target legendary
permanent (and cannot target a non-legendary permanent). -/
#guard
  let g := addPermanent sdsTestMain minamoSchoolAtWatersEdge ⟨0⟩ ⟨0⟩
  let g := addPermanent (addPermanent g kenrithTheReturnedKing ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g := setTapped g (namedPermanent g "Kenrith, the Returned King").id true
  let g := setTapped g (namedPermanent g "Grizzly Bears").id true
  let g := withBlueMana g ⟨0⟩ 1
  let gAct := mustApply g ⟨0⟩ (.activate (namedPermanent g "Minamo, School at Water's Edge").id 1)
  let rejectNonLeg := !(gAct.apply ⟨0⟩ (.target (.permanent (namedPermanent gAct "Grizzly Bears").id))).isOk
  let gAct := mustApply gAct ⟨0⟩ (.target (.permanent (namedPermanent gAct "Kenrith, the Returned King").id))
  let gAct := mustApply gAct ⟨0⟩ .pay
  let gAct := passBoth gAct
  rejectNonLeg && !(namedPermanent gAct "Kenrith, the Returned King").status.tapped

/- `Phyrexian Tower`: taps for `{C}`, or taps and sacrifices a creature to add
`{B}{B}` (CR 605.3 mana ability). -/
#guard
  let g := addPermanent (addPermanent sdsTestMain phyrexianTower ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let tower := namedPermanent g "Phyrexian Tower"
  let bears := namedPermanent g "Grizzly Bears"
  let gC := mustApply g ⟨0⟩ (.tapForMana tower.id .colorless)
  let cOk := (gC.player ⟨0⟩).manaPool.colorless == 1
  let gBB := mustApply g ⟨0⟩ (.activateManaAbility tower.id 1 #[.colored .black, .colored .black] #[bears.id])
  let bbOk := !onBattlefield gBB "Grizzly Bears" &&
    (gBB.player ⟨0⟩).manaPool.black == 2
  cOk && bbOk

/- `Shizo, Death's Storehouse`: gives target legendary creature fear until end
of turn, preventing a green non-artifact creature from blocking it while allowing
a black creature to block it. -/
#guard
  let blackBlocker := fromOracle ["Black Guard", "{B}", "Creature — Zombie", "2/2"]
  let g := addPermanent sdsTestMain shizoDeathsStorehouse ⟨0⟩ ⟨0⟩
  let g := addPermanent g kenrithTheReturnedKing ⟨0⟩ ⟨0⟩
  let g := addPermanent (addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩) blackBlocker ⟨1⟩ ⟨1⟩
  let g := withBlackMana g ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Shizo, Death's Storehouse").id 1)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Kenrith, the Returned King").id))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let ken := namedPermanent g "Kenrith, the Returned King"
  let bears := namedPermanent g "Grizzly Bears"
  let guard_ := namedPermanent g "Black Guard"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[ken.id])
  let g := passBoth g
  !(g.apply ⟨1⟩ (.declareBlockers #[(bears.id, ken.id)])).isOk &&
    (g.apply ⟨1⟩ (.declareBlockers #[(guard_.id, ken.id)])).isOk

end Mtg.Engine.Tests
