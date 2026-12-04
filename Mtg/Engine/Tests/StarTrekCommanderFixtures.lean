import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Tests.Common

/-!
# `#guard`-Free Star Trek Commander (TRC) Fixtures (`Mtg.Engine.Tests.StarTrekCommanderFixtures`)

Shared Star Trek Commander game-state fixtures extracted from
`Mtg.Engine.Tests.StarTrekCommander` so `TrcOracleTests2` and
`Tests.StarTrekCommander` elaborate in parallel without sibling `#guard`-bearing
imports.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

def trcMain : Game :=
  skipTo started .precombatMain 40

def trcNextUpkeep (g : Game) : Game :=
  passBoth (skipTo g .end 40)

/-- Casting *World at War* from hand exiles it as it resolves instead of putting it
into its owner's graveyard, schedules an additional combat + main phase after the
first postcombat main phase, and untaps all creatures that attacked this turn at the
beginning of that extra combat. -/
def trcWorldAtWarFlow : Game × Game × Game × Game :=
  let g := addPermanent trcMain grayOgre ⟨0⟩ ⟨0⟩
  let g := insertObject g worldAtWar ⟨0⟩ (.hand ⟨0⟩) none
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[ogre.id])
  let g := withRedMana (skipTo g .postcombatMain 40) ⟨0⟩ 5
  let waw := (g.objects.find? (fun o => o.name == "World at War" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast waw.id)
  let g := mustApply g ⟨0⟩ .pay
  let gAfterResolve := passBoth g
  let gExtraCombat := passBoth gAfterResolve
  let gExtraMain := skipTo gExtraCombat .postcombatMain 40
  let gOppTurn := trcNextUpkeep gExtraMain
  let gMyNextUpkeep := trcNextUpkeep gOppTurn
  (gAfterResolve, gExtraCombat, gExtraMain, gMyNextUpkeep)

/-- Exerting *Combat Celebrant* as it attacks untaps all other creatures you control,
schedules an extra combat phase (with NO main phase in between), and causes Combat
Celebrant not to untap during your next untap step. -/
def trcCombatCelebrantFlow : Game × Game × Game :=
  let g := addPermanent trcMain combatCelebrant ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let ogre := namedPermanent g "Gray Ogre"
  let g := setTapped g ogre.id true
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let cc := namedPermanent g "Combat Celebrant"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[cc.id] (exert := #[cc.id]))
  let gAfterTrig := passBoth g
  let gExtraCombat := passBoth (skipTo gAfterTrig .endOfCombat 40)
  let gOppTurn := trcNextUpkeep gAfterTrig
  let gMyNextUpkeep := trcNextUpkeep gOppTurn
  (gAfterTrig, gExtraCombat, gMyNextUpkeep)

/-- *Promise of Loyalty* puts a vow counter on a creature each player controls and
sacrifices the rest; a creature with a vow counter can't attack you while it has one. -/
def trcPromiseOfLoyalty : Game :=
  let g := addPermanent trcMain grayOgre ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := insertObject g promiseOfLoyalty ⟨0⟩ (.hand ⟨0⟩) none
  let g := withWhiteMana g ⟨0⟩ 5
  let pol := (g.objects.find? (fun o => o.name == "Promise of Loyalty")).get!
  let g := mustApply g ⟨0⟩ (.cast pol.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨1⟩ (.choosePermanents #[ogre.id])
  passBoth (skipTo (trcNextUpkeep g) .beginningOfCombat 40)

end Mtg.Engine.Tests
