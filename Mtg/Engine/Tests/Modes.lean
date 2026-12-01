import Mtg.Engine.Tests.Builders
import Mtg.Engine.Fixture

/-!
# Unified modal triggers (`Instruction.chooseModes`)

Alliance chooses one unused mode this turn. Gollum chooses one unused mode
for the source's lifetime. Chosen up-to-X modes resolve in printed order.
-/

namespace Mtg.Engine.ModeTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opponent : PlayerId := ⟨1⟩

def ally : CardDef :=
  creature "Test Ally" (ManaCost.ofGeneric 1) #[.elf] 1 1

def allyOf (g : Game) : GameObject :=
  match g.battlefield.find? (·.name == "Test Ally") with
  | some o => o
  | none => panic! "missing Test Ally"

def handSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).hand.size

def modeStep (g : Game) (ab : TriggeredAbility)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[]) : Game :=
  g.applyTriggeredAbility caster ab sourceId targets

def withModes (modes : Array Nat) : Game :=
  let g := addPermanent afterDraw ally caster caster
  let src := allyOf g
  modes.foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber src.id m (lifetime := true))) g

def allianceModes : TriggeredAbility :=
  .onAnotherCreatureYouControlEntersAlliance

def gollumModes : TriggeredAbility :=
  .onOpponentCastsChosenParityModes

def upToXModes : TriggeredAbility :=
  .onEnter Effect.enterChooseUpToXModes

/- The printed modal abilities carry unified `Instruction.chooseModes` bodies and preserve their phrases. -/
#guard TriggeredAbility.onAnotherCreatureYouControlEntersAlliance.isModal
#guard TriggeredAbility.onOpponentCastsChosenParityModes.isModal
#guard (TriggeredAbility.onEnter Effect.enterChooseUpToXModes).isModal
#guard (TriggeredAbility.onStep Effect.stepHydeChoose).isModal

#guard (toString allianceModes).contains
  "choose one that hasn't been chosen this turn — • Add {G}{G}{G}. • Put a +1/+1 counter on each creature you control. • Scry 2. Draw a card."
#guard (toString gollumModes).contains
  "choose one that hasn't been chosen — • Put a +1/+1 counter on this permanent. • Each opponent loses 2 life. You gain 2 life. • Draw a card."
#guard (toString upToXModes).contains "choose up to X"
#guard (toString (TriggeredAbility.onStep Effect.stepHydeChoose)).contains
  "Put a +1/+1 counter on this permanent."

/- Alliance offers the modes still unused this turn. All three chosen
removes the ability. A missing source does the same. -/
#guard
  let g0 := addPermanent afterDraw ally caster caster
  let src := allyOf g0
  let g := modeStep g0 (allianceModes) (some src.id)
  match g.pending with
  | .resolutionChoice p (.chooseOption (.mode (.interp ..) available _)) =>
    p == caster && available == #[0, 1, 2]
  | _ => false

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let src := allyOf g0
  let g0 := #[0, 1, 2].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber src.id m)) g0
  let g := modeStep g0 (allianceModes)
    (some (allyOf g0).id)
  g.pending == .none && logContains g "all three modes have been chosen" &&
    (g.player caster).manaPool.green == 0

#guard
  let g := modeStep afterDraw (allianceModes)
  g.pending == .none && logContains g "removed from the stack with no effect"

/- Adding mana, counters on each creature, and scry-then-draw are the
three Alliance modes. The source remembers the choice. -/
#guard
  let g0 := addPermanent afterDraw ally caster caster
  let g := modeStep g0 (allianceModes)
    (some (allyOf g0).id)
  let g := mustApply g caster (.chooseMode 0)
  (g.player caster).manaPool.green == 3 &&
    g.modesChosenThisTurn (allyOf g).id == #[0] &&
    logContains g "adds mana"

#guard
  let g0 := addPermanent (addPermanent afterDraw ally caster caster) ally caster caster
  let g := modeStep g0 (allianceModes)
    (some (allyOf g0).id)
  let g := mustApply g caster (.chooseMode 1)
  (g.battlefield.filter g.isCreature).all (·.status.plusOnePlusOne == 1) &&
    g.modesChosenThisTurn (allyOf g).id == #[1]

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let before := handSize g0 caster
  let g := modeStep g0 (allianceModes)
    (some (allyOf g0).id)
  let g := mustApply g caster (.chooseMode 2)
  let g := applyIdle g
  match g.pending with
  | .scry .. => false
  | _ =>
    handSize g caster == before + 1 &&
      g.modesChosenThisTurn (allyOf g).id == #[2]

/- Gollum offers one unused mode. The choice lasts for the source's
lifetime, and spending every mode leaves the source on the battlefield. -/
#guard
  let g0 := addPermanent afterDraw ally caster caster
  let src := allyOf g0
  let g := modeStep g0 (gollumModes) (some src.id)
  match g.pending with
  | .resolutionChoice p (.chooseOption (.mode (.interp ..) available _)) =>
    p == caster && available == #[0, 1, 2]
  | _ => false

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let g := modeStep g0 (gollumModes) (some (allyOf g0).id)
  let g := mustApply g caster (.chooseMode 0)
  (allyOf g).status.plusOnePlusOne == 1 &&
    g.modesChosenEver (allyOf g).id == #[0]

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let g := modeStep g0 (gollumModes) (some (allyOf g0).id)
  let g := mustApply g caster (.chooseMode 1)
  (g.player opponent).life == 18 && (g.player caster).life == 22 &&
    g.modesChosenEver (allyOf g).id == #[1]

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let before := handSize g0 caster
  let g := modeStep g0 (gollumModes) (some (allyOf g0).id)
  let g := mustApply g caster (.chooseMode 2)
  handSize g caster == before + 1 && g.modesChosenEver (allyOf g).id == #[2]

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let src := allyOf g0
  let g0 := #[0, 1, 2].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber src.id m (lifetime := true))) g0
  let g := modeStep g0 (gollumModes) (some (allyOf g0).id)
  g.battlefield.any (·.name == "Test Ally") && g.pending == .none &&
    logContains g "all three modes have been chosen"

/- Chosen up-to-X modes run in printed order. Destroying the token first
means the sacrifice mode finds it already gone. -/
#guard
  let g0 := withModes #[0]
  let before := handSize g0 caster
  let g := modeStep g0 (upToXModes) (some (allyOf g0).id)
  handSize g caster == before + 1 &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) => p == caster
    | _ => false

#guard
  let g0 := withModes #[1]
  let g := modeStep g0 (upToXModes) (some (allyOf g0).id) #[Target.player opponent]
  (g.player opponent).life == 18 && (g.player caster).life == 20

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let (g0, tok) := g0.createToken caster Game.soldier11whiteToken
  let src := allyOf g0
  let g0 := #[2, 3].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber src.id m (lifetime := true))) g0
  let g := modeStep g0 (upToXModes) (some src.id) #[Target.permanent tok.id]
  !g.battlefield.any (fun o => o.id == tok.id) &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      p == caster && spec.candidates == #[src.id] && !spec.candidates.contains tok.id
    | _ => false

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let (g0, tok) := g0.createToken caster Game.soldier11whiteToken
  let g := modeStep g0 (upToXModes) (some (allyOf g0).id) #[Target.permanent tok.id]
  g.battlefield.any (fun o => o.id == tok.id) &&
    g.pending == .none

/- The named abilities resolve through the same constructor. -/
#guard
  let g0 := addPermanent afterDraw ally caster caster
  let g := g0.applyTriggeredAbility caster
    .onAnotherCreatureYouControlEntersAlliance (some (allyOf g0).id)
  match g.pending with
  | .resolutionChoice _ (.chooseOption (.mode (.interp ..) available _)) => available == #[0, 1, 2]
  | _ => false

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let g := g0.applyTriggeredAbility caster .onOpponentCastsChosenParityModes
    (some (allyOf g0).id)
  match g.pending with
  | .resolutionChoice _ (.chooseOption (.mode (.interp ..) available _)) => available == #[0, 1, 2]
  | _ => false

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let (g0, tok) := g0.createToken caster Game.soldier11whiteToken
  let src := allyOf g0
  let g0 := #[2, 3].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber src.id m (lifetime := true))) g0
  let g := g0.applyTriggeredAbility caster (.onEnter Effect.enterChooseUpToXModes)
    (some src.id) #[Target.permanent tok.id]
  !g.battlefield.any (fun o => o.id == tok.id) &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      p == caster && spec.candidates == #[src.id] && !spec.candidates.contains tok.id
    | _ => false

end Mtg.Engine.ModeTests
