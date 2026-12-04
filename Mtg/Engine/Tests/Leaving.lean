import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Game
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures

/-!
# A player leaving a multiplayer game (CR 800.4).
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/-- Chandra concedes; Nissa and Liliana remain (CR 800.4). -/
def threeChandraConcedes : Game :=
  mustApply threeStarted ⟨0⟩ .concede

#guard (threeChandraConcedes.player ⟨0⟩).lost
#guard (threeChandraConcedes.player ⟨0⟩).leftTheGame
#guard !threeChandraConcedes.over
#guard threeChandraConcedes.livingPlayers.size == 2
#guard threeChandraConcedes.priority == ⟨1⟩
#guard threeChandraConcedes.activePlayer == ⟨0⟩
#guard threeChandraConcedes.log.any (fun s => mentions s "leaves the game")
#guard threeChandraConcedes.log.any (fun s => mentions s "concedes (CR 104.3a)")
#guard (threeChandraConcedes.player ⟨0⟩).hand.isEmpty
#guard (threeChandraConcedes.player ⟨0⟩).library.isEmpty
#guard (threeChandraConcedes.player ⟨1⟩).hand.size == 7
#guard threeChandraConcedes.actor == some ⟨1⟩

/-- Owned permanents leave; a teammate's permanent stays (CR 800.4a). -/
def threeOwnerLeavesPermanents : Game :=
  let g := addPermanent threeStarted grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  g.playerLeavesGame ⟨0⟩

#guard !threeOwnerLeavesPermanents.battlefield.any (fun o => o.name == "Gray Ogre")
#guard threeOwnerLeavesPermanents.battlefield.any (fun o => o.name == "Grizzly Bears")
#guard (threeOwnerLeavesPermanents.player ⟨0⟩).leftTheGame

/-- A permanent that entered under the leaving player is exiled (CR 800.4a,
Bribery). -/
def threeBriberyExile : Game :=
  let g := addPermanent threeStarted grizzlyBears ⟨1⟩ ⟨0⟩
  g.playerLeavesGame ⟨0⟩

#guard threeBriberyExile.objects.any (fun o =>
  o.name == "Grizzly Bears" && o.zone == .exile)
#guard !threeBriberyExile.battlefield.any (fun o => o.name == "Grizzly Bears")
#guard threeBriberyExile.log.any (fun s => mentions s "exiled (CR 800.4a)")

/-- An until-EOT control effect ends and the creature reverts (CR 800.4a,
Act of Treason). -/
def threeTreasonReverts : Game :=
  let g := addPermanent threeStarted grizzlyBears ⟨1⟩ ⟨1⟩
  let g := g.changeControl (namedPermanent g "Grizzly Bears") ⟨0⟩ (untilEot := true)
  g.playerLeavesGame ⟨0⟩

#guard threeTreasonReverts.controlledBy (namedPermanent threeTreasonReverts "Grizzly Bears") ⟨1⟩
#guard threeTreasonReverts.log.any (fun s => mentions s "reverts to Nissa's control")

/-- When a control effect ends and the default controller has left, exile
(CR 800.4c). -/
def threeControlEndsDefaultLeft : Game :=
  let g := addPermanent threeStarted grizzlyBears ⟨1⟩ ⟨0⟩
  let g := g.changeControl (namedPermanent g "Grizzly Bears") ⟨2⟩
  let g := g.playerLeavesGame ⟨0⟩
  let bid := (namedPermanent g "Grizzly Bears").id
  g.expireMatching (fun | .layered (.objects oids) (.control _) _ => oids.contains bid | _ => false)

#guard threeControlEndsDefaultLeft.objects.any (fun o =>
  o.name == "Grizzly Bears" && o.zone == .exile)
#guard threeControlEndsDefaultLeft.log.any (fun s => mentions s "exiled (CR 800.4c)")

/-- Tokens are not created under a player who has left (CR 800.4b). -/
def threeNoTokenForLeftPlayer : Game :=
  let g := threeStarted.playerLeavesGame ⟨0⟩
  (g.createToken ⟨0⟩ treasureToken).1

#guard !threeNoTokenForLeftPlayer.battlefield.any (fun o => o.name == "Treasure")
#guard threeNoTokenForLeftPlayer.log.any (fun s => mentions s "CR 800.4b")

/-- An object does not change control to a player who has left (CR 800.4b). -/
def threeNoControlToLeftPlayer : Game :=
  let g := addPermanent threeStarted grizzlyBears ⟨1⟩ ⟨1⟩
  let g := g.playerLeavesGame ⟨0⟩
  g.changeControl (namedPermanent g "Grizzly Bears") ⟨0⟩

#guard threeNoControlToLeftPlayer.controlledBy (namedPermanent threeNoControlToLeftPlayer "Grizzly Bears") ⟨1⟩
#guard threeNoControlToLeftPlayer.log.any (fun s => mentions s "CR 800.4b")

/-- Ante objects owned by the leaving player stay (CR 800.4n). -/
def threeAnteStays : Game :=
  let g := insertObject threeStarted mountain ⟨0⟩ .ante
  g.playerLeavesGame ⟨0⟩

#guard threeAnteStays.objects.any (fun o => o.name == "Mountain" && o.zone == .ante)

/-- A trigger controlled by a player who has left is not put on the stack
(CR 800.4d). -/
def threeLeftPlayerTriggerSkipped : Game :=
  let g := addPermanent threeStarted elvishVisionary ⟨1⟩ ⟨1⟩
  let g := g.playerLeavesGame ⟨0⟩
  let vis := namedPermanent g "Elvish Visionary"
  g.putTriggeredAbilityOnStack ⟨0⟩ vis (.onEnterDraw 1) "enters"

#guard threeLeftPlayerTriggerSkipped.stack.isEmpty

/-- Combat damage is not assigned to a player who has left (CR 800.4e). -/
def threeNoCombatToLeftPlayer : Bool :=
  let g := addPermanent threeStarted grayOgre ⟨0⟩ ⟨0⟩
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.markAttacking ogre.id (some (.player ⟨1⟩))
  let g := (g.record (GameEvent.playerLost g.turnNumber ⟨1⟩ .conceded)).record
    (GameEvent.playerLeftGame g.turnNumber ⟨1⟩)
  let asgn := g.defaultCombatAssignment (namedPermanent g "Gray Ogre") true #[]
  asgn.toPlayer == 0

#guard threeNoCombatToLeftPlayer

/-- A cost the leaving player would pay is not paid (CR 800.4f). -/
def threeUnpaidCostCounters : Game :=
  let g := addToHand threeStarted lightningBolt ⟨1⟩
  let bolt := handCardNamed g ⟨1⟩ "Lightning Bolt"
  let (g, newId) := g.move bolt.id .stack (some ⟨1⟩)
  let g := g.change (.pending (.resolutionChoice ⟨0⟩ (.chooseBool "pay {3} or counter" (some (CostSpec.ofGeneric 3)) 1 .decline (.interp true (some newId)))))
  g.playerLeavesGame ⟨0⟩

#guard !threeUnpaidCostCounters.stack.any (fun e =>
  (threeUnpaidCostCounters.findObject? e.objectId).any (fun o =>
    o.name == "Lightning Bolt"))
#guard threeUnpaidCostCounters.log.any (fun s => mentions s "CR 800.4f")

/-- After Chandra leaves during her turn, Nissa takes the next turn and the
until-next-turn effect still lasts (CR 800.4j / 800.4m). -/
def threeAfterLeftPlayerCurrentTurn : Game :=
  let g := threeStarted.createEffect (.protectionFromEverything ⟨0⟩)
  let g := mustApply g ⟨0⟩ .concede
  passBoth (skipTo g .end 200)

#guard threeAfterLeftPlayerCurrentTurn.activePlayer == ⟨1⟩
#guard threeAfterLeftPlayerCurrentTurn.step == .upkeep
#guard threeAfterLeftPlayerCurrentTurn.protectionFromEverything ⟨0⟩

/-- Chandra's next turn does not begin (CR 800.4k). Effects that last until
that turn expire when it would have begun (CR 800.4m). -/
def threeSkipLeftPlayerTurn : Game :=
  let g := passBoth (skipTo threeAfterLeftPlayerCurrentTurn .end 200)
  passBoth (skipTo g .end 200)

#guard threeSkipLeftPlayerTurn.activePlayer == ⟨1⟩
#guard threeSkipLeftPlayerTurn.step == .upkeep
#guard !(threeSkipLeftPlayerTurn.protectionFromEverything ⟨0⟩)
#guard threeSkipLeftPlayerTurn.log.any (fun s => mentions s "CR 800.4m")
#guard threeSkipLeftPlayerTurn.log.any (fun s => mentions s "Liliana's turn")

/-- Leaving without paying still resolves the inner `unlessPays` effect (CR 800.4f). -/
def unlessPaysLeaveAsked : Game :=
  let g := addPermanent threeStarted grayOgre ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Gray Ogre").id
  g.applyEffect ⟨1⟩ (Effect.mkSpell .creature
      (.unlessPays (.controllerOf (.target 0)) (CostSpec.ofGeneric 3) (Instruction.loseLifeFixed 5 .you))
     )
    #[Target.permanent id]

#guard
  match unlessPaysLeaveAsked.pending with
  | .resolutionChoice p (.chooseBool _ (some cs) _ _ (.interp true _) ..) =>
    p == ⟨0⟩ && cs.mana == ManaCost.ofGeneric 3 && unlessPaysLeaveAsked.topInterp?.isSome
  | _ => false

def unlessPaysLeftUnpaid : Game :=
  match unlessPaysLeaveAsked.pending with
  | .resolutionChoice p (.chooseBool ..) => mustApply unlessPaysLeaveAsked p .concede
  | _ => unlessPaysLeaveAsked

#guard (unlessPaysLeftUnpaid.player ⟨1⟩).life == 15
#guard (unlessPaysLeftUnpaid.player ⟨0⟩).leftTheGame
#guard !unlessPaysLeftUnpaid.over
#guard
  match unlessPaysLeftUnpaid.actor with
  | some p => !(unlessPaysLeftUnpaid.player p).leftTheGame
  | none => false
#guard unlessPaysLeftUnpaid.log.any (fun s => mentions s "CR 800.4f")

/-- Leaving while `may` is pending skips the optional effect. -/
def mayLeaveAsked : Game :=
  threeStarted.applyEffect ⟨0⟩
    (Effect.mkSpell .none (Instruction.may .you none (Instruction.gainLifeFixed 3))) #[]

#guard
  match mayLeaveAsked.pending with
  | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩ && mayLeaveAsked.topInterp?.isSome
  | _ => false

def mayLeft : Game :=
  match mayLeaveAsked.pending with
  | .resolutionChoice p (.chooseBool ..) => mustApply mayLeaveAsked p .concede
  | _ => mayLeaveAsked

#guard
  (mayLeft.player ⟨0⟩).leftTheGame &&
    (mayLeft.player ⟨0⟩).life == 20 &&
    mayLeft.pending == .none &&
    mayLeft.topInterp?.isNone &&
    !mayLeft.over

-- Final discarder leaving during `chooseDiscardCard` clears `conniveSource`
-- (CR 701.50 / 800.4a).
#guard
  let g0 := addPermanent threeStarted grayOgre ⟨0⟩ ⟨0⟩
  let ogreId := (namedPermanent g0 "Gray Ogre").id
  let gAsk :=
    ((g0.change (.pushContinuationFrame {})).changes #[
      .conniveSource (some ogreId),
      .pending (.resolutionChoice ⟨1⟩ (.chooseObjects {
        prompt := "discard a card", policy := .range 1 1 false,
        action := .discardChain #[], acceptDiscardAlias := true
      }))])
  let gLeft := mustApply gAsk ⟨1⟩ .concede
  gLeft.pending == .none &&
    gLeft.conniveSource.isNone &&
    gLeft.log.any (fun s => mentions s "does not receive a +1/+1 counter")

end Mtg.Engine.Tests
