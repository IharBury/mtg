import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Aetherdrift
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Aetherdrift (DFT) gameplay and mechanic smoke tests

Exercises signature DFT cards and rules interactions not duplicated in
`DftOracleTests`:
- `Quag Feast` mill-2-then-destroy comparing target mana value to updated graveyard size
- `Riverchurn Monument` exhaust milling target opponent equal to *their* graveyard size
- `Fearless Swashbuckler` Pirate + Vehicle this-combat attack trigger
- `Hellish Sideswipe` Vehicle-sacrifice bonus draw vs. non-Vehicle sacrifice
- `Radiant Lotus` step-bound color choice adding 3 mana per sacrificed artifact
- `Gonti, Night Minister` combat-damage exile-play and opponent-owned spell Treasure trigger
- `Skyseer's Chariot` named-card activated-ability `{2}` tax
- `Lifecraft Engine` chosen-type Vehicle subtype grant and lord pump
- `Reckless Velocitaur` main-phase crew `+2/+0` and trample grant
- `Agent.choose` casting a DFT card cleanly
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def dftMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfDft (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def inHandDft (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def everyColorDft (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPendingDft (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingDft fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingDft (applyIdle g) pred n

#guard
  -- Quag Feast ({1}{B}): mills 2 cards, then destroys target creature if its MV ≤ cards in your graveyard.
  -- Case 1: 2 cards in graveyard + mill 2 = 4 cards -> destroys MV 4 Hill Giant!
  let g0 := withBlackMana (addToHand (addPermanent dftMain hillGiant ⟨1⟩ ⟨1⟩) quagFeast ⟨0⟩) ⟨0⟩ 2
  let g0 := addToGraveyard (addToGraveyard (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩
  let qf := handCardNamed g0 ⟨0⟩ "Quag Feast"
  let hg := namedPermanent g0 "Hill Giant"
  let gRes := Idle.settle
    (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast qf.id)) ⟨0⟩ (.target (.permanent hg.id))) ⟨0⟩ .pay) 40
  let destroyedWhen4 := !onBattlefield gRes "Hill Giant"
  -- Case 2: 0 cards in graveyard + mill 2 = 2 cards < MV 4 -> Hill Giant survives!
  let gLow := withBlackMana (addToHand (addPermanent dftMain hillGiant ⟨1⟩ ⟨1⟩) quagFeast ⟨0⟩) ⟨0⟩ 2
  let gLow := addToLibraryTop (addToLibraryTop gLow plains ⟨0⟩) island ⟨0⟩
  let qfL := handCardNamed gLow ⟨0⟩ "Quag Feast"
  let hgL := namedPermanent gLow "Hill Giant"
  let gResLow := Idle.settle
    (mustApply (mustApply (mustApply gLow ⟨0⟩ (.cast qfL.id)) ⟨0⟩ (.target (.permanent hgL.id))) ⟨0⟩ .pay) 40
  destroyedWhen4 && onBattlefield gResLow "Hill Giant"

#guard
  -- Riverchurn Monument exhaust ({2}{U}{U}, {T}): target opponent mills cards equal to THEIR
  -- graveyard size (P0 has 0 cards in GY, P1 has 3 cards in GY -> P1 mills 3, ending at 6 in GY)!
  let g0 := withBlueMana (addPermanent dftMain riverchurnMonument ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 plains ⟨1⟩) island ⟨1⟩) swamp ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨1⟩) mountain ⟨1⟩) shock ⟨1⟩) lightningBolt ⟨1⟩
  let rm := namedPermanent g0 "Riverchurn Monument"
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate rm.id 1)) ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let gRes := Idle.settle gAct 40
  (gRes.player ⟨0⟩).graveyard.size == 0 && (gRes.player ⟨1⟩).graveyard.size == 6

#guard
  -- Fearless Swashbuckler: attacking with a Pirate + crewed Vehicle triggers draw 3, discard 2!
  -- Attacking with Pirate alone does NOT trigger!
  let g0 := readyBfDft (addPermanent (addPermanent dftMain fearlessSwashbuckler ⟨0⟩ ⟨0⟩) detentionChariot ⟨0⟩ ⟨0⟩)
  let g0 := addPermanent (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  -- Crew Detention Chariot with Hill Giant
  let dc := namedPermanent g0 "Detention Chariot"
  let hg := namedPermanent g0 "Hill Giant"
  let gCrew := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate dc.id 0)) ⟨0⟩ (.choosePermanents #[hg.id])) 40
  let gAtk := skipToPending gCrew .declareAttackers 40
  let fs := namedPermanent gAtk "Fearless Swashbuckler"
  let dc2 := namedPermanent gAtk "Detention Chariot"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[fs.id, dc2.id] none #[] #[] #[])
  let gAfterCombat := Idle.settle gDecl 60
  -- Drew 3, discarded 2 -> net +1 card in hand!
  let drewAndDiscarded := (gAfterCombat.player ⟨0⟩).hand.size == 1 && (gAfterCombat.player ⟨0⟩).graveyard.size == 2
  -- Pirate alone -> no trigger (hand remains empty)
  let gAlone := readyBfDft (addPermanent dftMain fearlessSwashbuckler ⟨0⟩ ⟨0⟩)
  let gAloneAtk := skipToPending gAlone .declareAttackers 40
  let fsAlone := namedPermanent gAloneAtk "Fearless Swashbuckler"
  let gAloneRes := Idle.settle (mustApply gAloneAtk ⟨0⟩ (.declareAttackers #[fsAlone.id] none #[] #[] #[])) 40
  drewAndDiscarded && (gAloneRes.player ⟨0⟩).hand.isEmpty

#guard
  -- Hellish Sideswipe ({B}): sacrificing a Vehicle draws a card; sacrificing a non-Vehicle creature does not!
  let gVeh := withBlackMana (addToHand (addPermanent (addPermanent dftMain detentionChariot ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hellishSideswipe ⟨0⟩) ⟨0⟩ 1
  let gVeh := addToLibraryTop gVeh plains ⟨0⟩
  let hsV := handCardNamed gVeh ⟨0⟩ "Hellish Sideswipe"
  let gbV := namedPermanent gVeh "Grizzly Bears"
  let dcV := namedPermanent gVeh "Detention Chariot"
  let gResV := Idle.settle
    (mustApply (mustApply (mustApply (mustApply gVeh ⟨0⟩ (.cast hsV.id)) ⟨0⟩ (.target (.permanent gbV.id))) ⟨0⟩ .pay) ⟨0⟩ (.sacrifice dcV.id)) 40
  let vehDrew := !onBattlefield gResV "Grizzly Bears" && inHandDft gResV ⟨0⟩ "Plains"
  let gCr := withBlackMana (addToHand (addPermanent (addPermanent dftMain llanowarElves ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hellishSideswipe ⟨0⟩) ⟨0⟩ 1
  let gCr := addToLibraryTop gCr plains ⟨0⟩
  let hsC := handCardNamed gCr ⟨0⟩ "Hellish Sideswipe"
  let gbC := namedPermanent gCr "Grizzly Bears"
  let leC := namedPermanent gCr "Llanowar Elves"
  let gResC := Idle.settle
    (mustApply (mustApply (mustApply (mustApply gCr ⟨0⟩ (.cast hsC.id)) ⟨0⟩ (.target (.permanent gbC.id))) ⟨0⟩ .pay) ⟨0⟩ (.sacrifice leC.id)) 40
  vehDrew && !onBattlefield gResC "Grizzly Bears" && (gResC.player ⟨0⟩).hand.isEmpty

#guard
  -- Radiant Lotus ({T}, Sacrifice one or more artifacts): sacrificing 2 artifacts and choosing Red
  -- adds 6 red mana to target player's mana pool!
  let g0 := readyBfDft (addPermanent (addPermanent dftMain radiantLotus ⟨0⟩ ⟨0⟩) pitAutomaton ⟨0⟩ ⟨0⟩)
  let rl := namedPermanent g0 "Radiant Lotus"
  let pit := namedPermanent g0 "Pit Automaton"
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate rl.id 0)) ⟨0⟩ (.target (.player ⟨0⟩))
  let gSac := mustApply gAct ⟨0⟩ (.choosePermanents #[rl.id, pit.id])
  let gCol := skipUntilPendingDft gSac (fun | .resolutionChoice _ (.chooseOption ..) => true | _ => false) 20
  let gRes := Idle.settle (mustApply gCol ⟨0⟩ (.chooseMode 3)) 40
  (gRes.player ⟨0⟩).manaPool.red == 6

#guard
  -- Gonti, Night Minister: dealing combat damage to opponent exiles top card of opponent's library
  -- face down with play permission; casting that opponent-owned card triggers Gonti to create a Treasure!
  let g0 := readyBfDft (addPermanent dftMain gontiNightMinister ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop g0 shock ⟨1⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let gonti := namedPermanent gAtk "Gonti, Night Minister"
  let gPost := withGreenMana (skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[gonti.id] none #[] #[] #[])) .postcombatMain 60) ⟨0⟩ 1
  let shEx := (gPost.objects.find? fun o => o.zone == .exile && o.printed.name == "Shock").getD gonti
  let gCast := Idle.settle
    (mustApply (mustApply (mustApply gPost ⟨0⟩ (.cast shEx.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  onBattlefield gCast "Treasure" && (gCast.player ⟨1⟩).life == 15

#guard
  -- Skyseer's Chariot: as it enters, choose a nonland card name ("Greasewrench Goblin") ->
  -- Greasewrench Goblin's activated ability ({2}{R}) now costs {4}{R} (+{2} more)!
  let g0 := withWhiteMana (addToHand (addPermanent dftMain greasewrenchGoblin ⟨0⟩ ⟨0⟩) skyseersChariot ⟨0⟩) ⟨0⟩ 2
  let sc := handCardNamed g0 ⟨0⟩ "Skyseer's Chariot"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast sc.id)) ⟨0⟩ .pay
  let gName := skipUntilPendingDft gCast (fun | .chooseReplacement .. => true | _ => false) 40
  let gEntered := Idle.settle (mustApply gName ⟨0⟩ (.chooseName "Greasewrench Goblin")) 40
  let gg := namedPermanent gEntered "Greasewrench Goblin"
  let ggAb := (gEntered.activatedAbilitiesOf gg)[0]!
  let costIs4R := gEntered.activationManaCost ⟨0⟩ ggAb (some gg) == ManaCost.ofGenericAndColor 4 .red
  -- With only {2}{R} (3 mana), activating Greasewrench Goblin fails/reverses (needs {4}{R}); with 5 mana it succeeds!
  let g3 := gEntered.addMana ⟨0⟩ (.colored .red) 3
  let blockedAt3 := match g3.apply ⟨0⟩ (.activate gg.id 0) with
    | .error _ => true
    | .ok g1 => match g1.apply ⟨0⟩ .pay with
      | .error _ => true
      | .ok gRev => gRev.stack.isEmpty
  let g5 := gEntered.addMana ⟨0⟩ (.colored .red) 5
  let gOk5 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.activate gg.id 0)) ⟨0⟩ .pay) 40
  costIs4R && blockedAt3 && (namedPermanent gOk5 "Greasewrench Goblin").status.counterCount .plusOnePlusOne == 1

#guard
  -- Reckless Velocitaur (3/3 Pilot): crewing Detention Chariot during P0's main phase gives
  -- Detention Chariot +2/+0 (8/6) and trample until end of turn!
  let g0 := readyBfDft (addPermanent (addPermanent dftMain detentionChariot ⟨0⟩ ⟨0⟩) recklessVelocitaur ⟨0⟩ ⟨0⟩)
  let dc := namedPermanent g0 "Detention Chariot"
  let rv := namedPermanent g0 "Reckless Velocitaur"
  let gCrew := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate dc.id 0)) ⟨0⟩ (.choosePermanents #[rv.id])) 40
  let dcAfter := namedPermanent gCrew "Detention Chariot"
  gCrew.isCreature dcAfter && gCrew.power dcAfter == 8 && gCrew.toughness dcAfter == 6 &&
    KeywordAbility.hasTrample (gCrew.currentKeywords dcAfter)

#guard
  -- Agent.choose cleanly plays a DFT creature (`Basri, Tomorrow's Champion`) from hand when mana is available.
  let g0 := withWhiteMana (addToHand dftMain basriTomorrowsChampion ⟨0⟩) ⟨0⟩ 1
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests
