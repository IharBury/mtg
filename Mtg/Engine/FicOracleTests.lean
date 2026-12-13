import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from FicOracleTests.lean
/-!
# Magic: The Gathering—FINAL FANTASY Commander (FIC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering—FINAL FANTASY
Commander* (FIC) is recorded in `uniqueOracleRulings`. Full FIC catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for FIC rulings and mechanics live in
`Mtg.Engine.FicOracleTests2`, `Mtg.Engine.FicOracleTests3`,
`Mtg.Engine.FicOracleTests4`, and `Mtg.Engine.Tests.FinalFantasyCommander`.
-/

namespace Mtg.Engine.FicRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniqueFicOracleRulingCount == 704
#guard uniqueFicOracleRulings.all (fun r => (ficRuling r.id).id == r.id)
#guard uniqueFicOracleRulings.all (fun r => r.sets.any (· == "fic"))
#guard (uniqueFicOracleRulings.filter (fun r => r.id ≥ 5767)).size == 310

end Mtg.Engine.FicRulingTests.Part1

-- Merged from FicOracleTests2.lean
/-
# Engine behavior for FINAL FANTASY Commander (FIC) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for core FIC keyword and action
mechanics:
- **Ninjutsu (`CR 702.49`)** (`Yuffie, Materia Hunter`, rulings `5780`, `5789`,
  `5861`, `5881`, `5899`, `5982`, `5983`, `6074`): cannot activate before
  blockers are declared; after unblocked attacker is declared, activating from
  hand returns the attacker to hand and puts Yuffie onto the battlefield tapped
  and attacking the same defender without triggering attack triggers; Yuffie's
  ETB steals target noncreature artifact only while Yuffie remains under your
  control.
- **Blitz (`CR 702.152`)** (`Sabin, Master Monk`, rulings `5843`, `5892`, `5900`,
  `6059`): casting for Blitz cost from hand or graveyard grants haste, death-draw
  trigger, and next-end-step sacrifice; dying before end step draws a card and
  leaves end-step sacrifice as a no-op; normal casting grants none of those.
- **Party (`CR 700.8`)** (`The Destined Thief`, `The Destined Warrior`,
  `The Destined Black Mage`, `The Destined White Mage`, rulings `5846`, `5897`,
  `5952`, `6007`): exact maximum bipartite matching across Cleric/Rogue/Warrior/
  Wizard (Cleric + Cleric Wizard = 2), full party at 4 skips discard on
  `The Destined Thief`.
- **Adapt (`CR 701.46`)** (`Incubation Druid`, rulings `959`, `5848`, `6037`):
  adds 3 `+1/+1` counters when it has none, does nothing if it already has a
  `+1/+1` counter, can adapt again once all `+1/+1` counters are removed, and
  taps for three mana once adapted.
- **Support (`CR 701.41`)** (`Blitzball Stadium`, `Generous Patron`, rulings
  `4108`, `4110`, `4112`, `5902`): `support X` puts one `+1/+1` counter on each
  of up to X distinct target creatures (including opponents' creatures), and
  `Generous Patron` triggers once per opponent's creature receiving a counter.
-/

namespace Mtg.Engine.FicRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def ficMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFic2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFic2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## Ninjutsu (`CR 702.49`): `Yuffie, Materia Hunter` (`5780`, `5789`, `5881`, `5899`, `5982`, `5983`, `6074`) -/

#guard (ficRuling 5780).comment.contains "was never declared as an attacking creature"
#guard (ficRuling 5789).comment.contains "Yuffie isn't put onto the battlefield until the ability resolves"
#guard (ficRuling 5899).comment.contains "won't gain control of the target noncreature artifact"
#guard (ficRuling 5983).comment.contains "can be activated only after blockers have been declared"
#guard (ficRuling 6074).comment.contains "enters attacking the same player, planeswalker, or battle"

#guard
  -- 5983 / 5780 / 6074: Yuffie's Ninjutsu cannot be activated before blockers are declared;
  -- once an attacker is unblocked in declare blockers, activating Ninjutsu {1}{R} returns the
  -- attacker to hand and puts Yuffie onto the battlefield tapped and attacking the defending
  -- player, triggering her ETB to steal an opponent's noncreature artifact.
  let solRingCard := fromOracle [
    "Test Signet",
    "{2}",
    "Artifact",
    "{T}: Add {C}."
  ]
  let g0 := readyCreaturesFic2 (addPermanent (addPermanent (addToHand ficMain2 yuffieMateriaHunter ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) solRingCard ⟨1⟩ ⟨1⟩)
  let yuffHand0 := handCardNamed g0 ⟨0⟩ "Yuffie, Materia Hunter"
  -- Before combat / before blockers: cannot activate Ninjutsu (5983).
  let cantInMain := isErrFic2 (g0.apply ⟨0⟩ (.activate yuffHand0.id 0))
  let gDeclAtk := skipToPending g0 .declareAttackers 40
  let bear := namedPermanent gDeclAtk "Grizzly Bears"
  let gAfterAtk := mustApply gDeclAtk ⟨0⟩ (.declareAttackers #[bear.id])
  let cantBeforeBlockers := isErrFic2 (gAfterAtk.apply ⟨0⟩ (.activate yuffHand0.id 0))
  let gDeclBlk := skipToPending gAfterAtk .declareBlockers 40
  let gUnblocked := withRedMana (mustApply gDeclBlk ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 4
  -- Now in declare blockers with priority, activate Ninjutsu {1}{R} returning Grizzly Bears!
  let yuffHand := handCardNamed gUnblocked ⟨0⟩ "Yuffie, Materia Hunter"
  let gAct0 := mustApply gUnblocked ⟨0⟩ (.activate yuffHand.id 0)
  let gPaid := if gAct0.pending == .activateManaAbilities ⟨0⟩ then mustApply gAct0 ⟨0⟩ .pay else gAct0
  let gAct1 :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[bear.id])
    | _ => gPaid
  let bearBackInHand := (gAct1.handObjects ⟨0⟩).any (·.name == "Grizzly Bears")
  let yuffStillInHand := (gAct1.handObjects ⟨0⟩).any (·.name == "Yuffie, Materia Hunter")
  -- Resolve Ninjutsu ability -> Yuffie enters tapped and attacking ⟨1⟩, ETB targets Test Signet.
  let gRes0 := passBoth gAct1
  let signet := namedPermanent gRes0 "Test Signet"
  let gRes1 :=
    match gRes0.pending with
    | .chooseTargets _ => mustApply gRes0 ⟨0⟩ (.target (.permanent signet.id))
    | _ => gRes0
  let gRes := Idle.settle gRes1 40
  let yuffBf := namedPermanent gRes "Yuffie, Materia Hunter"
  let yuffAttacking := yuffBf.status.tapped && yuffBf.status.attackingTarget == some (.player ⟨1⟩)
  let stoleSignet := gRes.controlledBy (namedPermanent gRes "Test Signet") ⟨0⟩
  cantInMain && cantBeforeBlockers && bearBackInHand && yuffStillInHand && yuffAttacking && stoleSignet

#guard
  -- 5899: If Yuffie leaves the battlefield before her ETB resolves, you don't gain control of the artifact.
  let signetCard := fromOracle [
    "Test Signet",
    "{2}",
    "Artifact",
    "{T}: Add {C}."
  ]
  let g0 := withRedMana (addPermanent (addToHand (addToHand ficMain2 yuffieMateriaHunter ⟨0⟩) lightningBolt ⟨1⟩) signetCard ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let g0 := withRedMana g0 ⟨1⟩ 2
  let yuffH := handCardNamed g0 ⟨0⟩ "Yuffie, Materia Hunter"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast yuffH.id)) ⟨0⟩ .pay
  let gEtb := passBoth gCast
  let sig := namedPermanent gEtb "Test Signet"
  let gTargeted :=
    match gEtb.pending with
    | .chooseTargets _ => mustApply gEtb ⟨0⟩ (.target (.permanent sig.id))
    | _ => gEtb
  let gPass := mustApply gTargeted ⟨0⟩ .pass
  let yuffBf := namedPermanent gPass "Yuffie, Materia Hunter"
  let bolt := handCardNamed gPass ⟨1⟩ "Lightning Bolt"
  let gKill := mustApply (mustApply (mustApply gPass ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent yuffBf.id))) ⟨1⟩ .pay
  let gDone := Idle.settle gKill 40
  let yuffDead := !onBattlefield gDone "Yuffie, Materia Hunter"
  let stillOppSignet := gDone.controlledBy (namedPermanent gDone "Test Signet") ⟨1⟩
  yuffDead && stillOppSignet

#guard
  -- CR 702.49c / ruling 6074: When the returned attacker was attacking a planeswalker that
  -- leaves the battlefield before Ninjutsu resolves, Yuffie enters tapped and NOT attacking
  -- (and does NOT prompt for or substitute a different defender such as the opponent).
  let pwDef : CardDef := { name := "Test Planeswalker", types := #[.planeswalker], loyalty := some 3 }
  let g0 := readyCreaturesFic2
    (insertObject
      (addPermanent (addToHand (addToHand ficMain2 yuffieMateriaHunter ⟨0⟩) lightningBolt ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
      pwDef ⟨1⟩ .battlefield (some ⟨1⟩) { counters := #[(.loyalty, 3)] })
  let gDeclAtk := skipToPending g0 .declareAttackers 40
  let bear := namedPermanent gDeclAtk "Grizzly Bears"
  let pw := namedPermanent gDeclAtk "Test Planeswalker"
  let gAfterAtk := mustApply gDeclAtk ⟨0⟩ (.declareAttackers #[bear.id] (planeswalkers := #[some pw.id]))
  let gDeclBlk := skipToPending gAfterAtk .declareBlockers 40
  let gUnblocked := withRedMana (mustApply gDeclBlk ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 6
  let yuffHand := handCardNamed gUnblocked ⟨0⟩ "Yuffie, Materia Hunter"
  let gAct0 := mustApply gUnblocked ⟨0⟩ (.activate yuffHand.id 0)
  let gPaid := if gAct0.pending == .activateManaAbilities ⟨0⟩ then mustApply gAct0 ⟨0⟩ .pay else gAct0
  let gAct1 :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[bear.id])
    | _ => gPaid
  -- Before Ninjutsu resolves, kill the planeswalker with Lightning Bolt!
  let pwLive := namedPermanent gAct1 "Test Planeswalker"
  let boltH := handCardNamed gAct1 ⟨0⟩ "Lightning Bolt"
  let gBolt := mustApply (mustApply (mustApply gAct1 ⟨0⟩ (.cast boltH.id)) ⟨0⟩ (.target (.permanent pwLive.id))) ⟨0⟩ .pay
  let gAfterBolt := passBoth gBolt
  let pwGone := !onBattlefield gAfterBolt "Test Planeswalker"
  -- Now resolve Ninjutsu: must NOT ask to pick a defender; Yuffie enters tapped and NOT attacking!
  let gRes := passBoth gAfterBolt
  let noChoicePrompt := gRes.pending == .none
  let yuffBf := namedPermanent gRes "Yuffie, Materia Hunter"
  pwGone && noChoicePrompt && yuffBf.status.tapped && !yuffBf.status.attacking && yuffBf.status.attackingTarget.isNone

/-! ## Blitz (`CR 702.152`): `Sabin, Master Monk` (`5843`, `5892`, `5900`, `6059`) -/

#guard (ficRuling 5843).comment.contains "copy won't have haste, won't be sacrificed"
#guard (ficRuling 5892).comment.contains "If you choose to pay the blitz cost rather than the mana cost"
#guard (ficRuling 5900).comment.contains "sacrificed only if it's still on the battlefield"
#guard (ficRuling 6059).comment.contains "don't have to attack with the creature with blitz"

#guard
  -- 5892 / 6059: Casting Sabin, Master Monk for its Blitz cost ({2}{R}{R}, Discard a card) from
  -- hand grants haste, allows attacking immediately, and at the beginning of the next end step
  -- sacrifices Sabin and draws a card from its Blitz death trigger.
  let g0 := withRedMana (addToLibraryTop (addToHand (addToHand ficMain2 sabinMasterMonk ⟨0⟩) lightningBolt ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 6
  let sabH := handCardNamed g0 ⟨0⟩ "Sabin, Master Monk"
  let boltH := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let gProp := mustApply g0 ⟨0⟩ (.cast sabH.id)
  let gBlitz :=
    match gProp.pending with
    | .chooseAlternativeCast _ _ => mustApply gProp ⟨0⟩ (.announceAlternativeCast true)
    | _ => gProp
  let gPaid := if gBlitz.pending == .activateManaAbilities ⟨0⟩ then mustApply gBlitz ⟨0⟩ .pay else gBlitz
  let gDisc :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[boltH.id])
    | _ => gPaid
  let gBf := Idle.settle gDisc 40
  let sabBf := namedPermanent gBf "Sabin, Master Monk"
  let hasHasteAndCanAttack := gBf.hasHaste sabBf && gBf.canAttack sabBf
  -- Advance to end step: Blitz sacrifices Sabin and draws 1 card!
  let handBeforeEnd := (gBf.handObjects ⟨0⟩).size
  let gEnd := Idle.settle (skipTo gBf .end 80) 40
  let sacdAtEnd := !onBattlefield gEnd "Sabin, Master Monk"
  let drewOne := (gEnd.handObjects ⟨0⟩).size == handBeforeEnd + 1
  hasHasteAndCanAttack && sacdAtEnd && drewOne

#guard
  -- 5900 & Sabin graveyard Blitz: Sabin can be cast from your graveyard ONLY using its Blitz
  -- ability ({2}{R}{R}, Discard a card), entering with haste and sacrificing at end step to draw.
  let g0 := withRedMana (addToLibraryTop (addToHand (addToGraveyard ficMain2 sabinMasterMonk ⟨0⟩) lightningBolt ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 6
  let sabGy := namedGraveyardCard g0 ⟨0⟩ "Sabin, Master Monk"
  let boltH := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let canCastFromGy := g0.canCast ⟨0⟩ sabGy
  let gCast := mustApply g0 ⟨0⟩ (.cast sabGy.id)
  let gPaid := if gCast.pending == .activateManaAbilities ⟨0⟩ then mustApply gCast ⟨0⟩ .pay else gCast
  let gDisc :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[boltH.id])
    | _ => gPaid
  let gBf := Idle.settle gDisc 40
  let enteredFromGy := onBattlefield gBf "Sabin, Master Monk" && gBf.hasHaste (namedPermanent gBf "Sabin, Master Monk")
  let gGyEnd := Idle.settle (skipTo gBf .end 80) 40
  let gySacdAndDrew := !onBattlefield gGyEnd "Sabin, Master Monk" && (gGyEnd.handObjects ⟨0⟩).size == 1
  -- Normal cast from hand (declining Blitz) does NOT grant haste and does NOT sacrifice at end step.
  let gNorm0 := withRedMana (addToHand ficMain2 sabinMasterMonk ⟨0⟩) ⟨0⟩ 6
  let sabH := handCardNamed gNorm0 ⟨0⟩ "Sabin, Master Monk"
  let gNormProp := mustApply gNorm0 ⟨0⟩ (.cast sabH.id)
  let gNormDecl :=
    match gNormProp.pending with
    | .chooseAlternativeCast _ _ => mustApply gNormProp ⟨0⟩ (.announceAlternativeCast false)
    | _ => gNormProp
  let gNormPaid := if gNormDecl.pending == .activateManaAbilities ⟨0⟩ then mustApply gNormDecl ⟨0⟩ .pay else gNormDecl
  let gNormBf := Idle.settle gNormPaid 40
  let noHasteNormal := !gNormBf.hasHaste (namedPermanent gNormBf "Sabin, Master Monk")
  let gNormEnd := Idle.settle (skipTo gNormBf .end 80) 40
  let survivedEnd := onBattlefield gNormEnd "Sabin, Master Monk"
  canCastFromGy && enteredFromGy && gySacdAndDrew && noHasteNormal && survivedEnd

#guard
  -- CR 702.152a / CR 608.3g: Haste and the dies-draw trigger come from Blitz's CR 702.152a
  -- battlefield static, while only the end-step sacrifice delayed trigger comes from CR 608.3g.
  -- Under an earlier "Creatures lose all abilities." enchantment, a blitzed Sabin has NO haste
  -- and does NOT draw when sacrificed, yet the CR 608.3g delayed trigger STILL sacrifices it at
  -- the end step. Destroying the enchantment beforehand restores both haste and the dies-draw trigger!
  let loseAllDef := fromOracle [
    "Test Humility",
    "{2}{W}",
    "Enchantment",
    "Creatures lose all abilities."
  ]
  let disenchantDef := fromOracle [
    "Test Disenchant",
    "{1}{W}",
    "Instant",
    "Destroy target enchantment."
  ]
  let g0 := withRedMana
    (addPermanent
      (addToLibraryTop
        (addToHand (addToHand (addToHand ficMain2 sabinMasterMonk ⟨0⟩) lightningBolt ⟨0⟩) disenchantDef ⟨0⟩)
        mountain ⟨0⟩)
      loseAllDef ⟨1⟩ ⟨1⟩)
    ⟨0⟩ 6
  let sabH := handCardNamed g0 ⟨0⟩ "Sabin, Master Monk"
  let boltH := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let gProp := mustApply g0 ⟨0⟩ (.cast sabH.id)
  let gBlitz :=
    match gProp.pending with
    | .chooseAlternativeCast _ _ => mustApply gProp ⟨0⟩ (.announceAlternativeCast true)
    | _ => gProp
  let gPaid := if gBlitz.pending == .activateManaAbilities ⟨0⟩ then mustApply gBlitz ⟨0⟩ .pay else gBlitz
  let gDisc :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[boltH.id])
    | _ => gPaid
  let gBf := Idle.settle gDisc 40
  let sabBf := namedPermanent gBf "Sabin, Master Monk"
  let suppressedHaste := !gBf.hasHaste sabBf && !gBf.canAttack sabBf
  -- Branch A: leave Test Humility on the battlefield -> CR 608.3g still sacrifices Sabin at end
  -- step, and the suppressed CR 702.152a battlefield static grants 0 draws.
  let handBeforeEndA := (gBf.handObjects ⟨0⟩).size
  let gEndA := Idle.settle (skipTo gBf .end 80) 40
  let sacdNoDraw := !onBattlefield gEndA "Sabin, Master Monk" && (gEndA.handObjects ⟨0⟩).size == handBeforeEndA
  -- Branch B: destroy Test Humility before end step -> Sabin regains haste and draws 1 on sacrifice.
  let gW := withWhiteMana gBf ⟨0⟩ 4
  let hum := namedPermanent gW "Test Humility"
  let disH := handCardNamed gW ⟨0⟩ "Test Disenchant"
  let gNoHum := Idle.settle
    (mustApply (mustApply (mustApply gW ⟨0⟩ (.cast disH.id)) ⟨0⟩ (.target (.permanent hum.id))) ⟨0⟩ .pay) 40
  let restoredHaste := gNoHum.hasHaste (namedPermanent gNoHum "Sabin, Master Monk")
  let handBeforeEndB := (gNoHum.handObjects ⟨0⟩).size
  let gEndB := Idle.settle (skipTo gNoHum .end 80) 40
  let sacdAndDrewAfterRestore := !onBattlefield gEndB "Sabin, Master Monk" && (gEndB.handObjects ⟨0⟩).size == handBeforeEndB + 1
  suppressedHaste && sacdNoDraw && restoredHaste && sacdAndDrewAfterRestore

#guard
  -- CR 707.10 / CR 702.152a / CR 608.3g: An uncast stack copy of a blitzed spell was not cast
  -- and did not pay its own blitz cost, so the resolved token copy gets NO haste, NO dies-draw
  -- trigger, and NO end-step sacrifice delayed trigger, while the original blitzed spell gets all three.
  let blitzerDef := fromOracle [
    "Test Blitzer",
    "{3}{R}",
    "Creature — Human Warrior",
    "3/3",
    "Blitz {1}{R}"
  ]
  let copyCreatureSpellDef := fromOracle [
    "Test Creature Copier",
    "{U}",
    "Instant",
    "Copy target creature spell you control."
  ]
  let g0 := withBlueMana
    (withRedMana
      (addToLibraryTop
        (addToLibraryTop
          (addToHand (addToHand (addToHand ficMain2 blitzerDef ⟨0⟩) copyCreatureSpellDef ⟨0⟩) lightningBolt ⟨0⟩)
          mountain ⟨0⟩)
        mountain ⟨0⟩)
      ⟨0⟩ 6)
    ⟨0⟩ 2
  let blH := handCardNamed g0 ⟨0⟩ "Test Blitzer"
  let gProp := mustApply g0 ⟨0⟩ (.cast blH.id)
  let gBlitz :=
    match gProp.pending with
    | .chooseAlternativeCast _ _ => mustApply gProp ⟨0⟩ (.announceAlternativeCast true)
    | _ => gProp
  let gOnStack := if gBlitz.pending == .activateManaAbilities ⟨0⟩ then mustApply gBlitz ⟨0⟩ .pay else gBlitz
  let blStackId := gOnStack.stack.back!.objectId
  -- Copy the blitzed spell on the stack via CR 707.10!
  let copH := handCardNamed gOnStack ⟨0⟩ "Test Creature Copier"
  let gCop := mustApply (mustApply (mustApply gOnStack ⟨0⟩ (.cast copH.id)) ⟨0⟩ (.target (.card blStackId))) ⟨0⟩ .pay
  let gBothBf := Idle.settle gCop 60
  let blitzers := (gBothBf.permanentsOf ⟨0⟩).filter (·.name == "Test Blitzer")
  let copyTok? := blitzers.find? (·.printed.isToken)
  let origPerm? := blitzers.find? (!·.printed.isToken)
  let copyNoBlitz :=
    match copyTok?, origPerm? with
    | some tok, some orig =>
      !GameEvent.castForBlitz gBothBf.events tok.id &&
        !gBothBf.hasHaste tok &&
        GameEvent.castForBlitz gBothBf.events orig.id &&
        gBothBf.hasHaste orig
    | _, _ => false
  -- Advance to end step: original is sacrificed and draws 1; token copy stays on battlefield!
  let handBeforeEnd := (gBothBf.handObjects ⟨0⟩).size
  let gEnd := Idle.settle (skipTo gBothBf .end 80) 40
  let remBlitzers := (gEnd.permanentsOf ⟨0⟩).filter (·.name == "Test Blitzer")
  let onlyCopySurvived :=
    remBlitzers.size == 1 &&
      (remBlitzers[0]?.any (·.printed.isToken)) &&
      (gEnd.handObjects ⟨0⟩).size == handBeforeEnd + 1
  -- Killing the surviving token copy with Lightning Bolt draws 0 cards (no Blitz dies-draw trigger).
  let gEndMana := withRedMana gEnd ⟨0⟩ 2
  let copySurv := remBlitzers[0]!
  let boltH := handCardNamed gEndMana ⟨0⟩ "Lightning Bolt"
  let handBeforeKill := (gEndMana.handObjects ⟨0⟩).size
  let gKilled := Idle.settle
    (mustApply (mustApply (mustApply gEndMana ⟨0⟩ (.cast boltH.id)) ⟨0⟩ (.target (.permanent copySurv.id))) ⟨0⟩ .pay) 40
  let copyDeadNoDraw :=
    !onBattlefield gKilled "Test Blitzer" &&
      (gKilled.handObjects ⟨0⟩).size == handBeforeKill - 1
  copyNoBlitz && onlyCopySurvived && copyDeadNoDraw

/-! ## Party (`CR 700.8`): `The Destined Thief` (`5846`, `5897`, `5952`, `6007`) -/

#guard (ficRuling 5846).comment.contains "Cleric and a Cleric Wizard, the number of creatures in your party is two"
#guard (ficRuling 5897).comment.contains "full party, you won't discard at all"
#guard (ficRuling 5952).comment.contains "full party"
#guard (ficRuling 6007).comment.contains "Each creature you control can be counted for only one of those checks"

#guard
  -- 5846 / 5952 / 6007: Exact bipartite matching for Party:
  -- Cleric + Cleric Wizard + Warrior + Rogue = full party (4 distinct roles);
  -- Cleric + Cleric Wizard + Warrior (only 3 creatures) is NOT a full party;
  -- The Destined Thief skips discarding when you have a full party (5897).
  let clericDef := fromOracle ["Test Cleric", "{W}", "Creature — Human Cleric", "1/1"]
  let clericWizDef := fromOracle ["Test Cleric Wizard", "{W}{U}", "Creature — Human Cleric Wizard", "1/1"]
  let warriorDef := fromOracle ["Test Warrior", "{R}", "Creature — Human Warrior", "2/2"]
  let gPartial := addPermanent (addPermanent (addPermanent (addPermanent ficMain2 clericDef ⟨0⟩ ⟨0⟩) clericWizDef ⟨0⟩ ⟨0⟩) warriorDef ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let env0 : EvalEnv := { controller := ⟨0⟩ }
  let notFull3 := !EvalExpr.evalPlayerPred gPartial env0 ⟨0⟩ .hasFullParty
  -- Adding The Destined Thief (Rogue) completes the 4-role party (Cleric, Cleric Wizard -> Wizard, Warrior, Rogue)!
  let gFull := addPermanent gPartial theDestinedThief ⟨0⟩ ⟨0⟩
  let isFull4 := EvalExpr.evalPlayerPred gFull env0 ⟨0⟩ .hasFullParty
  -- Combat damage with full party draws 3 cards and skips discarding (5897).
  let gFull := readyCreaturesFic2 (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToHand gFull mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩)
  let gAtk := skipToPending gFull .declareAttackers 40
  let thief := namedPermanent gAtk "The Destined Thief"
  let gAfterAtk := mustApply gAtk ⟨0⟩ (.declareAttackers #[thief.id])
  let gAfterBlk := mustApply (skipToPending gAfterAtk .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gDmg := Idle.settle (skipTo gAfterBlk .postcombatMain 80) 40
  -- Started with 1 Mountain in hand, drew 3 Mountains, did NOT discard -> 4 cards in hand!
  let noDiscardWhenFull := (gDmg.handObjects ⟨0⟩).size == 4
  notFull3 && isFull4 && noDiscardWhenFull

/-! ## Adapt (`CR 701.46`): `Incubation Druid` (`959`, `5848`, `6037`) -/

#guard (ficRuling 5848).comment.contains "loses all of its +1/+1 counters, it can adapt again"
#guard (ficRuling 6037).comment.contains "if the creature has a +1/+1 counter on it for any reason, you simply won't put any +1/+1 counters on it"

#guard
  -- 6037 / 5848: Incubation Druid activates {3}{G}{G}: Adapt 3 -> puts 3 +1/+1 counters.
  -- Activating Adapt 3 again while it still has +1/+1 counters adds 0 counters (still 3).
  -- Removing all +1/+1 counters lets it adapt again back to 3 +1/+1 counters!
  let g0 := withGreenMana (addPermanent ficMain2 incubationDruid ⟨0⟩ ⟨0⟩) ⟨0⟩ 15
  let g0 := readyCreaturesFic2 g0
  let druid0 := namedPermanent g0 "Incubation Druid"
  -- Activated ability index 1 is `{3}{G}{G}: Adapt 3` (index 0 is mana ability `{T}: ...`).
  let adaptIdx := (druid0.printed.activatedAbilities.findIdx? fun ab => !ab.isManaAbility).getD 1
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate druid0.id adaptIdx)) ⟨0⟩ .pay) 40
  let ctrsAfterFirst := (namedPermanent g1 "Incubation Druid").status.plusOnePlusOne
  -- Activate Adapt 3 a second time while counters remain -> stays at 3 (6037)!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate (namedPermanent g1 "Incubation Druid").id adaptIdx)) ⟨0⟩ .pay) 40
  let ctrsAfterSecond := (namedPermanent g2 "Incubation Druid").status.plusOnePlusOne
  -- Remove all +1/+1 counters -> can adapt again to 3 (5848)!
  let g3 := g2.recordRemoveCounters (namedPermanent g2 "Incubation Druid").id .plusOnePlusOne 3
  let ctrsRemoved := (namedPermanent g3 "Incubation Druid").status.plusOnePlusOne
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.activate (namedPermanent g3 "Incubation Druid").id adaptIdx)) ⟨0⟩ .pay) 40
  let ctrsAfterReAdapt := (namedPermanent g4 "Incubation Druid").status.plusOnePlusOne
  ctrsAfterFirst == 3 && ctrsAfterSecond == 3 && ctrsRemoved == 0 && ctrsAfterReAdapt == 3

/-! ## Support (`CR 701.41`): `Blitzball Stadium` & `Generous Patron` (`4110`, `4112`, `5902`) -/

#guard (ficRuling 4110).comment.contains "Support can target a creature another player controls"
#guard (ficRuling 5902).comment.contains "supporting two different creatures you don't control, Generous Patron's last ability triggers for each"

#guard
  -- 4110 / 5902: Casting Generous Patron (Support 2) targeting two opponent creatures puts
  -- one +1/+1 counter on each opponent creature and triggers Generous Patron twice (drawing 2 cards)!
  let g0 := withGreenMana (addToLibraryTop (addToLibraryTop (addPermanent (addPermanent (addToHand ficMain2 generousPatron ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) mountain ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 6
  let patH := handCardNamed g0 ⟨0⟩ "Generous Patron"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast patH.id)) ⟨0⟩ .pay
  let gEtb := passBoth gCast
  let bear := namedPermanent gEtb "Grizzly Bears"
  let giant := namedPermanent gEtb "Hill Giant"
  let gT := mustApply gEtb ⟨0⟩ (.targets #[.permanent bear.id, .permanent giant.id])
  let gDone := Idle.settle gT 40
  let bearCtr := (namedPermanent gDone "Grizzly Bears").status.plusOnePlusOne == 1
  let giantCtr := (namedPermanent gDone "Hill Giant").status.plusOnePlusOne == 1
  let drewTwo := (gDone.handObjects ⟨0⟩).size == 2
  bearCtr && giantCtr && drewTwo

end Mtg.Engine.FicRulingTests.Part2

-- Merged from FicOracleTests3.lean
/-
# Engine behavior for FINAL FANTASY Commander (FIC) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for Wave C high-precision FIC
rulings:
- **`Gatta and Luzzu`** (`5862`, `CR 615.12`): prevents damage to target
  creature you control and puts that many `+1/+1` counters on it; when damage
  can't be prevented (`Impractical Joke`), damage is still dealt AND the
  `+1/+1` counters are STILL placed on it.
- **`Garland, Royal Kidnapper`** (`5858`, `6027`, `6028`): ETB makes target
  opponent the monarch, triggering Garland to steal that opponent's creature
  for as long as they're the monarch (`+2/+2`, can't be sacrificed); losing
  monarch reverts control immediately, and losing monarch while the trigger is
  on the stack prevents control from being gained at all.
- **`Noctis, Heir Apparent`** (`5834`): `{3}` exiles Noctis and returns it
  tapped and attacking at its owner's next declare attackers step even when
  the owner declares zero attackers, and it can't be blocked that combat.
- **`Sin, Unending Cataclysm`** (`5879`, `5948`, `5949`): as-enters removes
  all counters from chosen permanents and enters with twice that many `+1/+1`
  counters; dies trigger puts all counter kinds (not just `+1/+1`) onto target
  creature you control and shuffles Sin into owner's library (fizzling cleanly
  if target becomes illegal).
- **`Summon: Magus Sisters` & `Umaro, Raging Yeti`** (`5790`, `5791`, `5909`,
  `5910`, `5987`): random mode selection happens on the stack before targets,
  strictly excluding modes with no legal targets.
- **`Judgment of Alexander`**: prevents damage from opponent's creature and
  queues reflexive trigger for your commander creature to deal damage equal to
  its power to that creature, while preventing noncreature damage (Lightning
  Bolt) without triggering the creature-only reflexive ability.
-/

namespace Mtg.Engine.FicRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def ficMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyCreaturesFic3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Gatta and Luzzu` (`5862`, `CR 615.12`) -/

#guard (ficRuling 5862).comment.contains "If damage that can't be prevented is dealt to the target creature"

#guard
  -- 5862: Gatta and Luzzu prevents normal damage to target creature and puts that many +1/+1 counters on it;
  -- when damage can't be prevented (CR 615.12), damage IS dealt AND the +1/+1 counters are STILL put on it!
  let unprevSpell := fromOracle [
    "Wild Slash Test",
    "{R}",
    "Instant",
    "Damage can't be prevented this turn.",
    "Wild Slash Test deals 2 damage to any target."
  ]
  -- (a) Normal preventable Lightning Bolt (3 damage) -> 0 damage marked, +3 +1/+1 counters!
  let gA0 := withWhiteMana (withRedMana (addPermanent (addToHand (addToHand ficMain3 gattaAndLuzzu ⟨0⟩) lightningBolt ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨1⟩ 4) ⟨0⟩ 6
  let glH := handCardNamed gA0 ⟨0⟩ "Gatta and Luzzu"
  let gA1 := passBoth (mustApply (mustApply gA0 ⟨0⟩ (.cast glH.id)) ⟨0⟩ .pay)
  let bearA := namedPermanent gA1 "Grizzly Bears"
  let gA2 := Idle.settle (mustApply gA1 ⟨0⟩ (.target (.permanent bearA.id))) 40
  let gA3 := mustApply gA2 ⟨0⟩ .pass
  let boltA := handCardNamed gA3 ⟨1⟩ "Lightning Bolt"
  let gA4 := Idle.settle (mustApply (mustApply (mustApply gA3 ⟨1⟩ (.cast boltA.id)) ⟨1⟩ (.target (.permanent bearA.id))) ⟨1⟩ .pay) 40
  let bearAFinal := namedPermanent gA4 "Grizzly Bears"
  let normalOk := bearAFinal.status.damage == 0 && bearAFinal.status.plusOnePlusOne == 3
  -- (b) Unpreventable 2 damage -> 2 damage IS marked AND 2 +1/+1 counters are STILL put on Grizzly Bears (5862)!
  let gB0 := withWhiteMana (withRedMana (addPermanent (addToHand (addToHand ficMain3 gattaAndLuzzu ⟨0⟩) unprevSpell ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨1⟩ 4) ⟨0⟩ 6
  let glH2 := handCardNamed gB0 ⟨0⟩ "Gatta and Luzzu"
  let gB1 := passBoth (mustApply (mustApply gB0 ⟨0⟩ (.cast glH2.id)) ⟨0⟩ .pay)
  let bearB := namedPermanent gB1 "Grizzly Bears"
  let gB2 := Idle.settle (mustApply gB1 ⟨0⟩ (.target (.permanent bearB.id))) 40
  let gB3 := mustApply gB2 ⟨0⟩ .pass
  let wsB := handCardNamed gB3 ⟨1⟩ "Wild Slash Test"
  let gB4 := Idle.settle (mustApply (mustApply (mustApply gB3 ⟨1⟩ (.cast wsB.id)) ⟨1⟩ (.target (.permanent bearB.id))) ⟨1⟩ .pay) 40
  let bearBFinal := namedPermanent gB4 "Grizzly Bears"
  let unprevOk := bearBFinal.status.damage == 2 && bearBFinal.status.plusOnePlusOne == 2
  normalOk && unprevOk

/-! ## `Garland, Royal Kidnapper` (`5858`, `6027`, `6028`) -/

#guard (ficRuling 5858).comment.contains "can't try to sacrifice a creature you control but don't own"
#guard (ficRuling 6027).comment.contains "creatures you control but don't own can't be sacrificed for any reason"
#guard (ficRuling 6028).comment.contains "if that opponent stops being the monarch before it resolves, you won't gain control"

#guard
  -- 6027 & 6028: Garland's ETB makes ⟨1⟩ the monarch -> triggers Garland to steal ⟨1⟩'s Hill Giant
  -- for as long as ⟨1⟩ is the monarch, giving it +2/+2 (5/5) and cantSacrifice; when ⟨0⟩ becomes the
  -- monarch, control of Hill Giant reverts immediately to ⟨1⟩!
  let g0 := everyColor (addPermanent (addToHand ficMain3 garlandRoyalKidnapper ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let garH := handCardNamed g0 ⟨0⟩ "Garland, Royal Kidnapper"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast garH.id)) ⟨0⟩ .pay)
  -- Target ⟨1⟩ with Garland's ETB ("target opponent becomes the monarch").
  let g2 := mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))
  let g3 := passBoth g2
  -- ⟨1⟩ is now the monarch, and Garland's second ability triggers targeting Hill Giant!
  let hg := namedPermanent g3 "Hill Giant"
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.target (.permanent hg.id))) 40
  let hgStolen := namedPermanent g4 "Hill Giant"
  let stoleAndBuffed := (g4.player ⟨1⟩).isMonarch && g4.controlledBy hgStolen ⟨0⟩ &&
    g4.power hgStolen == 5 && g4.toughness hgStolen == 5 && g4.cantSacrificeObject ⟨0⟩ hgStolen
  -- Now ⟨0⟩ becomes the monarch -> control of Hill Giant immediately reverts to ⟨1⟩!
  let crownSpell := fromOracle ["Become Monarch Test", "{W}", "Instant", "You become the monarch."]
  let g5 := addToHand g4 crownSpell ⟨0⟩
  let crH := handCardNamed g5 ⟨0⟩ "Become Monarch Test"
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.cast crH.id)) ⟨0⟩ .pay) 40
  let reverted := (g6.player ⟨0⟩).isMonarch && !(g6.player ⟨1⟩).isMonarch &&
    g6.controlledBy (namedPermanent g6 "Hill Giant") ⟨1⟩
  -- 6028: While Garland's steal trigger is on the stack, if ⟨1⟩ stops being the monarch BEFORE it resolves,
  -- ⟨0⟩ never gains control of Hill Giant at all!
  let gR0 := addToHand g3 crownSpell ⟨0⟩
  let gR1 := mustApply gR0 ⟨0⟩ (.target (.permanent hg.id))
  let crH2 := handCardNamed gR1 ⟨0⟩ "Become Monarch Test"
  let gR2 := Idle.settle (mustApply (mustApply gR1 ⟨0⟩ (.cast crH2.id)) ⟨0⟩ .pay) 40
  let neverStolen := (gR2.player ⟨0⟩).isMonarch && gR2.controlledBy (namedPermanent gR2 "Hill Giant") ⟨1⟩
  stoleAndBuffed && reverted && neverStolen

/-! ## `Noctis, Heir Apparent` (`5834`) -/

#guard (ficRuling 5834).comment.contains "return during its owner's next declare attackers step after that player has finished declaring attackers. It will return even if its owner declares no attackers"

#guard
  -- 5834: Activating Noctis's Warp-Strike ({3}: Exile Noctis...) exiles Noctis; on owner's next
  -- declare attackers step, EVEN WHEN declaring zero attackers, Noctis returns tapped and attacking
  -- and can't be blocked that combat!
  let g0 := withWhiteMana (addPermanent (addPermanent ficMain3 noctisHeirApparent ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let noc0 := namedPermanent g0 "Noctis, Heir Apparent"
  let gEx := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate noc0.id 0)) ⟨0⟩ .pay) 40
  let exiledOk := !onBattlefield gEx "Noctis, Heir Apparent" && !(exiledCopies gEx "Noctis, Heir Apparent").isEmpty
  -- Advance to ⟨0⟩'s declare attackers step and declare ZERO attackers!
  let gDeclAtk := skipToPending gEx .declareAttackers 40
  let gZeroAtk := mustApply gDeclAtk ⟨0⟩ (.declareAttackers #[])
  -- Noctis's delayed trigger is now on the stack -> settle it!
  let gReturned := Idle.settle gZeroAtk 40
  let nocBf := namedPermanent gReturned "Noctis, Heir Apparent"
  let returnedAttacking := nocBf.status.tapped && nocBf.status.attackingTarget == some (.player ⟨1⟩)
  -- Proceed to declare blockers: Grizzly Bears CANNOT block Noctis ("can't be blocked that combat")!
  let gDeclBlk := skipToPending gReturned .declareBlockers 40
  let bear := namedPermanent gDeclBlk "Grizzly Bears"
  let nocInBlk := namedPermanent gDeclBlk "Noctis, Heir Apparent"
  let cantBeBlocked := !gDeclBlk.canBlock bear nocInBlk
  exiledOk && returnedAttacking && cantBeBlocked

/-! ## `Sin, Unending Cataclysm` (`5879`, `5948`, `5949`) -/

#guard (ficRuling 5879).comment.contains "target creature is an illegal target as Sin's last ability tries to resolve"
#guard (ficRuling 5948).comment.contains "put the same number of each kind of counter Sin had when it died"
#guard (ficRuling 5949).comment.contains "puts all counters that were on Sin onto the target creature, not just its +1/+1 counters"

#guard
  -- 5948 / 5949: As Sin enters, remove all counters (2 +1/+1 and 1 shield = 3 counters) from
  -- Grizzly Bears -> Sin enters with 2 * 3 = 6 +1/+1 counters! Put a flying counter on Sin too,
  -- destroy Sin -> Sin's dies trigger puts 6 +1/+1 counters AND 1 flying counter onto Gray Ogre
  -- and shuffles Sin into owner's library!
  let g0 := everyColor (addPermanent (addPermanent (addToHand ficMain3 sinUnendingCataclysm ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩) ⟨0⟩ 10
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.recordPutCounters bear0.id .plusOnePlusOne 2
  let g0 := g0.recordPutCounters bear0.id .shield 1
  let sinH := handCardNamed g0 ⟨0⟩ "Sin, Unending Cataclysm"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast sinH.id)) ⟨0⟩ .pay
  let gEtb0 := passBoth gCast
  -- Choose Grizzly Bears to remove all counters from, then decline to finish!
  let gEtb1 :=
    match gEtb0.pending with
    | .chooseReplacement _ _ => mustApply gEtb0 ⟨0⟩ (.choosePermanents #[bear0.id])
    | _ => gEtb0
  let gEtb2 :=
    match gEtb1.pending with
    | .chooseReplacement _ _ => mustApply gEtb1 ⟨0⟩ .decline
    | _ => gEtb1
  let gSinBf := Idle.settle gEtb2 40
  let sinBf := namedPermanent gSinBf "Sin, Unending Cataclysm"
  let bearAfter := namedPermanent gSinBf "Grizzly Bears"
  let removedAndDoubled := !bearAfter.status.hasCounters && sinBf.status.plusOnePlusOne == 6
  -- Put a flying counter on Sin, then destroy Sin and target Gray Ogre!
  let gWithFly := gSinBf.recordPutCounters sinBf.id .flying 1
  let gKilled := gWithFly.destroyPermanent (namedPermanent gWithFly "Sin, Unending Cataclysm")
  let gTrig := gKilled.receivePriority ⟨0⟩
  let ogre := namedPermanent gTrig "Gray Ogre"
  let gDone := Idle.settle (mustApply gTrig ⟨0⟩ (.target (.permanent ogre.id))) 40
  let ogreFinal := namedPermanent gDone "Gray Ogre"
  let copiedAllCounters := ogreFinal.status.plusOnePlusOne == 6 && ogreFinal.status.counterCount .flying == 1
  let sinInLib := gDone.objects.any (fun o => o.name == "Sin, Unending Cataclysm" && o.zone == .library ⟨0⟩)
  removedAndDoubled && copiedAllCounters && sinInLib

/-! ## `Summon: Magus Sisters` & `Umaro, Raging Yeti` (`5790`, `5791`, `5909`, `5910`, `5987`) -/

#guard (ficRuling 5790).comment.contains "Umaro's triggered ability on the stack, you choose a mode at random"
#guard (ficRuling 5791).comment.contains "Summon: Magus Sisters's chapter abilities on the stack, you choose a mode at random"
#guard (ficRuling 5910).comment.contains "no legal target for the last mode, that mode can't be chosen"

#guard
  -- 5790 / 5910: Umaro, Raging Yeti chooses one mode at random at beginning of combat on your turn;
  -- when all players & creatures have shroud (making mode 3 "deals 5 damage to any target" have no
  -- legal target), mode 3 is excluded and the random request only asks over the 2 eligible modes!
  let g0 := addPermanent ficMain3 umaroRagingYeti ⟨0⟩ ⟨0⟩
  let um0 := namedPermanent g0 "Umaro, Raging Yeti"
  -- Give both players shroud (via protection from everything) and Umaro shroud so mode 3 has NO legal target.
  let g0 := g0.createEffect (.playerRule ⟨0⟩ (.protectionFrom .everything none none) .indefinite)
  let g0 := g0.createEffect (.playerRule ⟨1⟩ (.protectionFrom .everything none none) .indefinite)
  let g0 := g0.createEffect (.layered (.objects #[um0.id]) (.abilities { keywords := #[Keyword.shroud] } .none) .indefinite)
  let applyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
    match g.apply p a with | .ok g' => g' | .error e => panic! e
  let gComb := applyRaw (applyRaw g0 ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Umaro's trigger asks for `.chooseIndex 2` (NOT 3!), excluding mode 3!
  let onlyTwoEligible := gComb.pending == .resolveRandom (.chooseIndex 2)
  -- Choosing index 0 picks mode 1 ("Other creatures you control get +3/+0 and gain trample").
  let gPicked := mustApply gComb ⟨0⟩ (.supplyIndex 0)
  let gRes := Idle.settle gPicked 40
  onlyTwoEligible && onBattlefield gRes "Umaro, Raging Yeti"

/-! ## `Judgment of Alexander` -/

#guard
  -- Judgment of Alexander prevents all damage to you this turn from opponent's sources:
  -- (a) When opponent's attacking creature would deal combat damage to you, it is prevented AND
  --     the reflexive trigger makes your commander creature deal damage equal to its power to it!
  -- (b) When opponent's Lightning Bolt would deal damage to you, it is prevented WITHOUT triggering
  --     the creature-only reflexive trigger!
  let cmdDef := fromOracle ["Test Commander", "{2}{W}", "Legendary Creature — Human Knight", "4/4"]
  let g0 := addPermanent (addToHand ficMain3 judgmentOfAlexander ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let (g0, _) := g0.allocObject cmdDef ⟨0⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  -- Advance to ⟨1⟩'s turn, cast Judgment of Alexander, let Hill Giant (3/3) attack ⟨0⟩!
  let g1Turn := readyCreaturesFic3 (skipTo (passBoth (skipTo g0 .end 60)) .precombatMain 60)
  let g1Pass := withWhiteMana (mustApply g1Turn ⟨1⟩ .pass) ⟨0⟩ 6
  let joaH := handCardNamed g1Pass ⟨0⟩ "Judgment of Alexander"
  let gJoa := Idle.settle (mustApply (mustApply g1Pass ⟨0⟩ (.cast joaH.id)) ⟨0⟩ .pay) 40
  let gDeclAtk := skipToPending gJoa .declareAttackers 40
  let hg := namedPermanent gDeclAtk "Hill Giant"
  let gAtk := mustApply gDeclAtk ⟨1⟩ (.declareAttackers #[hg.id])
  let gBlk := mustApply (skipToPending gAtk .declareBlockers 40) ⟨0⟩ (.declareBlockers #[])
  let gAfterDmg := Idle.settle (skipTo gBlk .postcombatMain 80) 40
  -- ⟨0⟩ took 0 damage (still 20 life), and Test Commander (4 power) dealt 4 lethal damage to Hill Giant (3/3)!
  let preventedAndKilled := (gAfterDmg.player ⟨0⟩).life == 20 && !onBattlefield gAfterDmg "Hill Giant"
  -- (b) Opponent casts Lightning Bolt at ⟨0⟩ after Judgment of Alexander -> 0 damage, NO reflexive trigger!
  let gB0 := withRedMana (addToHand gJoa lightningBolt ⟨1⟩) ⟨1⟩ 2
  let bolt := handCardNamed gB0 ⟨1⟩ "Lightning Bolt"
  let gB1 := Idle.settle (mustApply (mustApply (mustApply gB0 ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let boltPrevented := (gB1.player ⟨0⟩).life == 20
  preventedAndKilled && boltPrevented

end Mtg.Engine.FicRulingTests.Part3

-- Merged from FicOracleTests4.lean
/-
# Engine behavior for FINAL FANTASY Commander (FIC) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for FIC casting permissions,
cost reductions, and multi-player resolution ops:
- **`Edgar, Master Machinist`** (`5802`, `5855`, `6071`): cast one artifact
  spell per turn from your graveyard, entering tapped; obeys sorcery-speed
  timing and resolves even if Edgar leaves the battlefield.
- **`Hildibrand Manderville // Gentleman's Rise`** (`2046`, `2049`, `6068`):
  when Hildibrand dies, grants permission to cast ONLY `Gentleman's Rise`
  (Adventure) from your graveyard — not the front creature face.
- **`Locke, Treasure Hunter`** (`5788`, `5922`, `6069`): mills each player on
  combat damage, creates at most one Treasure even when multiple lands are
  milled, and lets you cast ONE spell from among all milled cards across
  graveyards (casting one consumes the group permission), even if Locke leaves.
- **`Urianger Augurelt`** (`5868`, `5972`, `6015`, `6073`): Draw Arcanum
  exiles top card face down; Play Arcanum grants until-EOT play permission with
  `{2}` generic cost reduction on spells, and playing/casting from exile gains
  2 life.
- **`Professor Hojo`** (`5942`, `5943`): reduces generic mana by `{2}` on the
  first activated ability targeting a creature during your turn (not colored
  mana, not the second activation) and triggers draw a card before the ability
  resolves.
- **`Flash Photography`**: target-dependent self-flash allows casting at
  instant speed targeting a permanent you control while forbidding instant-speed
  targeting of an opponent's permanent.
- **`Lifestream's Blessing`** (`5795`, `6003`): draws cards equal to the
  greatest power among creatures you controlled as you CAST the spell, even if
  that creature dies before resolution.
- **`Snort`** (`5772`): opponent with an EMPTY hand may still choose to discard
  their hand, draws five cards, and still takes 5 damage.
- **`Scholar of New Horizons`** (`6063`): when an opponent controls more lands,
  searcher may choose either battlefield tapped (mode 1) or hand (mode 0); when
  no opponent controls more lands, card goes directly to hand.
-/

namespace Mtg.Engine.FicRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def ficMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFic4 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFic4 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Edgar, Master Machinist` (`5802`, `6071`) -/

#guard (ficRuling 5802).comment.contains "Edgar must be under your control in order to start casting an artifact spell"
#guard (ficRuling 6071).comment.contains "You must still pay all costs and follow any timing restrictions"

#guard
  -- 5802 / 6071: Cast an artifact spell from your graveyard via Edgar -> enters tapped;
  -- cannot cast a second artifact from graveyard in the same turn!
  let artDef := fromOracle ["Test Relic", "{1}", "Artifact", "{T}: Add {C}."]
  let g0 := withWhiteMana (addPermanent (addToGraveyard (addToGraveyard ficMain4 artDef ⟨0⟩) artDef ⟨0⟩) edgarMasterMachinist ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let rel1 := namedGraveyardCard g0 ⟨0⟩ "Test Relic"
  let canCast1 := g0.canCast ⟨0⟩ rel1
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rel1.id)) ⟨0⟩ .pay) 40
  let relBf := namedPermanent g1 "Test Relic"
  let enteredTapped := relBf.status.tapped
  let rel2 := namedGraveyardCard g1 ⟨0⟩ "Test Relic"
  let cantCastSecond := !g1.canCast ⟨0⟩ rel2
  canCast1 && enteredTapped && cantCastSecond

/-! ## `Hildibrand Manderville // Gentleman's Rise` (`6068`) -/

#guard (ficRuling 6068).comment.contains "normal timing permissions and restrictions for Gentleman's Rise"

#guard
  -- 6068: When Hildibrand Manderville dies, you may cast Gentleman's Rise (Adventure) from your
  -- graveyard this turn, NOT Hildibrand's front creature face!
  let g0 := everyColor (addPermanent ficMain4 hildibrandManderville ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let hil0 := namedPermanent g0 "Hildibrand Manderville"
  let g1 := Idle.settle ((g0.destroyPermanent hil0).receivePriority ⟨0⟩) 40
  let hilGy := namedGraveyardCard g1 ⟨0⟩ "Hildibrand Manderville"
  let cantFront := !g1.canCastFrontFace ⟨0⟩ hilGy
  let canAdv := g1.canCastAdventure ⟨0⟩ hilGy
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.castAdventure hilGy.id)) ⟨0⟩ .pay) 40
  let zombieMade := g2.battlefield.any (fun o => o.printed.isToken && g2.hasSubtype o .zombie)
  let exiledAfterAdv := !(exiledCopies g2 "Hildibrand Manderville").isEmpty
  cantFront && canAdv && zombieMade && exiledAfterAdv

/-! ## `Locke, Treasure Hunter` (`5788`, `5922`, `6069`) -/

#guard (ficRuling 5788).comment.contains "Additional land cards milled beyond the first won't cause you to create additional Treasures"
#guard (ficRuling 5922).comment.contains "Losing control of Locke after the last ability has triggered won't affect your ability"

#guard
  -- 5788 / 5922: Locke deals combat damage -> mills both players; creates at most 1 Treasure
  -- even when both milled cards are lands; when nonland cards are milled (one in each graveyard),
  -- you may cast ONE of them (even from opponent's graveyard!), and casting it consumes the
  -- shared permission for the other milled card!
  let gA0 := readyCreaturesFic4 (addToLibraryTop (addToLibraryTop (addPermanent ficMain4 lockeTreasureHunter ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) forest ⟨1⟩)
  let gA1 := mustApply (skipToPending gA0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[(namedPermanent gA0 "Locke, Treasure Hunter").id])
  let gA2 := mustApply (skipToPending gA1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gA3 := Idle.settle (skipTo gA2 .postcombatMain 80) 40
  let onlyOneTreasure := (gA3.battlefield.filter (fun o => gA3.hasSubtype o .treasure)).size == 1
  -- (b) Mill Grizzly Bears (⟨0⟩) and Shock (⟨1⟩): cast Shock from ⟨1⟩'s graveyard -> Grizzly Bears no longer castable!
  let gB0 := readyCreaturesFic4 (addToLibraryTop (addToLibraryTop (addPermanent ficMain4 lockeTreasureHunter ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) shock ⟨1⟩)
  let gB1 := mustApply (skipToPending gB0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[(namedPermanent gB0 "Locke, Treasure Hunter").id])
  let gB2 := mustApply (skipToPending gB1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gB3 := everyColor (Idle.settle (skipTo gB2 .postcombatMain 80) 40) ⟨0⟩ 6
  let oppShockGy := namedGraveyardCard gB3 ⟨1⟩ "Shock"
  let ownBearGy := namedGraveyardCard gB3 ⟨0⟩ "Grizzly Bears"
  let canBothInitially := gB3.canCast ⟨0⟩ oppShockGy && gB3.canCast ⟨0⟩ ownBearGy
  let gB4 := Idle.settle (mustApply (mustApply (mustApply gB3 ⟨0⟩ (.cast oppShockGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let shockCast := (gB4.player ⟨1⟩).life == 16
  let bearRevoked := !gB4.canCast ⟨0⟩ (namedGraveyardCard gB4 ⟨0⟩ "Grizzly Bears")
  onlyOneTreasure && canBothInitially && shockCast && bearRevoked

/-! ## `Urianger Augurelt` (`5868`, `5972`, `6015`) -/

#guard (ficRuling 5972).comment.contains "cost reduction applies only to generic mana in the total cost of spells you cast"
#guard (ficRuling 6015).comment.contains "Urianger Augurelt's first ability resolves before the spell"

#guard
  -- 5972 / 6015: Draw Arcanum exiles top card (Hill Giant, {3}{R}) face down linked to Urianger;
  -- Play Arcanum grants until-EOT play permission with {2} cost reduction ({1}{R} total!) and
  -- casting it from exile triggers Urianger to gain 2 life!
  let g0 := withRedMana (addToLibraryTop (addPermanent ficMain4 uriangerAugurelt ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩) ⟨0⟩ 2
  let g0 := readyCreaturesFic4 g0
  let ur0 := namedPermanent g0 "Urianger Augurelt"
  -- Activate Draw Arcanum (index 0) and accept exiling face down!
  let g1 := mustApply g0 ⟨0⟩ (.activate ur0.id 0)
  let g2 := passBoth g1
  let g3 :=
    match g2.pending with
    | .resolutionChoice _ _ => Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
    | _ => Idle.settle g2 40
  let exiledFaceDown := (exiledCopies g3 "Hill Giant").any (·.status.faceDown)
  -- Untap Urianger and activate Play Arcanum (index 1)!
  let g4 := g3.untapPermanent (namedPermanent g3 "Urianger Augurelt")
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.activate (namedPermanent g4 "Urianger Augurelt").id 1)) 40
  let hgEx := (exiledCopies g5 "Hill Giant")[0]!
  -- With only {R}{R} in pool, Hill Giant ({3}{R} reduced by {2} -> {1}{R}) is castable!
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.cast hgEx.id)) ⟨0⟩ .pay) 40
  let castAndGained := onBattlefield g6 "Hill Giant" && (g6.player ⟨0⟩).life == 22
  exiledFaceDown && castAndGained

/-! ## `Professor Hojo` (`5942`, `5943`) -/

#guard (ficRuling 5942).comment.contains "reduces only the amount of generic mana in the first activated ability you activate during your turn that targets a creature"
#guard (ficRuling 5943).comment.contains "resolves before the activated ability that caused it to trigger"

#guard
  -- 5942 / 5943: Professor Hojo reduces the generic cost of the first activated ability you activate
  -- during your turn targeting a creature by {2} (making "{2}: Target creature gets +1/+1" FREE!)
  -- and draws a card; the SECOND activation in the same turn is NOT reduced and costs {2}!
  let pumpArt := fromOracle [
    "Test Booster",
    "{1}",
    "Artifact",
    "{2}: Target creature gets +1/+1 until end of turn."
  ]
  let g0 := withWhiteMana (addToLibraryTop (addPermanent (addPermanent (addPermanent ficMain4 professorHojo ⟨0⟩ ⟨0⟩) pumpArt ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 1
  let art := namedPermanent g0 "Test Booster"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- With only 1 mana in pool, first activation ({2} reduced by {2} -> {0}) succeeds and draws 1 card!
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate art.id 0)) ⟨0⟩ (.target (.permanent bear.id))
  let g2 := Idle.settle (if g1.pending == .activateManaAbilities ⟨0⟩ then mustApply g1 ⟨0⟩ .pay else g1) 40
  let firstWorkedAndDrew := g2.power (namedPermanent g2 "Grizzly Bears") == 3 && (g2.handObjects ⟨0⟩).size == 1
  -- Second activation with only 1 mana in pool costs full {2} and reverses on payment (CR 602.2 / 734.1)!
  let gTry := mustApply (mustApply g2 ⟨0⟩ (.activate art.id 0)) ⟨0⟩ (.target (.permanent bear.id))
  let secondCostsTwo := gTry.proposedSpell.map (·.cost) == some (ManaCost.ofGeneric 2)
  let gTryPay := mustApply gTry ⟨0⟩ .pay
  let secondReversed := gTryPay.stack.isEmpty && gTryPay.power (namedPermanent gTryPay "Grizzly Bears") == 3
  firstWorkedAndDrew && secondCostsTwo && secondReversed

/-! ## `Flash Photography` (`1136`, `5691`) -/

#guard (ficRuling 5691).comment.contains "token copies exactly what was printed on the original permanent"

#guard
  -- Flash Photography may be cast at instant speed (during opponent's turn) targeting a permanent you
  -- control, but NOT targeting an opponent's permanent!
  let relicDef := fromOracle ["Test Relic", "{1}", "Artifact", "{T}: Add {C}."]
  let g0 := addPermanent (addPermanent (addToHand ficMain4 flashPhotography ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) relicDef ⟨1⟩ ⟨1⟩
  -- Advance to ⟨1⟩'s precombat main and pass priority to ⟨0⟩ (non-sorcery timing!).
  let gOpp := withBlueMana (mustApply (skipTo (passBoth (skipTo g0 .end 60)) .precombatMain 60) ⟨1⟩ .pass) ⟨0⟩ 6
  let fpH := handCardNamed gOpp ⟨0⟩ "Flash Photography"
  let bear := namedPermanent gOpp "Grizzly Bears"
  let relic := namedPermanent gOpp "Test Relic"
  let canStartAtInstant := gOpp.canCast ⟨0⟩ fpH
  let gProp := mustApply gOpp ⟨0⟩ (.cast fpH.id)
  -- Cannot target opponent's Test Relic at instant speed!
  let cantTargetOppPerm := isErrFic4 (gProp.apply ⟨0⟩ (.target (.permanent relic.id)))
  -- CAN target Grizzly Bears you control at instant speed -> creates a token copy of Grizzly Bears!
  let gRes := Idle.settle (mustApply (mustApply gProp ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let twoBears := (gRes.battlefield.filter (·.name == "Grizzly Bears")).size == 2
  canStartAtInstant && cantTargetOppPerm && twoBears

/-! ## `Lifestream's Blessing` (`5795`, `6003`) -/

#guard (ficRuling 6003).comment.contains "value of X is determined only once, as you cast Lifestream's Blessing"

#guard
  -- 6003: Cast Lifestream's Blessing while controlling Hill Giant (3 power); opponent kills Hill Giant
  -- with Lightning Bolt before Lifestream's Blessing resolves -> you STILL draw 3 cards!
  let g0 := withGreenMana (withRedMana (addPermanent (addToHand (addToHand ficMain4 lifestreamsBlessing ⟨0⟩) lightningBolt ⟨1⟩) hillGiant ⟨0⟩ ⟨0⟩) ⟨1⟩ 2) ⟨0⟩ 6
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let lbH := handCardNamed g0 ⟨0⟩ "Lifestream's Blessing"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast lbH.id)) ⟨0⟩ .pay
  let gPass := mustApply gCast ⟨0⟩ .pass
  let hg := namedPermanent gPass "Hill Giant"
  let bolt := handCardNamed gPass ⟨1⟩ "Lightning Bolt"
  let gBolt := mustApply (mustApply (mustApply gPass ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent hg.id))) ⟨1⟩ .pay
  let gDone := Idle.settle gBolt 40
  let hgDead := !onBattlefield gDone "Hill Giant"
  let drewThree := (gDone.handObjects ⟨0⟩).size == 3
  hgDead && drewThree

/-! ## `Snort` (`5772`) & `Scholar of New Horizons` (`6063`) -/

#guard (ficRuling 5772).comment.contains "choose to discard their hand even if their hand contains zero cards. Snort will still deal 5 damage"
#guard (ficRuling 6063).comment.contains "choose to put the card into your hand rather than onto the battlefield even if an opponent controls more lands"

#guard
  -- 5772: Snort lets opponent with EMPTY hand choose to discard their hand -> draws 5 cards and
  -- STILL takes 5 damage!
  let g0 := withRedMana (addToHand ficMain4 snort ⟨0⟩) ⟨0⟩ 6
  let g0 := (List.range 6).foldl (fun g _ => addToLibraryTop g mountain ⟨1⟩) g0
  let snH := handCardNamed g0 ⟨0⟩ "Snort"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast snH.id)) ⟨0⟩ .pay)
  -- ⟨0⟩ declines; ⟨1⟩ (empty hand!) chooses YES (accept)!
  let g2 := mustApply g1 ⟨0⟩ .decline
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ .accept) 40
  let oppDrew5 := (g3.handObjects ⟨1⟩).size == 5
  let oppTook5 := (g3.player ⟨1⟩).life == 15
  oppDrew5 && oppTook5

#guard
  -- 6063: Scholar of New Horizons enters with a +1/+1 counter; when opponent controls more lands,
  -- activating {T}, remove a counter searches for a Plains and lets you choose hand (mode 0) OR
  -- battlefield tapped (mode 1)!
  let g0 := addPermanent (addPermanent (addToLibraryTop ficMain4 plains ⟨0⟩) scholarOfNewHorizons ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩
  let g0 := readyCreaturesFic4 g0
  let sch := namedPermanent g0 "Scholar of New Horizons"
  let g0 := g0.recordPutCounters sch.id .plusOnePlusOne 1
  let gAct0 := mustApply g0 ⟨0⟩ (.activate sch.id 0)
  let gAct1 :=
    match gAct0.pending with
    | .resolutionChoice _ _ => mustApply gAct0 ⟨0⟩ (.choosePermanents #[sch.id])
    | _ => gAct0
  let gSearch := passBoth gAct1
  let plId := (gSearch.objects.find? (fun o => o.name == "Plains" && o.zone == .library ⟨0⟩)).get!.id
  let gPicked := mustApply gSearch ⟨0⟩ (.choosePermanents #[plId])
  -- Mode 1 -> battlefield tapped; Mode 0 -> hand (6063)!
  let gToBf := Idle.settle (mustApply gPicked ⟨0⟩ (.chooseMode 1)) 40
  let gToHand := Idle.settle (mustApply gPicked ⟨0⟩ (.chooseMode 0)) 40
  let bfOk := onBattlefield gToBf "Plains" && (namedPermanent gToBf "Plains").status.tapped
  let handOk := !onBattlefield gToHand "Plains" && (gToHand.handObjects ⟨0⟩).any (·.name == "Plains")
  bfOk && handOk

end Mtg.Engine.FicRulingTests.Part4
