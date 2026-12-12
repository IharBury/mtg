import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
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

namespace Mtg.Engine.FicRulingTests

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

end Mtg.Engine.FicRulingTests
