import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common


/-!
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 4)

Fourth slice of the MSH judge-ruling checks, from Mjölnir through Iron Man Armor.
-/

namespace Mtg.Engine.MshRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-- Rulings 177 / 179 / 237: Mjölnir doubles after assignment; two hammers
multiply by four; prevention of all damage skips Mjölnir. -/
def mjolnirDoubleOk : Bool :=
  let g := addPermanent afterDraw mjLnirHammerOfThor ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let hammer := namedPermanent g "Mjölnir, Hammer of Thor"
  let ogre := namedPermanent g "Gray Ogre"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.attachSourceTo hammer ogre
  let gHit := g.dealDamageFrom ogre.name bears 2 (source := some (namedPermanent g "Gray Ogre"))
  (namedPermanent gHit "Grizzly Bears").status.damage == 4 &&
    (let g := addPermanent g mjLnirHammerOfThor ⟨0⟩ ⟨0⟩
     let hammers := g.battlefield.filter (fun o => o.name == "Mjölnir, Hammer of Thor")
     let ogre := namedPermanent g "Gray Ogre"
     let g :=
       hammers.foldl (fun acc h => acc.attachSourceTo (acc.object! h.id) ogre) g
     let bears := namedPermanent g "Grizzly Bears"
     let g := g.dealDamageFrom ogre.name bears 2 (source := some (namedPermanent g "Gray Ogre"))
     (namedPermanent g "Grizzly Bears").status.damage == 8) &&
    (let gPrev := g.createEffect (.preventDamageWhileSource ogre.id ogre.id)
     let gPrev := gPrev.dealDamageFrom ogre.name (namedPermanent gPrev "Grizzly Bears") 2
       (source := some (namedPermanent gPrev "Gray Ogre"))
     (namedPermanent gPrev "Grizzly Bears").status.damage == 0 &&
       gPrev.log.any (fun s => mentions s "prevented")) &&
    (mshRuling 529).comment.contains "chooses the order" &&
    (mshRuling 531).comment.contains "divided or assigned before doubling" &&
    (mshRuling 589).comment.contains "multiplied by four"

#guard mjolnirDoubleOk

/-- Ruling 531: combat assignment is doubled after the split. -/
def mjolnirCombatDivideOk : Bool :=
  let g := addPermanent afterDraw mjLnirHammerOfThor ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let hammer := namedPermanent g "Mjölnir, Hammer of Thor"
  let ogre := namedPermanent g "Gray Ogre"
  let giant := namedPermanent g "Hill Giant"
  let g := g.attachSourceTo hammer ogre
  let g := (g.markAttacking ogre.id (some (.player ⟨1⟩))).markBlocked ogre.id
  let g := g.record (GameEvent.rules g.turnNumber
    (.combat (.damageAssigned false true
      #[{ source := ogre.id, toCreatures := #[(giant.id, 1)], toPlayer := 2 }]))
    (.turnBased (.assignCombatDamage false)))
  let g := g.dealAssignedCombatDamage
  (namedPermanent g "Hill Giant").status.damage == 2 &&
    (g.player ⟨1⟩).life == 20 - 4

#guard mjolnirCombatDivideOk

/-- Ruling 556: a creature not controlled by the target opponent is illegal,
but the ability may still reveal. -/
def cloakIllegalCreatureStillResolvesOk : Bool :=
  let g := addToHand afterDraw lightningBolt ⟨1⟩
  let g := addPermanent g cloakAndDaggerEntwined ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let cloak := namedPermanent g "Cloak and Dagger, Entwined"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyTriggeredAbility ⟨0⟩ cloakAndDaggerEntwined.triggeredAbilities[0]!
    (some cloak.id) #[Target.player ⟨1⟩, Target.permanent bears.id]
  let bearsOffered :=
    match g.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates.contains bears.id
    | _ => false
  logContains g "reveals their hand" &&
    !bearsOffered &&
    onBattlefield g "Grizzly Bears" &&
    (mshRuling 556).comment.contains "illegal target"

#guard cloakIllegalCreatureStillResolvesOk

/-- Ruling 586: a card exiled from hand returns to hand when Cloak leaves. -/
def cloakReturnToHandOk : Bool :=
  let g := addToHand afterDraw lightningBolt ⟨1⟩
  let g := addPermanent g cloakAndDaggerEntwined ⟨0⟩ ⟨0⟩
  let bolt := handCardNamed g ⟨1⟩ "Lightning Bolt"
  let cloak := namedPermanent g "Cloak and Dagger, Entwined"
  let g := g.exileUntilSourceLeaves (some cloak.id) bolt
  let (g, _) := g.move cloak.id (.graveyard ⟨0⟩) none
  (g.handObjects ⟨1⟩).any (fun o => o.name == "Lightning Bolt") &&
    (mshRuling 586).comment.contains "returns to their hand"

#guard cloakReturnToHandOk

/-- Ruling 557: if the enchanted creature left, Serum does not move Equipment. -/
def serumHostLeftOk : Bool :=
  let g := addPermanent afterDraw superSoldierSerum ⟨0⟩ ⟨0⟩
  let g := addPermanent g vibraniumEnergyDaggers ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let eq := namedPermanent g "Vibranium Energy Daggers"
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.attachSourceTo eq ogre
  let serum := namedPermanent g "Super-Soldier Serum"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchEnchantedAttachEquipment)
    (some serum.id) #[Target.permanent eq.id]
  (namedPermanent g "Vibranium Energy Daggers").attachedTo == some ogre.id &&
    logContains g "Equipment stays" &&
    (mshRuling 557).comment.contains "remain attached"

#guard serumHostLeftOk

/-- Ruling 558: if either fight target is illegal, HULK SMASH deals no damage. -/
def hulkSmashIllegalFizzleOk : Bool :=
  let g := addPermanent afterDraw grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let ogre := namedPermanent g "Gray Ogre"
  let bears := namedPermanent g "Grizzly Bears"
  let (g, _) := g.move bears.id (.graveyard ⟨1⟩) none
  let g := g.applyEffect ⟨0⟩ (Effect.creatureYouControlDealsPowerToOppCreature)
    #[Target.permanent ogre.id, Target.permanent bears.id]
  (namedPermanent g "Gray Ogre").status.damage == 0 &&
    (mshRuling 558).comment.contains "no damage will be dealt"

#guard hulkSmashIllegalFizzleOk

/-- Ruling 559: an illegal land target fizzles Avengers Disassembled entirely. -/
def avengersDisassembledFizzleOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g forest ⟨1⟩ ⟨1⟩
  let land := namedPermanent g "Forest"
  let putSpell (base : Game) : Game :=
    let (g, spell) := base.allocObject avengersDisassembled ⟨0⟩ .stack (some ⟨0⟩)
    let g := g.putStackEntry ⟨0⟩ spell.id
    let g := g.record (GameEvent.announced g.turnNumber spell.id (modes := #[0, 1]))
    (g.setStackEntryTargets spell.id #[Target.permanent land.id]).resolveTop
  let (gGone, _) := g.move land.id (.graveyard ⟨1⟩) none
  let fizzled := putSpell gGone
  (namedPermanent fizzled "Grizzly Bears").status.damage == 0 &&
    logContains fizzled "doesn't resolve" &&
    (let gOk := putSpell g
     (namedPermanent gOk "Grizzly Bears").status.damage == 3 &&
       logContains gOk "may search") &&
    (mshRuling 559).comment.contains "won't resolve"

#guard avengersDisassembledFizzleOk

/-- Ruling 572: Klaw reveals the whole hand if it is smaller than N. -/
def klawRevealAllOk : Bool :=
  let g :=
    (afterDraw.player ⟨1⟩).hand.foldl (fun acc id =>
      (acc.move id (.library ⟨1⟩) none).1) afterDraw
  let g := addToHand g lightningBolt ⟨1⟩
  let g := addPermanent g klawSonicSubjugator ⟨0⟩ ⟨0⟩
  let klaw := namedPermanent g "Klaw, Sonic Subjugator"
  let g := addToGraveyard g grizzlyBears ⟨0⟩
  let g := addToGraveyard g hillGiant ⟨0⟩
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterRevealDiscardFromHand)
    (some klaw.id) #[Target.player ⟨1⟩]
  (g.handObjects ⟨1⟩).size == 0 &&
    (g.player ⟨1⟩).graveyard.any (fun id => (g.object! id).name == "Lightning Bolt") &&
    logContains g "if fewer than" &&
    (mshRuling 572).comment.contains "reveal all the cards"

#guard klawRevealAllOk

/-- Ruling 574: Ultron's token becomes a creature only after it enters. -/
def ultronAfterEnterOk : Bool :=
  let g := addPermanent afterDraw ultronArtificialMalevolence ⟨0⟩ ⟨0⟩
  let g := addPermanent g theMindStone ⟨0⟩ ⟨0⟩
  let g := g.addMana ⟨0⟩ .colorless 2
  let stone := namedPermanent g "The Mind Stone"
  let before :=
    (g.waitingTriggers.filter (fun (t : WaitingTrigger) =>
      t.pattern == TriggerPattern.creatureYouControlEnters)).size
  let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchUltronCopy)
    (some (namedPermanent g "Ultron, Artificial Malevolence").id)
    #[Target.permanent stone.id]
  let g := mustApply g ⟨0⟩ .accept
  let tok :=
    (g.battlefield.find? (fun o =>
      o.printed.isToken && g.name o == "The Mind Stone")).getD stone
  g.isCreature tok &&
    g.power tok == 2 &&
    (g.waitingTriggers.filter (fun (t : WaitingTrigger) =>
      t.pattern == TriggerPattern.creatureYouControlEnters)).size == before &&
    g.log.any (fun s => mentions s "after it enters") &&
    (mshRuling 574).comment.contains "doesn't become a 2/2"

#guard ultronAfterEnterOk

/-- Ruling 578: original division stands; an illegal target is skipped. -/
def deathToOurEnemiesDivisionOk : Bool :=
  let g := addPermanent afterDraw deathToOurEnemies ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let plan := namedPermanent g "Death to Our Enemies"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyTriggeredAbility ⟨0⟩ .onFourthPlanDividedDamage (some plan.id)
  let g := mustApply g ⟨0⟩ (.divideDamage #[(Target.player ⟨1⟩, 4), (Target.permanent bears.id, 3)])
  let (gGone, _) := g.move bears.id (.graveyard ⟨1⟩) none
  let gGone := passBoth gGone
  (gGone.player ⟨1⟩).life == 16 &&
    (mshRuling 578).comment.contains "no damage is dealt to the illegal target"

#guard deathToOurEnemiesDivisionOk

/-- Ruling 706: each target of Death to Our Enemies' reflexive must receive
at least 1 of the 7 damage; a 0-damage share is illegal and deals nothing. -/
def deathToOurEnemiesEachTargetAtLeastOneOk : Bool :=
  let g := addPermanent afterDraw deathToOurEnemies ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let plan := namedPermanent g "Death to Our Enemies"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyTriggeredAbility ⟨0⟩ .onFourthPlanDividedDamage (some plan.id)
  let life0 := (g.player ⟨1⟩).life
  let zeroRejected :=
    match g.apply ⟨0⟩ (.divideDamage #[(Target.player ⟨1⟩, 0), (Target.permanent bears.id, 7)]) with
    | .error msg => mentions msg "at least 1 damage"
    | .ok _ => false
  let gOk :=
    (mustApply g ⟨0⟩ (.divideDamage #[(Target.player ⟨1⟩, 1), (Target.permanent bears.id, 6)])).resolveTop
  zeroRejected &&
    (gOk.player ⟨1⟩).life == life0 - 1 &&
    (namedPermanent gOk "Grizzly Bears").status.damage == 6 &&
    (mshRuling 706).comment.contains "Each target must receive at least 1 damage"

#guard deathToOurEnemiesEachTargetAtLeastOneOk

/-- Rulings 227 / 353: Zemo copies only this activation's exiles and casts
them while resolving. -/
def heavyWhisper : CardDef :=
  { nightsWhisper with manaCost := { symbols := Array.replicate 8 (.colored .black) } }

def zemoBoastThisActivationOk : Bool :=
  let g := addPermanent afterDraw baronHelmutZemo ⟨0⟩ ⟨0⟩
  let g := addToGraveyard (addToGraveyard g heavyWhisper ⟨0⟩) heavyWhisper ⟨0⟩
  let g := addToGraveyard g nightsWhisper ⟨0⟩
  let zemo := namedPermanent g "Baron Helmut Zemo"
  let g := g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩ #[(g.snapshot zemo, .player ⟨1⟩)])
  let gy := (g.player ⟨0⟩).graveyard.filter (fun id => (g.object! id).printed.manaCost.symbols.size == 8)
  let idx := (g.activatedAbilitiesOf zemo).size - 1
  let g := mustApply g ⟨0⟩ (.activate zemo.id idx)
  let g := mustApply g ⟨0⟩ (.choosePermanents gy)
  let g := passBoth g
  let copies := match g.pending with
    | .resolutionChoice _ (.castDuringResolution { eligible := ids, cleanup := .multiFreeCopies _ 3, .. }) => ids
    | _ => #[]
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := mustApply g ⟨0⟩ (.cast copies[0]!)
  copies.size == 2 &&
    g.stack.any (fun e => (g.object! e.objectId).isCopy) &&
    (namedGraveyardCard g ⟨0⟩ "Night's Whisper").zone == .graveyard ⟨0⟩ &&
    (let g := passBoth (mustApply g ⟨0⟩ .decline)
     (g.player ⟨0⟩).hand.size == hand0 + 2) &&
    (mshRuling 579).comment.contains "copy only the cards exiled" &&
    (mshRuling 705).comment.contains "while Baron Helmut Zemo's boast ability is resolving"

#guard zemoBoastThisActivationOk

/-- Ruling 580: if every Vision mode was chosen, the ability does nothing. -/
def visionModesExhaustedOk : Bool :=
  let g := addPermanent afterDraw theVision ⟨0⟩ ⟨0⟩
  let vis := namedPermanent g "The Vision"
  let g := #[0, 1, 2].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber vis.id m)) g
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingVisionModes)
    (some (namedPermanent g "The Vision").id)
  (g.player ⟨0⟩).hand.size == hand0 &&
    logContains g "removed from the stack" &&
    (mshRuling 580).comment.contains "removed from the stack"

#guard visionModesExhaustedOk

/-- Ruling 583: if either Swordsman target is illegal, the Equipment stays. -/
def swordsmanIllegalOk : Bool :=
  let g := addPermanent afterDraw swordsmanSharpScoundrel ⟨0⟩ ⟨0⟩
  let g := addPermanent g vibraniumEnergyDaggers ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let eq := namedPermanent g "Vibranium Energy Daggers"
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.attachSourceTo eq ogre
  let (g, _) := g.move ogre.id (.graveyard ⟨0⟩) none
  let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchVillainAttachEquipment)
    (some (namedPermanent g "Swordsman, Sharp Scoundrel").id)
    #[Target.permanent eq.id, Target.permanent ogre.id]
  (namedPermanent g "Vibranium Energy Daggers").attachedTo.isNone &&
    logContains g "won't move" &&
    (mshRuling 583).comment.contains "Equipment won't move"

#guard swordsmanIllegalOk

/-- Ruling 584: Hyde's second mode must remove a counter if able. -/
def hydeMustRemoveOk : Bool :=
  let g := addPermanent afterDraw misterHydeMonsterWithin ⟨0⟩ ⟨0⟩
  let hyde := namedPermanent g "Mister Hyde, Monster Within"
  let g := g.addPlusOnePlusOneTo hyde 1
  let hand0 := (g.player ⟨0⟩).hand.size
  -- Live untargeted Mode 2 with one creature with a counter auto-removes and draws.
  let g0 := g.change (.pushContinuationFrame { resolvingModes := some #[1] })
  let gSingle := g0.applyTriggeredAbility ⟨0⟩ misterHydeMonsterWithin.triggeredAbilities[0]!
    (some hyde.id) #[]
  let singleOk :=
    (namedPermanent gSingle "Mister Hyde, Monster Within").status.plusOnePlusOne == 0 &&
      (gSingle.player ⟨0⟩).hand.size == hand0 + 1
  -- With two creatures with counters, Mode 2 opens a mandatory choice rejecting decline.
  let gTwo0 := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent gTwo0 "Grizzly Bears"
  let gTwo0 := (gTwo0.addPlusOnePlusOneTo bears 1).change (.pushContinuationFrame { resolvingModes := some #[1] })
  let gPrompt := gTwo0.applyTriggeredAbility ⟨0⟩ misterHydeMonsterWithin.triggeredAbilities[0]!
    (some hyde.id) #[]
  let declineRejected := match gPrompt.apply ⟨0⟩ .decline with | .error _ => true | .ok _ => false
  let gPicked := match gPrompt.apply ⟨0⟩ (.choosePermanents #[hyde.id]) with | .ok g' => g' | .error _ => gPrompt
  singleOk && declineRejected &&
    (namedPermanent gPicked "Mister Hyde, Monster Within").status.plusOnePlusOne == 0 &&
    (gPicked.player ⟨0⟩).hand.size == hand0 + 1 &&
    (mshRuling 584).comment.contains "must remove a counter"

#guard hydeMustRemoveOk

/-- Ruling 585: Human Torch needs another Hero both to trigger and to resolve. -/
def humanTorchInterveningOk : Bool :=
  let g := addPermanent afterDraw humanTorchJohnnyStorm ⟨0⟩ ⟨0⟩
  let torch := namedPermanent g "Human Torch, Johnny Storm"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onResource Effect.resourceDrawIfAnotherHeroDamage) (some torch.id)
    #[Target.player ⟨1⟩]
  (g.player ⟨1⟩).life == 20 &&
    logContains g "has no effect" &&
    (let g := addPermanent afterDraw humanTorchJohnnyStorm ⟨0⟩ ⟨0⟩
     let g := addPermanent g colleenWingStreetSamurai ⟨0⟩ ⟨0⟩
     let torch := namedPermanent g "Human Torch, Johnny Storm"
     let g := g.applyTriggeredAbility ⟨0⟩ (.onResource Effect.resourceDrawIfAnotherHeroDamage) (some torch.id)
       #[Target.player ⟨1⟩]
     (g.player ⟨1⟩).life == 19) &&
    (mshRuling 585).comment.contains "won't trigger"

#guard humanTorchInterveningOk

/-- Rulings 235 / 275: the last Reptil ability to resolve sets P/T and types. -/
def reptilLastResolvesOk : Bool :=
  let g := addPermanent afterDraw reptilDinomorpher ⟨0⟩ ⟨0⟩
  let r := namedPermanent g "Reptil, Dinomorpher"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.becomeDinosaurHero 3 5 (#[Keyword.reach, Keyword.vigilance])) #[] (some r.id)
  let r := namedPermanent g "Reptil, Dinomorpher"
  g.power r == 3 && g.toughness r == 5 &&
    g.hasSubtype r .dinosaur && !g.hasSubtype r .human &&
    (let g := g.applyAbilityEffect ⟨0⟩ (Effect.becomeDinosaurHero 6 6 #[Keyword.trample]) #[] (some r.id)
     let r := namedPermanent g "Reptil, Dinomorpher"
     g.power r == 6 && g.toughness r == 6 &&
       g.hasSubtype r .dinosaur && !g.hasSubtype r .human) &&
    (mshRuling 587).comment.contains "last one to resolve" &&
    (mshRuling 627).comment.contains "overwrite all previous effects"

#guard reptilLastResolvesOk

/-- Ruling 593: Iron Man Armor unattaches when it becomes a creature. -/
def ironManArmorUnattachOk : Bool :=
  let g := addPermanent afterDraw ironManArmor ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let armor := namedPermanent g "Iron Man Armor"
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.attachSourceTo armor ogre
  let armor := namedPermanent g "Iron Man Armor"
  armor.attachedTo == some ogre.id &&
    (let g := g.applyAbilityEffect ⟨0⟩ (Effect.equipmentBecomesConstructHero) #[]
       (some armor.id)
     let armor := namedPermanent g "Iron Man Armor"
     armor.attachedTo.isNone &&
       g.isCreature armor &&
       g.hasSubtype armor .equipment &&
       (mshRuling 593).comment.contains "become unattached")

#guard ironManArmorUnattachOk

end Mtg.Engine.MshRulingTests
