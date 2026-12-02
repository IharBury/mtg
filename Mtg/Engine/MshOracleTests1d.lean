import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common

/-!
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 1d)

Parallel shard of MSH judge ruling checks.
-/

namespace Mtg.Engine.MshRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-- Create X tokens uses the chosen X, including zero. -/
def createTokensXOk : Bool :=
  let g := afterDraw.applyEffect ⟨0⟩ (Effect.createTokensX .dwarf) #[] (chosenX := some 3)
  let dwarves := g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .dwarf)
  dwarves.size == 3 && dwarves.all (fun o => g.power o == 2) &&
    (let gZero := afterDraw.applyEffect ⟨0⟩ (Effect.createTokensX .dwarf) #[] (chosenX := some 0)
     (gZero.battlefield.filter (fun o => o.printed.isToken)).isEmpty) &&
    (let treasures := afterDraw.applyUnifiedAbility ⟨0⟩
        (Effect.abilityCreateTokensX .treasure) #[] (chosenX := some 2)
     (treasures.battlefield.filter (fun o => treasures.hasSubtype o .treasure)).size == 2)

#guard createTokensXOk

/-- Settle the Wreckage exiles the attackers, then that player may search for
that many basic lands. -/
def settleSearchOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let g := g.markAttacking (namedPermanent g "Grizzly Bears").id
  let g := g.markAttacking (namedPermanent g "Hill Giant").id
  let g := g.applyEffect ⟨0⟩ Effect.exileAttackersSearchBasics #[Target.player ⟨1⟩]
  !g.battlefield.any (fun o => o.status.attacking) &&
    match g.pending with
    | .resolutionChoice ⟨1⟩ (.chooseBool _ _ _ _ (.maySearch { policy := .range 0 2 true _, .. } _ _ _) _ _) =>
      let g := mustApply g ⟨1⟩ .accept
      match g.pending with
      | .resolutionChoice _ (.chooseObjects { candidates := eligible, action := .finishSearch .., .. }) =>
        let lands := eligible.filter (fun id => (g.object! id).printed.isLand)
        let pick := lands.extract 0 2
        pick.size == 2 &&
          (let g := mustApply g ⟨1⟩ (.choosePermanents pick)
           (g.battlefield.filter (fun o =>
              o.printed.isLand && o.status.tapped && g.controlledBy o ⟨1⟩)).size == 2)
      | _ => false
    | _ => false

#guard settleSearchOk

/-- Destroying the land still lets its controller search, including when the
land is indestructible. -/
def avengersLandSearchOk : Bool :=
  let g := addPermanent (addToLibraryTop afterDraw forest ⟨1⟩) forest ⟨1⟩ ⟨1⟩
  let land := namedPermanent g "Forest"
  let g := g.applyEffect ⟨0⟩ Effect.destroyLandSearchBasic #[Target.permanent land.id]
  !g.battlefield.any (fun o => o.name == "Forest" && !o.printed.isToken) &&
    match g.pending with
    | .resolutionChoice ⟨1⟩ (.chooseBool _ _ _ _ (.maySearch { policy := .range 0 1 true _, .. } _ _ _) _ _) =>
      let kept := addPermanent afterDraw forest ⟨1⟩ ⟨1⟩
      let land := namedPermanent kept "Forest"
      let kept := kept.recordPutCounters land.id .indestructible 1
      let kept := kept.applyEffect ⟨0⟩ Effect.destroyLandSearchBasic
        #[Target.permanent (namedPermanent kept "Forest").id]
      kept.battlefield.any (fun o => o.name == "Forest") &&
        match kept.pending with
        | .resolutionChoice ⟨1⟩ (.chooseBool _ _ _ _ (.maySearch { policy := .range 0 1 true _, .. } _ _ _) _ _) => true
        | _ => false
    | _ => false

#guard avengersLandSearchOk

/-- Hour of Defeat destroys the creature, then surveils. -/
def hourOfDefeatSurveilOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyEffect ⟨0⟩ Effect.destroyCreatureSurveil #[Target.permanent bears.id]
  !g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    match g.pending with
    | .surveil ⟨0⟩ 1 _ => true
    | _ => false

#guard hourOfDefeatSurveilOk

/-- Punishing Punch deals twice the creature's power, and the other creature
does not hit back. -/
def punishingPunchTwiceOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let giant := namedPermanent g "Hill Giant"
  let g := g.applyEffect ⟨0⟩ Effect.creatureYouControlDealsTwicePower
    #[Target.permanent bears.id, Target.permanent giant.id]
  (namedPermanent g "Hill Giant").status.damage == 4 &&
    (namedPermanent g "Grizzly Bears").status.damage == 0

#guard punishingPunchTwiceOk

/-- A fight deals damage both ways. With no second creature, nothing is dealt. -/
def fightBothSidesOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let giant := namedPermanent g "Hill Giant"
  let g := g.applyEffect ⟨0⟩ Effect.fight
    #[Target.permanent bears.id, Target.permanent giant.id]
  (namedPermanent g "Grizzly Bears").status.damage == 3 &&
    (namedPermanent g "Hill Giant").status.damage == 2 &&
    (let fresh := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
     let bears := namedPermanent fresh "Grizzly Bears"
     let alone := fresh.applyEffect ⟨0⟩ Effect.fightUpToOne #[Target.permanent bears.id]
     (namedPermanent alone "Grizzly Bears").status.damage == 0 &&
       logContains alone "nothing to fight")

#guard fightBothSidesOk

/-- Trickster's Stratagem asks the owner for second-from-the-top or bottom,
then the creature you control connives. -/
def tricksterChoiceAndConniveOk : Bool :=
  let g := addPermanent afterDraw grayOgre ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let ogre := namedPermanent g "Gray Ogre"
  let bears := namedPermanent g "Grizzly Bears"
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyEffect ⟨0⟩ Effect.ownerPutsLibraryThenConnive
    #[Target.permanent ogre.id, Target.permanent bears.id]
  match g.pending with
  | .resolutionChoice ⟨1⟩ (.chooseOption (.mode (.interp true _ (some targetId) _ _ (some ⟨0⟩)) _ _)) =>
    targetId == ogre.id &&
      (let gTop := mustApply g ⟨1⟩ .chooseTop
       let lib := (gTop.player ⟨1⟩).library
       lib.size ≥ 2 && (gTop.object! lib[lib.size - 2]!).name == "Gray Ogre" &&
         (gTop.player ⟨0⟩).hand.size == hand0 + 1 &&
         logContains gTop "connives") &&
      (let gBot := mustApply g ⟨1⟩ .chooseBottom
       let lib := (gBot.player ⟨1⟩).library
       lib.size ≥ 1 && (gBot.object! lib[0]!).name == "Gray Ogre")
  | _ => false

#guard tricksterChoiceAndConniveOk

/-- Panther Pounce investigates for the targeted player and pumps the creature. -/
def pantherPounceTargetsOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := setTapped g bears.id true
  let g := g.applyEffect ⟨0⟩ Effect.investigatePumpFlyingUntap
    #[Target.player ⟨1⟩, Target.permanent bears.id]
  (g.permanentsOf ⟨1⟩).any (fun o => o.name == "Clue") &&
    !(g.permanentsOf ⟨0⟩).any (fun o => o.name == "Clue") &&
    (let bears := namedPermanent g "Grizzly Bears"
     !bears.status.tapped && g.pumpOf bears == (1, 0) && g.hasFlying bears)

#guard pantherPounceTargetsOk

/-- Decoy Ploy returns only the chosen subtype. -/
def decoyPloySubtypeOk : Bool :=
  decoyPloy.modalSpec?.any (fun ms => ms.minModes == .const 1 && ms.maxModes == .const 2) &&
    decoyPloy.modes.size == 2 &&
    (let g := addToGraveyard (addToGraveyard (addToGraveyard afterDraw doctorDoom ⟨0⟩)
        reptilDinomorpher ⟨0⟩) grizzlyBears ⟨0⟩
     let doom := namedGraveyardCard g ⟨0⟩ "Doctor Doom"
     let hero := namedGraveyardCard g ⟨0⟩ "Reptil, Dinomorpher"
     let bear := namedGraveyardCard g ⟨0⟩ "Grizzly Bears"
     let gVillain := g.applyEffect ⟨0⟩ (Effect.returnGySubtypeToHand "Villain")
       #[Target.card doom.id]
     (gVillain.player ⟨0⟩).hand.any (fun id => (gVillain.object! id).name == "Doctor Doom") &&
       (let gMiss := g.applyEffect ⟨0⟩ (Effect.returnGySubtypeToHand "Villain")
           #[Target.card bear.id]
        (gMiss.player ⟨0⟩).graveyard.any (fun id => (gMiss.object! id).name == "Grizzly Bears") &&
          logContains gMiss "no longer legal") &&
       (let gHero := g.applyEffect ⟨0⟩ (Effect.returnGySubtypeToHand "Hero")
           #[Target.card hero.id]
        (gHero.player ⟨0⟩).hand.any (fun id =>
          (gHero.object! id).name == "Reptil, Dinomorpher")))

#guard decoyPloySubtypeOk

/-- Too Evil to Stay Dead returns only mana value 4 or less, unless teamwork
was paid, and the creature's enters triggers run. -/
def tooEvilTeamworkEntersOk : Bool :=
  let g := addToGraveyard (addToGraveyard afterDraw savageLandDinosaur ⟨0⟩)
    grizzlyBears ⟨0⟩
  let dino := namedGraveyardCard g ⟨0⟩ "Savage Land Dinosaur"
  let bear := namedGraveyardCard g ⟨0⟩ "Grizzly Bears"
  let gMiss := g.applyEffect ⟨0⟩ (Effect.returnGyCreatureMvAtMostOrAny 4)
    #[Target.card dino.id]
  (gMiss.player ⟨0⟩).graveyard.any (fun id =>
      (gMiss.object! id).name == "Savage Land Dinosaur") &&
    (let gBear := g.applyEffect ⟨0⟩ (Effect.returnGyCreatureMvAtMostOrAny 4)
        #[Target.card bear.id]
     let returned := namedPermanent gBear "Grizzly Bears"
     gBear.loggedEntered returned.id) &&
    (let paid := g.record (GameEvent.announced g.turnNumber bear.id (costs := #[.teamwork #[]]))
     let paid := paid.change (.pushContinuationFrame { resolvingSpell := some bear.id })
     let paid := paid.applyEffect ⟨0⟩ (Effect.returnGyCreatureMvAtMostOrAny 4)
       #[Target.card dino.id]
     paid.loggedEntered (namedPermanent paid "Savage Land Dinosaur").id)

#guard tooEvilTeamworkEntersOk

/-- Cruel Alliance exiles only mana value 3 or less, and teamwork exiles any
creature and gains 3 life. -/
def cruelAllianceTeamworkOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let giant := namedPermanent g "Hill Giant"
  let kind := (Effect.exileCreatureMvAtMostOrAnyIfTeamwork 3 3).targetSpec
  let legal := g.legalTargetsForSpec ⟨0⟩ kind
  legal.contains (Target.permanent bears.id) &&
    !legal.contains (Target.permanent giant.id) &&
    (let gExile := g.applyEffect ⟨0⟩ (Effect.exileCreatureMvAtMostOrAnyIfTeamwork 3 3)
        #[Target.permanent bears.id]
     !gExile.battlefield.any (fun o => o.name == "Grizzly Bears") &&
       gExile.loggedLifeGained ⟨0⟩ == 0) &&
    (let gMiss := g.applyEffect ⟨0⟩ (Effect.exileCreatureMvAtMostOrAnyIfTeamwork 3 3)
        #[Target.permanent giant.id]
     gMiss.battlefield.any (fun o => o.name == "Hill Giant")) &&
    (let paid := g.record (GameEvent.announced g.turnNumber bears.id (costs := #[.teamwork #[]]))
     let paid := paid.change (.pushContinuationFrame { resolvingSpell := some bears.id })
     let wide := paid.legalTargetsForSpec ⟨0⟩ kind
     wide.contains (Target.permanent giant.id) &&
       (let paid := paid.applyEffect ⟨0⟩ (Effect.exileCreatureMvAtMostOrAnyIfTeamwork 3 3)
           #[Target.permanent giant.id]
        !paid.battlefield.any (fun o => o.name == "Hill Giant") &&
          (paid.player ⟨0⟩).life == 23 &&
          paid.loggedLifeGained ⟨0⟩ == 3))

#guard cruelAllianceTeamworkOk

/-- Meager Meal gains life through the life-gain action. -/
def meagerMealGainLifeOk : Bool :=
  let g := addPermanent afterDraw heroicFeast ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyEffect ⟨0⟩ (Effect.plusOneUpToOneAndPlayerGainsLife 2)
    #[Target.permanent bears.id, Target.player ⟨0⟩]
  (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 1 &&
    g.loggedLifeGained ⟨0⟩ == 2 &&
    g.waitingTriggers.any (fun w => w.pattern == .gainLife .you)

#guard meagerMealGainLifeOk

/-- Call Forth counts other spells cast this turn, including a cascade spell
cast after it, and leaves out the resolving spell itself. A copy that was
not cast is not subtracted. -/
def callForthCountsOtherSpellsOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let (g, spell) := g.allocObject callForthTheTempest ⟨0⟩ .stack (some ⟨0⟩)
  let g := #[2, 8, 1].foldl (fun g mv =>
    g.record (GameEvent.spellCast g.turnNumber ⟨0⟩ { manaValue := mv } (.hand ⟨0⟩))) g
  let g := g.change (.pushContinuationFrame { resolvingSpell := some spell.id })
  let dealt := g.applyEffect ⟨0⟩ Effect.damageOppCreaturesEqualOtherSpellsMv #[]
  (namedPermanent dealt "Hill Giant").status.damage == 3 &&
    (namedPermanent dealt "Grizzly Bears").status.damage == 0 &&
    (let (g0, spell0) :=
        (addPermanent afterDraw hillGiant ⟨1⟩ ⟨1⟩).allocObject callForthTheTempest ⟨0⟩ .stack (some ⟨0⟩)
     let g0 := g0.record (GameEvent.spellCast g0.turnNumber ⟨0⟩ { manaValue := 8 } (.hand ⟨0⟩))
     let g0 := g0.change (.pushContinuationFrame { resolvingSpell := some spell0.id })
     let dealt0 := g0.applyEffect ⟨0⟩ Effect.damageOppCreaturesEqualOtherSpellsMv #[]
     (namedPermanent dealt0 "Hill Giant").status.damage == 0) &&
    (let gCopy := addPermanent afterDraw hillGiant ⟨1⟩ ⟨1⟩
     let (gCopy, spellC) := gCopy.allocObject callForthTheTempest ⟨0⟩ (.outside ⟨0⟩) none
     let (gCopy, spellCId) := gCopy.move spellC.id .stack (some ⟨0⟩) (isCopy := some true)
     let gCopy := gCopy.record (GameEvent.spellCast gCopy.turnNumber ⟨0⟩ { manaValue := 2 } (.hand ⟨0⟩))
     let gCopy := gCopy.change (.pushContinuationFrame { resolvingSpell := some spellCId })
     let dealtC := gCopy.applyEffect ⟨0⟩ Effect.damageOppCreaturesEqualOtherSpellsMv #[]
     (namedPermanent dealtC "Hill Giant").status.damage == 2)

#guard callForthCountsOtherSpellsOk

/-- Inside Information's play permission lasts this turn and then expires. -/
def insideInformationExpiresThisTurnOk : Bool :=
  let g := addToLibraryTop afterDraw shock ⟨1⟩
  let g := g.applyEffect ⟨0⟩ Effect.exileTopXOppPlayForLife #[Target.player ⟨1⟩]
    (chosenX := some 1)
  match g.objects.find? (fun o => o.name == "Shock" && o.zone == .exile) with
  | some card =>
    match g.playPermission card with
    | some perm =>
      perm.payLifeEqualManaValue && g.playPermissionDuration card == some .untilEndOfTurn &&
        !perm.whileExiled && !perm.ignoreTiming && !perm.anyMana &&
        !perm.withoutManaCost &&
        g.mayPlayFromExile ⟨0⟩ card &&
        (let kept := g.expirePlayPermissions ⟨1⟩
         (kept.objects.find? (fun o => o.name == "Shock" && o.zone == .exile)).any
           (fun c => (kept.playPermission c).isSome && kept.mayPlayFromExile ⟨0⟩ c)) &&
        (let expired := g.expirePlayPermissions ⟨0⟩
         match expired.objects.find? (fun o => o.name == "Shock" && o.zone == .exile) with
         | some c => (expired.playPermission c).isNone && !expired.mayPlayFromExile ⟨0⟩ c
         | none => false)
    | none => false
  | none => false

#guard insideInformationExpiresThisTurnOk

/-- Riddles asks for a face-up pile, then an opponent chooses which pile
goes to hand. A 4/0 face-down pile is not revealed. -/
def riddlesPileChoiceOk : Bool :=
  let g := emptyLibrary afterDraw ⟨0⟩
  let g := addToLibraryTop g shock ⟨0⟩
  let g := addToLibraryTop g lightningBolt ⟨0⟩
  let g := addToLibraryTop g grizzlyBears ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyEffect ⟨0⟩ Effect.riddlesInTheDark #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .riddlesSplit looked, .. }) =>
    looked.size == 4 &&
      (let allDown := mustApply g ⟨0⟩ .decline
       match allDown.pending with
       | .resolutionChoice ⟨1⟩ (.chooseBool _ _ _ _ (.riddlesChoosePile _ faceUp faceDown) _ _) =>
         faceUp.isEmpty && faceDown.size == 4 &&
           (let gHand := mustApply allDown ⟨1⟩ .decline
            (gHand.player ⟨0⟩).hand.size == hand0 + 4 &&
              (gHand.player ⟨0⟩).library.isEmpty &&
              logContains gHand "without being revealed" &&
              !logContains gHand "reveals")
       | _ => false) &&
      (let top := looked.back!
       let gUp := mustApply g ⟨0⟩ (.choosePermanents #[top])
       logContains gUp "reveals" &&
         match gUp.pending with
         | .resolutionChoice ⟨1⟩ (.chooseBool _ _ _ _ (.riddlesChoosePile ..) _ _) =>
           let gHand := mustApply gUp ⟨1⟩ .accept
           (gHand.player ⟨0⟩).hand.any (fun id => (gHand.object! id).name == "Mountain") &&
             gHand.objects.any (fun o => o.name == "Shock" && o.zone == .graveyard ⟨0⟩) &&
             logContains gHand "face-up pile is put into hand"
         | _ => false)
  | _ => false

#guard riddlesPileChoiceOk

/-- Raise the Palisade offers creature types on the battlefield. -/
def palisadeChoosesCreatureTypeOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let g := g.applyEffect ⟨0⟩ Effect.chooseTypeReturnOthers #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseOption (.subtype types true _)) =>
    types.contains .bear && types.contains .giant && !types.contains .elf &&
      (match g.apply ⟨0⟩ (.chooseName "Elf") with
       | .error _ => true
       | .ok _ => false) &&
      (match types.findIdx? (· == .bear) with
       | some i =>
         let g2 := mustApply g ⟨0⟩ (.chooseMode i)
         g2.battlefield.any (fun o => o.name == "Grizzly Bears") &&
           !g2.battlefield.any (fun o => o.name == "Hill Giant") &&
           (g2.player ⟨1⟩).hand.any (fun id => (g2.object! id).name == "Hill Giant")
       | none => false) &&
      (let empty := afterDraw.applyEffect ⟨0⟩ Effect.chooseTypeReturnOthers #[]
       empty.pending == .none && logContains empty "creature type")
  | _ => false

#guard palisadeChoosesCreatureTypeOk

/-- Earth's Mightiest Heroes may put one revealed creature, or any number
once teamwork is paid. The chosen creatures' enters abilities run. -/
def earthsMightiestChoosesOk : Bool :=
  let base := emptyLibrary afterDraw ⟨0⟩
  let base := addToLibraryTop base mountain ⟨0⟩
  let base := addToLibraryTop base grizzlyBears ⟨0⟩
  let g := base.applyEffect ⟨0⟩ (Effect.revealTopPutCreatures 8) #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := creatures, policy := .range 0 1 true _, action := .resumeInterp, .. }) =>
    creatures.size == 1 && logContains g "reveals" &&
      (let gPut := mustApply g ⟨0⟩ (.choosePermanents creatures)
       gPut.loggedEntered (namedPermanent gPut "Grizzly Bears").id &&
         gPut.objects.any (fun o => o.name == "Mountain" && o.zone == .graveyard ⟨0⟩)) &&
      (let gNo := mustApply g ⟨0⟩ .decline
       !gNo.battlefield.any (fun o => o.name == "Grizzly Bears") &&
         gNo.objects.any (fun o => o.name == "Grizzly Bears" && o.zone == .graveyard ⟨0⟩)) &&
      (let two := addToLibraryTop base hillGiant ⟨0⟩
       let gTwo := two.applyEffect ⟨0⟩ (Effect.revealTopPutCreatures 8) #[]
       match gTwo.pending with
       | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := both, policy := .range 0 1 true _, action := .resumeInterp, .. }) =>
         both.size == 2 &&
           (match gTwo.apply ⟨0⟩ (.choosePermanents both) with
            | .error _ => true
            | .ok _ => false)
       | _ => false) &&
      (let two := addToLibraryTop base hillGiant ⟨0⟩
       let (two, spell) := two.allocObject earthSMightiestHeroes ⟨0⟩ .stack (some ⟨0⟩)
       let two := two.record (GameEvent.announced two.turnNumber spell.id (costs := #[.teamwork #[]]))
       let two := two.change (.pushContinuationFrame { resolvingSpell := some spell.id })
       let gTeam := two.applyEffect ⟨0⟩ (Effect.revealTopPutCreatures 8) #[]
       match gTeam.pending with
       | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := both, policy := .range 0 maxC true _, action := .resumeInterp, .. }) =>
         maxC ≥ 2 && both.size == 2 &&
           (let gPut := mustApply gTeam ⟨0⟩ (.choosePermanents both)
            gPut.loggedEntered (namedPermanent gPut "Grizzly Bears").id &&
              gPut.loggedEntered (namedPermanent gPut "Hill Giant").id &&
              gPut.objects.any (fun o => o.name == "Mountain" && o.zone == .graveyard ⟨0⟩))
       | _ => false)
  | _ => false

#guard earthsMightiestChoosesOk

/-- Galactus attacks and destroys a target land. -/
def galactusAttacksDestroyLandOk : Bool :=
  let g := afterDraw.applyEffect ⟨0⟩ Effect.createGalactus #[]
  let gal := namedPermanent g "Galactus"
  KeywordAbility.hasFlying gal.printed.keywords && KeywordAbility.hasTrample gal.printed.keywords &&
    match gal.printed.triggeredAbilities[0]? with
    | some ab =>
      ab.firesOn .thisAttacks &&
        (let e := ab.effect
         let g := addPermanent g mountain ⟨1⟩ ⟨1⟩
         let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
         let land := namedPermanent g "Mountain"
         let bears := namedPermanent g "Grizzly Bears"
         let legal := g.legalTargetsForSpec ⟨0⟩ e.targetSpec (some gal.id)
         legal.contains (Target.permanent land.id) &&
           !legal.contains (Target.permanent bears.id) &&
           (let g2 := g.applyAbilityEffect ⟨0⟩ e #[Target.permanent land.id] (some gal.id)
            !g2.battlefield.any (fun o => o.name == "Mountain") &&
              g2.battlefield.any (fun o => o.name == "Galactus")))
    | none => false

#guard galactusAttacksDestroyLandOk

/-- The Tiger God can't be blocked by more than one creature. -/
def tigerGodOneBlockerOk : Bool :=
  let g := addPermanent afterDraw whiteTigerAvaAyala ⟨0⟩ ⟨0⟩
  let tiger := namedPermanent g "White Tiger, Ava Ayala"
  let g := g.applyAbilityEffect ⟨0⟩ Effect.plusOneAndCreateTigerGod #[] (some tiger.id)
  let god := namedPermanent g "The Tiger God"
  g.staticAbilities god == #[.cantBeBlockedByMoreThan 1] &&
    g.legalBlockerCount god 0 && g.legalBlockerCount god 1 &&
    !g.legalBlockerCount god 2

#guard tigerGodOneBlockerOk

/-- Gone Fishing returns a land, and that land's landfall abilities trigger. -/
def lakeTownLandfallOk : Bool :=
  let g := addPermanent afterDraw beornsHospitality ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g mountain ⟨0⟩ ⟨0⟩
  let land := namedPermanent g "Mountain"
  let bears := namedPermanent g "Grizzly Bears"
  let gLand := g.applyEffect ⟨0⟩ Effect.exileThenReturnYouControl #[Target.permanent land.id]
  gLand.battlefield.any (fun o => o.name == "Mountain") &&
    gLand.waitingTriggers.any (fun w => w.pattern == .landYouControlEnters) &&
    (let gCreature := g.applyEffect ⟨0⟩ Effect.exileThenReturnYouControl
        #[Target.permanent bears.id]
     gCreature.battlefield.any (fun o => o.name == "Grizzly Bears") &&
       !gCreature.waitingTriggers.any (fun w => w.pattern == .landYouControlEnters))

#guard lakeTownLandfallOk

/-- Troll Negotiations puts the counters even when the opposing creature is
gone, and fights only while both creatures are still legal. -/
def trollNegotiationsPartialOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let giant := namedPermanent g "Hill Giant"
  let gFight := g.applyEffect ⟨0⟩ (Effect.plusOneThenFight 2)
    #[Target.permanent bears.id, Target.permanent giant.id]
  (namedPermanent gFight "Grizzly Bears").status.plusOnePlusOne == 2 &&
    (namedPermanent gFight "Hill Giant").status.damage == 4 &&
    (namedPermanent gFight "Grizzly Bears").status.damage == 3 &&
    (let (gGone, _) := g.move giant.id (.graveyard ⟨1⟩) none
     let gCounters := gGone.applyEffect ⟨0⟩ (Effect.plusOneThenFight 2)
       #[Target.permanent bears.id, Target.permanent giant.id]
     (namedPermanent gCounters "Grizzly Bears").status.plusOnePlusOne == 2 &&
       (namedPermanent gCounters "Grizzly Bears").status.damage == 0)

#guard trollNegotiationsPartialOk

/-- Sound the Trumpets uses the spell's mana value on the stack, including X. -/
def soundTheTrumpetsManaValueOk : Bool :=
  let (g, shockId) := afterDraw.allocObject shock ⟨1⟩ .stack (some ⟨1⟩)
  let g := g.putStackEntry ⟨1⟩ shockId.id
  let gShock := g.applyEffect ⟨0⟩ (Effect.counterThenRecruitIfMvAtMost 2)
    #[Target.card shockId.id]
  (match gShock.pending with
   | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .discardChain #[] false 0 "", .. }) => true
   | _ => false) &&
    (let (gX, spell) := afterDraw.allocObject insideInformation ⟨1⟩ .stack (some ⟨1⟩)
     let gX := gX.record (GameEvent.announced gX.turnNumber spell.id (x := some 3))
     let gX := gX.putStackEntry ⟨1⟩ spell.id
     let gX := gX.applyEffect ⟨0⟩ (Effect.counterThenRecruitIfMvAtMost 2)
       #[Target.card spell.id]
     gX.pending == .none &&
       gX.objects.any (fun o => o.name == "Inside Information" && o.zone == .graveyard ⟨1⟩))

#guard soundTheTrumpetsManaValueOk

/-- Elrond exiles the permanent and returns it at the next end step. -/
def elrondReturnsAtEndStepOk : Bool :=
  let g := addPermanent afterDraw elrondMoonReader ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let elrond := namedPermanent g "Elrond, Moon-Reader"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyAbilityEffect ⟨0⟩ Effect.exileThenReturnNextEnd
    #[Target.permanent bears.id] (some elrond.id)
  !g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    g.delayedTriggers.size == 1 &&
    g.objects.any (fun o => o.name == "Grizzly Bears" && o.zone == .exile) &&
    (let gEnd := (g.beginStep .end).resolveTop
     gEnd.loggedEntered (namedPermanent gEnd "Grizzly Bears").id &&
       gEnd.delayedTriggers.isEmpty)

#guard elrondReturnsAtEndStepOk

/-- Kang takes an extra turn, and power-up abilities can't be activated then. -/
def kangExtraTurnOk : Bool :=
  let g := addPermanent afterDraw kangTheConqueror ⟨0⟩ ⟨0⟩
  let kang := namedPermanent g "Kang the Conqueror"
  let g := g.applyAbilityEffect ⟨0⟩ Effect.plusOneAndExtraTurn #[] (some kang.id)
  (namedPermanent g "Kang the Conqueror").status.plusOnePlusOne == 1 &&
    g.extraTurnPlayers == #[⟨0⟩] &&
    (let gEx := g.startNextTurn
     gEx.activePlayer == ⟨0⟩ && gEx.powerUpsForbidden && gEx.extraTurns.isEmpty &&
       (match gEx.apply ⟨0⟩ (.activate (namedPermanent gEx "Kang the Conqueror").id 0) with
        | .error _ => true
        | .ok _ => false) &&
       (let gNext := gEx.startNextTurn
        gNext.activePlayer == ⟨1⟩ && !gNext.powerUpsForbidden))

#guard kangExtraTurnOk

/-- Nick Fury puts two +1/+1 counters, then may put a Hero, Equipment, or
Vehicle from the top seven onto the battlefield and may transform a
double-faced card. -/
def nickFuryLookPutOk : Bool :=
  let g := addPermanent afterDraw nickFuryAgentOfSHIELD ⟨0⟩ ⟨0⟩
  let g := emptyLibrary g ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let g := addToLibraryTop g whiteTigerAvaAyala ⟨0⟩
  let g := addToLibraryTop g tonyStark ⟨0⟩
  let nick := namedPermanent g "Nick Fury, Agent of S.H.I.E.L.D."
  let g := g.applyAbilityEffect ⟨0⟩
    (Effect.lookAtTopPutTypes 7 #["Hero", "Equipment", "Vehicle"]) #[] (some nick.id)
  (namedPermanent g "Nick Fury, Agent of S.H.I.E.L.D.").status.plusOnePlusOne == 2 &&
    match g.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := eligible, policy := .range 0 1 true _, action := .resumeInterp, .. }) =>
      logContains g "looks at the top 3 cards" &&
        match eligible.find? (fun id => (g.object! id).name == "Tony Stark"),
            eligible.find? (fun id => (g.object! id).name == "White Tiger, Ava Ayala") with
        | some tony, some tiger =>
          !eligible.any (fun id => (g.object! id).name == "Mountain") &&
            (let gTiger := mustApply g ⟨0⟩ (.choosePermanents #[tiger])
             gTiger.battlefield.any (fun o => o.name == "White Tiger, Ava Ayala") &&
               (gTiger.player ⟨0⟩).library.size == 2 &&
               !gTiger.battlefield.any (fun o => o.name == "Tony Stark")) &&
            (let gTony := mustApply g ⟨0⟩ (.choosePermanents #[tony])
             match gTony.pending with
             | .resolutionChoice ⟨0⟩ (.chooseBool _ none 1 .decline .interp (some _) _) =>
               (let gIron := mustApply gTony ⟨0⟩ .accept
                gIron.battlefield.any (fun o => o.name == "The Invincible Iron Man")) &&
                 (let gStay := mustApply gTony ⟨0⟩ .decline
                  gStay.battlefield.any (fun o => o.name == "Tony Stark") &&
                    !gStay.battlefield.any (fun o => o.name == "The Invincible Iron Man"))
             | _ => false) &&
            (let gNo := mustApply g ⟨0⟩ .decline
             !gNo.battlefield.any (fun o => o.name == "White Tiger, Ava Ayala") &&
               (gNo.player ⟨0⟩).library.size == 3 &&
               (namedPermanent gNo "Nick Fury, Agent of S.H.I.E.L.D.").status.plusOnePlusOne == 2)
        | _, _ => false
    | _ => false

#guard nickFuryLookPutOk

/-- Tony Stark may reveal an artifact from the top four and put it into his hand. -/
def tonyStarkRevealArtifactOk : Bool :=
  let g := addPermanent afterDraw tonyStark ⟨0⟩ ⟨0⟩
  let g := emptyLibrary g ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let g := addToLibraryTop g superSuit ⟨0⟩
  let src := namedPermanent g "Tony Stark"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.lookAtTopRevealArtifact 4) #[] (some src.id)
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := eligible, policy := .range 0 1 true _, action := .resumeInterp, .. }) =>
    eligible.size == 1 &&
      (let gHand := mustApply g ⟨0⟩ (.choosePermanents eligible)
       (gHand.player ⟨0⟩).hand.any (fun id => (gHand.object! id).name == "Super Suit") &&
         (gHand.player ⟨0⟩).library.any (fun id => (gHand.object! id).name == "Mountain") &&
         gHand.pending == .none)
  | _ => false

#guard tonyStarkRevealArtifactOk

/-- Avengers Tower may reveal a Hero, then the rest go on the bottom in the
chosen order. -/
def avengersTowerHeroOrderOk : Bool :=
  let g := addPermanent afterDraw avengersTower ⟨0⟩ ⟨0⟩
  let g := emptyLibrary g ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let g := addToLibraryTop g shock ⟨0⟩
  let g := addToLibraryTop g whiteTigerAvaAyala ⟨0⟩
  let tower := namedPermanent g "Avengers Tower"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.lookAtTopRevealSubtype 3 "Hero") #[]
    (some tower.id)
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := eligible, policy := .range 0 1 true _, action := .resumeInterp, .. }) =>
    match eligible[0]? with
    | some hero =>
      (g.object! hero).name == "White Tiger, Ava Ayala" &&
        (let g1 := mustApply g ⟨0⟩ (.choosePermanents #[hero])
         match g1.pending with
         | .resolutionChoice ⟨0⟩ (.orderObjects ids (.library ⟨0⟩) _ false) =>
           match ids.find? (fun id => (g1.object! id).name == "Shock"),
               ids.find? (fun id => (g1.object! id).name == "Mountain") with
           | some s, some m =>
             let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[s, m])
             let lib := (g2.player ⟨0⟩).library
             lib.size == 2 && (g2.object! lib[0]!).name == "Shock" &&
               (g2.object! lib[1]!).name == "Mountain" &&
               (g2.player ⟨0⟩).hand.any (fun id =>
                 (g2.object! id).name == "White Tiger, Ava Ayala")
           | _, _ => false
         | _ => false)
    | none => false
  | _ => false

#guard avengersTowerHeroOrderOk

/-- Ninja of the Hand has each opponent discard, then gets a +1/+1 counter. -/
def ninjaEachOpponentDiscardsOk : Bool :=
  let g := addPermanent afterDraw ninjaOfTheHand ⟨0⟩ ⟨0⟩
  let ninja := namedPermanent g "Ninja of the Hand"
  let hand1 := (g.player ⟨1⟩).hand.size
  let g := g.applyAbilityEffect ⟨0⟩ Effect.eachOppDiscardThenPlusOne #[] (some ninja.id)
  hand1 > 0 &&
    (namedPermanent g "Ninja of the Hand").status.plusOnePlusOne == 0 &&
    match g.pending with
    | .resolutionChoice ⟨1⟩ (.chooseObjects { action := .discardChain rest false 0 "", .. }) =>
      rest.isEmpty &&
        (let card := (g.player ⟨1⟩).hand.back!
         let g2 := mustApply g ⟨1⟩ (.discard card)
         (namedPermanent g2 "Ninja of the Hand").status.plusOnePlusOne == 1 &&
           (g2.player ⟨1⟩).hand.size == hand1 - 1 &&
           g2.topInterp?.isNone)
    | _ => false

#guard ninjaEachOpponentDiscardsOk

/-- Echo's copy may take a new target. Declining keeps the original target. -/
def echoCopyNewTargetOk : Bool :=
  let g := addPermanent afterDraw echoPerceptiveProdigy ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let echo := namedPermanent g "Echo, Perceptive Prodigy"
  let bears := namedPermanent g "Grizzly Bears"
  let giant := namedPermanent g "Hill Giant"
  let (g, ab) := g.allocStackAbility echo ⟨0⟩ (abilityEffect := some (Effect.dealDamage 2))
  let g := g.putStackEntry ⟨0⟩ ab.id
  let g := g.setStackEntryTargets ab.id #[Target.permanent bears.id]
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.copyControlledAbility .creature)
    #[Target.card ab.id] (some echo.id)
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.retargetStackObjects #[copyId] 0 #[] true) =>
    match g.stack.find? (fun e => e.objectId == copyId) with
    | some e =>
      e.targets == #[Target.permanent bears.id] &&
        (let gNew := mustApply g ⟨0⟩ (.choosePermanents #[giant.id])
         match gNew.stack.find? (fun e => e.objectId == copyId) with
         | some copied => copied.targets == #[Target.permanent giant.id]
         | none => false) &&
        (let gKeep := mustApply g ⟨0⟩ .decline
         match gKeep.stack.find? (fun e => e.objectId == copyId) with
         | some copied => copied.targets == #[Target.permanent bears.id]
         | none => false)
    | none => false
  | _ => false

#guard echoCopyNewTargetOk

/-- +1/+1 counters from Take Up the Shield, Agent Phil Coulson, and Captain
Marvel are put through the counter action, so “you put a +1/+1 counter”
triggers. -/
def directPlusOneCountersOk : Bool :=
  let g := addPermanent afterDraw antManColonyCommander ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let gShield := g.applyEffect ⟨0⟩ Effect.plusOneLifelinkIndestructible
    #[Target.permanent bears.id]
  let shielded := namedPermanent gShield "Grizzly Bears"
  shielded.status.plusOnePlusOne == 1 &&
    gShield.hasLifelink shielded && gShield.hasIndestructible shielded &&
    gShield.waitingTriggers.any (fun w => w.pattern == .youPutPlusOneOnCreature) &&
    (let gHero := addPermanent afterDraw agentPhilCoulson ⟨0⟩ ⟨0⟩
     let gHero := addPermanent gHero antManColonyCommander ⟨0⟩ ⟨0⟩
     let gHero := addPermanent gHero whiteTigerAvaAyala ⟨0⟩ ⟨0⟩
     let coulson := namedPermanent gHero "Agent Phil Coulson"
     let gHero := gHero.applyAbilityEffect ⟨0⟩
       (Effect.plusOneOnEachOtherSubtype "Hero" 1) #[] (some coulson.id)
     (namedPermanent gHero "White Tiger, Ava Ayala").status.plusOnePlusOne == 1 &&
       (namedPermanent gHero "Agent Phil Coulson").status.plusOnePlusOne == 0 &&
       gHero.waitingTriggers.any (fun w => w.pattern == .youPutPlusOneOnCreature)) &&
    (let gCap := addPermanent afterDraw captainMarvelEarthSProtector ⟨0⟩ ⟨0⟩
     let gCap := addPermanent gCap antManColonyCommander ⟨0⟩ ⟨0⟩
     let cap := namedPermanent gCap "Captain Marvel, Earth's Protector"
     let gCap := gCap.applyAbilityEffect ⟨0⟩ Effect.plusOneAndIndestructibleCounter
       #[] (some cap.id)
     let cap := namedPermanent gCap "Captain Marvel, Earth's Protector"
     cap.status.plusOnePlusOne == 1 && cap.status.indestructibleCounters == 1 &&
       gCap.waitingTriggers.any (fun w => w.pattern == .youPutPlusOneOnCreature))

#guard directPlusOneCountersOk

/-- Speak Secrets asks which instant or sorcery to take from the milled cards. -/
def speakSecretsChoosesOk : Bool :=
  let g := emptyLibrary afterDraw ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let g := addToLibraryTop g shock ⟨0⟩
  let g := addToLibraryTop g lightningBolt ⟨0⟩
  let g := g.applyEffect ⟨0⟩ (Effect.millThenPutInstantOrSorcery 4) #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, policy := .range 1 1 false _, action := .toHand, .. }) =>
    ids.size == 2 &&
      match ids.find? (fun id => (g.object! id).name == "Lightning Bolt") with
      | some bolt =>
        let g2 := mustApply g ⟨0⟩ (.choosePermanents #[bolt])
        (g2.player ⟨0⟩).hand.any (fun id => (g2.object! id).name == "Lightning Bolt") &&
          g2.objects.any (fun o => o.name == "Shock" && o.zone == .graveyard ⟨0⟩)
      | none => false
  | _ => false

#guard speakSecretsChoosesOk

/-- Silvan Rally may put up to two of the milled lands into hand. -/
def silvanRallyUpToTwoOk : Bool :=
  let g := emptyLibrary afterDraw ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let g := addToLibraryTop g forest ⟨0⟩
  let g := addToLibraryTop g shock ⟨0⟩
  let g := g.applyEffect ⟨0⟩ (Effect.millThenPutLands 4 2) #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, policy := .range 0 2 true _, action := .toHand, .. }) =>
    ids.size == 2 &&
      (let before := (g.player ⟨0⟩).hand.size
       let gNo := mustApply g ⟨0⟩ .decline
       (gNo.player ⟨0⟩).hand.size == before &&
         gNo.objects.any (fun o => o.name == "Mountain" && o.zone == .graveyard ⟨0⟩) &&
         gNo.objects.any (fun o => o.name == "Forest" && o.zone == .graveyard ⟨0⟩))
  | _ => false

#guard silvanRallyUpToTwoOk

/-- Last March of the Ents may put any number of creature cards from hand. -/
def lastMarchChoosesCreaturesOk : Bool :=
  let g := addToHand afterDraw whiteTigerAvaAyala ⟨0⟩
  let tiger := handCardNamed g ⟨0⟩ "White Tiger, Ava Ayala"
  let g := g.applyEffect ⟨0⟩ Effect.drawEqualToughnessThenPutCreatures #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, action := .creaturesToBattlefield, .. }) =>
    ids.contains tiger.id &&
      (let gPut := mustApply g ⟨0⟩ (.choosePermanents #[tiger.id])
       gPut.loggedEntered (namedPermanent gPut "White Tiger, Ava Ayala").id) &&
      (let gNo := mustApply g ⟨0⟩ .decline
       (gNo.player ⟨0⟩).hand.any (fun id => (gNo.object! id).name == "White Tiger, Ava Ayala") &&
         !gNo.battlefield.any (fun o => o.name == "White Tiger, Ava Ayala"))
  | _ => false

#guard lastMarchChoosesCreaturesOk

/-- Through the Forest Gate may put any number of the looked-at lands. -/
def forestGateChoosesLandsOk : Bool :=
  let g := emptyLibrary afterDraw ⟨0⟩
  let g := addToLibraryTop g shock ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let life0 := (g.player ⟨0⟩).life
  let g := g.applyEffect ⟨0⟩ (Effect.lookAtTopLandsGainLife 20 8) #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, action := .landsTappedGainLife 0, .. }) =>
    ids.size == 1 &&
      (let gPut := mustApply g ⟨0⟩ (.choosePermanents ids)
       let land := namedPermanent gPut "Mountain"
       land.status.tapped && (gPut.player ⟨0⟩).life == life0 + 8) &&
      (let gNo := mustApply g ⟨0⟩ .decline
       !gNo.battlefield.any (fun o => o.name == "Mountain") &&
         (gNo.player ⟨0⟩).life == life0 + 8)
  | _ => false

#guard forestGateChoosesLandsOk

/-- The Black Gate asks which tied player has the most life. -/
def blackGateTieChoosesPlayerOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyAbilityEffect ⟨0⟩ Effect.blackGateUnblockable
    #[Target.permanent bears.id]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseOption (.player players (some id) _)) =>
    id == bears.id && players.size == 2 &&
      (let g0 := mustApply g ⟨0⟩ (.chooseMode 1)
       g0.cantBeBlockedByPlayer (namedPermanent g0 "Grizzly Bears") == some ⟨1⟩)
  | _ => false

#guard blackGateTieChoosesPlayerOk

/-- Mount Doom chooses up to two creatures to keep. They are not targets. -/
def mountDoomChoosesKeepersOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyAbilityEffect ⟨0⟩ Effect.chooseTwoDestroyRest #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { policy := .range _ 2 .., action := .keepDestroyRest, .. }) =>
    Effect.chooseTwoDestroyRest.targetSpec == .none &&
      (let gKeep := mustApply g ⟨0⟩ (.choosePermanents #[bears.id])
       gKeep.battlefield.any (fun o => o.name == "Grizzly Bears") &&
         !gKeep.battlefield.any (fun o => o.name == "Gray Ogre"))
  | _ => false

#guard mountDoomChoosesKeepersOk

/-- Amass asks which Army when you control more than one. -/
def amassChoosesArmyOk : Bool :=
  let g := afterDraw.amassGoblins ⟨0⟩ 1
  let (g, _) := g.createToken ⟨0⟩ Game.goblinArmyToken
  let first := namedPermanent g "Goblin Army"
  let before := first.status.plusOnePlusOne
  let g := g.amassGoblins ⟨0⟩ 1
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, policy := .range 1 1 false _, action := .amassArmy sub 1 _, .. }) =>
    sub == .goblin && ids.size == 2 &&
      (let g2 := mustApply g ⟨0⟩ (.choosePermanents #[first.id])
       (g2.battlefield.filter (fun o => o.name == "Goblin Army" &&
         o.status.plusOnePlusOne == before + 1)).size == 1)
  | _ => false

#guard amassChoosesArmyOk

/-- Burglar's Plot exchanges control of two nonlands that still share a type. -/
def exchangeControlSwapsOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.applyEffect ⟨0⟩ Effect.exchangeControlSharingType
    #[Target.permanent bears.id, Target.permanent ogre.id]
  g.controllerOf (namedPermanent g "Grizzly Bears") == some ⟨1⟩ &&
    g.controllerOf (namedPermanent g "Gray Ogre") == some ⟨0⟩

#guard exchangeControlSwapsOk

/-- A land, or a permanent that no longer shares a card type, stops the exchange. -/
def exchangeControlRecheckOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g forest ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let land := namedPermanent g "Forest"
  let gLand := g.applyEffect ⟨0⟩ Effect.exchangeControlSharingType
    #[Target.permanent bears.id, Target.permanent land.id]
  let g2 := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g2 := addPermanent g2 grayOgre ⟨1⟩ ⟨1⟩
  let ogre := namedPermanent g2 "Gray Ogre"
  let g2 := g2.createEffect (.onlyFoodArtifact ogre.id)
  let bears2 := namedPermanent g2 "Grizzly Bears"
  let ogre2 := namedPermanent g2 "Gray Ogre"
  let g2 := g2.applyEffect ⟨0⟩ Effect.exchangeControlSharingType
    #[Target.permanent bears2.id, Target.permanent ogre2.id]
  (namedPermanent gLand "Grizzly Bears").controller == some ⟨0⟩ &&
    (namedPermanent gLand "Forest").controller == some ⟨1⟩ &&
    (namedPermanent g2 "Grizzly Bears").controller == some ⟨0⟩ &&
    (namedPermanent g2 "Gray Ogre").controller == some ⟨1⟩

#guard exchangeControlRecheckOk

/-- Atlantis Attacks returns each nonland that is still a legal target. -/
def returnOneOrTwoPartialOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g forest ⟨1⟩ ⟨1⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let land := namedPermanent g "Forest"
  let ogre := namedPermanent g "Gray Ogre"
  let handBefore := (g.player ⟨1⟩).hand.size
  let g := (g.move ogre.id (.graveyard ⟨1⟩) none).1
  let g := g.applyEffect ⟨0⟩ Effect.returnOneOrTwoNonlands
    #[Target.permanent bears.id, Target.permanent land.id, Target.permanent ogre.id]
  (g.player ⟨1⟩).hand.size == handBefore + 1 &&
    !onBattlefield g "Grizzly Bears" &&
    onBattlefield g "Forest" &&
    g.objects.any (fun o => o.name == "Gray Ogre" && o.zone == .graveyard ⟨1⟩)

#guard returnOneOrTwoPartialOk

/-- A resolution that is not a spell shape does not play an additional land. -/
def unrecognizedIsNotExtraLandOk : Bool :=
  let e : Effect := { body := .noop }
  let before := afterDraw.additionalLandsThisTurn ⟨0⟩
  let g := afterDraw.applyEffect ⟨0⟩ e #[]
  e.body == .noop &&
    g.additionalLandsThisTurn ⟨0⟩ == before &&
    (let g2 := afterDraw.applyEffect ⟨0⟩ Effect.playAdditionalLandThisTurn #[]
     g2.additionalLandsThisTurn ⟨0⟩ == before + 1)

#guard unrecognizedIsNotExtraLandOk

def withGraveyard (g : Game) (p : PlayerId) (n : Nat) : Game :=
  (List.range n).foldl (fun g _ => addToGraveyard g forest p) g

def attackStep (g : Game) : Game :=
  (g.record (GameEvent.stepBegan g.turnNumber .declareAttackers ⟨0⟩)).changes
    #[.pending .declareAttackers, .priority ⟨0⟩]

/-- Threshold gives +1/+1 once seven cards are in your graveyard. -/
def thresholdGetsOk : Bool :=
  let g := addPermanent afterDraw mostDecrepitOldBird ⟨0⟩ ⟨0⟩
  let shy := namedPermanent g "Most Decrepit Old Bird"
  let six := withGraveyard g ⟨0⟩ 6
  let seven := withGraveyard g ⟨0⟩ 7
  let opp := withGraveyard g ⟨1⟩ 7
  g.power shy == 1 && g.toughness shy == 1 &&
    six.power (namedPermanent six "Most Decrepit Old Bird") == 1 &&
    seven.power (namedPermanent seven "Most Decrepit Old Bird") == 2 &&
    seven.toughness (namedPermanent seven "Most Decrepit Old Bird") == 2 &&
    opp.power (namedPermanent opp "Most Decrepit Old Bird") == 1

#guard thresholdGetsOk

/-- Long-Lost Lances pumps its host, and equipped creatures you control have
first strike and vigilance on your turn. -/
def longLostLancesOk : Bool :=
  let g := addPermanent afterDraw longLostLances ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := g.attachSourceTo (namedPermanent g "Long-Lost Lances")
    (namedPermanent g "Grizzly Bears")
  let bears := namedPermanent g "Grizzly Bears"
  let ogre := namedPermanent g "Gray Ogre"
  let theirs := g.record (GameEvent.turnBegan (g.turnNumber + 1) ⟨1⟩ false)
  g.power bears == 4 && g.toughness bears == 2 &&
    g.hasFirstStrike bears && g.hasVigilance bears &&
    !g.hasFirstStrike ogre && !g.hasVigilance ogre &&
    !theirs.hasFirstStrike (namedPermanent theirs "Grizzly Bears") &&
    theirs.power (namedPermanent theirs "Grizzly Bears") == 4

#guard longLostLancesOk

/-- With an enduring story, attacking Dáin's controller costs {1} per creature.
A creature that must attack may decline when that cost is the only way. -/
def dainAttackTaxOk : Bool :=
  let g := addPermanent afterDraw dainLordOfTheIronHills ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bearsId := (namedPermanent g "Grizzly Bears").id
  let free := attackStep g
  let taxed := attackStep
    (g.record (GameEvent.gainedDesignation g.turnNumber ⟨1⟩ .enduringStory
      (cause := some (.gameRule .staticAbility))))
  let paid := taxed.addMana ⟨0⟩ .colorless 1
  let withAres := attackStep (addPermanent g aresGodOfWar ⟨0⟩ ⟨0⟩)
  let aresTaxed := attackStep
    (let g' := addPermanent g aresGodOfWar ⟨0⟩ ⟨0⟩
     g'.record (GameEvent.gainedDesignation g'.turnNumber ⟨1⟩ .enduringStory
       (cause := some (.gameRule .staticAbility))))
  (match free.apply ⟨0⟩ (.declareAttackers #[bearsId]) with
    | .ok g => (namedPermanent g "Grizzly Bears").status.attacking
    | .error _ => false) &&
    (match taxed.apply ⟨0⟩ (.declareAttackers #[bearsId]) with
      | .error _ => true
      | .ok _ => false) &&
    (match paid.apply ⟨0⟩ (.declareAttackers #[bearsId]) with
      | .ok g =>
        (namedPermanent g "Grizzly Bears").status.attacking &&
          !(g.player ⟨0⟩).manaPool.canPay (ManaCost.ofGeneric 1)
      | .error _ => false) &&
    (match withAres.apply ⟨0⟩ (.declareAttackers #[]) with
      | .error _ => true
      | .ok _ => false) &&
    !aresTaxed.mustAttackIfAble (namedPermanent aresTaxed "Ares, God of War") &&
    (match aresTaxed.apply ⟨0⟩ (.declareAttackers #[]) with
      | .ok _ => true
      | .error _ => false)

#guard dainAttackTaxOk

/-- An Unexpected Party asks for a creature type as it enters, and pumps only that type. -/
def unexpectedPartyChoosesTypeOk : Bool :=
  let g := addPermanent afterDraw lakeshoreApothecary ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let bare := g.power (namedPermanent g "Lakeshore Apothecary") == 1 &&
    g.power (namedPermanent g "Gray Ogre") == 2
  let (g, partyObj) := g.allocObject anUnexpectedParty ⟨0⟩ (.outside ⟨0⟩) none
  let (g, _) := g.putOntoBattlefield partyObj.id ⟨0⟩ (summoningSick := false)
  anUnexpectedParty.staticAbilities.contains .asEntersChooseCreatureType && bare &&
    match g.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      choices.any (fun c => c.object == some ⟨partyObj.id.raw + 1⟩ && c.kind == .asEntersChooseCreatureTypePrompt) &&
        (let g := mustApply g ⟨0⟩ (.chooseName "Human")
         (namedPermanent g "An Unexpected Party").status.chosenCreatureType == some .human &&
           g.power (namedPermanent g "Lakeshore Apothecary") == 3 &&
           g.power (namedPermanent g "Gray Ogre") == 2)
    | _ => false

#guard unexpectedPartyChoosesTypeOk

/-- Gollum, Riddle Master chooses odd or even as he enters. -/
def gollumChoosesParityOk : Bool :=
  let (g, gollumObj) := afterDraw.allocObject gollumRiddleMaster ⟨0⟩ (.outside ⟨0⟩) none
  let (g, _) := g.putOntoBattlefield gollumObj.id ⟨0⟩ (summoningSick := false)
  gollumRiddleMaster.staticAbilities.contains .asEntersChooseOddEven &&
    match g.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      choices.any (fun c => c.object == some ⟨gollumObj.id.raw + 1⟩ && c.kind == .asEntersChooseOdd true) &&
        (let g := mustApply g ⟨0⟩ (.chooseMode 1)
         (namedPermanent g "Gollum, Riddle Master").status.chosenOdd == some true)
    | _ => false

#guard gollumChoosesParityOk

/-- Undercover Skrull is every creature type, and gets +2/+2, with two creature cards in the graveyard. -/
def undercoverSkrullTypesOk : Bool :=
  let g := addPermanent afterDraw undercoverSkrull ⟨0⟩ ⟨0⟩
  let one := addToGraveyard g grizzlyBears ⟨0⟩
  let two := addToGraveyard one grayOgre ⟨0⟩
  let shy := namedPermanent one "Undercover Skrull"
  let bold := namedPermanent two "Undercover Skrull"
  one.power shy == 1 && !one.hasSubtype shy .goblin &&
    two.power bold == 3 && two.toughness bold == 3 &&
    two.hasSubtype bold .goblin && two.hasSubtype bold .elf &&
    !two.hasSubtype bold .equipment

#guard undercoverSkrullTypesOk

/-- Super-Soldier Serum makes the enchanted creature a legendary Soldier with +2/+2,
first strike, and vigilance. -/
def serumLegendarySoldierOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g superSoldierSerum ⟨0⟩ ⟨0⟩
  let g := addPermanent g superSoldierSerum ⟨0⟩ ⟨0⟩
  let bears := g.battlefield.filter (fun o => o.name == "Grizzly Bears")
  let serums := g.battlefield.filter (fun o => o.name == "Super-Soldier Serum")
  let g := g.attachSourceTo serums[0]! bears[0]!
  let g := g.attachSourceTo serums[1]! bears[1]!
  let host := g.object! bears[0]!.id
  g.power host == 4 && g.toughness host == 4 &&
    g.hasFirstStrike host && g.hasVigilance host &&
    g.hasSubtype host .soldier && g.hasSubtype host .bear &&
    g.treatedAsLegendary host &&
    match (g.legendRuleGroups)[0]? with
    | some (_, name, ids) => name == "Grizzly Bears" && ids.size == 2
    | none => false

#guard serumLegendarySoldierOk

/-- Granted haste, from an Aura or an enduring story, removes summoning sickness. -/
def grantedHasteRemovesSicknessOk : Bool :=
  let g := addSickPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g superSpeed ⟨0⟩ ⟨0⟩
  let g := g.attachSourceTo (namedPermanent g "Super Speed") (namedPermanent g "Grizzly Bears")
  let sped := namedPermanent g "Grizzly Bears"
  let sick := addSickPermanent afterDraw oinTheBrave ⟨0⟩ ⟨0⟩
  let story := sick.record (GameEvent.gainedDesignation sick.turnNumber ⟨0⟩ .enduringStory
    (cause := some (.gameRule .staticAbility)))
  let brave := namedPermanent story "Óin the Brave"
  g.hasHaste sped && g.canAttack sped && g.power sped == 3 &&
    !sick.hasHaste (namedPermanent sick "Óin the Brave") &&
    !sick.canAttack (namedPermanent sick "Óin the Brave") &&
    story.hasHaste brave && story.canAttack brave && story.power brave == 2

#guard grantedHasteRemovesSicknessOk

/-- Equipment keywords are read for menace, indestructible, and trample. -/
def hostKeywordChecksOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g goblinPlateMail ⟨0⟩ ⟨0⟩
  let g := g.attachSourceTo (namedPermanent g "Goblin Plate Mail")
    (namedPermanent g "Grizzly Bears")
  let mail := namedPermanent g "Grizzly Bears"
  let g2 := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g2 := addPermanent g2 mithrilCoat ⟨0⟩ ⟨0⟩
  let g2 := g2.attachSourceTo (namedPermanent g2 "Mithril Coat")
    (namedPermanent g2 "Grizzly Bears")
  let coat := namedPermanent g2 "Grizzly Bears"
  let g3 := addPermanent afterDraw theReaverCleaver ⟨0⟩ ⟨0⟩
  let g3 := addPermanent g3 grizzlyBears ⟨0⟩ ⟨0⟩
  let g3 := g3.attachSourceTo (namedPermanent g3 "The Reaver Cleaver")
    (namedPermanent g3 "Grizzly Bears")
  let armed := namedPermanent g3 "Grizzly Bears"
  let g3 := g3.markAttacking armed.id (some (.player ⟨1⟩))
  let g3 := g3.record (GameEvent.combatDamageAssigned g3.turnNumber true
    #[{ source := armed.id, toPlayer := 3 }])
  let g3 := (g3.dealAssignedCombatDamage.receivePriority ⟨0⟩).resolveTop
  g.hasMenace mail && g.power mail == 3 &&
    g2.hasIndestructible coat &&
    g3.hasTrample (g3.object! armed.id) &&
    (g3.battlefield.filter (fun o => o.name == "Treasure")).size == 3

#guard hostKeywordChecksOk

/-- Frozen in Ice removes abilities and blocks every untap. River's Grasp
removes abilities and skips only the untap step. -/
def loseAbilitiesUntapOk : Bool :=
  let g := addPermanent afterDraw largeBear ⟨0⟩ ⟨0⟩
  let g := setTapped g (namedPermanent g "Large Bear").id true
  let ice := addPermanent g frozenInIce ⟨0⟩ ⟨0⟩
  let ice := ice.attachSourceTo (namedPermanent ice "Frozen in Ice")
    (namedPermanent ice "Large Bear")
  let bear := namedPermanent ice "Large Bear"
  let untapEff : Effect := { targets := .creature, body := .permanent (.setTapped (.target 0) false) }
  let iced := ice.applyEffect ⟨0⟩ untapEff #[.permanent bear.id]
  let river := addPermanent g enchantedRiverSGrasp ⟨0⟩ ⟨0⟩
  let river := river.attachSourceTo (namedPermanent river "Enchanted River's Grasp")
    (namedPermanent river "Large Bear")
  let freed := river.applyEffect ⟨0⟩ untapEff #[.permanent (namedPermanent river "Large Bear").id]
  let held := river.beginStep .untap
  !ice.hasTrample bear && !ice.hasHaste bear &&
    (namedPermanent iced "Large Bear").status.tapped &&
    !river.hasTrample (namedPermanent river "Large Bear") &&
    !(namedPermanent freed "Large Bear").status.tapped &&
    (namedPermanent held "Large Bear").status.tapped

#guard loseAbilitiesUntapOk

/-- Captain America's shield gives you and other Heroes hexproof, not himself. -/
def capShieldHexproofOk : Bool :=
  let (g, capObj) := afterDraw.allocObject captainAmericaSuperSoldier ⟨0⟩ (.outside ⟨0⟩) none
  let (g, capId) := g.putOntoBattlefield capObj.id ⟨0⟩ (summoningSick := false)
  let g := g.afterPermanentEnters (g.object! capId)
  let g := addPermanent g whiteTigerAvaAyala ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let cap := namedPermanent g "Captain America, Super-Soldier"
  let hero := namedPermanent g "White Tiger, Ava Ayala"
  let ogre := namedPermanent g "Gray Ogre"
  cap.status.shield > 0 &&
    !g.hasHexproof cap &&
    g.hasHexproof hero &&
    !g.hasHexproof ogre &&
    g.playerHasHexproof ⟨0⟩ &&
    !(g.legalTargetsForSpec ⟨1⟩ .player).contains (Target.player ⟨0⟩) &&
    (g.legalTargetsForSpec ⟨1⟩ .player).contains (Target.player ⟨1⟩) &&
    (g.legalTargetsForSpec ⟨1⟩ .creature).contains (Target.permanent cap.id) &&
    !(g.legalTargetsForSpec ⟨1⟩ .creature).contains (Target.permanent hero.id)

#guard capShieldHexproofOk

/-- Quicksilver may stay in the opening hand. -/
def quicksilverMayStayInHandOk : Bool :=
  let g := addToHand afterDraw quicksilverBrashBlur ⟨0⟩
  let g := g.applyOpeningHandActions
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseBool _ _ _ _ (.beginOnBattlefield _) _ _) =>
    let g := mustApply g ⟨0⟩ .decline
    (g.player ⟨0⟩).hand.any (fun id => (g.object! id).name == "Quicksilver, Brash Blur") &&
      !g.battlefield.any (fun o => o.name == "Quicksilver, Brash Blur")
  | _ => false

#guard quicksilverMayStayInHandOk

/-- Printed prowess and prowess from Wizard's Staff are separate triggers. -/
def prowessPrintedPlusGrantedOk : Bool :=
  let g1 := addPermanent afterDraw { grizzlyBears with keywords := #[Keyword.prowess, Keyword.prowess] } ⟨0⟩ ⟨0⟩
  let host := namedPermanent g1 "Grizzly Bears"
  let g2 := g1.createEffect (.keywordsUntilEot host.id #[Keyword.prowess])
  let gStaff := addPermanent afterDraw { grizzlyBears with keywords := #[Keyword.prowess] } ⟨0⟩ ⟨0⟩
  let gStaff := addPermanent gStaff wizardSStaff ⟨0⟩ ⟨0⟩
  let gStaff := gStaff.attachSourceTo (namedPermanent gStaff "Wizard's Staff")
    (namedPermanent gStaff "Grizzly Bears")
  let armed := namedPermanent gStaff "Grizzly Bears"
  (g1.prowessTriggers (g1.object! host.id)).size == 2 &&
    (g2.prowessTriggers (g2.object! host.id)).size == 3 &&
    (gStaff.prowessTriggers (gStaff.object! armed.id)).size == 2

#guard prowessPrintedPlusGrantedOk

end Mtg.Engine.MshRulingTests
