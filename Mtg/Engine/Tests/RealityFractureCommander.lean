import Mtg.Engine.Tests.AstBuilders
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Fixture
import Mtg.Engine.Game

/-!
# Reality Fracture Commander

Parsed cards resolve: commander mana rocks, pain and check lands, removal,
morph, monarch tokens, and life that cannot change.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

def findPerm (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def must (e : Except String Game) : Game :=
  match e with
  | .ok g => g
  | .error msg => panic! msg

def spellEff (c : CardDef) : Effect :=
  match c.spellEffect with
  | some e => e
  | none => panic! s!"{c.name} has no spell"

def entered (card : CardDef) : Game × ObjectId :=
  let (g, obj) := afterDraw.allocObject card ⟨0⟩ .exile none
  let (g, id) := g.putOntoBattlefield obj.id ⟨0⟩
  let g := if let .chooseReplacement .. := g.pending then applyIdle g else g
  (g, g.followMoved id)

#guard glacialFortress.staticAbilities.contains (.entersTappedUnlessAnySubtype #[.plains, .island])
#guard drownedCatacomb.staticAbilities.contains (.entersTappedUnlessAnySubtype #[.island, .swamp])
#guard sulfurFalls.staticAbilities.contains (.entersTappedUnlessAnySubtype #[.island, .mountain])
#guard fetidHeath.activatedAbilities.any fun ab => ab.isManaAbility && !ab.cost.mana.symbols.isEmpty
#guard reflectingPool.activatedAbilities.any fun ab =>
  ab.manaProduction?.any fun mp => match mp.spec with | .colorAmong (.typesLandsCouldProduce _) true => true | _ => false
#guard fellwarStone.activatedAbilities.any fun ab =>
  ab.manaProduction?.any fun mp => match mp.spec with | .colorAmong (.typesLandsCouldProduce _) false => true | _ => false
#guard akromaAngelOfFury.morph.isSome
#guard overlordOfTheMistmoors.impending.isSome
#guard izzetSignet.activatedAbilities.size == 1

#guard
  match izzetSignet.activatedAbilities[0]!.manaProduction? with
  | some mp => mp.spec == .fixed #[.colored .blue, .colored .red]
  | none => false

def solRingCast : Game :=
  let g := addPermanent afterDraw solRing ⟨0⟩ ⟨0⟩
  let o := findPerm g "Sol Ring"
  must (g.activateManaAbility ⟨0⟩ o.id 0 #[.colorless, .colorless])

#guard (solRingCast.manaAbilityDefs (findPerm solRingCast "Sol Ring")).size == 1
#guard (solRingCast.player ⟨0⟩).manaPool.total == 2

def forgePain : Game :=
  let g := addPermanent afterDraw battlefieldForge ⟨0⟩ ⟨0⟩
  let o := findPerm g "Battlefield Forge"
  must (g.activateManaAbility ⟨0⟩ o.id 1 #[.colored .red])

#guard (forgePain.player ⟨0⟩).life == 19

def brainstormPrompted : Game :=
  afterDraw.applyEffect ⟨0⟩ (spellEff brainstorm) #[]

#guard (brainstormPrompted.player ⟨0⟩).hand.size ==
  (afterDraw.player ⟨0⟩).hand.size + 3
#guard
  match brainstormPrompted.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
    spec.policy == .range 2 2 false && spec.liveZone? == some .hand
  | _ => false

def brainstormed : Game :=
  let h := (brainstormPrompted.player ⟨0⟩).hand
  must (brainstormPrompted.apply ⟨0⟩ (.choosePermanents #[h[h.size - 2]!, h[h.size - 1]!]))

#guard brainstormed.pending == .none
#guard (brainstormed.player ⟨0⟩).hand.size ==
  (afterDraw.player ⟨0⟩).hand.size + 1

def desparked : Game :=
  let g := addPermanent afterDraw darksteelAngel ⟨1⟩ ⟨1⟩
  let id := (findPerm g "Darksteel Angel").id
  g.applyEffect ⟨0⟩ (spellEff despark) #[Target.permanent id]

#guard desparked.objects.any (fun o => o.name == "Darksteel Angel" && o.zone == .exile)

def pathed : Game :=
  let g := addPermanent afterDraw grayOgre ⟨1⟩ ⟨1⟩
  let id := (findPerm g "Gray Ogre").id
  g.applyEffect ⟨0⟩ (spellEff pathToExile) #[Target.permanent id]

#guard pathed.objects.any (fun o => o.name == "Gray Ogre" && o.zone == .exile)
#guard
  match pathed.pending with
  | .resolutionChoice _ (.chooseBool _ _ _ _ (.maySearch ..) ..) => true
  | _ => false

def swordsLife : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let id := (findPerm g "Grizzly Bears").id
  g.applyEffect ⟨0⟩ (spellEff swordsToPlowshares) #[Target.permanent id]

#guard (swordsLife.player ⟨1⟩).life == 22
#guard swordsLife.objects.any (fun o => o.name == "Grizzly Bears" && o.zone == .exile)

def fictionSplit : Game :=
  afterDraw.applyEffect ⟨0⟩ (spellEff factOrFiction) #[]

def fiction : Game :=
  match fictionSplit.pending with
  | .resolutionChoice p (.chooseObjects spec) =>
    let g1 := must (fictionSplit.applyAction p (.choosePermanents (spec.candidates.extract 0 3)))
    must (g1.applyAction ⟨0⟩ .accept)
  | _ => fictionSplit

#guard
  match fictionSplit.pending with
  | .resolutionChoice p (.chooseObjects spec) =>
    p == ⟨1⟩ && spec.candidates.size == 5 && spec.policy == .range 0 5 true
  | _ => false
#guard fiction.pending == .none
#guard (fiction.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 3
#guard (fiction.player ⟨0⟩).graveyard.size == 2

def faceDownAkroma : Game :=
  let g := addPermanent afterDraw akromaAngelOfFury ⟨0⟩ ⟨0⟩
  let o := findPerm g "Akroma, Angel of Fury"
  setFaceDown g o.id true

#guard faceDownAkroma.power (findPerm faceDownAkroma "Akroma, Angel of Fury") == 2
#guard faceDownAkroma.toughness (findPerm faceDownAkroma "Akroma, Angel of Fury") == 2
#guard (faceDownAkroma.activatedAbilitiesOf (findPerm faceDownAkroma "Akroma, Angel of Fury")).size == 1

def angelAtZero : Game :=
  let g := addPermanent afterDraw darksteelAngel ⟨0⟩ ⟨0⟩
  let g := g.setLife ⟨0⟩ 0 "life total becomes 0"
  g.checkSBA

#guard !(angelAtZero.player ⟨0⟩).lost
#guard (angelAtZero.player ⟨0⟩).life == 0

def reproach : Game :=
  let g := afterDraw.applyEffect ⟨0⟩ (spellEff teferisReproach) #[Target.player ⟨1⟩]
  let g := g.gainLife ⟨1⟩ 5
  g.loseLife ⟨1⟩ 3

#guard reproach.lifeCantChange ⟨1⟩
#guard reproach.protectionFromEverything ⟨1⟩
#guard (reproach.player ⟨1⟩).life == 20

#guard
  let (g, id) := entered serrasEmissary
  (g.object! id).status.chosenCardType == some .creature

def monarchGinger : Game :=
  let g := afterDraw.becomeMonarch ⟨0⟩
  g.applyEffect ⟨0⟩ { body := Instruction.createTokensFixed .gingerbrute 1 } #[]

#guard monarchGinger.battlefield.any (fun o => o.name == "Gingerbrute" && o.printed.isToken)

def windcragEnters : Game :=
  entered windcragSiege |>.1

#guard (findPerm windcragEnters "Windcrag Siege").status.chosenAnchor == some "Mardu"

end Mtg.Engine.Tests
