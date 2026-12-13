import Mtg.Engine.Tests.RealityFractureFixtures
import Mtg.Engine.Tests.AstBuilders
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Fixture
import Mtg.Engine.Game
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbender
import Mtg.Engine.Tests.Common
import Mtg.Engine.Catalog.ThroughTheOmenpaths
import Mtg.Engine.Catalog.OmenpathsBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Agent

/-! ## Consolidated from `RealityFracture.lean` -/

/-!
# Reality Fracture

Empower Jace creates one planeswalker token and stacks loyalty on it.
A prepare creature enters prepared and unprepares when its spell is cast.
-/

namespace Mtg.Engine.Tests.RealityFracture
open Mtg.Engine
open Mtg.Engine.Catalog

#guard empoweredJace.battlefield.any (fun o =>
  o.name == "Jace" && o.printed.isToken && o.printed.isPlaneswalker &&
    o.status.loyaltyCounters == 2)

#guard (empoweredJaceAgain.battlefield.filter (fun o => o.name == "Jace")).size == 1
#guard (namedPermanent empoweredJaceAgain "Jace").status.loyaltyCounters == 5

#guard (namedPermanent preparedAngel "Blossom-Blessed Angel").status.prepared
#guard preparedAngel.objects.any (fun o =>
  o.zone == .exile && o.name == "Seed Suture" &&
    (preparedAngel.playPermission o).any (·.prepareSource.isSome))

def proposedSeedSuture : Game :=
  let g := withWhiteMana preparedAngel ⟨0⟩ 2
  mustApply g ⟨0⟩ (.cast (seedSutureCopy g).id)

#guard !(namedPermanent proposedSeedSuture "Blossom-Blessed Angel").status.prepared
#guard proposedSeedSuture.pending == .chooseTargets ⟨0⟩

def targetedSeedSuture : Game :=
  let angel := namedPermanent proposedSeedSuture "Blossom-Blessed Angel"
  mustApply proposedSeedSuture ⟨0⟩ (.target (.permanent angel.id))

#guard targetedSeedSuture.pending == .activateManaAbilities ⟨0⟩

def paidSeedSuture : Game :=
  mustApply targetedSeedSuture ⟨0⟩ .pay

#guard paidSeedSuture.stack.size == 1
#guard paidSeedSuture.log.any (fun s => mentions s "Seed Suture")

/-- Seed Suture puts a +1/+1 counter on the Angel and gains 1 life. The
copy of the prepare spell then ceases to exist instead of going to a
graveyard. -/
def resolvedSeedSuture : Game := passBoth paidSeedSuture

#guard (namedPermanent resolvedSeedSuture "Blossom-Blessed Angel").status.plusOnePlusOne == 1
#guard (resolvedSeedSuture.player ⟨0⟩).life == (paidSeedSuture.player ⟨0⟩).life + 1
#guard !resolvedSeedSuture.objects.any (fun o => o.name == "Seed Suture")
#guard karnGildedGuardian.manaCost.manaValue == 10

end Mtg.Engine.Tests.RealityFracture

/-! ## Consolidated from `RealityFractureCommander.lean` -/

/-!
# Reality Fracture Commander

Parsed cards resolve: commander mana rocks, pain and check lands, removal,
morph, monarch tokens, and life that cannot change.
-/

namespace Mtg.Engine.Tests.RealityFractureCommander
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

end Mtg.Engine.Tests.RealityFractureCommander

/-! ## Consolidated from `AvatarTheLastAirbender.lean` -/

/-!
# Avatar: The Last Airbender (TLA) card & mechanic smoke tests

Live `Game` checks exercising signature TLA cards and runtime interactions:
- `Trusty Boomerang`: equipped creature's granted ability returns
  `Trusty Boomerang` (the grantor) to its owner's hand via `grantorId?`.
- `Avatar's Wrath`: airbends all other creatures and prevents opponents from
  casting spells from anywhere other than their hands until your next turn.
- `Combustion Man`: attacks and destroys target permanent unless its controller
  has Combustion Man deal damage equal to his power to them.
- `Aang's Journey`: unkicked searches for a basic land; kicked searches for
  a basic land AND/OR a Lesson or Shrine card.
- `Diligent Zookeeper`: Layer 7c scales non-Human creatures by their distinct
  creature types (leaving Humans unchanged).
- `The Unagi of Kyoshi Island`: opponent drawing 2nd card triggers draw 2 once
  per turn.
- `Suki, Kyoshi Warrior`: CDA power `*` works in all zones and attacking token
  does not re-trigger attack triggers.
-/

namespace Mtg.Engine.Tests.AvatarTheLastAirbender

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tlaCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTla {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingTla (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingTla (mustApply g g.priority .pass) n

/-! ### `Trusty Boomerang` (granted ability returns grantor to owner's hand) -/

#guard
  let g0 := withMana (addPermanent (addPermanent (addPermanent tlaCardMain
    trustyBoomerang ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ .white 2
  let tb := namedPermanent g0 "Trusty Boomerang"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  -- Attach Trusty Boomerang to Grizzly Bears (non-summoning-sick)
  let g1 := { g0 with objects := g0.objects.map fun o =>
    if o.id == tb.id then { o with attachedTo := some bears.id }
    else if o.id == bears.id then { o with status := { o.status with summoningSick := false } }
    else o }
  -- Activate granted ability on Grizzly Bears targeting Hill Giant!
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate bears.id 0))
    ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 40
  (namedPermanent g2 "Hill Giant").status.tapped &&
    inHand g2 ⟨0⟩ "Trusty Boomerang" && !onBattlefield g2 "Trusty Boomerang" &&
    onBattlefield g2 "Grizzly Bears"

/-! ### `Avatar's Wrath` (airbend all other creatures + opponents can't cast outside hand) -/

#guard
  let g0 := withMana (addToHand (addPermanent (addPermanent tlaCardMain
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) avatarsWrath ⟨0⟩) ⟨0⟩ .white 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let aw := handCardNamed g0 ⟨0⟩ "Avatar's Wrath"
  -- Choose Grizzly Bears to keep -> airbends Hill Giant; exiles Avatar's Wrath
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast aw.id))
    ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let keptBears := onBattlefield g1 "Grizzly Bears" && inExile g1 "Hill Giant" && inExile g1 "Avatar's Wrath"
  -- On Player 1's turn: Player 1 has {2} mana, yet CANNOT cast airbent Hill Giant from exile!
  let g2 := withMana (skipTo (passBoth g1) .precombatMain 80) ⟨1⟩ .red 4
  let exiledGiantId := ((g2.zoneObjects .exile).find? (·.name == "Hill Giant")).map (·.id) |>.getD ⟨0⟩
  let blockedFromExile := isErrTla (g2.apply ⟨1⟩ (.cast exiledGiantId))
  -- Player 1 CAN still cast a spell from hand!
  let g3 := addToHand g2 shock ⟨1⟩
  let sh := handCardNamed g3 ⟨1⟩ "Shock"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨1⟩ (.cast sh.id))
    ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  keptBears && blockedFromExile && life g4 ⟨0⟩ == 18

/-! ### `Combustion Man` (unless controller has Combustion Man deal power damage) -/

#guard
  let g0 := addPermanent (addPermanent tlaCardMain combustionMan ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let cm := namedPermanent g0 "Combustion Man"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := { g0 with objects := g0.objects.map fun o =>
    if o.id == cm.id then { o with status := { o.status with summoningSick := false } } else o }
  let g2 := skipToPending g1 .declareAttackers 40
  let g3 := passUntilPendingTla (mustApply g2 ⟨0⟩ (.declareAttackers #[cm.id] (some ⟨1⟩) #[] #[] #[])) 10
  let g4 := passUntilPendingTla (mustApply g3 ⟨0⟩ (.target (.permanent giant.id))) 10
  -- Branch A: opponent accepts taking 4 damage from Combustion Man -> Hill Giant survives!
  let gA := Idle.settle (mustApply g4 ⟨1⟩ .accept) 20
  -- Branch B: opponent declines taking damage -> Hill Giant is destroyed!
  let gB := Idle.settle (mustApply g4 ⟨1⟩ .decline) 20
  life gA ⟨1⟩ == 16 && onBattlefield gA "Hill Giant" &&
    life gB ⟨1⟩ == 20 && !onBattlefield gB "Hill Giant"

/-! ### `Diligent Zookeeper` (Layer 7c scaling per creature type on non-Humans) -/

#guard
  -- Turtle-Duck (Turtle Bird = 2 types, non-Human -> +2/+2 -> 2/6);
  -- Grizzly Bears (Bear = 1 type, non-Human -> +1/+1 -> 3/3);
  -- Diligent Zookeeper (Human Citizen Ally -> Human, unchanged 4/4)!
  let g0 := addPermanent (addPermanent (addPermanent tlaCardMain
    diligentZookeeper ⟨0⟩ ⟨0⟩) turtleDuck ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let td := namedPermanent g0 "Turtle-Duck"
  let bears := namedPermanent g0 "Grizzly Bears"
  let zk := namedPermanent g0 "Diligent Zookeeper"
  g0.power td == 2 && g0.toughness td == 6 &&
    g0.power bears == 3 && g0.toughness bears == 3 &&
    g0.power zk == 4 && g0.toughness zk == 4

/-! ### `The Unagi of Kyoshi Island` (triggers once per turn on opponent's 2nd draw) -/

#guard
  let g0 := withMana (addToHand (addPermanent tlaCardMain theUnagiOfKyoshiIsland ⟨1⟩ ⟨1⟩)
    waterbendingLesson ⟨0⟩) ⟨0⟩ .blue 6
  let wl := handCardNamed g0 ⟨0⟩ "Waterbending Lesson"
  let g1 := passUntilPendingTla (mustApply (mustApply g0 ⟨0⟩ (.cast wl.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[])) 40
  -- Player 0 drew 3 cards -> Unagi triggered ONCE for Player 1 -> Player 1 drew 2 cards!
  handSize g2 ⟨1⟩ == 2

/-! ### `Suki, Kyoshi Warrior` (CDA power in all zones) -/

#guard
  -- With 2 other creatures on battlefield, Suki's power in hand is 2; on battlefield (counting herself) is 3!
  let g0 := addToHand (addPermanent (addPermanent tlaCardMain grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩ ⟨0⟩) sukiKyoshiWarrior ⟨0⟩
  let sukiHand := handCardNamed g0 ⟨0⟩ "Suki, Kyoshi Warrior"
  let powerInHand := g0.power sukiHand == 2
  let g1 := addPermanent g0 sukiKyoshiWarrior ⟨0⟩ ⟨0⟩
  let sukiBf := namedPermanent g1 "Suki, Kyoshi Warrior"
  powerInHand && g1.power sukiBf == 3

end Mtg.Engine.Tests.AvatarTheLastAirbender

/-! ## Consolidated from `ThroughTheOmenpaths.lean` -/

/-!
# Through the Omenpaths (OM1) card & mechanic smoke tests

Live `Game` checks exercising signature cards and Arena Universes-Within
mechanics in *Through the Omenpaths* (OM1):
- **`Enweb` (CR 702.188a Arena equivalent)**:
  - `Borys, the Spider Rider`: enweb bounces a tapped creature and enters with
    `X` `+1/+1` counters equal to its battlefield LKI mana value (`X = 0` for
    `{X}` costs), vs. `0` counters when cast normally.
  - `The Clutter Cluster`: enters trigger checks `"if they were cast using
    enweb"` to gain 3 life and create two 2/1 green Spider tokens with reach,
    vs. not triggering on normal cast.
  - `Yera and Oski, Weaver and Guide`: chooses a non-creature card type as it
    enters (`creature` excluded) and increases spells of that type by `{1}`.
- **`The Terminus of Return`** (`Terminus` artifact subtype, `Origin —`
  CR 702.186 Arena equivalent): carries subtype `Terminus` and `Stone`, taps
  for `{B}`, and activates its `Origin` upkeep reanimation once harnessed.
- **Transforming MDFCs** (`Surris, Spidersilk Innovator` // `Surris, Silk-Tech
  Vanguard`, `Goben, Gene-Splice Savant` // `Fleem, Goben's Creation`,
  `Viggo, Enforcer of Ig's Crossing` // `Viggo, End of Ig's Crossing`,
  `Nia, Skysail Storyteller` // `Nia, Fabled Skyclimber`,
  `Cren, Undercity Dreamer` // `Cren of the Spider Brood`): castable on front
  or back face and transformable from front to back.
- **`Ademi of the Silkchutes`** & **`A Most Helpful Weaver`**: activated
  flying / team hexproof+indestructible sacrifice, and Saga chapters I–III.
-/

namespace Mtg.Engine.Tests.ThroughTheOmenpaths

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def om1Main : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def passUntilPendingOm1 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingOm1 (mustApply g g.priority .pass) n

private def pickReplOm1 (g : Game) (p : PlayerId) (pred : ReplacementId → Bool) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? pred with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

/-! ### `Borys, the Spider Rider` (`Enweb` LKI mana value counters) -/

#guard
  -- Enweb bouncing tapped Hill Giant (MV 4) -> 4 +1/+1 counters; bouncing {X}{G} creature -> 1;
  -- normal cast -> 0 counters!
  let xCreature : CardDef := fromOracle ["Test Hydra", "{X}{G}", "Creature — Hydra", "1/1"]
  let g0 := addPermanent om1Main hillGiant ⟨0⟩ ⟨0⟩
  let hgId := (namedPermanent g0 "Hill Giant").id
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == hgId then { o with status := { o.status with tapped := true } } else o }
  let g0 := withMana (withMana (addToHand g0 borysTheSpiderRider ⟨0⟩) ⟨0⟩ .red 1) ⟨0⟩ .green 1
  let borys := handCardNamed g0 ⟨0⟩ "Borys, the Spider Rider"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast borys.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[hgId])) 40
  let counters4 := (namedPermanent g1 "Borys, the Spider Rider").status.plusOnePlusOne == 4
  let gA := addPermanent om1Main xCreature ⟨0⟩ ⟨0⟩
  let xId := (namedPermanent gA "Test Hydra").id
  let gA := { gA with objects := gA.objects.map fun o =>
    if o.id == xId then { o with status := { o.status with tapped := true } } else o }
  let gA := withMana (withMana (addToHand gA borysTheSpiderRider ⟨0⟩) ⟨0⟩ .red 1) ⟨0⟩ .green 1
  let borysA := handCardNamed gA ⟨0⟩ "Borys, the Spider Rider"
  let gB := Idle.settle (mustApply (mustApply (mustApply (mustApply gA ⟨0⟩ (.cast borysA.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[xId])) 40
  let counters1 := (namedPermanent gB "Borys, the Spider Rider").status.plusOnePlusOne == 1
  let gC := everyColor (addToHand om1Main borysTheSpiderRider ⟨0⟩) ⟨0⟩ 4
  let borysC := handCardNamed gC ⟨0⟩ "Borys, the Spider Rider"
  let gD := Idle.settle (mustApply (mustApply gC ⟨0⟩ (.cast borysC.id)) ⟨0⟩ .pay) 40
  let counters0 := (namedPermanent gD "Borys, the Spider Rider").status.plusOnePlusOne == 0
  counters4 && counters1 && counters0

/-! ### `The Clutter Cluster` (`Enweb` cast-condition trigger) -/

#guard
  -- Cast via Enweb -> gains 3 life and creates two 2/1 green Spider tokens with reach;
  -- cast normally -> gains 0 life and creates 0 tokens!
  let g0 := addPermanent om1Main grizzlyBears ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == bearId then { o with status := { o.status with tapped := true } } else o }
  let g0 := withMana (addToHand g0 theClutterCluster ⟨0⟩) ⟨0⟩ .green 6
  let cc := handCardNamed g0 ⟨0⟩ "The Clutter Cluster"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cc.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[bearId])) 40
  let tokensEnweb := ((g1.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g1.hasSubtype o .spider)).size
  let enwebOk := (g1.player ⟨0⟩).life == 23 && tokensEnweb == 2
  let gN := withMana (addToHand om1Main theClutterCluster ⟨0⟩) ⟨0⟩ .green 2
  let ccN := handCardNamed gN ⟨0⟩ "The Clutter Cluster"
  let gN1 := Idle.settle (mustApply (mustApply gN ⟨0⟩ (.cast ccN.id)) ⟨0⟩ .pay) 40
  let tokensNorm := ((gN1.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gN1.hasSubtype o .spider)).size
  enwebOk && (gN1.player ⟨0⟩).life == 20 && tokensNorm == 0

/-! ### `Yera and Oski, Weaver and Guide` (non-creature card type choice + tax) -/

#guard
  let g0 := withMana (addToHand om1Main yeraAndOskiWeaverAndGuide ⟨0⟩) ⟨0⟩ .white 3
  let yo := handCardNamed g0 ⟨0⟩ "Yera and Oski, Weaver and Guide"
  let g1 := passUntilPendingOm1 (mustApply (mustApply g0 ⟨0⟩ (.cast yo.id)) ⟨0⟩ .pay) 10
  let noCreatureOffered :=
    match g1.pending with
    | .chooseReplacement _ choices =>
      !choices.isEmpty &&
      choices.all (fun rid =>
        match rid.kind with
        | .asEntersChooseCardType ct => ct != .creature
        | _ => false)
    | _ => false
  let g2 := Idle.settle (pickReplOm1 g1 ⟨0⟩ (fun rid => rid.kind == .asEntersChooseCardType .instant)) 40
  let g3 := withMana (addToHand g2 lightningBolt ⟨0⟩) ⟨0⟩ .red 1
  let bolt := handCardNamed g3 ⟨0⟩ "Lightning Bolt"
  let g3Fail := mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let fail1 := (g3.playManaCost bolt lightningBolt).manaValue == 2 && inHand g3Fail ⟨0⟩ "Lightning Bolt"
  let g4 := Idle.settle (mustApply (mustApply (mustApply (withMana g3 ⟨0⟩ .red 1) ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  noCreatureOffered && fail1 && (g4.player ⟨1⟩).life == 17

/-! ### `The Terminus of Return` (`Terminus` subtype & mana ability) -/

#guard
  let g0 := addPermanent om1Main theTerminusOfReturn ⟨0⟩ ⟨0⟩
  let term := namedPermanent g0 "The Terminus of Return"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana term.id (.colored .black))
  g0.hasSubtype term .terminus && (term.printed.subtypes.any (·.englishName == "Stone")) &&
    g0.hasKeyword term (· == Keyword.indestructible) &&
    (g1.player ⟨0⟩).manaPool.black == 1

/-! ### OM1 Transforming MDFCs (all 5 front/back pairs) -/

#guard
  -- Surris, Spidersilk Innovator enters creating a 2/1 green Spider token, then transforms
  -- into Surris, Silk-Tech Vanguard (4/4 with reach and vigilance)!
  let g0 := everyColor (addToHand om1Main surrisSpidersilkInnovator ⟨0⟩) ⟨0⟩ 6
  let sur := handCardNamed g0 ⟨0⟩ "Surris, Spidersilk Innovator"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sur.id)) ⟨0⟩ .pay) 40
  let hasSpider := (g1.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g1.hasSubtype o .spider)
  let surPerm := namedPermanent g1 "Surris, Spidersilk Innovator"
  let tfIdx := abIdx g1 surPerm "Transform"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate surPerm.id tfIdx)) ⟨0⟩ .pay) 40
  let backPerm := namedPermanent g2 "Surris, Silk-Tech Vanguard"
  hasSpider && g2.power backPerm == 4 && g2.hasKeyword backPerm (· == Keyword.reach)

#guard
  -- Cast Viggo on its back face directly (Viggo, End of Ig's Crossing, 5/5 menace/trample/haste)
  -- and transform Goben -> Fleem, Cren -> Cren of the Spider Brood!
  let g0 := everyColor (addToHand om1Main viggoEnforcerOfIgsCrossing ⟨0⟩) ⟨0⟩ 7
  let vig := handCardNamed g0 ⟨0⟩ "Viggo, Enforcer of Ig's Crossing"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.castBackFace vig.id)) ⟨0⟩ .pay) 40
  let backVig := namedPermanent g1 "Viggo, End of Ig's Crossing"
  let vigOk := g1.power backVig == 5 && g1.hasKeyword backVig (· == Keyword.menace)
  -- Goben -> Fleem
  let gG0 := everyColor (addPermanent om1Main gobenGeneSpliceSavant ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let gob := namedPermanent gG0 "Goben, Gene-Splice Savant"
  let gG1 := Idle.settle (mustApply (mustApply gG0 ⟨0⟩ (.activate gob.id (abIdx gG0 gob "Transform"))) ⟨0⟩ .pay) 40
  let fleemOk := onBattlefield gG1 "Fleem, Goben's Creation"
  -- Cren -> Cren of the Spider Brood
  let gC0 := everyColor (addPermanent om1Main crenUndercityDreamer ⟨0⟩ ⟨0⟩) ⟨0⟩ 7
  let cr := namedPermanent gC0 "Cren, Undercity Dreamer"
  let gC1 := Idle.settle (mustApply (mustApply gC0 ⟨0⟩ (.activate cr.id (abIdx gC0 cr "Transform"))) ⟨0⟩ .pay) 40
  let crenOk := onBattlefield gC1 "Cren of the Spider Brood"
  vigOk && fleemOk && crenOk

/-! ### `Ademi of the Silkchutes` -/

#guard
  -- Activate {1} for flying, then {1}, Sacrifice Ademi to give other creatures hexproof + indestructible!
  let g0 := withMana (addPermanent (addPermanent om1Main ademiOfTheSilkchutes ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ .white 2
  let ademi := namedPermanent g0 "Ademi of the Silkchutes"
  let flyIdx := abIdx g0 ademi "flying"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate ademi.id flyIdx)) ⟨0⟩ .pay) 20
  let hasFly := g1.hasKeyword (namedPermanent g1 "Ademi of the Silkchutes") (· == Keyword.flying)
  let ademi1 := namedPermanent g1 "Ademi of the Silkchutes"
  let sacIdx := abIdx g1 ademi1 "indestructible"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate ademi1.id sacIdx)) ⟨0⟩ .pay) 20
  let bear := namedPermanent g2 "Grizzly Bears"
  hasFly && !onBattlefield g2 "Ademi of the Silkchutes" &&
    g2.hasKeyword bear (· == .hexproof none) && g2.hasKeyword bear (· == Keyword.indestructible)

/-! ### `A Most Helpful Weaver` (Saga chapters I–III) -/

#guard
  -- Chapter I creates a 2/1 green Spider token with reach; Chapter II puts a +1/+1 counter on
  -- Grizzly Bears and makes it a legendary Spider Hero; Chapter III grants double strike until EOT!
  let g0 := withMana (addToHand (addPermanent om1Main grizzlyBears ⟨0⟩ ⟨0⟩) aMostHelpfulWeaver ⟨0⟩) ⟨0⟩ .white 2
  let saga := handCardNamed g0 ⟨0⟩ "A Most Helpful Weaver"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast saga.id)) ⟨0⟩ .pay) 40
  let ch1Ok := (g1.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g1.hasSubtype o .spider && g1.hasKeyword o (· == Keyword.reach))
  -- Advance to next own draw step, then step into precombatMain where Chapter II asks for a target!
  let g2d := skipTo (passBoth g1) .draw 200
  let g2d := if g2d.activePlayer == ⟨0⟩ then g2d else skipTo (passBoth g2d) .draw 200
  let g2p := passBoth g2d
  let bearId := (namedPermanent g2p "Grizzly Bears").id
  let g3 := Idle.settle (mustApply g2p ⟨0⟩ (.target (.permanent bearId))) 40
  let bear2 := namedPermanent g3 "Grizzly Bears"
  let ch2Ok := bear2.status.plusOnePlusOne == 1 && g3.hasSubtype bear2 .spider && g3.hasSubtype bear2 .hero && g3.hasSupertype bear2 .legendary
  -- Advance to next own draw step, then step into precombatMain where Chapter III asks for a target!
  let g4d := skipTo (passBoth g3) .draw 200
  let g4d := if g4d.activePlayer == ⟨0⟩ then g4d else skipTo (passBoth g4d) .draw 200
  let g4p := passBoth g4d
  let g5 := Idle.settle (mustApply g4p ⟨0⟩ (.target (.permanent bearId))) 40
  let bear3 := namedPermanent g5 "Grizzly Bears"
  let ch3Ok := g5.hasKeyword bear3 (· == Keyword.doubleStrike) && !onBattlefield g5 "A Most Helpful Weaver"
  ch1Ok && ch2Ok && ch3Ok

end Mtg.Engine.Tests.ThroughTheOmenpaths

/-! ## Consolidated from `OmenpathsBonusSheet.lean` -/

/-!
# Omenpaths Bonus Sheet (OMB) card smoke tests

Live `Game` checks exercising cards in *Omenpaths Bonus Sheet* (OMB), with
focused coverage of all nine unruled official Gatherer OMB cards:
- **`Counterspell`**: counters a spell on the stack and moves it to its
  owner's graveyard.
- **`Goblin Bombardment`**: sacrifices a creature at zero mana to deal 1
  damage to any target.
- **`Hunter's Insight`**: draws cards equal to the combat damage dealt by
  the targeted creature to a player this turn.
- **`Infernal Grasp`**: destroys target creature and causes its controller
  to lose 2 life.
- **`Shock`**: deals 2 damage to any target.
- **`Terminate`**: destroys target creature and prevents regeneration.
- **`Unexpected Windfall`**: requires discarding a card as an additional
  cost, draws two cards, and creates two Treasure tokens.
- **`Arachnogenesis`** & **`Traumatize`**: Spider token creation with
  non-Spider combat damage prevention, and milling half of target player's
  library rounded down.
- **`Ponder`**: looks at the top three cards, optionally shuffles, and draws
  a card.
-/

namespace Mtg.Engine.Tests.OmenpathsBonusSheet

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def ombCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyCreaturesOmbCard (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def passUntilPendingOmbCard (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingOmbCard (mustApply g g.priority .pass) n

/-! ### `Counterspell` & `Shock` -/

#guard
  let g0 := withRedMana (withBlueMana
    (addToHand (addToHand ombCardMain shock ⟨0⟩) counterspell ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 1
  let sh0 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ sh0.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let shStackId := g1.stack.back!.objectId
  let g1 := mustApply g1 ⟨0⟩ .pass
  let cs := handCardNamed g1 ⟨1⟩ "Counterspell"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨1⟩ cs.id (.card shStackId)) ⟨1⟩ .pay) 40
  let counteredOk := (g2.player ⟨1⟩).life == 20 && inGraveyard g2 ⟨0⟩ "Shock"
  -- Uncountered Shock deals 2 damage
  let gS0 := withRedMana (addToHand ombCardMain shock ⟨0⟩) ⟨0⟩ 1
  let shS := handCardNamed gS0 ⟨0⟩ "Shock"
  let gS1 := Idle.settle (mustApply (proposeTargeted gS0 ⟨0⟩ shS.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  counteredOk && (gS1.player ⟨1⟩).life == 18

/-! ### `Goblin Bombardment` -/

#guard
  let g0 := addPermanent (addPermanent ombCardMain goblinBombardment ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gb := namedPermanent g0 "Goblin Bombardment"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.activate gb.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))
  let g3 := Idle.settle (match g2.pending with
    | .resolutionChoice p _ => mustApply g2 p (.sacrifice bear.id)
    | _ => g2) 40
  !onBattlefield g3 "Grizzly Bears" && inGraveyard g3 ⟨0⟩ "Grizzly Bears" &&
    (g3.player ⟨1⟩).life == 19

/-! ### `Hunter's Insight` -/

#guard
  let g0 := readyCreaturesOmbCard (addPermanent
    (withGreenMana (addToHand ombCardMain huntersInsight ⟨0⟩) ⟨0⟩ 3)
    hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := (List.range 6).foldl (fun acc _ => addToLibraryTop acc forest ⟨0⟩) g0
  let giant := namedPermanent g0 "Hill Giant"
  let hi := handCardNamed g0 ⟨0⟩ "Hunter's Insight"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ hi.id (.permanent giant.id)) ⟨0⟩ .pay) 40
  let g2 := skipToPending g1 .declareAttackers 40
  let g3 := passBoth (mustApply g2 ⟨0⟩ (.declareAttackers #[giant.id]))
  let g4 := Idle.settle (passBoth (mustApply g3 ⟨1⟩ (.declareBlockers #[]))) 60
  (g4.player ⟨1⟩).life == 17 && (g4.player ⟨0⟩).hand.size == 3

/-! ### `Infernal Grasp` & `Terminate` (can't be regenerated) -/

#guard
  -- Infernal Grasp destroys target creature and costs caster 2 life
  let g0 := addPermanent (withBlackMana (addToHand ombCardMain infernalGrasp ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let ig := handCardNamed g0 ⟨0⟩ "Infernal Grasp"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ ig.id (.permanent bear.id)) ⟨0⟩ .pay) 40
  let igOk := !onBattlefield g1 "Grizzly Bears" && (g1.player ⟨0⟩).life == 18
  -- Terminate destroys Skithiryx even through an active regeneration shield
  let gT0 := addPermanent (withBlackMana (withRedMana (withBlackMana
    (addToHand ombCardMain terminate ⟨0⟩) ⟨1⟩ 2) ⟨0⟩ 1) ⟨0⟩ 1)
    skithiryxTheBlightDragon ⟨1⟩ ⟨1⟩
  let skith := namedPermanent gT0 "Skithiryx, the Blight Dragon"
  let gT1 := mustApply gT0 ⟨0⟩ .pass
  let gT2 := Idle.settle (mustApply (mustApply gT1 ⟨1⟩ (.activate skith.id 1)) ⟨1⟩ .pay) 40
  let term := handCardNamed gT2 ⟨0⟩ "Terminate"
  let gT3 := Idle.settle (mustApply (proposeTargeted gT2 ⟨0⟩ term.id (.permanent skith.id)) ⟨0⟩ .pay) 40
  igOk && !onBattlefield gT3 "Skithiryx, the Blight Dragon" &&
    inGraveyard gT3 ⟨1⟩ "Skithiryx, the Blight Dragon"

/-! ### `Unexpected Windfall` -/

#guard
  let g0 := (List.range 4).foldl (fun acc _ => addToLibraryTop acc mountain ⟨0⟩)
    (withRedMana (addToHand (addToHand ombCardMain unexpectedWindfall ⟨0⟩) forest ⟨0⟩) ⟨0⟩ 4)
  let uw := handCardNamed g0 ⟨0⟩ "Unexpected Windfall"
  let forCard := handCardNamed g0 ⟨0⟩ "Forest"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast uw.id)) ⟨0⟩ .pay
  let g1 := Idle.settle (match g1.pending with
    | .resolutionChoice p _ => mustApply g1 p (.discard forCard.id)
    | _ => g1) 40
  let treasures := ((g1.permanentsOf ⟨0⟩).filter (fun o => g1.hasSubtype o .treasure)).size
  inGraveyard g1 ⟨0⟩ "Forest" && (g1.player ⟨0⟩).hand.size == 2 && treasures == 2

/-! ### `Arachnogenesis` & `Traumatize` -/

#guard
  -- Arachnogenesis creates Spider tokens equal to attackers and prevents non-Spider combat damage
  let g0 := addPermanent ombCardMain hillGiant ⟨1⟩ ⟨1⟩
  let gOpp := skipTo g0 .beginningOfCombat 120
  let gOpp := if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .beginningOfCombat 120 else gOpp
  let g1 := passBoth gOpp
  let giant := namedPermanent g1 "Hill Giant"
  let g2 := mustApply (withGreenMana (addToHand (mustApply g1 ⟨1⟩ (.declareAttackers #[giant.id]))
    arachnogenesis ⟨0⟩) ⟨0⟩ 3) ⟨1⟩ .pass
  let arach := handCardNamed g2 ⟨0⟩ "Arachnogenesis"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast arach.id)) ⟨0⟩ .pay) 40
  let spiders := ((g3.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g3.hasSubtype o .spider)).size
  let g4 := Idle.settle (passBoth (mustApply (passBoth g3) ⟨0⟩ (.declareBlockers #[]))) 40
  let arachOk := spiders == 1 && (g4.player ⟨0⟩).life == 20
  -- Traumatize mills half of opponent's library rounded down
  let gTr0 := withBlueMana (addToHand ombCardMain traumatize ⟨0⟩) ⟨0⟩ 5
  let libBefore := (gTr0.player ⟨1⟩).library.size
  let tr := handCardNamed gTr0 ⟨0⟩ "Traumatize"
  let gTr1 := Idle.settle (mustApply (proposeTargeted gTr0 ⟨0⟩ tr.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  arachOk && (gTr1.player ⟨1⟩).library.size == libBefore - (libBefore / 2)

/-! ### `Ponder` -/

#guard
  let g0 := withBlueMana (addToHand ombCardMain ponder ⟨0⟩) ⟨0⟩ 1
  let pond := handCardNamed g0 ⟨0⟩ "Ponder"
  let g1 := passUntilPendingOmbCard (mustApply (mustApply g0 ⟨0⟩ (.cast pond.id)) ⟨0⟩ .pay) 40
  let g2 := match g1.pending with
    | .resolutionChoice p (.orderObjects ids ..) =>
      passUntilPendingOmbCard (mustApply g1 p (.choosePermanents ids)) 40
    | _ => g1
  let g3 := match g2.pending with
    | .resolutionChoice p (.chooseBool ..) =>
      Idle.settle (mustApply g2 p .accept) 40
    | _ => g2
  (g3.player ⟨0⟩).hand.size == 1 && inGraveyard g3 ⟨0⟩ "Ponder"

end Mtg.Engine.Tests.OmenpathsBonusSheet

/-! ## Consolidated from `EdgeOfEternitiesBonusSheet.lean` -/

/-!
# Edge of Eternities Bonus Sheet (EOS) card & mechanic live gameplay tests

Comprehensive live `Game` checks exercising unruled and signature EOS lands:
- **`Ancient Tomb`**: `{T}: Add {C}{C}` and deals 2 damage to you (stackless
  mana ability).
- **`Cascading Cataracts`**: Indestructible + `{5}, {T}: Add five mana in any
  combination of colors`.
- **`Cathedral of War`**: enters tapped + Exalted (`+1/+1` when attacking alone).
- **`Creeping Tar Pit`**: enters tapped, animates into a `3/2` blue and black
  Elemental creature that can't be blocked this turn.
- **`Crystal Quarry`**: `{5}, {T}: Add {W}{U}{B}{R}{G}`.
- **`Deserted Temple`**: `{1}, {T}: Untap target land`.
- **`Dust Bowl`**: `{3}, {T}, Sacrifice a land: Destroy target nonbasic land`
  (rejects basic lands).
- **`Grove of the Burnwillows`**: `{T}: Add {R} or {G}. Each opponent gains 1
  life.` (stackless mana ability + `Reflecting Pool` sees `{R}` and `{G}`).
- **`Hissing Quagmire`**, **`Inkmoth Nexus`** (flying + infect), **`Lavaclaw
  Reaches`** (`{X}` pump), **`Lumbering Falls`** (hexproof), **`Needle Spires`**
  (double strike), and **`Stirring Wildwood`** (reach).
- **`Mana Confluence`**: `{T}, Pay 1 life: Add one mana of any color`.
- **`Petrified Field`**: `{T}, Sacrifice this land: Return target land card
  from your graveyard to your hand`.
- **`Strip Mine`**: `{T}, Sacrifice this land: Destroy target land` (destroys
  basic or nonbasic).
- **`Swarmyard`**: `{T}: Regenerate target Insect, Rat, Spider, or Squirrel`.
- **`High Market`**, **`Mutavault`**, and **`Plaza of Heroes`** EOS reprint
  checks.
-/

namespace Mtg.Engine.Tests.EdgeOfEternitiesBonusSheet

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eosMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrEos {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesEos (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Ancient Tomb` & `Mana Confluence` & `Grove of the Burnwillows` -/

#guard
  -- Ancient Tomb: {T} adds {C}{C} and deals 2 damage to you without using the stack!
  let g0 := addPermanent eosMain ancientTomb ⟨0⟩ ⟨0⟩
  let at0 := namedPermanent g0 "Ancient Tomb"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility at0.id 0 #[.colorless, .colorless] #[])
  g1.stack.isEmpty && (g1.player ⟨0⟩).manaPool.get .colorless == 2 && life g1 ⟨0⟩ == 18

#guard
  -- Mana Confluence: {T}, Pay 1 life adds one mana of any color!
  let gM0 := addPermanent eosMain manaConfluence ⟨0⟩ ⟨0⟩
  let mc0 := namedPermanent gM0 "Mana Confluence"
  let gM1 := mustApply gM0 ⟨0⟩ (.activateManaAbility mc0.id 0 #[.colored .black] #[])
  gM1.stack.isEmpty && (gM1.player ⟨0⟩).manaPool.get (.colored .black) == 1 && life gM1 ⟨0⟩ == 19

#guard
  -- Grove of the Burnwillows: {T} adds {R} or {G} and each opponent gains 1 life (and Reflecting Pool sees R/G)!
  let gG0 := addPermanent (addPermanent eosMain groveOfTheBurnwillows ⟨0⟩ ⟨0⟩) reflectingPool ⟨0⟩ ⟨0⟩
  let gr0 := namedPermanent gG0 "Grove of the Burnwillows"
  let rp0 := namedPermanent gG0 "Reflecting Pool"
  let rpOut := (gG0.manaAbilityDefs rp0)[0]!.output.producibleTypes
  let rpSeesRG :=
    rpOut.contains (.colored .red) && rpOut.contains (.colored .green) && !rpOut.contains (.colored .blue) &&
    ((mustApply gG0 ⟨0⟩ (.tapForMana rp0.id (.colored .red))).player ⟨0⟩).manaPool.get (.colored .red) == 1 &&
    ((mustApply gG0 ⟨0⟩ (.tapForMana rp0.id (.colored .green))).player ⟨0⟩).manaPool.get (.colored .green) == 1 &&
    ((mustApply gG0 ⟨0⟩ (.tapForMana rp0.id (.colored .blue))).player ⟨0⟩).manaPool.get (.colored .blue) == 0
  let gG1 := mustApply gG0 ⟨0⟩ (.activateManaAbility gr0.id 1 #[.colored .red] #[])
  let groveOk := gG1.stack.isEmpty && (gG1.player ⟨0⟩).manaPool.get (.colored .red) == 1 && life gG1 ⟨1⟩ == 21
  rpSeesRG && groveOk

/-! ## `Cascading Cataracts` & `Crystal Quarry` -/

#guard
  -- Cascading Cataracts: indestructible survives Strip Mine, and {5}, {T} adds five mana in any combination!
  let g0 := addPermanent (addPermanent eosMain cascadingCataracts ⟨0⟩ ⟨0⟩) stripMine ⟨1⟩ ⟨1⟩
  let cc := namedPermanent g0 "Cascading Cataracts"
  let g0 := g0.addMana ⟨0⟩ .colorless 5
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility cc.id 1
    #[.colored .white, .colored .blue, .colored .blue, .colored .red, .colored .green] #[])
  let pool1 := (g1.player ⟨0⟩).manaPool
  let comboOk := pool1.get (.colored .white) == 1 && pool1.get (.colored .blue) == 2 &&
    pool1.get (.colored .red) == 1 && pool1.get (.colored .green) == 1
  let g2 := mustApply g1 ⟨0⟩ .pass
  let sm := namedPermanent g2 "Strip Mine"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨1⟩ (.activate sm.id 1)) ⟨1⟩ (.target (.permanent cc.id))) 40
  let survivedDestroy := onBattlefield g3 "Cascading Cataracts"
  -- Crystal Quarry: {5}, {T} adds {W}{U}{B}{R}{G}!
  let gQ0 := (addPermanent eosMain crystalQuarry ⟨0⟩ ⟨0⟩).addMana ⟨0⟩ .colorless 5
  let cq := namedPermanent gQ0 "Crystal Quarry"
  let gQ1 := mustApply gQ0 ⟨0⟩ (.activateManaAbility cq.id 1
    #[.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green] #[])
  let poolQ := (gQ1.player ⟨0⟩).manaPool
  let wubrgOk := Color.all.all fun c => poolQ.get (.colored c) == 1
  comboOk && survivedDestroy && wubrgOk

/-! ## `Cathedral of War` & `Creeping Tar Pit` & `Inkmoth Nexus` -/

#guard
  -- Cathedral of War enters tapped and gives an attacker attacking alone +1/+1 (Exalted)!
  let gE0 := readyCreaturesEos (addPermanent (addToHand eosMain cathedralOfWar ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let cowCard := handCardNamed gE0 ⟨0⟩ "Cathedral of War"
  let gE1 := mustApply gE0 ⟨0⟩ (.playLand cowCard.id)
  let cowTapped := (namedPermanent gE1 "Cathedral of War").status.tapped
  let gE2 := skipToPending gE1 .declareAttackers 40
  let bears := namedPermanent gE2 "Grizzly Bears"
  let gE3 := skipTo (mustApply gE2 ⟨0⟩ (.declareAttackers #[bears.id])) .postcombatMain 60
  let exaltedDealt3 := life gE3 ⟨1⟩ == 17
  -- Creeping Tar Pit animates into 3/2 blue/black Elemental that can't be blocked!
  let gT0 := readyCreaturesEos (everyColor (addPermanent (addPermanent eosMain creepingTarPit ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 6)
  let ctp := namedPermanent gT0 "Creeping Tar Pit"
  let gT1 := Idle.settle (mustApply (mustApply gT0 ⟨0⟩ (.activate ctp.id 1)) ⟨0⟩ .pay) 40
  let gT2 := skipToPending gT1 .declareAttackers 40
  let gT3 := skipToPending (mustApply gT2 ⟨0⟩ (.declareAttackers #[ctp.id])) .declareBlockers 40
  let oppBear := namedPermanent gT3 "Grizzly Bears"
  let cantBlockTarPit := isErrEos (gT3.apply ⟨1⟩ (.declareBlockers #[(oppBear.id, ctp.id)]))
  -- Inkmoth Nexus animates into 1/1 Phyrexian Blinkmoth artifact creature with flying and infect (deals poison)!
  let gI0 := readyCreaturesEos (everyColor (addPermanent eosMain inkmothNexus ⟨0⟩ ⟨0⟩) ⟨0⟩ 3)
  let ink := namedPermanent gI0 "Inkmoth Nexus"
  let gI1 := Idle.settle (mustApply (mustApply gI0 ⟨0⟩ (.activate ink.id 1)) ⟨0⟩ .pay) 40
  let inkStats := gI1.isArtifact (gI1.object! ink.id) && gI1.isCreature (gI1.object! ink.id) &&
    gI1.hasSubtype (gI1.object! ink.id) .phyrexian && gI1.hasSubtype (gI1.object! ink.id) .blinkmoth &&
    gI1.hasKeyword (gI1.object! ink.id) (· == Keyword.flying) &&
    gI1.hasKeyword (gI1.object! ink.id) (· == Keyword.infect)
  let gI2 := skipToPending gI1 .declareAttackers 40
  let gI3 := skipTo (mustApply gI2 ⟨0⟩ (.declareAttackers #[ink.id])) .postcombatMain 60
  let dealtPoison := (gI3.player ⟨1⟩).poison == 1 && life gI3 ⟨1⟩ == 20
  cowTapped && exaltedDealt3 && cantBlockTarPit && inkStats && dealtPoison

/-! ## `Lavaclaw Reaches`, `Hissing Quagmire`, `Lumbering Falls`, `Needle Spires`, `Stirring Wildwood` -/

#guard
  -- Lavaclaw Reaches: animate into 2/2 black/red Elemental and activate granted {X}: +X/+0 with X = 3 -> 5/2!
  let gL0 := readyCreaturesEos (everyColor (addPermanent eosMain lavaclawReaches ⟨0⟩ ⟨0⟩) ⟨0⟩ 8)
  let lr := namedPermanent gL0 "Lavaclaw Reaches"
  let gL1 := Idle.settle (mustApply (mustApply gL0 ⟨0⟩ (.activate lr.id 1)) ⟨0⟩ .pay) 40
  let gL2 := Idle.settle (mustApply (mustApply (mustApply gL1 ⟨0⟩ (.activate lr.id 2)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay) 40
  let lavaclaw52 := gL2.power (gL2.object! lr.id) == 5 && gL2.toughness (gL2.object! lr.id) == 2
  -- Hissing Quagmire (deathtouch), Lumbering Falls (hexproof), Needle Spires (double strike), Stirring Wildwood (reach)
  let gA0 := readyCreaturesEos (everyColor
    (addPermanent (addPermanent (addPermanent (addPermanent eosMain hissingQuagmire ⟨0⟩ ⟨0⟩) lumberingFalls ⟨0⟩ ⟨0⟩) needleSpires ⟨0⟩ ⟨0⟩) stirringWildwood ⟨0⟩ ⟨0⟩)
    ⟨0⟩ 12)
  let hq := namedPermanent gA0 "Hissing Quagmire"
  let lf := namedPermanent gA0 "Lumbering Falls"
  let ns := namedPermanent gA0 "Needle Spires"
  let sw := namedPermanent gA0 "Stirring Wildwood"
  let gA1 := Idle.settle (mustApply (mustApply gA0 ⟨0⟩ (.activate hq.id 1)) ⟨0⟩ .pay) 40
  let gA2 := Idle.settle (mustApply (mustApply gA1 ⟨0⟩ (.activate lf.id 1)) ⟨0⟩ .pay) 40
  let gA3 := Idle.settle (mustApply (mustApply gA2 ⟨0⟩ (.activate ns.id 1)) ⟨0⟩ .pay) 40
  let gA4 := Idle.settle (mustApply (mustApply gA3 ⟨0⟩ (.activate sw.id 1)) ⟨0⟩ .pay) 40
  let allFourAnimated :=
    gA4.power (gA4.object! hq.id) == 2 && gA4.hasKeyword (gA4.object! hq.id) (· == Keyword.deathtouch) &&
    gA4.power (gA4.object! lf.id) == 3 && gA4.hasHexproof (gA4.object! lf.id) &&
    gA4.power (gA4.object! ns.id) == 2 && gA4.toughness (gA4.object! ns.id) == 1 &&
      gA4.hasKeyword (gA4.object! ns.id) (· == Keyword.doubleStrike) &&
    gA4.power (gA4.object! sw.id) == 3 && gA4.toughness (gA4.object! sw.id) == 4 &&
      gA4.hasKeyword (gA4.object! sw.id) (· == Keyword.reach)
  lavaclaw52 && allFourAnimated

/-! ## `Deserted Temple`, `Dust Bowl`, `Strip Mine`, `Petrified Field`, `Swarmyard` -/

#guard
  -- Dust Bowl destroys nonbasic land (rejects basic Mountain), sacrifices a land as cost!
  let gD0 := everyColor (addPermanent (addPermanent (addPermanent eosMain dustBowl ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩) ancientTomb ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let gD0 := addPermanent gD0 forest ⟨0⟩ ⟨0⟩
  let db := namedPermanent gD0 "Dust Bowl"
  let oppMtn := namedPermanent gD0 "Mountain"
  let oppTomb := namedPermanent gD0 "Ancient Tomb"
  let myForest := namedPermanent gD0 "Forest"
  let rejectsBasic := isErrEos ((mustApply gD0 ⟨0⟩ (.activate db.id 1)).apply ⟨0⟩ (.target (.permanent oppMtn.id)))
  let gD1 := mustApply (mustApply gD0 ⟨0⟩ (.activate db.id 1)) ⟨0⟩ (.target (.permanent oppTomb.id))
  let gD2 := Idle.settle (mustApply (mustApply gD1 ⟨0⟩ .pay) ⟨0⟩ (.sacrifice myForest.id)) 40
  let destroyedNonbasic := !onBattlefield gD2 "Ancient Tomb" && inGraveyard gD2 ⟨0⟩ "Forest"
  -- Strip Mine destroys a basic land!
  let gS0 := addPermanent (addPermanent eosMain stripMine ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩
  let sm := namedPermanent gS0 "Strip Mine"
  let mtn1 := namedPermanent gS0 "Mountain"
  let gS1 := Idle.settle (mustApply (mustApply gS0 ⟨0⟩ (.activate sm.id 1)) ⟨0⟩ (.target (.permanent mtn1.id))) 40
  let stripDestroyedBasic := !onBattlefield gS1 "Mountain" && inGraveyard gS1 ⟨0⟩ "Strip Mine"
  -- Petrified Field sacrifices itself to return target land card from your graveyard to your hand!
  let gP0 := addToGraveyard (addPermanent eosMain petrifiedField ⟨0⟩ ⟨0⟩) ancientTomb ⟨0⟩
  let pf := namedPermanent gP0 "Petrified Field"
  let gyTomb := namedGraveyardCard gP0 ⟨0⟩ "Ancient Tomb"
  let gP1 := Idle.settle (mustApply (mustApply gP0 ⟨0⟩ (.activate pf.id 1)) ⟨0⟩ (.target (.card gyTomb.id))) 40
  let returnedLand := inHand gP1 ⟨0⟩ "Ancient Tomb" && inGraveyard gP1 ⟨0⟩ "Petrified Field"
  -- Swarmyard regenerates Giant Spider (Spider) against lethal Lightning Bolt damage!
  let gSw0 := everyColor (addToHand (addPermanent (addPermanent eosMain swarmyard ⟨0⟩ ⟨0⟩) giantSpider ⟨0⟩ ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 4
  let sy := namedPermanent gSw0 "Swarmyard"
  let sp := namedPermanent gSw0 "Giant Spider"
  let gSw1 := Idle.settle (mustApply (mustApply gSw0 ⟨0⟩ (.activate sy.id 1)) ⟨0⟩ (.target (.permanent sp.id))) 40
  -- Deal 4 damage (2 bolts) to 2/4 Giant Spider -> regeneration shield saves it and taps it!
  let gSw2 := addToHand gSw1 lightningBolt ⟨0⟩
  let b1 := handCardNamed gSw2 ⟨0⟩ "Lightning Bolt"
  let gSw3 := Idle.settle (mustApply (proposeTargeted gSw2 ⟨0⟩ b1.id (.permanent sp.id)) ⟨0⟩ .pay) 40
  let b2 := handCardNamed gSw3 ⟨0⟩ "Lightning Bolt"
  let gSw4 := Idle.settle (mustApply (proposeTargeted gSw3 ⟨0⟩ b2.id (.permanent sp.id)) ⟨0⟩ .pay) 40
  let spiderRegenerated := onBattlefield gSw4 "Giant Spider" && (namedPermanent gSw4 "Giant Spider").status.tapped
  rejectsBasic && destroyedNonbasic && stripDestroyedBasic && returnedLand && spiderRegenerated

/-! ## EOS reprints smoke (`High Market`, `Plaza of Heroes`, `Mutavault`) -/

#guard
  let g0 := addPermanent (addPermanent eosMain highMarket ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let hm := namedPermanent g0 "High Market"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate hm.id 1)) ⟨0⟩ (.sacrifice bears.id)) 40
  !onBattlefield g1 "Grizzly Bears" && life g1 ⟨0⟩ == 21 &&
    edgeOfEternitiesBonusSheetCards.any (·.name == "Plaza of Heroes") &&
    edgeOfEternitiesBonusSheetCards.any (·.name == "Mutavault")

end Mtg.Engine.Tests.EdgeOfEternitiesBonusSheet

/-! ## Consolidated from `EdgeOfEternitiesCommander.lean` -/

/-!
# Edge of Eternities Commander (EOC) card & mechanic live gameplay tests

Comprehensive live `Game` checks exercising EOC mechanics and signature cards:
- **Committing a crime (CR 700.13, `Patrolling Peacemaker`)**:
  targeting an opponent, an opponent's permanent, an opponent's spell on the
  stack, and a card in an opponent's graveyard; multi-target single crime;
  non-crime guards for own targets, cards in exile, untargeted spells, spell
  copies, and target changes.
- **`Moraug, Fury of Akoum`**: precombat main extra combat before regular
  combat (untap in extra, no untap in regular), postcombat main multiple extra
  combats directly to end step (no extra main), `+1/+0` per attack scaling
  (stops when Moraug leaves), and enter-attacking non-count.
- **`Solar Array` & `Lux Artillery`**: sunburst stacking across multiple
  sources on artifact creatures (`+1/+1` counters) and noncreature artifacts
  (`charge` counters), persistence if source leaves after delayed trigger
  resolves, and 30-counter intervening-if end-step trigger.
- **`Tekuthal, Inquiry Dominus`**: multiplicative proliferate doubling (`2×`
  with one, `4×` with two) and removing three counters from among multiple
  other artifacts, creatures, and planeswalkers to put an indestructible
  counter on Tekuthal.
- **`Moxite Refinery`**: choosing `X`, modal charge vs. `+1/+1` counters, and
  removing `X` counters from a controlled artifact or creature.
- **`Planetary Annihilation`**: APNAP choose-6 lands (auto-keeping `≤ 6`
  lands), simultaneous sacrifice of remaining lands, and 6 damage to each
  creature.
- **`Eumidian Wastewaker`**: sequential discard-or-sacrifice (you then
  defending player), forced sacrifice when hand is empty, land-card graveyard
  draw counting, and exclusion of land tokens and nonland cards.
- **`Braids, Arisen Nightmare`**: sacrificing permanent (including artifact
  creature LKI matching), opponent sacrificing a matching permanent vs.
  declining (losing 2 life and controller drawing a card).
- **`Evendo Brushrazer`**: nontoken sacrifice exiling top card (token sacrifice
  does not trigger), playing exiled lands and casting exiled spells from exile
  only on your turn.
- **`Exploration Broodship`**: Station 3+ extra land play, Station 8+ `4/4`
  Flying creature, and once-per-turn graveyard permanent casting sacrificing a
  land (rejecting instants/sorceries, second casts, and zero lands).
- **`Myriad Landscape`**: shared land-type validation (`2 Forests` OK,
  `1 Wastes` OK, `2 Wastes` rejected, `Plains + Forest` rejected).
- **`Resourceful Defense`**: leaves-battlefield intervening-if counter
  transfer (no trigger with 0 counters) and `{4}{W}` moving any number of
  mixed counter kinds across permanents.
- **`Ripples of Potential`**, **`Loamcrafter Faun`**, **`Eumidian Hatchery`**,
  **`Empowered Autogenerator`**, **`Inspirit, Flagship Vessel`**,
  **`Rakdos Charm`**, and **`Windgrace's Judgment`**.
-/

namespace Mtg.Engine.Tests.EdgeOfEternitiesCommander

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eocMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-! ## 1. CR 700.13 Committing a crime (`Patrolling Peacemaker`) -/

#guard
  -- Crime on opponent's spell on the stack (`Counterspell`) and on a card in an opponent's graveyard!
  let gyTargetInstant : CardDef :=
    fromOracle [
      "Exile Grave", "{B}", "Instant",
      "Exile target card from a graveyard."
    ]
  let g0 := addPermanent (addPermanent eocMain patrollingPeacemaker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := plusOnes (plusOnes g0 "Patrolling Peacemaker" 2) "Grizzly Bears" 1
  let g0 := addToGraveyard g0 forest ⟨0⟩
  let g0 := everyColor (addToHand (addToHand g0 shock ⟨0⟩) gyTargetInstant ⟨1⟩) ⟨0⟩ 4
  let g0 := everyColor (addToHand g0 counterspell ⟨1⟩) ⟨1⟩ 4
  -- Player 0 casts Shock targeting opponent's face; Player 1 responds with Counterspell targeting Player 0's Shock!
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let shStackId := (g1.stack.back!).objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let cs := handCardNamed g2 ⟨1⟩ "Counterspell"
  let g3 := mustApply (proposeTargeted g2 ⟨1⟩ cs.id (.card shStackId)) ⟨1⟩ .pay
  -- Counterspell targeting Player 0's Shock on the stack commits a crime → Peacemaker triggers (stack size 3)!
  let crimeOnStackSpell := g3.stack.size == 3
  -- Settle stack (Peacemaker resolves, Bears gets proliferated from 1 → 2)
  let bears0 := namedPermanent g3 "Grizzly Bears"
  let g4 := passBoth g3
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.targets #[.permanent bears0.id])) 40
  let proliferatedAfterStackCrime := (namedPermanent g5 "Grizzly Bears").status.plusOnePlusOne == 2
  -- Now Player 1 casts Exile Grave targeting Forest in Player 0's graveyard → CRIME!
  let g6 := mustApply g5 ⟨0⟩ .pass
  let exg := handCardNamed g6 ⟨1⟩ "Exile Grave"
  let frGy := namedGraveyardCard g6 ⟨0⟩ "Forest"
  let g7 := mustApply (proposeTargeted g6 ⟨1⟩ exg.id (.card frGy.id)) ⟨1⟩ .pay
  let crimeOnOppGy := g7.stack.size == 2
  crimeOnStackSpell && proliferatedAfterStackCrime && crimeOnOppGy

#guard
  -- CR 700.13 (Gatherer ruling 5297): Multi-target spell hitting BOTH opponent and opponent's creature commits ONLY ONE crime!
  -- And an untargeted spell (Divination) commits ZERO crimes!
  let twoTargetBurn : CardDef :=
    fromOracle [
      "Twin Bolt", "{R}", "Instant",
      "Twin Bolt deals 1 damage to target creature and 1 damage to target player."
    ]
  let untargetedSpell : CardDef :=
    fromOracle [
      "Calm Study", "{U}", "Instant",
      "Draw a card."
    ]
  let g0 := addPermanent (addPermanent eocMain patrollingPeacemaker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := plusOnes g0 "Patrolling Peacemaker" 2
  let g0 := everyColor (addToHand (addToHand g0 twoTargetBurn ⟨1⟩) untargetedSpell ⟨1⟩) ⟨1⟩ 6
  let g1 := mustApply g0 ⟨0⟩ .pass
  -- Untargeted spell → NOT a crime (stack size 1)
  let cs := handCardNamed g1 ⟨1⟩ "Calm Study"
  let gUntgt := mustApply (mustApply g1 ⟨1⟩ (.cast cs.id)) ⟨1⟩ .pay
  let noCrimeUntargeted := gUntgt.stack.size == 1
  let g2 := mustApply (Idle.settle gUntgt 40) ⟨0⟩ .pass
  -- Twin Bolt targeting BOTH Player 0's Bears and Player 0 → ONLY ONE Peacemaker trigger (stack size 2, NOT 3)!
  let tb := handCardNamed g2 ⟨1⟩ "Twin Bolt"
  let bears := namedPermanent g2 "Grizzly Bears"
  let g3 := mustApply (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast tb.id)) ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let singleCrimeForMultiTarget := g3.stack.size == 2
  noCrimeUntargeted && singleCrimeForMultiTarget

#guard
  -- CR 700.13: Non-mana activated ability targeting opponent's permanent commits a crime,
  -- AND triggered ability targeting opponent's permanent commits a crime!
  let pingCreature : CardDef :=
    fromOracle [
      "Pinger", "{R}", "Creature — Goblin", "1/1",
      "{T}: This creature deals 1 damage to any target."
    ]
  let etbPingCreature : CardDef :=
    fromOracle [
      "Spark Imp", "{R}", "Creature — Imp", "1/1",
      "When this creature enters, it deals 1 damage to target creature."
    ]
  let g0 := addPermanent (addPermanent (addPermanent eocMain patrollingPeacemaker ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) pingCreature ⟨1⟩ ⟨1⟩
  let g0 := plusOnes g0 "Patrolling Peacemaker" 2
  let g0 := everyColor (addToHand g0 etbPingCreature ⟨1⟩) ⟨1⟩ 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let pinger := namedPermanent g0 "Pinger"
  let g1 := mustApply g0 ⟨0⟩ .pass
  -- Opponent activates Pinger targeting Player 0's Bears → CRIME (stack size 2)!
  let gAct := mustApply (mustApply g1 ⟨1⟩ (.activate pinger.id 0)) ⟨1⟩ (.target (.permanent bears.id))
  let crimeOnActivated := gAct.stack.size == 2
  let gAfter := Idle.settle gAct 40
  -- Advance to Player 1's main phase so Player 1 can cast Spark Imp (sorcery speed)
  let gP1 := everyColor (skipTo (passBoth gAfter) .precombatMain 120) ⟨1⟩ 4
  let imp := handCardNamed gP1 ⟨1⟩ "Spark Imp"
  let gImp := passBoth (mustApply (mustApply gP1 ⟨1⟩ (.cast imp.id)) ⟨1⟩ .pay)
  let bearsP1 := namedPermanent gImp "Grizzly Bears"
  let gTrig := mustApply gImp ⟨1⟩ (.target (.permanent bearsP1.id))
  -- Spark Imp's ETB trigger targeting Player 0's Bears commits a crime → Peacemaker triggers (stack size 2)!
  let crimeOnTrigger := gTrig.stack.size == 2
  crimeOnActivated && crimeOnTrigger

/-! ## 2. `Tekuthal, Inquiry Dominus` (2×/4× proliferate doubling & multi-permanent 3-counter removal) -/

#guard
  -- One Tekuthal doubles proliferate (1 → 2 rounds); two Tekuthals quadruple it (1 → 4 rounds)!
  let g0 := everyColor (addToHand (addPermanent (addPermanent eocMain tekuthalInquiryDominus ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) ripplesOfPotential ⟨0⟩) ⟨0⟩ 4
  let g0 := plusOnes g0 "Grizzly Bears" 1
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let rip := handCardNamed g0 ⟨0⟩ "Ripples of Potential"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rip.id)) ⟨0⟩ .pay)
  -- Round 1 of 2
  let g2 := mustApply g1 ⟨0⟩ (.targets #[.permanent bears0.id])
  let stillProliferating := match g2.pending with | .chooseProliferate _ 1 => true | _ => false
  -- Round 2 of 2
  let g3 := mustApply g2 ⟨0⟩ (.targets #[.permanent bears0.id])
  -- Decline phasing out
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .decline) 40
  let doubledCounters := (namedPermanent g4 "Grizzly Bears").status.plusOnePlusOne == 3
  -- Test Tekuthal's activated ability removing 3 counters from among TWO OTHER permanents (2 from Bears + 1 from Sol Ring)
  let gA0 := everyColor (addPermanent (addPermanent (addPermanent eocMain tekuthalInquiryDominus ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) solRing ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bA := namedPermanent gA0 "Grizzly Bears"
  let srA := namedPermanent gA0 "Sol Ring"
  let gA0 := (gA0.addCounters bA .plusOnePlusOne 2).addCounters srA .charge 1
  let tek := namedPermanent gA0 "Tekuthal, Inquiry Dominus"
  let gA1 := mustApply gA0 ⟨0⟩ (.activate tek.id 0)
  -- Decline both Phyrexian life payments (pay with mana)
  let gA2 := match gA1.pending with
    | .resolutionChoice _ (.chooseBool ..) => mustApply gA1 ⟨0⟩ .decline
    | _ => gA1
  let gA3 := match gA2.pending with
    | .resolutionChoice _ (.chooseBool ..) => mustApply gA2 ⟨0⟩ .decline
    | _ => gA2
  let gA4 := mustApply gA3 ⟨0⟩ .pay
  -- Choose 2 counters from Bears + 1 counter from Sol Ring (3 total!)
  let gA5 := Idle.settle (mustApply gA4 ⟨0⟩ (.choosePermanents #[bA.id, bA.id, srA.id])) 40
  let tekGotIndest := (namedPermanent gA5 "Tekuthal, Inquiry Dominus").status.indestructibleCounters == 1 &&
    (namedPermanent gA5 "Grizzly Bears").status.plusOnePlusOne == 0 &&
    (namedPermanent gA5 "Sol Ring").status.counterCount .charge == 0
  stillProliferating && doubledCounters && tekGotIndest

/-! ## 3. `Moxite Refinery` (`Remove X counters` + modal charge / `+1/+1`) -/

#guard
  let g0 := everyColor (addPermanent (addPermanent (addPermanent eocMain moxiteRefinery ⟨0⟩ ⟨0⟩)
    solRing ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let sr := namedPermanent g0 "Sol Ring"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.addCounters sr .charge 3
  let mr := namedPermanent g0 "Moxite Refinery"
  -- Activate Moxite Refinery: choose X = 2, choose mode 1 (Put X +1/+1 counters on target creature),
  -- target Grizzly Bears, pay {2}, remove 2 charge counters from Sol Ring!
  let g1 := mustApply g0 ⟨0⟩ (.activate mr.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.chooseX 2)
  let g3 := mustApply g2 ⟨0⟩ (.chooseMode 1)
  let g4 := mustApply g3 ⟨0⟩ (.target (.permanent bears.id))
  let g5 := mustApply g4 ⟨0⟩ .pay
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ (.choosePermanents #[sr.id, sr.id])) 40
  (namedPermanent g6 "Sol Ring").status.counterCount .charge == 1 &&
    (namedPermanent g6 "Grizzly Bears").status.plusOnePlusOne == 2

/-! ## 4. `Planetary Annihilation` (keep 6 lands APNAP, sac rest, 6 damage to each creature) -/

#guard
  -- Player 0 controls 8 Forests (chooses 6 to keep, sacrifices 2);
  -- Player 1 controls 4 Mountains (≤ 6, keeps all 4 automatically);
  -- Grizzly Bears (2/2) dies to 6 damage, while a 7/7 survives with 6 damage marked!
  let bigBeast : CardDef := creature "Titan Beast" (ManaCost.ofGeneric 6) #[] 7 7
  let g0 := addForests (addPermanent (addPermanent (addToHand (everyColor eocMain ⟨0⟩ 6)
    planetaryAnnihilation ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) bigBeast ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let g0 := (List.range 4).foldl (fun g _ => addPermanent g mountain ⟨1⟩ ⟨1⟩) g0
  let pa := handCardNamed g0 ⟨0⟩ "Planetary Annihilation"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast pa.id)) ⟨0⟩ .pay)
  -- Player 0 is prompted to choose 6 of their 8 Forests to keep
  let myForestIds := (g1.permanentsOf ⟨0⟩ |>.filter (fun o => g1.name o == "Forest")).map (·.id)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents (myForestIds.extract 0 6))) 60
  let p0Lands := (g2.permanentsOf ⟨0⟩ |>.filter (g2.isLand ·)).size
  let p1Lands := (g2.permanentsOf ⟨1⟩ |>.filter (g2.isLand ·)).size
  let bearsDied := !onBattlefield g2 "Grizzly Bears"
  let titanSurvived := onBattlefield g2 "Titan Beast" &&
    (namedPermanent g2 "Titan Beast").status.damage == 6
  p0Lands == 6 && p1Lands == 4 && bearsDied && titanSurvived

/-! ## 5. `Resourceful Defense` (LTB counter transfer + `{4}{W}` mixed counter move) -/

#guard
  -- LTB trigger: when Bears with 2 +1/+1 counters and 1 shield counter dies,
  -- Resourceful Defense transfers ALL of those counters to target Hill Giant!
  let g0 := addPermanent (addPermanent (addPermanent eocMain resourcefulDefense ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let b0 := namedPermanent g0 "Grizzly Bears"
  let hg0 := namedPermanent g0 "Hill Giant"
  let g0 := (g0.addCounters b0 .plusOnePlusOne 2).addCounters b0 .shield 1
  let g1 := (g0.sacrificeToGraveyard b0 "sac bears").receivePriority ⟨0⟩
  -- Choose Hill Giant as target of Resourceful Defense's LTB trigger
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent hg0.id))) 40
  let hg2 := namedPermanent g2 "Hill Giant"
  let transferredAll := hg2.status.plusOnePlusOne == 2 && hg2.status.counterCount .shield == 1
  -- Now test `{4}{W}` activated ability moving 1 +1/+1 counter and 1 shield counter from Hill Giant to Resourceful Defense!
  let g3 := everyColor g2 ⟨0⟩ 6
  let rd := namedPermanent g3 "Resourceful Defense"
  let g4 := mustApply g3 ⟨0⟩ (.activate rd.id 0)
  let g5 := mustApply g4 ⟨0⟩ (.target (.permanent hg2.id))
  let g6 := mustApply g5 ⟨0⟩ (.target (.permanent rd.id))
  let g7 := passBoth (mustApply g6 ⟨0⟩ .pay)
  -- Move 1 of the 2 +1/+1 counters, then move 1 of the 1 shield counters!
  let g8 := mustApply g7 ⟨0⟩ (.chooseMode 1)
  let g9 := Idle.settle (mustApply g8 ⟨0⟩ (.chooseMode 1)) 40
  let hg9 := namedPermanent g9 "Hill Giant"
  let rd9 := namedPermanent g9 "Resourceful Defense"
  let movedMixed := hg9.status.plusOnePlusOne == 1 && hg9.status.counterCount .shield == 0 &&
    rd9.status.plusOnePlusOne == 1 && rd9.status.counterCount .shield == 1
  transferredAll && movedMixed

/-! ## 6. `Braids, Arisen Nightmare` (opponent declining loses 2 life and controller draws) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent eocMain braidsArisenNightmare ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := skipTo g0 .end 40
  let g2 := passBoth g1
  let hBefore := handSize g2 ⟨0⟩
  let bears := namedPermanent g2 "Grizzly Bears"
  let g2a := mustApply g2 ⟨0⟩ .accept
  let g3 := mustApply g2a ⟨0⟩ (.choosePermanents #[bears.id])
  -- Player 1 declines to sacrifice Hill Giant → loses 2 life and Player 0 draws a card!
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ .decline) 40
  !onBattlefield g4 "Grizzly Bears" && onBattlefield g4 "Hill Giant" &&
    life g4 ⟨1⟩ == 18 && handSize g4 ⟨0⟩ == hBefore + 1

/-! ## 7. `Solar Array` on noncreature artifact (charge counters) + `Eumidian Hatchery` -/

#guard
  -- Solar Array grants sunburst to a noncreature artifact spell → enters with CHARGE counters!
  let plainRock : CardDef :=
    fromOracle [
      "Star Orb", "{2}", "Artifact",
      "{T}: Add {C}."
    ]
  let g0 := addPermanent (addToHand eocMain plainRock ⟨0⟩) solarArray ⟨0⟩ ⟨0⟩
  let sa := namedPermanent g0 "Solar Array"
  -- Activate Solar Array's mana ability for {U} and add {R} → 2 colors spent on Star Orb!
  let g2 := mustApply g0 ⟨0⟩ (.activateManaAbility sa.id 0 #[.colored .blue])
  let g3 := g2.addMana ⟨0⟩ (.colored .red) 1
  let orb := handCardNamed g3 ⟨0⟩ "Star Orb"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast orb.id)) ⟨0⟩ .pay) 60
  let orbGotCharge := onBattlefield g4 "Star Orb" &&
    (namedPermanent g4 "Star Orb").status.counterCount .charge == 2
  -- Eumidian Hatchery: {T} mana ability adds {B} + puts hatchling counter; sac creates that many 1/1 Insects!
  let gH0 := addPermanent eocMain eumidianHatchery ⟨0⟩ ⟨0⟩
  let eh0 := namedPermanent gH0 "Eumidian Hatchery"
  let gH1 := mustApply gH0 ⟨0⟩ (.activate eh0.id 0)
  let hatch1 := gH1.stack.isEmpty && (namedPermanent gH1 "Eumidian Hatchery").status.counterCount .hatchling == 1
  -- Untap and add a second hatchling counter, then sacrifice it!
  let eh1 := namedPermanent gH1 "Eumidian Hatchery"
  let gH2 := gH1.addCounters eh1 .hatchling 2
  let gH3 := Idle.settle ((gH2.sacrificeToGraveyard eh1 "sac hatchery").receivePriority ⟨0⟩) 40
  let insects := gH3.battlefield.filter (fun o => gH3.hasSubtype o .insect && o.printed.isToken)
  orbGotCharge && hatch1 && insects.size == 3

/-! ## 8. `Myriad Landscape` rejects mismatched land types (`Plains + Forest`) -/

#guard
  let g0 := everyColor (addPermanent eocMain myriadLandscape ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) forest ⟨0⟩
  let ml := namedPermanent g0 "Myriad Landscape"
  let idx := abIdx g0 ml "search your library"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate ml.id idx)) ⟨0⟩ .pay)
  let lib := (g1.player ⟨0⟩).library
  let plId := (lib.find? fun id => (g1.findObject? id).any (fun o => g1.name o == "Plains")).getD ⟨0⟩
  let frId := (lib.find? fun id => (g1.findObject? id).any (fun o => g1.name o == "Forest")).getD ⟨0⟩
  isErr (g1.apply ⟨0⟩ (.choosePermanents #[plId, frId]))

/-! ## 9. `Exploration Broodship` station 3+ extra land play & station 8+ `4/4` Flying -/

#guard
  let g0 := addPermanent (addToHand (addToHand eocMain forest ⟨0⟩) mountain ⟨0⟩)
    explorationBroodship ⟨0⟩ ⟨0⟩
  let eb0 := namedPermanent g0 "Exploration Broodship"
  let g1 := g0.addCounters eb0 .charge 3
  -- With 3 charge counters, not yet a creature, but allows 2 land plays this turn!
  let notCreatureAt3 := !g1.isCreature (namedPermanent g1 "Exploration Broodship")
  let f1 := handCardNamed g1 ⟨0⟩ "Forest"
  let g2 := mustApply g1 ⟨0⟩ (.playLand f1.id)
  let m1 := handCardNamed g2 ⟨0⟩ "Mountain"
  let g3 := mustApply g2 ⟨0⟩ (.playLand m1.id)
  let playedTwoLands := onBattlefield g3 "Forest" && onBattlefield g3 "Mountain"
  -- At 8 charge counters, becomes a 4/4 Flying artifact creature!
  let eb3 := namedPermanent g3 "Exploration Broodship"
  let g4 := g3.addCounters eb3 .charge 5
  let eb4 := namedPermanent g4 "Exploration Broodship"
  let is44Flying := g4.isCreature eb4 && g4.power eb4 == 4 && g4.toughness eb4 == 4 &&
    (g4.currentKeywords eb4).contains (.simple .flying)
  notCreatureAt3 && playedTwoLands && is44Flying

/-! ## 10. `Evendo Brushrazer` casting spell from exile & token-sac non-trigger -/

#guard
  -- Token sacrifice does NOT trigger Evendo Brushrazer; nontoken sacrifice exiles top card
  -- (Grizzly Bears) and lets Player 0 cast it from exile during their main phase!
  let bearTok : CardDef := { grizzlyBears with name := "Bear Token", isToken := true }
  let g0 := everyColor (addToLibraryTop (addPermanent (addPermanent (addPermanent eocMain evendoBrushrazer ⟨0⟩ ⟨0⟩)
    bearTok ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 4
  let tok := namedPermanent g0 "Bear Token"
  let g1 := Idle.settle ((g0.sacrificeToGraveyard tok "sac token").receivePriority ⟨0⟩) 40
  let noExileFromToken := !inExile g1 "Grizzly Bears"
  let hg := namedPermanent g1 "Hill Giant"
  let g2 := Idle.settle ((g1.sacrificeToGraveyard hg "sac giant").receivePriority ⟨0⟩) 40
  let exiledSpell? := g2.objects.find? (fun o => o.zone == .exile && g2.name o == "Grizzly Bears")
  match exiledSpell? with
  | none => false
  | some exBear =>
    let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast exBear.id)) ⟨0⟩ .pay) 40
    noExileFromToken && onBattlefield g3 "Grizzly Bears"

/-! ## 11. Additional CR 700.13, `Tekuthal` 4×, `Moraug` LTB, and `Resourceful Defense` 0-counter guards -/

#guard
  -- Non-crime guards under CR 700.13:
  -- 1. Targeting an opponent's card in exile is NOT a crime (CR 700.13 / Gatherer ruling 5298).
  -- 2. Copying a spell without casting the copy — even when choosing an opponent as the copy's
  --    initial target — is NOT a crime (CR 700.13 / CR 707.10 / CR 707.10c).
  -- 3. Changing the target of a spell already on the stack to an opponent is NOT a crime
  --    (CR 700.13 / Gatherer ruling 5305).
  let exileTgtSpell : CardDef :=
    fromOracle [
      "Pull from Eternity Test", "{W}", "Instant",
      "Put target exiled card into its owner's graveyard."
    ]
  let copySpellCard : CardDef :=
    fromOracle [
      "Copy Bolt", "{R}", "Instant",
      "Copy target instant or sorcery spell you control. You may choose new targets for the copy."
    ]
  let redirectSpellCard : CardDef :=
    fromOracle [
      "Redirect Test", "{U}", "Instant",
      "Change the target of target spell with a single target."
    ]
  let g0 := addPermanent (addPermanent eocMain patrollingPeacemaker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := plusOnes g0 "Patrolling Peacemaker" 2
  -- Put a card owned by Player 0 into exile
  let g0 := insertObject g0 forest ⟨0⟩ .exile
  let g0 := everyColor (addToHand (addToHand (addToHand (addToHand g0 exileTgtSpell ⟨1⟩) shock ⟨1⟩) copySpellCard ⟨1⟩) redirectSpellCard ⟨1⟩) ⟨1⟩ 10
  let g1 := mustApply g0 ⟨0⟩ .pass
  -- 1. Opponent targets Player 0's exiled Forest → NOT a crime (CR 700.13 / Gatherer ruling 5298)
  let pfe := handCardNamed g1 ⟨1⟩ "Pull from Eternity Test"
  let exFr := (g1.objects.find? (fun o => o.zone == .exile && g1.name o == "Forest")).getD (namedPermanent g1 "Grizzly Bears")
  let gEx := mustApply (proposeTargeted g1 ⟨1⟩ pfe.id (.card exFr.id)) ⟨1⟩ .pay
  let noCrimeOnExile := gEx.stack.size == 1
  let g2 := mustApply (Idle.settle gEx 40) ⟨0⟩ .pass
  -- 2. Opponent casts Shock targeting themselves (NOT a crime), then copies their own Shock
  -- and chooses Player 0 as the copy's initial target (CR 707.10 / 707.10c) → NOT a crime!
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let gSh := mustApply (proposeTargeted g2 ⟨1⟩ sh.id (.player ⟨1⟩)) ⟨1⟩ .pay
  let shStackId := (gSh.stack.back!).objectId
  let cp := handCardNamed gSh ⟨1⟩ "Copy Bolt"
  let gCp := mustApply (proposeTargeted gSh ⟨1⟩ cp.id (.card shStackId)) ⟨1⟩ .pay
  let noCrimeOnSelfCopy := gCp.stack.size == 2
  -- Resolve Copy Bolt and choose Player 0 as the copy's initial target → CR 700.13 / CR 707.10: no Peacemaker trigger!
  let gCpRes := passBoth gCp
  let gCopy := mustApply gCpRes ⟨1⟩ (.chooseMode 0)
  let noCrimeOnUncastCopy :=
    gCopy.stack.size == 2 &&
    gCopy.waitingTriggers.isEmpty &&
    (gCopy.stack.back!).targets == #[.player ⟨0⟩]
  -- 3. Opponent casts Redirect Test targeting their own Shock (still targeting Player 1) and
  -- changes Shock's target from Player 1 to Player 0 → Gatherer ruling 5305: STILL no Peacemaker trigger!
  let g3 := mustApply gCopy ⟨0⟩ .pass
  let rd := handCardNamed g3 ⟨1⟩ "Redirect Test"
  let gRd := mustApply (proposeTargeted g3 ⟨1⟩ rd.id (.card shStackId)) ⟨1⟩ .pay
  let noCrimeOnSelfRedirectCast := gRd.stack.size == 3
  let gRdRes := passBoth gRd
  let gChanged := mustApply gRdRes ⟨1⟩ (.chooseMode 0)
  let noCrimeAfterTargetChange :=
    gChanged.stack.size == 2 &&
    gChanged.waitingTriggers.isEmpty &&
    (gChanged.stackEntry? shStackId).map (·.targets) == some #[.player ⟨0⟩]
  noCrimeOnExile && noCrimeOnSelfCopy && noCrimeOnUncastCopy &&
    noCrimeOnSelfRedirectCast && noCrimeAfterTargetChange

#guard
  -- Two Tekuthal effects multiply proliferate 1 → 4 rounds!
  let g0 := addPermanent (addPermanent (addPermanent eocMain tekuthalInquiryDominus ⟨0⟩ ⟨0⟩)
    tekuthalInquiryDominus ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  g0.proliferateFactor ⟨0⟩ == 4 && g0.proliferateFactor ⟨1⟩ == 1

#guard
  -- Resourceful Defense intervening-if: leaving with 0 counters does NOT trigger!
  let g0 := addPermanent (addPermanent (addPermanent eocMain resourcefulDefense ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let b0 := namedPermanent g0 "Grizzly Bears"
  let g1 := (g0.sacrificeToGraveyard b0 "sac bears").receivePriority ⟨0⟩
  g1.stack.isEmpty && g1.pending == .none

#guard
  -- Moraug ruling 5369: leaving battlefield immediately removes the +1/+0 attack bonus!
  let g0 := addPermanent (addPermanent eocMain moraugFuryOfAkoum ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := skipToPending g0 .declareAttackers 40
  let b1 := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[b1.id])
  let boostedWithMoraug := power g2 "Grizzly Bears" == 3
  let mor2 := namedPermanent g2 "Moraug, Fury of Akoum"
  let g3 := g2.sacrificeToGraveyard mor2 "sac moraug"
  let unboostedWithoutMoraug := power g3 "Grizzly Bears" == 2
  boostedWithMoraug && unboostedWithoutMoraug

end Mtg.Engine.Tests.EdgeOfEternitiesCommander

/-! ## Consolidated from `TarkirDragonstormCommander.lean` -/

/-!
# Tarkir: Dragonstorm Commander (TDC) gameplay and mechanic smoke tests

Exercises signature TDC cards and cycles not duplicated in
`TdcOracleTests2`–`TdcOracleTests4`:
- `Eshki, Temur's Roar` tiered creature-cast trigger (any creature -> +1/+1,
  power 4+ -> draw, power 6+ -> damage equal to Eshki's power to each opponent)
- `Ureni of the Unwritten` ETB top-8 Dragon put-onto-battlefield
- `Will of the Mardu` commander-gated dual-mode spell
- `Expansion // Explosion` split card casting
- `Nogi, Draco-Zealot` Dragon cost reduction and 3-Dragon attack trigger
- `Hammerhead Tyrant` spell-cast nonland bounce with MV ≤ spell MV
- `Broodcaller Scourge` Dragon combat damage hand-to-battlefield put
- `Selvala's Stampede` Council's dilemma `wild` / `free` votes
- `Agent.choose` playing TDC cards cleanly
-/

namespace Mtg.Engine.Tests.TarkirDragonstormCommander
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def tdcMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfTdc (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def everyColorTdc (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPendingTdc (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingTdc fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingTdc (applyIdle g) pred n

#guard
  -- Eshki, Temur's Roar (2/2):
  -- Cast 2/2 Grizzly Bears -> +1/+1 (3/3), no draw, no damage;
  -- Cast 6/5 Territorial Hellkite -> +1/+1 (4/4), draw 1 card, AND deal 4 damage to P1 (20 -> 16)!
  let g0 := everyColorTdc (addPermanent tdcMain eshkiTemursRoar ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩
  let g0 := addToHand (addToHand g0 grizzlyBears ⟨0⟩) territorialHellkite ⟨0⟩
  let gb := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gb.id)) ⟨0⟩ .pay) 40
  let afterSmall := g1.power (namedPermanent g1 "Eshki, Temur's Roar") == 3 &&
    (g1.player ⟨0⟩).hand.size == 1 && (g1.player ⟨1⟩).life == 20
  let th := handCardNamed g1 ⟨0⟩ "Territorial Hellkite"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast th.id)) ⟨0⟩ .pay) 40
  afterSmall && g2.power (namedPermanent g2 "Eshki, Temur's Roar") == 4 &&
    (g2.player ⟨0⟩).hand.size == 1 && (g2.player ⟨1⟩).life == 16

#guard
  -- Ureni of the Unwritten: ETB looks at top 8 cards of library and puts Leyline Tyrant onto battlefield!
  let g0 := everyColorTdc (addToHand tdcMain ureniOfTheUnwritten ⟨0⟩) ⟨0⟩ 8
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) leylineTyrant ⟨0⟩) island ⟨0⟩
  let ur := handCardNamed g0 ⟨0⟩ "Ureni of the Unwritten"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast ur.id)) ⟨0⟩ .pay
  let gPick := skipUntilPendingTdc gCast (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  let sdId := (gPick.objects.find? fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Leyline Tyrant").map (·.id) |>.getD ⟨0⟩
  let gDone := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[sdId])) 60
  onBattlefield gDone "Ureni of the Unwritten" && onBattlefield gDone "Leyline Tyrant"

#guard
  -- Will of the Mardu with a commander: chooses BOTH modes -> creates 1/1 Warriors equal to
  -- P1's creatures (1), then deals damage equal to P0's creatures (commander + 1 Warrior = 2) to P1's Grizzly Bears!
  let (g0, _) := tdcMain.allocObject zurgoStormrender ⟨0⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  let g0 := withWhiteMana (addPermanent (addToHand g0 willOfTheMardu ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let wm := handCardNamed g0 ⟨0⟩ "Will of the Mardu"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gDone := Idle.settle (mustApply (mustApply (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast wm.id))
    ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let warriors := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .warrior
  warriors.size == 1 && !onBattlefield gDone "Grizzly Bears"

#guard
  -- Nogi, Draco-Zealot: reduces Dragon spells by {1} (Leyline Tyrant costs {1}{R}{R} instead of {2}{R}{R}),
  -- and with 3 Dragons on battlefield attacking turns Nogi into a 5/5 Dragon with flying!
  let g0 := withRedMana (addToHand (addPermanent tdcMain nogiDracoZealot ⟨0⟩ ⟨0⟩) leylineTyrant ⟨0⟩) ⟨0⟩ 3
  let sd := handCardNamed g0 ⟨0⟩ "Leyline Tyrant"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sd.id)) ⟨0⟩ .pay) 40
  let discountWorked := onBattlefield g1 "Leyline Tyrant"
  let g2 := readyBfTdc (addPermanent (addPermanent g1 broodcallerScourge ⟨0⟩ ⟨0⟩) thundermaneDragon ⟨0⟩ ⟨0⟩)
  let gAtk := skipToPending g2 .declareAttackers 40
  let nogi := namedPermanent gAtk "Nogi, Draco-Zealot"
  let gAfter := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[nogi.id])) 20
  let nogiAfter := namedPermanent gAfter "Nogi, Draco-Zealot"
  discountWorked && gAfter.power nogiAfter == 5 && gAfter.toughness nogiAfter == 5 &&
    gAfter.hasSubtype nogiAfter .dragon && gAfter.hasSimpleKeyword nogiAfter .flying

#guard
  -- Hammerhead Tyrant: casting a MV-4 spell (Hill Giant) triggers bounce of opponent's Grizzly Bears (MV 2 <= 4)!
  let g0 := withRedMana (addPermanent (addPermanent (addToHand tdcMain hillGiant ⟨0⟩)
    hammerheadTyrant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let hg := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPendingTdc gCast (fun | .chooseTargets .. => true | _ => false) 30
  let bears := namedPermanent gTgt "Grizzly Bears"
  let gDone := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent bears.id))) 40
  !onBattlefield gDone "Grizzly Bears" && inHand gDone ⟨1⟩ "Grizzly Bears"

#guard
  -- Broodcaller Scourge (5/7 Flying): deals 5 combat damage to P1 -> lets P0 put Hill Giant (MV 4 <= 5)
  -- from hand onto the battlefield!
  let g0 := readyBfTdc (addToHand (addPermanent tdcMain broodcallerScourge ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩)
  let gAtk := skipToPending g0 .declareAttackers 40
  let bs := namedPermanent gAtk "Broodcaller Scourge"
  let gPick := skipUntilPendingTdc (mustApply gAtk ⟨0⟩ (.declareAttackers #[bs.id]))
    (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 60
  let hg := handCardNamed gPick ⟨0⟩ "Hill Giant"
  let gDone := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[hg.id])) 40
  onBattlefield gDone "Hill Giant"

#guard
  -- Selvala's Stampede: P0 votes wild (0), P1 votes free (1) -> puts top creature from library
  -- onto battlefield AND lets P0 put a permanent card from hand onto battlefield!
  let g0 := withGreenMana (addToHand (addToHand tdcMain selvalasStampede ⟨0⟩) leylineTyrant ⟨0⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) plains ⟨0⟩
  let ss := handCardNamed g0 ⟨0⟩ "Selvala's Stampede"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast ss.id)) ⟨0⟩ .pay
  let gV0 := skipUntilPendingTdc gCast (fun | .resolutionChoice ⟨0⟩ (.chooseOption ..) => true | _ => false) 30
  let gV1 := mustApply gV0 ⟨0⟩ (.chooseMode 0)
  let gPick := skipUntilPendingTdc (mustApply gV1 ⟨1⟩ (.chooseMode 1))
    (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  let sd := handCardNamed gPick ⟨0⟩ "Leyline Tyrant"
  let gDone := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[sd.id])) 60
  onBattlefield gDone "Grizzly Bears" && onBattlefield gDone "Leyline Tyrant"

#guard
  -- Agent.choose handles casting a TDC commander (`Zurgo Stormrender`) cleanly!
  let g0 := everyColorTdc (addToHand tdcMain zurgoStormrender ⟨0⟩) ⟨0⟩ 3
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests.TarkirDragonstormCommander
