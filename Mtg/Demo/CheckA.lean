import Mtg.Demo
import Mtg.Engine.Tests.DemoFixtures
import Mtg.Engine.Tests.Builders
import Mtg.Demo.Render
import Mtg.Demo.Shortcuts
import Mtg.Engine.Catalog.Bloomburrow
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Tests.SharedFixtures

/-! ## Consolidated from `Check0.lean` -/

namespace MtgDemoCheck0
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

def parsedOneCombatTriple : Bool :=
  match parseCombatAssignments Tests.started ⟨0⟩ ["3", "#7", "2"] with
  | .ok asgns => asgns == #[{ source := ⟨3⟩, toCreatures := #[(⟨7⟩, 2)] }]
  | .error _ => false


def parsedTwoAmountsSameSource : Bool :=
  match parseCombatAssignments Tests.started ⟨0⟩ ["1", "2", "3", "1", "4", "0"] with
  | .ok asgns =>
    asgns == #[{ source := ⟨1⟩, toCreatures := #[(⟨2⟩, 3), (⟨4⟩, 0)] }]
  | .error _ => false


#guard demoFormat false == .limited

#guard
  match parsePlayerName demoSeats "Frodo" with
  | .error msg => msg == "No player named Frodo"
  | .ok _ => false


#guard assignDecider defaultDemoPlayers 1 none < 2


#guard humanChoosesFirst true true 1

#guard describeFirstChooser defaultDemoPlayers 1 false ==
  "Nissa will choose who takes the first turn (CR 103.1)."

#guard
  match parseFirstPlayer demoSeats ["nissa"] with
  | .ok 1 => true
  | _ => false


#guard
  match parseFirstPlayer demoSeats ["Chandra", "Nissa"] with
  | .error msg => msg == firstUsage demoSeats
  | .ok _ => false


#guard demoSeats[1]!.deck.any (fun c => c.name == "Elvish Archdruid")


#guard (seatsFromPlayers elspethJace)[1]!.deck.any (fun c => c.name == "Bilbo Baggins, Burglar")

#guard firstUsage (seatsFromPlayers elspethJaceLiliana) ==
  "usage: first <name> (Elspeth or Jace or Liliana)"

#guard duplicatePlayerName? #[
    { name := "Jace", deck := .welcome .blue },
    { name := "jace", deck := .welcome .white }] == some "Jace"


#guard
  match playersFromFlags #["Elspeth", "Jace"] #[.welcome .white] with
  | .error msg =>
    msg == "--name and --deck must be given the same number of times (got 2 names and 1 decks)"
  | .ok _ => false


#guard
  match Start.start (demoConfig 1 (some 0) elspethJaceLiliana) with
  | .error _ => false
  | .ok g =>
    match g.apply ⟨0⟩ .takeMulligan with
    | .error _ => false
    | .ok g =>
      match g.apply ⟨1⟩ .keep with
      | .error _ => false
      | .ok g =>
        match g.apply ⟨2⟩ .keep with
        | .error _ => false
        | .ok g =>
          let g := g.resolveRandom
          g.pending == .declareMulligan ⟨0⟩ &&
          (g.player ⟨0⟩).hand.size == 7 &&
          (g.player ⟨0⟩).mulligansTaken == 1 &&
          g.countedMulligans ⟨0⟩ == 0 &&
          g.log.any (fun s => (s.splitOn "CR 103.5c").length > 1)


#guard ((helpInteractive false "Chandra").splitOn "Chandra can see").length > 1

#guard ((helpInteractive false).splitOn "scry top").length > 1

#guard ((helpInteractive false).splitOn "mode <n>").length > 1

#guard ((helpInteractive false).splitOn "CR 716.3").length > 1

#guard ((helpInteractive false).splitOn "CR 103.1").length > 1

#guard ((helpInteractive false).splitOn "stack <id>").length > 1

#guard ((helpInteractive false).splitOn "attach <id>").length > 1

#guard ((helpInteractive false).splitOn "Baron Strucker").length > 1

#guard ((helpInteractive false).splitOn "your turn").length > 1

#guard ((helpInteractive false).splitOn "attack step").length > 1

#guard ((helpInteractive false).splitOn "Each listed creature attacks that player").length > 1

#guard ((helpInteractive false).splitOn "CR 601.2b").length > 1

#guard (usage.splitOn "--check").length > 1

#guard (usage.splitOn "replays that file and appends").length > 1

#guard (usage.splitOn "do not interrupt a pending shortcut").length > 1

#guard (usage.splitOn "such as state and quit").length > 1

#guard (usage.splitOn "supported catalog").length > 1

#guard (usage.splitOn "--constructed").length > 1

#guard (usage.splitOn "white, blue, black, red, or green").length > 1

#guard (helpChooseFirst.splitOn "CR 103.1").length > 1

#guard (parseManaType? "12").isNone


#guard parseObjectId? "12" == some ⟨12⟩

#guard
  match parseObjectIds ["x"] attackUsage with
  | .error msg => msg == attackUsage
  | .ok _ => false

#guard
  let g := Tests.readyToDeclareAttackers
  match applyAttack g ⟨0⟩ ["Nissa"] with
  | .ok g' =>
    (Tests.namedPermanent g' "Grizzly Bears").status.attacking &&
    (Tests.namedPermanent g' "Grizzly Bears").status.attackingTarget == some (.player ⟨1⟩) &&
    (Tests.namedPermanent g' "Gray Ogre").status.attackingTarget == some (.player ⟨1⟩)
  | .error _ => false


#guard
  match applyAttack Tests.readyToDeclareAttackers ⟨0⟩ ["nope"] with
  | .error msg => msg == attackUsage
  | .ok _ => false

/- Gray Ogre attacks Nissa's planeswalker by its id; Grizzly Bears attacks
Nissa (CR 506.3). -/
#guard
  let g := Tests.readyToDeclareAttackers
  let g := Tests.addPermanent g ajaniResolute ⟨1⟩ ⟨1⟩
  let ajani := Tests.namedPermanent g "Ajani Resolute"
  let ogre := Tests.namedPermanent g "Gray Ogre"
  let bears := Tests.namedPermanent g "Grizzly Bears"
  match applyAttack g ⟨0⟩ [toString ogre.id, "at", toString ajani.id, toString bears.id, "at", "Nissa"] with
  | .ok g' =>
    (g'.object! ogre.id).status.attackingTarget == some (.planeswalker ajani.id) &&
      g'.defendingPlayerOf (g'.object! ogre.id) == ⟨1⟩ &&
      (g'.object! bears.id).status.attackingTarget == some (.player ⟨1⟩)
  | .error _ => false

#guard ((helpInteractive false).splitOn "Attack that planeswalker").length > 1

#guard ((helpInteractive false).splitOn "name <card name>").length > 1


#guard
  let g := Tests.threeTwoOgresReady
  let ogres := g.battlefield.filter (·.name == "Gray Ogre")
  match applyAttack g ⟨0⟩
      [toString ogres[0]!.id, "at", "Nissa", toString ogres[1]!.id, "at", "Liliana"] with
  | .ok g' =>
    let after := g'.battlefield.filter (·.name == "Gray Ogre")
    after[0]!.status.attackingTarget == some (.player ⟨1⟩) &&
      after[1]!.status.attackingTarget == some (.player ⟨2⟩)
  | .error _ => false


#guard
  match parseBlockAssignments ["x", "1"] with
  | .error msg => msg == blockUsage
  | .ok _ => false


#guard
  match applyBlock Tests.readyToDeclareBlockers ⟨1⟩ ["99999", "1"] with
  | .error msg => msg == "no such object"
  | .ok _ => false


#guard
  let g := Tests.ogreVsCrusherReadyToBlock
  match applyBlock g ⟨1⟩ [
      toString (Tests.namedPermanent g "Olog-hai Crusher").id,
      toString (Tests.namedPermanent g "Gray Ogre").id] with
  | .error msg => Tests.mentions msg "cannot block"
  | .ok _ => false


#guard parsedOneCombatTriple


#guard parsedTwoAmountsSameSource


#guard
  match parseCombatAssignments Tests.started ⟨0⟩ ["1", "2"] with
  | .error msg => msg == assignUsage
  | .ok _ => false


#guard
  match parseCombatAssignments Tests.bearsBlockingTwoOgresReady ⟨1⟩
      ["3", "opponent", "2"] with
  | .error msg => msg == assignUsage
  | .ok _ => false


#guard
  let g := Tests.giantReadyToAssign
  let giant := Tests.namedPermanent g "Hill Giant"
  let g := g.createEffect (.keywordsUntilEot giant.id #[Keyword.trample])
  let giant := Tests.namedPermanent g "Hill Giant"
  let elves := g.battlefield.filter (fun o => o.name == "Llanowar Elves")
  match applyAssign g ⟨0⟩
      [toString giant.id, toString elves[0]!.id, "1",
        toString giant.id, toString elves[1]!.id, "1",
        toString giant.id, "Nissa", "1"] with
  | .ok g' =>
    (g'.player ⟨1⟩).life == 19 &&
    (g'.battlefield.filter (fun o => o.name == "Llanowar Elves")).isEmpty &&
    g'.log.any (fun s => Tests.mentions s "tramples for 1 to Nissa")
  | .error _ => false


#guard
  match applyBottom Tests.afterChandraMulligan ⟨0⟩ ["nope"] with
  | .error msg => msg == bottomUsage
  | .ok _ => false


#guard
  match applyVisible ["on"] with
  | .ok (some true) => true
  | _ => false


#guard (humanView false).isNone

#guard (currentView Tests.nissaDraw false true).isNone

#guard
  match actingPlayer Tests.readyToDeclareBlockers with
  | .ok p => p == ⟨1⟩
  | .error _ => false


#guard
  match applyTap Tests.baubleReady ⟨0⟩ ["99999"] with
  | .error msg => msg == "no such object"
  | .ok _ => false


#guard
  let g := Tests.hiddenLairStuck
  let lair := Tests.namedPermanent g "Hidden Lair"
  match applyTap g ⟨0⟩ [toString lair.id, "U"] with
  | .error msg => Tests.mentions msg "cannot produce"
  | .ok _ => false


#guard
  let g := Tests.proposedBauble
  let lands := (g.permanentsOf ⟨0⟩).filter (·.printed.isLand)
  lands.size == 2 &&
  match applyTap g ⟨0⟩ [toString lands[0]!.id, toString lands[1]!.id] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
    (g'.player ⟨0⟩).manaPool.canPay (ManaCost.ofGeneric 2) &&
    (g'.battlefield.filter (fun o => o.printed.isLand && o.status.tapped)).size == 2
  | .error _ => false


#guard
  match applyPlay Tests.afterDraw ⟨0⟩ ["1", "2"] with
  | .error msg => msg == playUsage
  | .ok _ => false


#guard
  match applyPayExtra Tests.stirChooseAdditional ⟨0⟩ ["extra"] with
  | .error msg => msg == payExtraUsage
  | .ok _ => false


#guard
  match applyActivate Tests.baubleReady ⟨0⟩ [] with
  | .error msg => msg == activateUsage
  | .ok _ => false


#guard
  match applyActivate Tests.baubleReady ⟨0⟩ ["1", "2", "3"] with
  | .error msg => msg == activateUsage
  | .ok _ => false


#guard
  let g := Tests.baubleReady
  let bauble := Tests.baubleSource g
  match applyActivate g ⟨0⟩ [toString bauble.id, "1"] with
  | .ok g' => g'.pending == .activateManaAbilities ⟨0⟩
  | .error _ => false


#guard
  let g := Tests.baubleReady
  let bauble := Tests.baubleSource g
  match applyActivate g ⟨0⟩ [s!"{bauble.id.raw}"] with
  | .ok g' => g'.stack.size == 1
  | .error _ => false


#guard
  match applySacrifice Tests.hunterReady ⟨0⟩ ["1", "2"] with
  | .error msg => msg == sacrificeUsage
  | .ok _ => false


#guard
  let g := Tests.paidClub
  let fodder := Tests.clubFodder g
  match applySacrifice g ⟨0⟩ [toString fodder.id] with
  | .ok g' =>
    g'.pending == .none &&
    g'.log.any (fun s => Tests.mentions s "sacrifices Raging Goblin") &&
    g'.log.any (fun s => Tests.mentions s "casts Improvised Club")
  | .error _ => false


#guard
  match applyMode Tests.proposedCratermaker ⟨0⟩ ["0"] with
  | .error msg => msg == modeUsage
  | .ok _ => false


#guard
  match applyX Tests.proposedStature ⟨0⟩ [] with
  | .error msg => msg == xUsage
  | .ok _ => false


#guard
  match applyX Tests.afterDraw ⟨0⟩ ["3"] with
  | .error msg => Tests.mentions msg "Not time to choose X"
  | .ok _ => false


#guard
  match applyCast Tests.boltSetup ⟨0⟩ ["1", "2"] with
  | .error msg => msg == castUsage
  | .ok _ => false


#guard
  match applyCast Tests.giftSetup ⟨0⟩
      [toString (Tests.handCardNamed Tests.giftSetup ⟨0⟩ "Gift of Strands").id] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.stack.back!.targets.isEmpty &&
    g'.log.any (fun s => Tests.mentions s "begins casting Gift of Strands")
  | .error _ => false


#guard
  match applyCast Tests.bilbosDeadlySliceSetup ⟨0⟩
      [toString (Tests.handCardNamed Tests.bilbosDeadlySliceSetup ⟨0⟩
        "Bilbo's Deadly Slice").id] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.stack.back!.targets.isEmpty &&
    g'.log.any (fun s => Tests.mentions s "begins casting Bilbo's Deadly Slice") &&
    g'.log.any (fun s => Tests.mentions s "must choose a target (CR 601.2c)")
  | .error _ => false


#guard
  match applyTarget Tests.proposedBolt ⟨0⟩ ["1", "2"] with
  | .error msg => msg == sequentialTargetUsage
  | .ok _ => false


#guard
  let g := Tests.giftSetup
  let gid := (Tests.handCardNamed g ⟨0⟩ "Gift of Strands").id
  let tid := (Tests.namedPermanent g "Grizzly Bears").id
  match applyCast g ⟨0⟩ [toString gid] with
  | .error _ => false
  | .ok g' =>
    match applyTarget g' ⟨0⟩ [toString tid] with
    | .ok g'' =>
      g''.pending == .activateManaAbilities ⟨0⟩ &&
      g''.stack.back!.targets == #[Target.permanent tid]
    | .error _ => false


#guard
  match applyTarget Tests.gandalfEntered ⟨0⟩ ["opponent"] with
  | .ok g' =>
    g'.pending == .none &&
    g'.stack.back!.targets == #[Target.player ⟨1⟩] &&
    g'.stack.back!.dividedDamage == #[3] &&
    g'.log.any (fun s => Tests.mentions s "chooses Nissa to be dealt 3 damage")
  | .error _ => false


#guard
  match applyTarget Tests.gazeProposed ⟨0⟩ ["Grizzly Bears"] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
      g'.stack.back!.targets ==
        #[Target.permanent (Tests.namedPermanent g' "Grizzly Bears").id]
  | .error _ => false


#guard
  match applyTarget Tests.proposedMeagerMeal ⟨0⟩ ["Chandra"] with
  | .error msg => Tests.mentions msg "Illegal target"
  | .ok _ => false


#guard
  match Tests.proposedMeagerMeal.apply ⟨0⟩ .decline with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.stack.back!.targets.isEmpty &&
    g'.log.any (fun s => Tests.mentions s "chooses no target") &&
    match applyTarget g' ⟨0⟩ ["opponent"] with
    | .ok g'' =>
      g''.pending == .activateManaAbilities ⟨0⟩ &&
      g''.stack.back!.targets == #[Target.player ⟨1⟩]
    | .error _ => false
  | .error _ => false


#guard
  match applyMode Tests.proposedWarg ⟨0⟩ ["0"] with
  | .error msg => msg == modeUsage
  | .ok _ => false


#guard
  match applyMode Tests.proposedWarg ⟨0⟩ ["2"] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.stack.back!.chosenMode == some 1
  | .error _ => false


#guard
  match applyScry Tests.giftKnownScrying ⟨0⟩ ["top"] with
  | .error msg => msg == scryUsage
  | .ok _ => false


#guard
  match applyDiscard Tests.proposedTitania ⟨0⟩ [] with
  | .ok g' =>
    match g'.proposedSpell with
    | some prop => prop.needsDiscardCard
    | none => false
  | .error _ => false


#guard
  match applyDiscard Tests.spearMayDiscard ⟨0⟩ ["99999"] with
  | .error msg => msg == "no such object"
  | .ok _ => false


#guard
  match applyConniveChoice Tests.spearMayDiscard ⟨0⟩ [] with
  | .error msg => Tests.mentions msg "Not time to have a Villain connive"
  | .ok _ => false


#guard
  match applyAttach Tests.vowMayAttach ⟨0⟩ [] with
  | .error msg => msg == attachUsage
  | .ok _ => false


#guard
  match applyAttach Tests.spearMayDiscard ⟨0⟩
      [toString (Tests.namedPermanent Tests.spearMayDiscard "Ragged Short Spear").id] with
  | .error msg => Tests.mentions msg "Not time to choose permanents"
  | .ok _ => false


#guard
  match applyDecline Tests.vowMayAttach ⟨0⟩ [] with
  | .ok g' =>
    g'.pending == .none &&
    (Tests.namedPermanent g' "Ragged Short Spear").attachedTo.isNone &&
    g'.log.any (fun s => Tests.mentions s "declines to attach Equipment")
  | .error _ => false


#guard
  match applyAutopay Tests.drawnHands ⟨0⟩ [] with
  | .error msg => msg == "No spell or ability is waiting to be paid for (CR 601.2h)"
  | .ok _ => false


#guard
  match applyAutopay Tests.tappedForBolt ⟨0⟩ [] with
  | .ok r =>
    r.commands == #["pay"] &&
      r.game.log.any (fun s => Tests.mentions s "casts Lightning Bolt")
  | .error _ => false


#guard
  match applyAutopay Tests.forestFirstBolt ⟨0⟩ [] with
  | .ok r =>
    let mountain := Tests.namedPermanent Tests.forestFirstBolt "Mountain"
    r.commands == #[tapCommand mountain.id (.colored .red), "pay"] &&
      (Tests.namedPermanent r.game "Forest").status.tapped == false &&
      r.game.log.any (fun s => Tests.mentions s "casts Lightning Bolt")
  | .error _ => false


#guard
  match applyAutopay Tests.elvesFirstGrowth ⟨0⟩ [] with
  | .ok r =>
    let forest := Tests.namedPermanent Tests.elvesFirstGrowth "Forest"
    r.commands == #[tapCommand forest.id (.colored .green), "pay"] &&
      (Tests.namedPermanent r.game "Llanowar Elves").status.tapped == false &&
      r.game.log.any (fun s => Tests.mentions s "casts Giant Growth")
  | .error _ => false


#guard
  match applyAutopay Tests.hiddenLairStuckPayingDoombot ⟨0⟩ [] with
  | .error msg =>
    Tests.mentions msg "cannot pay" &&
      !(Tests.namedPermanent Tests.hiddenLairStuckPayingDoombot "Hidden Lair").status.tapped
  | .ok _ => false


#guard nextTurnPlayer Tests.nissaDraw == ⟨0⟩

#guard isPassShortcut "attack" ["step"]

#guard !isPassShortcut "pass" []

#guard isPassShortcutCmd "attack" ["step"]

#guard !reachedPassUntil
  (Tests.afterDraw.record (GameEvent.stepBegan Tests.afterDraw.turnNumber .declareAttackers Tests.afterDraw.activePlayer))
  Tests.afterDraw.turnNumber .declareAttackers .nextDeclareAttackers

#guard isPassSequenceCommand "pass" []

#guard isPassSequenceCommand "ignore" []

#guard isPassSequenceAction (.declareAttackers #[])

#guard shortcutKind? "ignore" [] == some .ignore

#guard passUntilSkipsAttackers .nextMain

#guard passUntilGoalCommand? Tests.readyToDeclareAttackers
    (passUntilGoalAt Tests.readyToDeclareAttackers ⟨0⟩ (.named .nextMain)) ==
  some "noattack"

#guard (passUntilGoalCommand? Tests.readyToDeclareAttackers
    (passUntilGoalAt Tests.readyToDeclareAttackers ⟨1⟩ (.named .nextMain))).isNone

#guard (passUntilGoalCommand? Tests.readyToDeclareAttackers
    (passUntilGoalAt Tests.readyToDeclareAttackers ⟨0⟩
      (.named .nextDeclareAttackers))).isNone

#guard
  match applyInteractiveAsActor Tests.drawnHands "keep" [] with
  | .ok g' => (g'.player ⟨0⟩).keptOpeningHand && g'.actor == some ⟨1⟩
  | .error _ => false


#guard
  match applyStack Tests.twoAttercopsLandPending ⟨0⟩ [] with
  | .error msg => msg == stackUsage
  | .ok _ => false


#guard
  match applyInteractiveAsActor Tests.nissaDraw "concede" [] with
  | .ok g' =>
    match g'.result with
    | some (.won p) => p == ⟨0⟩
    | _ => false
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.hospitalityLandPlayed "target"
      [toString (Tests.namedPermanent Tests.hospitalityLandPlayed "Grizzly Bears").id] with
  | .ok g' =>
    g'.pending == .none &&
    g'.hasPriority ⟨0⟩ &&
    g'.stack.back!.targets ==
      #[Target.permanent (Tests.namedPermanent g' "Grizzly Bears").id]
  | .error _ => false


#guard
  let sid := Tests.paidBolt.stack.back!.objectId
  match parseTarget Tests.paidBolt ⟨0⟩ (toString sid) with
  | .ok (Target.card id) => id == sid
  | _ => false


#guard
  match applyTarget Tests.elkEntered ⟨0⟩
      [toString (Tests.namedGraveyardCard Tests.elkEntered ⟨0⟩ "Llanowar Elves").id] with
  | .ok g' =>
    g'.pending == .none &&
    g'.hasPriority ⟨0⟩ &&
    g'.stack.back!.targets ==
      #[Target.card (Tests.namedGraveyardCard Tests.elkEntered ⟨0⟩ "Llanowar Elves").id]
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.elkEntered "decline" [] with
  | .error msg => Tests.mentions msg "requires a target"
  | .ok _ => false


#guard
  let g := Tests.dunedainReady
  let blade := Tests.namedPermanent g "Dúnedain Blade"
  let bears := Tests.namedPermanent g "Grizzly Bears"
  match applyActivate g ⟨0⟩ [toString blade.id] with
  | .error _ => false
  | .ok g' =>
    match applyTarget g' ⟨0⟩ [toString bears.id] with
    | .error msg => Tests.mentions msg "Illegal target"
    | .ok _ => false


#guard
  match applyInteractiveAsActor Tests.galionAttackDeclared "target"
      [toString (Tests.namedPermanent Tests.galionAttackDeclared "Llanowar Elves").id] with
  | .ok g' =>
    g'.pending == .none &&
    g'.hasPriority ⟨0⟩ &&
    g'.stack.back!.targets ==
      #[Target.permanent (Tests.namedPermanent g' "Llanowar Elves").id]
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.hospitalityAnimateSetup "activate"
      [toString (Tests.namedPermanent Tests.hospitalityAnimateSetup "Beorn's Hospitality").id] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
    g'.log.any (fun s => Tests.mentions s "begins activating Beorn's Hospitality")
  | .error _ => false


#guard
  match blockAssignmentsForCommand Tests.gollumVsOneBearReadyToBlock [] with
  | .ok asgn => asgn.isEmpty
  | .error _ => false


#guard
  match blockAssignmentsForCommand Tests.gollumAndOgreVsOneBearReadyToBlock [] with
  | .ok asgn =>
    let g := Tests.gollumAndOgreVsOneBearReadyToBlock
    asgn == #[(
      (Tests.namedPermanent g "Grizzly Bears").id,
      (Tests.namedPermanent g "Gray Ogre").id)]
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.spearMayDiscard "decline" [] with
  | .ok g' => g'.pending == .none && g'.hasPriority ⟨0⟩
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.vowMayAttach "decline" [] with
  | .ok g' =>
    g'.pending == .none &&
    g'.hasPriority ⟨0⟩ &&
    (Tests.namedPermanent g' "Ragged Short Spear").attachedTo.isNone &&
    g'.log.any (fun s => Tests.mentions s "declines to attach Equipment")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.lookoutScrying "scry" [] with
  | .ok g' =>
    g'.pending == .none && g'.hasPriority ⟨0⟩ &&
      g'.battlefield.any (fun o => o.name == "Lothlórien Lookout")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.woodElvesSetup "cast"
      [toString (Tests.handCardNamed Tests.woodElvesSetup ⟨0⟩ "Wood Elves").id] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
      g'.log.any (fun s => Tests.mentions s "begins casting Wood Elves")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.weavemasterElfSetup "cast"
      [toString (Tests.handCardNamed Tests.weavemasterElfSetup ⟨0⟩ "Llanowar Elves").id] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
      g'.log.any (fun s => Tests.mentions s "begins casting Llanowar Elves")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.pathmakerSetup "cast"
      [toString (Tests.handCardNamed Tests.pathmakerSetup ⟨0⟩ "Mirkwood Pathmaker").id] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
      g'.log.any (fun s => Tests.mentions s "begins casting Mirkwood Pathmaker")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.proposedStature "x" ["3"] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
      (g'.object! g'.stack.back!.objectId).chosenX == some 3
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.drawnHands "xyzzy" [] with
  | .error msg => msg == "Unknown command: xyzzy"
  | .ok _ => false


#guard
  match applyLoggedAction Tests.proposedOgre "autopay" [] "autopay" with
  | .error msg => Tests.mentions msg "cannot pay"
  | .ok _ => false


#guard
  match applyAttackStep Tests.afterDraw ⟨0⟩ [] with
  | .error msg => msg == attackStepUsage
  | .ok _ => false


#guard
  match applyLoggedAction Tests.readyToDeclareAttackers "attack" ["step"] "attack step" with
  | .error msg => msg == "A player must take an action other than pass"
  | .ok _ => false


#guard
  match applyLoggedAction Tests.started "attack" ["step"] "attack step" with
  | .ok (g', cmds) =>
    cmds == #["pass"] &&
      !cmds.contains "attack step" &&
      g'.step == .upkeep &&
      g'.turnNumber == 1 &&
      g'.hasPriority ⟨1⟩
  | .error _ => false


#guard
  match Tests.nissaDraw.apply ⟨1⟩ .pass with
  | .error _ => false
  | .ok g =>
    match applyLoggedAction g "my" ["turn"] "my turn" with
    | .ok (g', cmds) =>
      cmds == #["pass"] &&
        !cmds.contains "my turn" &&
        g'.step == .precombatMain &&
        g'.turnNumber == 2 &&
        g'.activePlayer == ⟨1⟩ &&
        g'.hasPriority ⟨1⟩ &&
        (goalsAfterCommand g g' ⟨0⟩ "my" ["turn"] #[]).size == 1
    | .error _ => false


#guard
  match applyLoggedAction Tests.afterDraw "ignore" [] "ignore" with
  | .ok (g', cmds) =>
    cmds == #["pass"] &&
      !cmds.contains "ignore" &&
      g'.step == .precombatMain &&
      g'.hasPriority ⟨1⟩ &&
      !(reachedIgnore g' (passUntilGoalAt Tests.afterDraw ⟨0⟩ .ignore))
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.drawnHands "shuffle" [] with
  | .error msg => msg == "No random event is waiting for a result"
  | .ok _ => false


#guard !isFlagLine "keep"

#guard commandsFromLines #["  keep  ", "", "pass"] == ["keep", "pass"]

#guard (inputScriptFromLines #["--visible", "keep", "pass"]).flags == ["--visible"]

#guard (inputScriptFromLines #["keep", "--visible", "pass"]).commands == ["keep", "pass"]

#guard flagTokens ["--name Elspeth --deck white"] ==
  ["--name", "Elspeth", "--deck", "white"]

#guard !sameInputOutput (some "opening.txt") (some "session.txt")

#guard shouldWriteInputFlags false ["--visible"]

#guard !shouldWriteInputFlags true []


#guard !shouldRecordCommand true true


#guard isNonStateCommand "help"

#guard !isNonStateCommand "first"

#guard !isCheckSkipCommand "quit"

#guard
  match takeStartingPlayer demoSeats true 0 ["help", "first Nissa"] with
  | .ok (1, []) => true
  | _ => false


#guard
  match replayCompleteGame Tests.drawnHands ["keep", "keep", "concede"] with
  | .ok g' => g'.over
  | .error _ => false


#guard
  match replayCompleteGame Tests.started ["help", "state", "concede"] with
  | .ok g' => g'.over
  | .error _ => false


#guard
  match replayCompleteGame Tests.afterDraw ["main phase", "concede"] with
  | .ok g' =>
    match g'.result with
    | some (.won p) =>
      p == ⟨0⟩ && g'.log.any (fun s => Tests.mentions s "Nissa concedes") &&
        !g'.log.any (fun s => Tests.mentions s "postcombat main")
    | _ => false
  | .error _ => false


#guard
  match replayCompleteGame Tests.afterDraw ["ignore", "pass", "concede"] with
  | .ok g' =>
    g'.over &&
      g'.log.any (fun s => Tests.mentions s "beginning of combat") &&
      match g'.result with
      | some (.won p) => p == ⟨0⟩
      | _ => false
  | .error _ => false


#guard
  let g0 := Tests.ogreDeclaredAttacker
  match applyLoggedAction g0 "main" ["phase"] "main phase" with
  | .ok (g1, cmds) =>
    cmds == #["pass"] &&
      g1.step == .declareAttackers &&
      g1.hasPriority ⟨1⟩ &&
      (goalsAfterCommand g0 g1 ⟨0⟩ "main" ["phase"] #[]).size == 1 &&
      match replayCompleteGame g0 ["main phase", "main phase", "concede"] with
      | .ok g' =>
        g'.over && g'.log.any (fun s => Tests.mentions s "postcombat main") &&
          match g'.result with
          | some (.won p) => p == ⟨1⟩
          | _ => false
      | .error _ => false
  | .error _ => false

-- A non-pass action by the other player cancels an interruptible shortcut.

#guard
  match applyLoggedAction Tests.readyToDeclareBlockers "main" ["phase"]
      "main phase" true with
  | .ok (g', cmds) =>
    cmds.contains "noblock" &&
      g'.pending != .declareBlockers &&
      g'.hasPriority ⟨0⟩
  | .error _ => false


#guard shouldWriteOutput false false true "keep"

#guard shouldWriteOutput true false true "keep"

#guard !shouldWriteOutput false false true "help"

#guard !shouldWriteOutput true true true "keep"


#guard !shouldAutoPay Tests.proposedOgre []

#guard shouldAutoPay Tests.targetedClub []

#guard shouldAutoPay Tests.paidClub []

#guard
  match autoPayStep? Tests.paidClub [] with
  | some (.ok (g', cmds)) =>
    cmds == #[s!"sacrifice {(Tests.clubFodder Tests.paidClub).id}"] &&
      g'.pending == .none &&
      g'.log.any (fun s => Tests.mentions s "casts Improvised Club")
  | _ => false


#guard !shouldAutoPass Tests.drawnHands []


#guard
  let g := Tests.readyToDeclareBlockers.objects.foldl (fun g o =>
    if g.controlledBy o ⟨1⟩ then Tests.setTapped g o.id true else g)
    Tests.readyToDeclareBlockers
  shouldAutoNoBlock g []

#guard shouldAutoTarget Tests.proposedSmite []

#guard !shouldAutoTarget Tests.started []

#guard !shouldAutoTarget Tests.galionAloneDeclared []

#guard
  match applyTarget Tests.proposedSmite ⟨0⟩
      [targetCommandArg Tests.proposedSmite ⟨0⟩
        (Target.permanent (Tests.namedPermanent Tests.proposedSmite "Grizzly Bears").id)] with
  | .ok g' =>
    g'.stack.back!.targets ==
      #[Target.permanent (Tests.namedPermanent Tests.proposedSmite "Grizzly Bears").id]
  | .error _ => false


#guard
  let tid := (Tests.namedPermanent Tests.hospitalityLandPlayed "Grizzly Bears").id
  match autoTargetStep? Tests.hospitalityLandPlayed [] with
  | some (.ok (g', cmd)) =>
    cmd == s!"target {tid}" &&
      g'.stack.back!.targets == #[Target.permanent tid]
  | _ => false

#guard
  match parseWelcomeDeck "gold" with
  | .error msg => msg == "Unknown Welcome Deck: gold (white, blue, black, red, or green)"
  | .ok _ => false


#guard !looksLikeDeckFile "gold"

#guard
  match parseDemoDeck "gold" with
  | .error msg =>
    msg == "Unknown deck: gold (white, blue, black, red, green, azorius-momo, 4c-control, azorius-momo-vs-4c-control, 4c-control-vs-azorius-momo, or a deck list file)"
  | .ok _ => false


#guard
  match parseArgs ["--interactive"] with
  | .ok opt => opt.interactive && !opt.multiplayer && !opt.playerView
  | _ => false


#guard
  match parseArgs ["--multiplayer", "--interactive"] with
  | .ok opt => opt.interactive && !opt.multiplayer
  | _ => false


#guard
  match parseArgs ["--multiplayer", "--input", "opening.txt"] with
  | .ok opt => opt.interactive && opt.multiplayer && opt.inputFile == some "opening.txt"
  | _ => false


#guard
  match parseArgs ["--interactive", "--norandom"] with
  | .ok opt => opt.norandom && opt.interactive
  | _ => false


#guard
  match parseArgsWithFlags ["--constructed"] ["--constructed"] with
  | .ok opt => opt.constructed
  | _ => false


#guard (demoConfig 1 (constructed := true)).format == .constructed


#guard
  match parseArgs ["--norandom", "--input", "opening.txt"] with
  | .ok opt => opt.norandom && opt.inputFile == some "opening.txt"
  | _ => false


#guard
  match parseArgs ["--check", "--interactive", "--input", "foo.txt"] with
  | .ok opt => opt.check && opt.interactive && !opt.multiplayer
  | _ => false


#guard
  match parseArgs ["--check", "--norandom", "--input", "foo.txt"] with
  | .ok opt => opt.check && opt.norandom && opt.interactive && opt.multiplayer
  | _ => false


#guard
  match parseArgs ["--interactive", "--input"] with
  | .error msg => msg == "Missing input file path"
  | .ok _ => false


#guard
  match parseArgs ["--multiplayer", "--output", "session.txt"] with
  | .ok opt => opt.interactive && opt.multiplayer && opt.outputFile == some "session.txt"
  | _ => false


#guard
  match parseArgs ["--output", "session.txt"] with
  | .error msg => msg == "--output requires --interactive or --multiplayer"
  | .ok _ => false


#guard
  match parseArgs [] with
  | .ok opt =>
    opt.players == defaultDemoPlayers && opt.decides.isNone && !opt.constructed
  | _ => false


#guard
  match parseArgs ["--auto", "--name", "Liliana", "--deck", "black",
      "--name", "Nissa", "--deck", "green"] with
  | .ok opt =>
    !opt.interactive &&
    opt.players[0]!.name == "Liliana" && opt.players[0]!.deck == .welcome .black &&
    opt.players[1]!.name == "Nissa" && opt.players[1]!.deck == .welcome .green
  | _ => false


#guard
  match parseArgs [
      "--name", "Alice", "--deck", "decks/a.txt",
      "--name", "Bob", "--deck", "./b"] with
  | .ok opt =>
    opt.players[0]!.deck == .file "decks/a.txt" &&
    opt.players[1]!.deck == .file "./b"
  | _ => false


#guard
  match parseArgs ["--name", "--interactive"] with
  | .error msg => msg == "Missing player name"
  | .ok _ => false


#guard
  match parseArgs ["--name", "Jace", "--deck", "blue", "--name", "jace", "--deck", "white"] with
  | .error msg => msg == "Duplicate player name: Jace"
  | .ok _ => false


#guard
  match parseArgs ["--interactive", "--decides", "Nissa"] with
  | .ok opt => opt.interactive && !opt.multiplayer && opt.decides == some 1
  | _ => false


#guard
  match parseArgs ["--decides", "Frodo"] with
  | .error msg => msg == "No player named Frodo"
  | .ok _ => false


#guard
  match parseArgsWithFlags ["--interactive", "--input", "opening.txt"] [] with
  | .ok opt => opt.interactive && opt.inputFile == some "opening.txt" && !opt.playerView
  | _ => false


#guard
  match parseArgsWithFlags
      ["--interactive", "--input", "opening.txt"] ["--fuel 12"] with
  | .ok opt => opt.fuel == 12
  | _ => false


#guard
  match parseArgsWithFlags
      ["--interactive", "--input", "a.txt", "--output", "b.txt"]
      ["--output c.txt", "--input d.txt", "--visible"] with
  | .ok opt =>
    opt.inputFile == some "a.txt" && opt.outputFile == some "b.txt" && opt.playerView
  | _ => false


#guard
  match parseArgsWithFlags ["--interactive"] ["--chandra"] with
  | .error msg => msg == "Unknown argument: --chandra"
  | .ok _ => false
end MtgDemoCheck0

/-! ## Consolidated from `Check1.lean` -/

namespace MtgDemoCheck1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

#guard demoFormat true == .constructed


#guard assignDecider defaultDemoPlayers 1 (some 1) == 1

#guard
  let picks := (List.range 64).map (fun n =>
    assignDecider defaultDemoPlayers (UInt64.ofNat n) none)
  picks.all (fun i => i < 2) && picks.any (fun i => i == 0) && picks.any (fun i => i == 1)


#guard !humanChoosesFirst false false 0

#guard heuristicChoseToGoFirst "Nissa" == "Nissa chooses to take the first turn."


#guard
  match parseFirstPlayer demoSeats ["Nissa"] with
  | .ok 1 => true
  | _ => false


#guard
  match Start.start (demoConfig 1 (some 1)) with
  | .ok g =>
    g.startingPlayer == ⟨1⟩ &&
    g.pending == .declareMulligan ⟨1⟩ &&
    g.actor == some ⟨1⟩ &&
    (g.player ⟨1⟩).name == "Nissa" &&
    g.log.any (· == "Starting player: Nissa")
  | .error _ => false


#guard (seatsFromPlayers elspethJace)[0]!.name == "Elspeth"

#guard (seatsFromPlayers #[
    { name := "Liliana", deck := .welcome .black },
    { name := "Chandra", deck := .welcome .red }])[0]!.deck.any
  (fun c => c.name == "Gollum, Silent Slinker")

#guard describeFirstChooser elspethJaceLiliana 2 true ==
  "Liliana is chosen at random to decide who takes the first turn (CR 103.1)."

#guard
  match playersFromFlags #[] #[] with
  | .ok ps => ps == defaultDemoPlayers
  | .error _ => false


#guard
  match playersFromFlags #["Jace", "jace"] #[.welcome .blue, .welcome .white] with
  | .error msg => msg == "Duplicate player name: Jace"
  | .ok _ => false


#guard
  match Start.start (demoConfig 1 (some 0) #[
      { name := "Elspeth", deck := .welcome .white },
      { name := "Liliana", deck := .welcome .black }]) with
  | .ok g =>
    g.objects.any (fun o => o.name == "Bofur, Reliable Guardian") &&
    g.objects.any (fun o => o.name == "Gollum, Silent Slinker") &&
    !g.objects.any (fun o => o.name == "Smaug, the Great Calamity")
  | .error _ => false


#guard ((helpInteractive true).splitOn "the acting player can see").length > 1

#guard ((helpInteractive false).splitOn "target <id|name|opponent>").length > 1

#guard ((helpInteractive false).splitOn "x <n>").length > 1

#guard ((helpInteractive false).splitOn "assign <s> <t> <n>").length > 1

#guard ((helpInteractive false).splitOn "103.5c").length > 1

#guard ((helpInteractive false).splitOn "CR 603.3b").length > 1

#guard ((helpInteractive false).splitOn "decline").length > 1

#guard ((helpInteractive false).splitOn "choose no target").length > 1

#guard ((helpInteractive false).splitOn "only you pass").length > 5

#guard ((helpInteractive false).splitOn "uses noattack").length > 4

#guard ((helpInteractive false).splitOn "ignore").length > 1

#guard ((helpInteractive false).splitOn "resolved trigger requires").length > 1

#guard (usage.splitOn "the game ends (a winner or a draw)").length > 1

#guard (usage.splitOn "Unique automatic cost payments").length > 1

#guard (usage.splitOn "only pass for the player who issued them").length > 1

#guard (usage.splitOn "--name NAME").length > 1

#guard (usage.splitOn "--decides NAME").length > 1

#guard (usage.splitOn "constructed play").length > 1

#guard (usage.splitOn "first <name>").length > 1

#guard (helpChooseFirst.splitOn "quit").length > 1


#guard splitAtKeyword "bottom" ["1", "2", "bottom", "3"] == (["1", "2"], some ["3"])

#guard parseObjectId? "#12" == some ⟨12⟩

#guard
  match parseObjectIds [] attackUsage with
  | .error _ => true
  | .ok _ => false


#guard
  let g := Tests.readyToDeclareAttackers
  let bears := Tests.namedPermanent g "Grizzly Bears"
  match applyAttack g ⟨0⟩ [toString bears.id, "at", "opponent"] with
  | .ok g' =>
    (Tests.namedPermanent g' "Grizzly Bears").status.attackingTarget == some (.player ⟨1⟩) &&
    !(Tests.namedPermanent g' "Gray Ogre").status.attacking
  | .error _ => false


#guard
  match applyAttack Tests.threeReadyToAttack ⟨0⟩ ["Liliana"] with
  | .ok g' =>
    (Tests.namedPermanent g' "Gray Ogre").status.attackingTarget == some (.player ⟨2⟩) &&
      g'.defendingPlayer == ⟨2⟩
  | .error _ => false


#guard
  match parseBlockAssignments ["3", "#7"] with
  | .ok asgn => asgn == #[(⟨3⟩, ⟨7⟩)]
  | .error _ => false


#guard
  match blockAssignmentsForCommand Tests.readyToDeclareBlockers [] with
  | .ok asgn =>
    let g := Tests.readyToDeclareBlockers
    asgn == #[(
      (Tests.namedPermanent g "Grizzly Bears").id,
      (Tests.namedPermanent g "Gray Ogre").id)]
  | .error _ => false


#guard
  match applyBlock Tests.readyToDeclareBlockers ⟨1⟩ ["nope"] with
  | .error msg => msg == blockUsage
  | .ok _ => false


#guard
  match applyBlock Tests.ogreVsCrusherReadyToBlock ⟨1⟩ [] with
  | .ok g' =>
    (Tests.namedPermanent g' "Olog-hai Crusher").status.blocking.isEmpty &&
      !(Tests.namedPermanent g' "Gray Ogre").status.blocked
  | .error _ => false


#guard
  match parseCombatAssignments Tests.giantReadyToAssign ⟨0⟩ ["3", "Nissa", "2"] with
  | .ok asgns => asgns == #[{ source := ⟨3⟩, toPlayer := 2 }]
  | .error _ => false


#guard
  match parseCombatAssignments Tests.started ⟨0⟩ ["3", "1", "2", "3", "Nissa", "1"] with
  | .ok asgns =>
    asgns == #[{ source := ⟨3⟩, toCreatures := #[(⟨1⟩, 2)], toPlayer := 1 }]
  | .error _ => false


#guard
  match applyAssign Tests.readyToDeclareBlockers ⟨0⟩ [] with
  | .error msg => msg == "Not time to assign combat damage (CR 510.1)"
  | .ok _ => false


#guard
  match applyBottom Tests.afterChandraMulligan ⟨0⟩ [] with
  | .error msg => msg == bottomUsage
  | .ok _ => false


#guard
  match applyVisible ["off"] with
  | .ok (some false) => true
  | _ => false


#guard humanView true == some ⟨0⟩


#guard (currentView Tests.drawnHands true true) == some ⟨0⟩


#guard
  match actingPlayer Tests.afterChandraDeclaresMulligan with
  | .ok p => p == ⟨1⟩
  | .error _ => false


#guard
  let g := Tests.baubleReady
  let bauble := Tests.baubleSource g
  match applyTap g ⟨0⟩ [toString bauble.id] with
  | .error msg => Tests.mentions msg "has no mana ability"
  | .ok _ => false


#guard
  let g := Tests.hiddenLairWithIsland
  let lair := Tests.namedPermanent g "Hidden Lair"
  match applyTap g ⟨0⟩ [toString lair.id, "blue"] with
  | .ok g' =>
    (Tests.namedPermanent g' "Hidden Lair").status.tapped &&
    (g'.player ⟨0⟩).manaPool.canPay (ManaCost.ofColor .blue)
  | .error _ => false


#guard
  let g := Tests.withMountain
  let mtn := Tests.lastPermanent g
  match applyTap g ⟨0⟩ [toString mtn.id, toString mtn.id] with
  | .error msg => Tests.mentions msg "already tapped"
  | .ok _ => false


#guard
  match applyPlay Tests.afterDraw ⟨0⟩ ["99999"] with
  | .error msg => msg == "no such object"
  | .ok _ => false


#guard
  match applySacrifice Tests.stirChooseAdditional ⟨0⟩ [] with
  | .ok g' =>
    match g'.proposedSpell with
    | some prop => prop.needsSacrificeOther
    | none => false
  | .error _ => false


#guard
  match applyActivate Tests.baubleReady ⟨0⟩ ["nope"] with
  | .error msg => msg == activateUsage
  | .ok _ => false


#guard
  match applyActivate Tests.baubleReady ⟨0⟩ ["99999"] with
  | .error msg => msg == "no such object"
  | .ok _ => false


#guard
  let g := Tests.baubleReady
  let bauble := Tests.baubleSource g
  match applyActivate g ⟨0⟩ [toString bauble.id, "2"] with
  | .error msg => Tests.mentions msg "has no such activated ability"
  | .ok _ => false


#guard
  let g := Tests.hunterReady
  let hunter := Tests.hunterSource g
  match applyActivate g ⟨0⟩ [toString hunter.id] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
    g'.log.any (fun s => Tests.mentions s "begins activating Snowslope Hunter")
  | .error _ => false


#guard
  let g := Tests.hunterReady
  match applySacrifice g ⟨0⟩ [toString (Tests.hunterFodder g).id] with
  | .error msg => Tests.mentions msg "Not time to sacrifice"
  | .ok _ => false


#guard
  let g := Tests.bladeMustSac
  let bears := Tests.namedPermanent g "Grizzly Bears"
  match applySacrifice g ⟨1⟩ [toString bears.id] with
  | .ok g' =>
    g'.pending == .none &&
    g'.log.any (fun s => Tests.mentions s "sacrifices Grizzly Bears")
  | .error _ => false


#guard
  match applyMode Tests.proposedCratermaker ⟨0⟩ ["1", "2"] with
  | .error msg => msg == modeUsage
  | .ok _ => false


#guard
  match applyX Tests.proposedStature ⟨0⟩ ["nope"] with
  | .error msg => msg == xUsage
  | .ok _ => false


#guard
  let g := Tests.cratermakerDestroyReady
  let src := Tests.cratermakerSource g
  match applyActivate g ⟨0⟩ [toString src.id] with
  | .error _ => false
  | .ok g' =>
    match applyMode g' ⟨0⟩ ["2"] with
    | .ok g'' =>
      g''.pending == .chooseTargets ⟨0⟩ &&
      (g''.object! g''.stack.back!.objectId).abilityEffect ==
        some (Effect.destroyTargetColorlessNonland)
    | .error _ => false


#guard
  match applyCast Tests.boltSetup ⟨0⟩ ["1", "2", "3"] with
  | .error msg => msg == castUsage
  | .ok _ => false


#guard
  match applyCast Tests.smaugSetup ⟨0⟩
      [toString (Tests.handCardNamed Tests.smaugSetup ⟨0⟩ "Smaug, the Great Calamity").id,
        "adventure"] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    (g'.object! g'.stack.back!.objectId).name == "Spew Flame" &&
    g'.log.any (fun s => Tests.mentions s "begins casting Spew Flame")
  | .error _ => false


#guard
  match applyCast Tests.boltSetup ⟨0⟩ [toString Tests.boltInHand.id, "adventure"] with
  | .error msg => Tests.mentions msg "has no Adventure"
  | .ok _ => false


#guard
  match applyTarget Tests.proposedBolt ⟨0⟩ ["99999"] with
  | .error msg => msg == "no such object"
  | .ok _ => false


#guard
  let g := Tests.quarrelSetup
  let qid := (Tests.handCardNamed g ⟨0⟩ "Quarrel").id
  let src := (Tests.namedPermanent g "Llanowar Elves").id
  let dest := (Tests.namedPermanent g "Grizzly Bears").id
  match applyCast g ⟨0⟩ [toString qid] with
  | .error _ => false
  | .ok g' =>
    match applyTarget g' ⟨0⟩ ["Llanowar Elves"] with
    | .error _ => false
    | .ok g'' =>
      g''.pending == .chooseTargets ⟨0⟩ &&
      g''.stack.back!.targets == #[Target.permanent src] &&
      match applyTarget g'' ⟨0⟩ [toString dest] with
      | .ok g''' =>
        g'''.pending == .activateManaAbilities ⟨0⟩ &&
        g'''.stack.back!.targets == #[Target.permanent src, Target.permanent dest]
      | .error _ => false


#guard
  match applyTarget Tests.gandalfSplitSetup ⟨0⟩
      ["opponent", "2", toString (Tests.namedPermanent Tests.gandalfSplitSetup "Grizzly Bears").id, "1"] with
  | .ok g' =>
    g'.pending == .none &&
    g'.stack.back!.dividedDamage == #[2, 1] &&
    (g'.player ⟨1⟩).life == 20
  | .error _ => false


#guard
  match applyTarget Tests.gazeProposed ⟨0⟩ ["Grizzly Bears", "Gray Ogre"] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
      g'.stack.back!.targets ==
        #[Target.permanent (Tests.namedPermanent g' "Grizzly Bears").id,
          Target.permanent (Tests.namedPermanent g' "Gray Ogre").id]
  | .error _ => false


#guard
  match applyTarget Tests.proposedMeagerMeal ⟨0⟩ ["opponent"] with
  | .error msg => Tests.mentions msg "Illegal target"
  | .ok _ => false


#guard
  match applyTarget Tests.gandalfEntered ⟨0⟩ ["opponent", "x"] with
  | .error msg => msg == divideTargetUsage
  | .ok _ => false


#guard
  match applyMode Tests.proposedWarg ⟨0⟩ ["1", "2"] with
  | .error msg => msg == modeUsage
  | .ok _ => false


#guard
  match applyScry Tests.giftScrying ⟨0⟩ [] with
  | .ok g' => g'.pending == .none && g'.hasPriority ⟨0⟩
  | .error _ => false


#guard
  let g := Tests.giftKnownScrying
  let looked := g.scryLookedIds ⟨0⟩ 2
  match looked[0]?, looked[1]? with
  | some forest, some elves =>
    match applyScry g ⟨0⟩ ["top", toString elves, toString forest] with
    | .ok g' =>
      (g'.object! (g'.player ⟨0⟩).library.back!).name == "Forest" &&
        g'.log.any (fun s => Tests.mentions s "puts Forest on top of their library")
    | .error _ => false
  | _, _ => false


#guard
  match applyDiscard Tests.spearMayDiscard ⟨0⟩ [] with
  | .error msg => msg == discardUsage
  | .ok _ => false


#guard
  let g := Tests.spearKnownMayDiscard
  let forest := Tests.handCardNamed g ⟨0⟩ "Forest"
  match applyDiscard g ⟨0⟩ [toString forest.id] with
  | .ok g' =>
    g'.pending == .none &&
    g'.log.any (fun s => Tests.mentions s "discards Forest")
  | .error _ => false


#guard
  match applyDecline Tests.spearMayDiscard ⟨0⟩ ["extra"] with
  | .error msg => msg == declineUsage
  | .ok _ => false


#guard
  match applyAttach Tests.vowMayAttach ⟨0⟩ ["nope"] with
  | .error msg => msg == attachUsage
  | .ok _ => false


#guard
  match applyAttach Tests.vowMayAttach ⟨1⟩
      [toString (Tests.namedPermanent Tests.vowMayAttach "Ragged Short Spear").id] with
  | .error msg => Tests.mentions msg "Only Chandra may attach Equipment"
  | .ok _ => false


#guard tapCommand ⟨12⟩ (.colored .red) == "tap #12 R"

#guard
  match applyAutopay Tests.proposedBolt ⟨0⟩ [] with
  | .error msg => Tests.mentions msg "Choose a target first"
  | .ok _ => false


#guard
  match applyAutopay Tests.proposedVisionary ⟨0⟩ [] with
  | .ok r =>
    r.commands == #["pay"] &&
      r.game.log.any (fun s => Tests.mentions s "casts Elvish Visionary")
  | .error _ => false


#guard
  match applyAutopay Tests.weavemasterForestGrowth ⟨0⟩ [] with
  | .ok r =>
    let forest := Tests.namedPermanent Tests.weavemasterForestGrowth "Forest"
    r.commands == #[tapCommand forest.id (.colored .green), "pay"] &&
      (Tests.namedPermanent r.game "Woodland Weavemaster").status.tapped == false &&
      r.game.log.any (fun s => Tests.mentions s "casts Giant Growth")
  | .error _ => false


#guard
  match applyAutopay Tests.mountainThenPassageBauble ⟨0⟩ [] with
  | .ok r =>
    let passage := Tests.namedPermanent Tests.mountainThenPassageBauble "Rogue's Passage"
    let mountain := Tests.namedPermanent Tests.mountainThenPassageBauble "Mountain"
    r.commands ==
      #[tapCommand passage.id .colorless,
        tapCommand mountain.id (.colored .red), "pay"] &&
      r.game.pending == .none &&
      r.game.log.any (fun s => Tests.mentions s "activates Wayfarer's Bauble")
  | .error _ => false


#guard
  match applyAutopay Tests.hiddenLairScientistWithIsland ⟨0⟩ [] with
  | .ok r =>
    let lair := Tests.namedPermanent Tests.hiddenLairScientistWithIsland "Hidden Lair"
    let isl := Tests.namedPermanent Tests.hiddenLairScientistWithIsland "Island"
    r.commands ==
      #[tapCommand lair.id (.colored .black),
        tapCommand isl.id (.colored .blue), "pay"] &&
      (Tests.namedPermanent r.game "Hidden Lair").status.tapped &&
      (Tests.namedPermanent r.game "Island").status.tapped &&
      r.game.log.any (fun s => Tests.mentions s "casts Scientist Supreme")
  | .error _ => false


#guard isPassShortcut "your" ["turn"]

#guard isPassShortcut "ignore" []

#guard !isPassShortcut "ignore" ["now"]

#guard !isPassShortcutCmd "attack" []

#guard !reachedPassUntil Tests.afterDraw Tests.afterDraw.turnNumber
  Tests.afterDraw.step .nextMain

#guard isPassSequenceCommand "noattack" []
end MtgDemoCheck1

/-! ## Consolidated from `Check2.lean` -/

namespace MtgDemoCheck2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

#guard
  match parsePlayerName demoSeats "Chandra" with
  | .ok 0 => true
  | _ => false


#guard assignDecider defaultDemoPlayers 1 (some 0) == 0

#guard humanChoosesFirst true false 0

#guard !humanChoosesFirst false true 0


#guard firstUsage demoSeats == "usage: first <name> (Chandra or Nissa)"


#guard
  match parseFirstPlayer demoSeats ["Frodo"] with
  | .error msg => msg == "No player named Frodo"
  | .ok _ => false


#guard
  match Start.start (demoConfig 1) with
  | .ok g =>
    g.startingPlayer == ⟨0⟩ &&
    g.pending == .declareMulligan ⟨0⟩
  | .error _ => false


#guard (seatsFromPlayers elspethJace)[1]!.name == "Jace"

#guard (seatsFromPlayers #[
    { name := "Liliana", deck := .welcome .black },
    { name := "Chandra", deck := .welcome .red }])[1]!.deck.any
  (fun c => c.name == "Smaug, the Great Calamity")

#guard
  let picks := (List.range 64).map (fun n =>
    assignDecider elspethJaceLiliana (UInt64.ofNat n) none)
  picks.all (fun i => i < 3) &&
    picks.any (fun i => i == 0) &&
    picks.any (fun i => i == 1) &&
    picks.any (fun i => i == 2)

#guard
  match playersFromFlags #["Elspeth", "Jace"] #[.welcome .white, .welcome .blue] with
  | .ok ps => ps == elspethJace
  | .error _ => false


#guard
  match playersFromFlags #["Alice", "Bob"] #[.file "alice.txt", .welcome .red] with
  | .ok ps =>
    ps.size == 2 &&
    ps[0]!.name == "Alice" && ps[0]!.deck == .file "alice.txt" &&
    ps[1]!.name == "Bob" && ps[1]!.deck == .welcome .red
  | .error _ => false


#guard ((helpInteractive false).splitOn "visible").length > 1

#guard ((helpInteractive false).splitOn "tap <id> [id...]").length > 1

#guard ((helpInteractive false).splitOn "together").length > 1

#guard ((helpInteractive false).splitOn "cast <id> adventure").length > 1

#guard ((helpInteractive false).splitOn "defending player").length > 1

#guard ((helpInteractive false).splitOn "keep <id>").length > 1

#guard ((helpInteractive false).splitOn "discard <id>").length > 1

#guard ((helpInteractive false).splitOn "optional discard, attach").length > 1

#guard ((helpInteractive false).splitOn "pay-extra").length > 1

#guard ((helpInteractive false).splitOn "my turn").length > 1

#guard (usage.splitOn "use noattack when declaring").length > 1

#guard ((helpInteractive false).splitOn "never interrupted").length > 1

#guard (usage.splitOn "--input FILE").length > 1

#guard (usage.splitOn "additional flags instead of commands").length > 1

#guard (usage.splitOn "Pass-until shortcuts").length > 1

#guard (usage.splitOn "ignore is never interrupted").length > 1

#guard (usage.splitOn "--deck COLOR").length > 1

#guard (usage.splitOn "random player").length > 1

#guard ((helpInteractive false).splitOn "shuffle [id...]").length > 1

#guard (usage.splitOn "CR 103.1").length > 1


#guard parseManaType? "G" == some (.colored .green)

#guard splitAtKeyword "bottom" ["1", "2"] == (["1", "2"], none)

#guard (parseObjectId? "x").isNone

#guard
  match attackerIdsForCommand Tests.readyToDeclareAttackers [] with
  | .ok ids => ids.size == 2
  | .error _ => false


#guard
  match applyAttack Tests.readyToDeclareAttackers ⟨0⟩ ["Chandra"] with
  | .error msg => msg == "cannot attack yourself"
  | .ok _ => false


#guard
  let g := Tests.threeReadyToAttack
  let ogre := Tests.namedPermanent g "Gray Ogre"
  match applyAttack g ⟨0⟩ [toString ogre.id, "at", "Liliana"] with
  | .ok g' => (Tests.namedPermanent g' "Gray Ogre").status.attackingTarget == some (.player ⟨2⟩)
  | .error _ => false


#guard
  match parseBlockAssignments ["1", "2", "#3", "4"] with
  | .ok asgn => asgn == #[(⟨1⟩, ⟨2⟩), (⟨3⟩, ⟨4⟩)]
  | .error _ => false


#guard
  let g := Tests.readyToDeclareBlockers
  let bears := Tests.namedPermanent g "Grizzly Bears"
  let ogre := Tests.namedPermanent g "Gray Ogre"
  match applyBlock g ⟨1⟩ [toString bears.id, toString ogre.id] with
  | .ok g' =>
    (Tests.namedPermanent g' "Grizzly Bears").status.blocking == #[ogre.id]
  | .error _ => false


#guard
  match applyBlock Tests.readyToDeclareAttackers ⟨0⟩ [] with
  | .error msg => msg == "Not time to declare blockers"
  | .ok _ => false


#guard
  match applyBlock Tests.ogreVsCrusherAndGoblinReadyToBlock ⟨1⟩ [] with
  | .ok g' =>
    (Tests.namedPermanent g' "Olog-hai Crusher").status.blocking ==
      #[(Tests.namedPermanent g' "Gray Ogre").id]
  | .error _ => false


#guard
  match parseCombatAssignments Tests.giantReadyToAssign ⟨0⟩ ["3", "opponent", "2"] with
  | .ok asgns => asgns == #[{ source := ⟨3⟩, toPlayer := 2 }]
  | .error _ => false


#guard
  match applyAssign Tests.giantReadyToAssign ⟨0⟩ [] with
  | .ok g' =>
    g'.pending == .none &&
    (g'.battlefield.filter (fun o => o.name == "Llanowar Elves")).size == 1
  | .error _ => false


#guard
  match applyBottom Tests.afterChandraMulligan ⟨0⟩
      [toString Tests.chandraBottomCard.id] with
  | .ok g' => (g'.player ⟨0⟩).hand.size == 6
  | .error _ => false


#guard
  match applyBottom Tests.drawnHands ⟨0⟩
      [toString (Tests.drawnHands.player ⟨0⟩).hand[0]!] with
  | .error msg => msg == "Not time to put cards on the bottom (CR 103.5)"
  | .ok _ => false


#guard
  match applyVisible ["nope"] with
  | .error msg => msg == visibleUsage
  | .ok _ => false


#guard (currentView Tests.nissaDraw true false) == some ⟨0⟩

#guard
  match actingPlayer Tests.drawnHands with
  | .ok p => p == ⟨0⟩
  | .error _ => false


#guard
  match applyTap Tests.baubleReady ⟨0⟩ [] with
  | .error msg => msg == tapUsage
  | .ok _ => false


#guard
  let g := Tests.withMountain
  let mtn := Tests.lastPermanent g
  match applyTap g ⟨0⟩ [toString mtn.id] with
  | .ok g' =>
    (Tests.lastPermanent g').status.tapped &&
    (g'.player ⟨0⟩).manaPool.canPay (ManaCost.ofColor .red)
  | .error _ => false


#guard
  let g := Tests.archAndElves
  let arch := Tests.namedPermanent g "Elvish Archdruid"
  match applyTap g ⟨0⟩ [toString arch.id] with
  | .ok g' =>
    (Tests.namedPermanent g' "Elvish Archdruid").status.tapped &&
    (g'.player ⟨0⟩).manaPool.green == 2 &&
    g'.log.any (fun s => Tests.mentions s "green ×2")
  | .error _ => false


#guard
  match applyPlay Tests.afterDraw ⟨0⟩ [] with
  | .error msg => msg == playUsage
  | .ok _ => false


#guard
  let g := Tests.afterDraw
  match (g.handObjects ⟨0⟩).find? (·.printed.isLand) with
  | none => false
  | some land =>
    match applyPlay g ⟨0⟩ [toString land.id] with
    | .ok g' =>
      g'.loggedLandsPlayed ⟨0⟩ == 1 &&
      g'.battlefield.any (fun o => o.name == land.name)
    | .error _ => false


#guard
  match applySacrifice Tests.proposedTitania ⟨0⟩ [] with
  | .error msg => msg == sacrificeUsage
  | .ok _ => false


#guard
  match applyActivate Tests.baubleReady ⟨0⟩ ["1", "nope"] with
  | .error msg => msg == activateUsage
  | .ok _ => false


#guard
  let g := Tests.baubleReady
  match (g.permanentsOf ⟨0⟩).find? (·.printed.isLand) with
  | none => false
  | some land =>
    match applyActivate g ⟨0⟩ [toString land.id] with
    | .ok g' => g'.stack.isEmpty && (g'.object! land.id).status.tapped
    | .error _ => false


#guard
  let g := Tests.dunedainReady
  let blade := Tests.namedPermanent g "Dúnedain Blade"
  match applyActivate g ⟨0⟩ [toString blade.id] with
  | .ok g' => g'.pending == .chooseTargets ⟨0⟩
  | .error _ => false


#guard
  match applySacrifice Tests.hunterReady ⟨0⟩ [] with
  | .error msg => msg == sacrificeUsage
  | .ok _ => false


#guard
  let g := Tests.paidHunter
  match applySacrifice g ⟨0⟩ ["99999"] with
  | .error msg => msg == "no such object"
  | .ok _ => false


#guard
  match applyMode Tests.proposedCratermaker ⟨0⟩ [] with
  | .error msg => msg == modeUsage
  | .ok _ => false


#guard
  match applyMode Tests.proposedCratermaker ⟨0⟩ ["1"] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.log.any (fun s => Tests.mentions s "chooses a mode")
  | .error _ => false


#guard
  match applyX Tests.proposedStature ⟨0⟩ ["3", "1"] with
  | .error msg => msg == xUsage
  | .ok _ => false


#guard
  match applyCast Tests.boltSetup ⟨0⟩ [] with
  | .error msg => msg == castUsage
  | .ok _ => false


#guard
  match applyCast Tests.boltSetup ⟨0⟩ ["99999"] with
  | .error msg => msg == "no such object"
  | .ok _ => false


#guard
  match applyCast Tests.beornSetup ⟨0⟩
      [toString (Tests.handCardNamed Tests.beornSetup ⟨0⟩ "Beorn, Reluctant Host").id,
        "adventure"] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
    (g'.object! g'.stack.back!.objectId).name == "Till and Tend" &&
    (g'.object! g'.stack.back!.objectId).isAdventureSpell &&
    g'.log.any (fun s => Tests.mentions s "begins casting Till and Tend")
  | .error _ => false


#guard
  match applyTarget Tests.proposedBolt ⟨0⟩ [] with
  | .error msg => msg == targetUsage
  | .ok _ => false


#guard
  match applyTarget Tests.proposedBolt ⟨0⟩ ["opponent"] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
    g'.stack.back!.targets == #[Target.player ⟨1⟩] &&
    g'.log.any (fun s => Tests.mentions s "chooses Nissa as a target (CR 601.2c)")
  | .error _ => false


#guard
  let g := Tests.smiteSetup
  match applyCast g ⟨0⟩ [toString (Tests.handCardNamed g ⟨0⟩ "Smite the Deathless").id] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.log.any (fun s => Tests.mentions s "begins casting Smite the Deathless") &&
    g'.log.any (fun s => Tests.mentions s "must choose a target (CR 601.2c)")
  | .error _ => false


#guard
  match applyTarget Tests.gandalfEntered ⟨0⟩ ["opponent", "2"] with
  | .error msg => Tests.mentions msg "Must assign all remaining damage"
  | .ok _ => false


#guard
  match applyTarget Tests.gazeOneTarget ⟨0⟩ ["Gray Ogre"] with
  | .error msg => Tests.mentions msg "Not time to choose targets"
  | .ok _ => false


#guard
  match applyTarget Tests.proposedMeagerMeal ⟨0⟩ ["Grizzly Bears", "Chandra"] with
  | .error msg => msg == sequentialTargetUsage
  | .ok _ => false


#guard
  match applyMode Tests.proposedWarg ⟨0⟩ [] with
  | .error msg => msg == modeUsage
  | .ok _ => false


#guard
  match applyMode Tests.proposedWarg ⟨0⟩ ["3"] with
  | .error msg => Tests.mentions msg "No such mode"
  | .ok _ => false


#guard
  match applyScry Tests.giftSetup ⟨0⟩ [] with
  | .error msg => Tests.mentions msg "Not time to scry"
  | .ok _ => false


#guard
  let g := Tests.giftKnownScrying
  let looked := g.scryLookedIds ⟨0⟩ 2
  match looked[0]?, looked[1]? with
  | some forest, some elves =>
    match applyScry g ⟨0⟩ ["top", toString forest, "bottom", toString elves] with
    | .ok g' =>
      (g'.object! (g'.player ⟨0⟩).library.back!).name == "Forest" &&
        (g'.object! (g'.player ⟨0⟩).library[0]!).name == "Llanowar Elves"
    | .error _ => false
  | _, _ => false


#guard
  match applyDiscard Tests.spearMayDiscard ⟨0⟩ ["nope"] with
  | .error msg => msg == discardUsage
  | .ok _ => false


#guard
  match applyConniveChoice Tests.struckerMayConnive ⟨0⟩ ["extra"] with
  | .error msg => msg == conniveUsage
  | .ok _ => false


#guard
  match applyDecline Tests.spearMayDiscard ⟨0⟩ [] with
  | .ok g' =>
    g'.pending == .none &&
    g'.log.any (fun s => Tests.mentions s "declines to discard")
  | .error _ => false


#guard
  match applyAttach Tests.vowMayAttach ⟨0⟩ ["1", "2"] with
  | .error msg => msg == attachUsage
  | .ok _ => false


#guard
  match applyAttach Tests.vowMayAttach ⟨0⟩
      [toString (Tests.namedPermanent Tests.vowMayAttach "Bofur, Reliable Guardian").id] with
  | .error msg => Tests.mentions msg "is not an Equipment you control"
  | .ok _ => false


#guard tapCommand ⟨3⟩ .colorless == "tap #3 C"


#guard
  match applyAutopay Tests.proposedOgre ⟨0⟩ [] with
  | .error msg => Tests.mentions msg "cannot pay"
  | .ok _ => false


#guard
  let g := Tests.proposedBauble
  let lands := (g.permanentsOf ⟨0⟩).filter (·.printed.isLand)
  lands.size == 2 &&
  match applyAutopay g ⟨0⟩ [] with
  | .ok r =>
    r.commands ==
      #[tapCommand lands[0]!.id (.colored .red),
        tapCommand lands[1]!.id (.colored .red), "pay"] &&
      r.game.pending == .none &&
      r.game.log.any (fun s => Tests.mentions s "activates Wayfarer's Bauble")
  | .error _ => false


#guard
  match applyAutopay Tests.delightedHalflingForestGrowth ⟨0⟩ [] with
  | .ok r =>
    let forest := Tests.namedPermanent Tests.delightedHalflingForestGrowth "Forest"
    r.commands == #[tapCommand forest.id (.colored .green), "pay"] &&
      (Tests.namedPermanent r.game "Delighted Halfling").status.tapped == false &&
      r.game.log.any (fun s => Tests.mentions s "casts Giant Growth")
  | .error _ => false


#guard
  match applyAutopay Tests.hiddenLairPayingDoombot ⟨0⟩ [] with
  | .ok r =>
    let lair := Tests.namedPermanent Tests.hiddenLairPayingDoombot "Hidden Lair"
    r.commands == #[tapCommand lair.id (.colored .blue), "pay"] &&
      (Tests.namedPermanent r.game "Hidden Lair").status.tapped &&
      r.game.log.any (fun s => Tests.mentions s "casts Aerial Doombot")
  | .error _ => false


#guard
  match applyAutopay Tests.hiddenLairScientistWithSwamp ⟨0⟩ [] with
  | .ok r =>
    let lair := Tests.namedPermanent Tests.hiddenLairScientistWithSwamp "Hidden Lair"
    let sw := Tests.namedPermanent Tests.hiddenLairScientistWithSwamp "Swamp"
    r.commands ==
      #[tapCommand lair.id (.colored .blue),
        tapCommand sw.id (.colored .black), "pay"] &&
      r.game.log.any (fun s => Tests.mentions s "casts Scientist Supreme")
  | .error _ => false


#guard isPassShortcut "my" ["turn"]

#guard !isPassShortcut "your" []

#guard isPassShortcutCmd "your" []

#guard reachedPassUntil
  (Tests.afterDraw.record (GameEvent.stepBegan Tests.afterDraw.turnNumber .declareAttackers Tests.afterDraw.activePlayer))
  Tests.afterDraw.turnNumber Tests.afterDraw.step .nextDeclareAttackers

#guard reachedPassUntil
  (Tests.afterDraw.record (GameEvent.stepBegan Tests.afterDraw.turnNumber .postcombatMain Tests.afterDraw.activePlayer))
  Tests.afterDraw.turnNumber Tests.afterDraw.step .nextMain

#guard isPassSequenceCommand "noblock" []

#guard !isPassSequenceCommand "attack" ["3"]

#guard !isPassSequenceAction .concede

#guard passUntilSkipsAttackers .nextTurnCombat

#guard passUntilCommand? Tests.readyToDeclareAttackers == none

#guard passUntilGoalCommand? Tests.readyToDeclareAttackers
    (passUntilGoalAt Tests.readyToDeclareAttackers ⟨0⟩ (.named .nextTurnMain)) ==
  some "noattack"

#guard (passUntilGoalCommand? Tests.readyToDeclareAttackers
    (passUntilGoalAt Tests.readyToDeclareAttackers ⟨1⟩ .ignore)).isNone

#guard
  let named := passUntilGoalAt Tests.afterDraw ⟨0⟩ (.named .nextMain)
  let ign := passUntilGoalAt Tests.afterDraw ⟨0⟩ .ignore
  !named.uninterruptible && ign.uninterruptible &&
    !reachedPassUntilGoal Tests.afterDraw named &&
    reachedPassUntilGoal
      (Tests.afterDraw.record (GameEvent.stepBegan Tests.afterDraw.turnNumber .postcombatMain Tests.afterDraw.activePlayer))
      named

#guard
  match applyKeep Tests.twoBofursSBA ⟨0⟩ [] with
  | .error msg => msg == keepUsage
  | .ok _ => false


#guard
  match applyInteractiveAsActor Tests.afterChandraDeclaresMulligan "keep" [] with
  | .ok g' => (g'.player ⟨1⟩).keptOpeningHand
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.guttersnipeBoltSetup "cast"
      [toString (Tests.handCardNamed Tests.guttersnipeBoltSetup ⟨0⟩ "Lightning Bolt").id] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.log.any (fun s => Tests.mentions s "begins casting Lightning Bolt")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.titanEntered "target" ["opponent"] with
  | .ok g' =>
    g'.pending == .none &&
    g'.stack.back!.dividedDamage == #[3]
  | .error _ => false


#guard
  match applyTarget Tests.proposedDecree ⟨1⟩ ["Lightning Bolt"] with
  | .ok g' =>
    g'.stack.back!.targets == #[Target.card Tests.paidBolt.stack.back!.objectId]
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.elkEntered "target"
      [toString (Tests.namedGraveyardCard Tests.elkEntered ⟨0⟩ "Llanowar Elves").id] with
  | .ok g' =>
    g'.pending == .none &&
    g'.hasPriority ⟨0⟩ &&
    g'.stack.back!.targets ==
      #[Target.card (Tests.namedGraveyardCard g' ⟨0⟩ "Llanowar Elves").id]
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.titanPumpReady "activate"
      [toString (Tests.titanSource Tests.titanPumpReady).id] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
    g'.log.any (fun s => Tests.mentions s "begins activating Inferno Titan")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.dunedainReady "activate"
      [toString (Tests.namedPermanent Tests.dunedainReady "Dúnedain Blade").id, "2"] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.log.any (fun s => Tests.mentions s "begins activating Dúnedain Blade")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.oliphauntAttackDeclared "target"
      [toString (Tests.namedPermanent Tests.oliphauntAttackDeclared "Gray Ogre").id] with
  | .ok g' =>
    g'.pending == .none &&
    g'.hasPriority ⟨0⟩ &&
    g'.stack.back!.targets ==
      #[Target.permanent (Tests.namedPermanent g' "Gray Ogre").id]
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.ogreVsCrusherReadyToBlock "block" [] with
  | .ok g' =>
    (Tests.namedPermanent g' "Olog-hai Crusher").status.blocking.isEmpty &&
      !(Tests.namedPermanent g' "Gray Ogre").status.blocked
  | .error _ => false


#guard
  match blockAssignmentsForCommand Tests.gollumVsTwoBearsReadyToBlock [] with
  | .ok asgn =>
    let g := Tests.gollumVsTwoBearsReadyToBlock
    let gollum := Tests.namedPermanent g "Gollum, Silent Slinker"
    asgn.size == 2 && asgn.all (fun (_, a) => a == gollum.id)
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.readyToDeclareAttackers "noattack" [] with
  | .ok g' => !(g'.battlefield.any (·.status.attacking))
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.struckerMayConnive "decline" [] with
  | .ok g' =>
    !g'.optionalOnceUsedThisTurn (Tests.namedPermanent g' "Baron Strucker, HYDRA Overlord").id &&
      g'.pending == .none &&
      g'.log.any (fun s => Tests.mentions s "declines to have the Villain connive")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.guideSetup "cast"
      [toString (Tests.handCardNamed Tests.guideSetup ⟨0⟩ "Galadhrim Guide").id] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
      g'.log.any (fun s => Tests.mentions s "begins casting Galadhrim Guide")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.visionarySetup "cast"
      [toString (Tests.handCardNamed Tests.visionarySetup ⟨0⟩ "Elvish Visionary").id] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
      g'.log.any (fun s => Tests.mentions s "begins casting Elvish Visionary")
  | .error _ => false


#guard
  let g := Tests.weavemasterReady
  let w := Tests.namedPermanent g "Woodland Weavemaster"
  match applyTap g ⟨0⟩ [toString w.id] with
  | .ok g' =>
    (Tests.namedPermanent g' "Woodland Weavemaster").status.tapped &&
      (g'.player ⟨0⟩).manaPool.elfGreen == 1 &&
      (g'.player ⟨0⟩).manaPool.canPay (ManaCost.ofColor .green) (ManaSpend.forSpell (subtypes := #[.elf]))
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.attercopLandPlayed "pass" [] with
  | .ok g1 =>
    match applyInteractiveAsActor g1 "pass" [] with
    | .ok g' =>
      g'.power (Tests.namedPermanent g' "Attercop") == 3 &&
        g'.toughness (Tests.namedPermanent g' "Attercop") == 2 &&
        g'.log.any (fun s => Tests.mentions s "Attercop gets +1/+1 until end of turn")
    | .error _ => false
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.archAndElves "tap"
      [toString (Tests.namedPermanent Tests.archAndElves "Elvish Archdruid").id] with
  | .ok g' =>
    (g'.player ⟨0⟩).manaPool.green == 2 &&
      (Tests.namedPermanent g' "Elvish Archdruid").status.tapped &&
      g'.log.any (fun s => Tests.mentions s "taps Elvish Archdruid for green ×2")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.giantReadyToAssign "assign" [] with
  | .ok g' =>
    g'.pending == .none &&
    g'.log.any (fun s => Tests.mentions s "Hill Giant deals 3 combat damage")
  | .error _ => false


#guard
  match applyLoggedAction Tests.targetedBolt "autopay" [] "autopay" with
  | .ok (g', cmds) =>
    cmds == #[tapCommand Tests.boltMountain.id (.colored .red), "pay"] &&
      g'.log.any (fun s => Tests.mentions s "casts Lightning Bolt")
  | .error _ => false


#guard
  match applyMyTurn Tests.afterDraw ⟨0⟩ ["turn", "now"] with
  | .error msg => msg == myTurnUsage
  | .ok _ => false


#guard
  match Tests.nissaDraw.apply ⟨1⟩ .pass with
  | .error _ => false
  | .ok g =>
    match applyLoggedAction g "your" ["turn"] "your turn" with
    | .error msg => msg == "The next turn is yours"
    | .ok _ => false


#guard
  match applyLoggedAction Tests.started "main" ["phase"] "main phase" with
  | .ok (g', cmds) =>
    cmds == #["pass"] &&
      g'.step == .upkeep &&
      g'.turnNumber == 1 &&
      g'.activePlayer == ⟨0⟩ &&
      g'.hasPriority ⟨1⟩ &&
      (goalsAfterCommand Tests.started g' ⟨0⟩ "main" ["phase"] #[]).size == 1
  | .error _ => false


#guard
  match applyLoggedAction Tests.afterDraw "main" ["phase"] "main phase" with
  | .ok (g', cmds) =>
    cmds == #["pass"] &&
      !cmds.contains "main phase" &&
      g'.step == .precombatMain &&
      g'.turnNumber == 1 &&
      g'.activePlayer == ⟨0⟩ &&
      g'.hasPriority ⟨1⟩ &&
      (goalsAfterCommand Tests.afterDraw g' ⟨0⟩ "main" ["phase"] #[]).size == 1
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.afterDraw "attack" ["step"] with
  | .ok g' =>
    g'.step == .precombatMain && g'.hasPriority ⟨1⟩ &&
      g'.pending != .declareAttackers
  | .error _ => false


#guard
  match applyShuffle Tests.norandomOpening [] with
  | .ok g' =>
    match g'.pendingRandom? with
    | some (.shuffleLibrary p) => p == ⟨1⟩ && (g'.player ⟨0⟩).hand.isEmpty
    | _ => false
  | .error _ => false


#guard isFlagLine "--seed 42"

#guard !isFlagLine "visible"


#guard commandsFromLines #["keep\r", "bottom 3 4"] == ["keep", "bottom 3 4"]

#guard (inputScriptFromLines #["--seed 42", "--name Elspeth", "keep"]).flags ==
  ["--seed 42", "--name Elspeth"]

#guard flagTokens ["--visible"] == ["--visible"]

#guard flagTokens [] == []


#guard !sameInputOutput (some "session.txt") none

#guard !shouldWriteInputFlags true ["--visible"]

#guard shouldRecordCommand false true

#guard isNonStateCommand "quit"

#guard !isNonStateCommand "keep"

#guard isCheckSkipCommand "help"

#guard
  match takeStartingPlayer demoSeats false 1 ["keep"] with
  | .ok (1, ["keep"]) => true
  | _ => false


#guard
  match takeStartingPlayer demoSeats true 0 ["keep"] with
  | .error msg => msg == "Choose who takes the first turn (CR 103.1): first <name>"
  | _ => false


#guard
  match replayCompleteGame Tests.started ["pass"] with
  | .error msg => msg == "Game is not complete"
  | .ok _ => false


#guard
  match replayCompleteGame Tests.afterDraw ["your turn", "concede"] with
  | .ok g' =>
    match g'.result with
    | some (.won p) =>
      p == ⟨0⟩ && g'.log.any (fun s => Tests.mentions s "Nissa concedes") &&
        !g'.log.any (fun s => Tests.mentions s "beginning of combat")
    | _ => false
  | .error _ => false


#guard
  match Tests.nissaDraw.apply ⟨1⟩ .pass with
  | .error _ => false
  | .ok g =>
    match replayCompleteGame g ["my turn", "concede"] with
    | .ok g' =>
      match g'.result with
      | some (.won p) => p == ⟨0⟩ && g'.turnNumber == 2 && g'.step == .precombatMain
      | _ => false
    | .error _ => false


#guard
  match replayCompleteGame Tests.afterDraw
      ["ignore", "pass", "pass", "pass", "pass", "concede"] with
  | .ok g' =>
    match g'.result with
    | some (.won p) =>
      p == ⟨1⟩ && g'.log.any (fun s => Tests.mentions s "postcombat main")
    | _ => false
  | .error _ => false

-- `main phase` only passes for the issuer; `noattack` waits until that
-- player is declaring attackers (after the opponent passes).

#guard
  match replayCompleteGame Tests.afterDraw ["ignore", "main phase", "concede"] with
  | .ok g' =>
    g'.over && g'.log.any (fun s => Tests.mentions s "postcombat main") &&
      match g'.result with
      | some (.won p) => p == ⟨1⟩
      | _ => false
  | .error _ => false


#guard describeCheckResult (Tests.started.record (GameEvent.gameEnded Tests.started.turnNumber .draw)) == "The game is a draw."

#guard shouldWriteOutput false false true "target"

#guard !shouldWriteOutput false false true "quit"

#guard !shouldWriteOutput false false false "keep"

#guard !shouldAutoPay Tests.targetedBolt ["pay"]

#guard shouldAutoPay Tests.tappedForBolt []

#guard
  let g := Tests.addUntappedLand Tests.targetedBolt Catalog.mountain
  !shouldAutoPay g []

#guard (autoPayStep? Tests.targetedBolt ["pay"]).isNone

#guard !shouldAutoPass Tests.started ["pass"]

#guard
  let g := Tests.readyToDeclareAttackers.objects.foldl
    (fun g o => Tests.setTapped g o.id true)
    Tests.readyToDeclareAttackers
  !shouldAutoNoAttack g ["noattack"]

#guard !shouldAutoNoBlock Tests.readyToDeclareBlockers []

#guard !shouldAutoTarget Tests.proposedBolt []

#guard shouldAutoTarget Tests.hospitalityLandPlayed []

#guard targetCommand Tests.proposedBolt ⟨0⟩ (Target.player ⟨0⟩) == "target Chandra"

#guard (autoTargetStep? Tests.proposedSmite ["target opponent"]).isNone

#guard
  match parseWelcomeDeck "white" with
  | .ok .white => true
  | _ => false


#guard looksLikeDeckFile "decks/nissa.txt"

#guard
  match parseDemoDeck "red" with
  | .ok (.welcome .red) => true
  | _ => false


#guard deckAssignmentLine { name := "Alice", deck := .file "alice.txt" } ==
  "Alice uses the deck list alice.txt."


#guard
  match parseArgs ["--multiplayer", "--visible"] with
  | .ok opt => opt.interactive && opt.multiplayer && opt.playerView
  | _ => false


#guard
  match parseArgs ["--interactive"] with
  | .ok opt => opt.inputFile.isNone
  | _ => false


#guard
  match parseArgs ["--auto", "--input", "opening.txt"] with
  | .error msg => msg == "--input requires --interactive or --multiplayer"
  | .ok _ => false


#guard
  match parseArgs ["--constructed"] with
  | .ok opt => opt.constructed && !opt.interactive
  | _ => false


#guard
  match parseArgs ["--check", "--constructed", "--input", "foo.txt"] with
  | .ok opt =>
    opt.constructed &&
      match checkCompleteGame opt demoSeats ["first Chandra", "keep", "keep", "concede"] with
      | .error msg => msg == "Chandra: Deck has 40 cards; minimum is 60"
      | .ok _ => false
  | _ => false


#guard
  match Start.start (demoConfig 1 (constructed := true)) with
  | .error msg => msg == "Chandra: Deck has 40 cards; minimum is 60"
  | .ok _ => false


#guard
  match parseArgs ["--check", "--input", "examples/foo.txt"] with
  | .ok opt =>
    opt.check && opt.interactive && opt.multiplayer &&
      opt.inputFile == some "examples/foo.txt"
  | _ => false


#guard
  match parseArgs ["--interactive"] with
  | .ok opt => !opt.check
  | _ => false


#guard
  match parseArgs ["--check", "--input", "foo.txt"] with
  | .ok opt =>
    match checkCompleteGame opt demoSeats ["keep"] with
    | .error msg =>
      msg == "Choose who takes the first turn (CR 103.1): first <name>"
    | .ok _ => false
  | _ => false


#guard
  match parseArgs ["--interactive"] with
  | .ok opt => opt.outputFile.isNone
  | _ => false


#guard
  match parseArgs ["--interactive", "--input", "session.txt", "--output", "session.txt"] with
  | .ok opt =>
    opt.inputFile == some "session.txt" && opt.outputFile == some "session.txt" &&
    sameInputOutput opt.inputFile opt.outputFile
  | _ => false


#guard
  match parseArgs ["--interactive", "--output"] with
  | .error msg => msg == "Missing output file path"
  | .ok _ => false


#guard
  match parseArgs [
      "--name", "Elspeth", "--name", "Jace", "--name", "Liliana",
      "--deck", "W", "--deck", "U", "--deck", "B"] with
  | .ok opt => opt.players == elspethJaceLiliana
  | _ => false


#guard
  match parseArgs ["--deck", "gold", "--name", "Elspeth", "--name", "Jace", "--deck", "blue"] with
  | .error msg =>
    msg == "Unknown deck: gold (white, blue, black, red, green, azorius-momo, 4c-control, azorius-momo-vs-4c-control, 4c-control-vs-azorius-momo, or a deck list file)"
  | .ok _ => false


#guard
  match parseArgs ["--name"] with
  | .error msg => msg == "Missing player name"
  | .ok _ => false


#guard
  match parseArgs ["--name", "Elspeth", "--deck", "white"] with
  | .error msg => msg == "A game needs at least two players (CR 100.1)"
  | .ok _ => false


#guard
  match parseArgs ["--decides", "Nissa"] with
  | .ok opt => !opt.interactive && opt.decides == some 1 && opt.players == defaultDemoPlayers
  | _ => false


#guard
  match parseArgs [
      "--name", "Elspeth", "--deck", "white",
      "--name", "Jace", "--deck", "blue",
      "--decides", "Jace"] with
  | .ok opt => opt.players == elspethJace && opt.decides == some 1
  | _ => false


#guard
  match parseArgs ["--decides"] with
  | .error msg => msg == "Missing player name for --decides"
  | .ok _ => false


#guard
  match parseArgsWithFlags
      ["--interactive", "--input", "opening.txt"] ["--seed 42"] with
  | .ok opt => opt.seed == 42 && opt.interactive
  | _ => false


#guard
  match parseArgsWithFlags
      ["--interactive", "--input", "opening.txt"] ["--multiplayer"] with
  | .ok opt => opt.interactive && opt.multiplayer
  | _ => false


#guard
  match parseArgsWithFlags
      ["--interactive", "--name", "Chandra", "--deck", "red",
        "--name", "Nissa", "--deck", "green", "--input", "opening.txt"]
      ["--name Elspeth --deck white", "--name Jace --deck blue"] with
  | .ok opt => opt.players == elspethJace
  | _ => false


#guard
  match parseDecider defaultDemoPlayers ["frodo"] with
  | .error msg => msg == "No player named frodo"
  | .ok _ => false
end MtgDemoCheck2

/-! ## Consolidated from `Check3.lean` -/

namespace MtgDemoCheck3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

#guard
  match parsePlayerName demoSeats "nissa" with
  | .ok 1 => true
  | _ => false


#guard assignDecider defaultDemoPlayers 1 none == assignDecider defaultDemoPlayers 1 none

#guard !humanChoosesFirst true false 1

#guard describeFirstChooser defaultDemoPlayers 0 true ==
  "Chandra is chosen at random to decide who takes the first turn (CR 103.1)."

#guard
  match parseFirstPlayer demoSeats ["Chandra"] with
  | .ok 0 => true
  | _ => false


#guard
  match parseFirstPlayer demoSeats [] with
  | .error msg => msg == firstUsage demoSeats
  | .ok _ => false


#guard demoSeats[0]!.deck.any (fun c => c.name == "Smaug, the Great Calamity")

#guard (seatsFromPlayers elspethJace)[0]!.deck.any (fun c => c.name == "Bofur, Reliable Guardian")

#guard (seatsFromPlayers #[
    { name := "Nissa", deck := .welcome .green },
    { name := "Elspeth", deck := .welcome .white }])[0]!.deck.any
  (fun c => c.name == "Elvish Archdruid")

#guard (duplicatePlayerName? defaultDemoPlayers).isNone

#guard
  match playersFromFlags #["Elspeth"] #[.welcome .white] with
  | .error msg => msg == "A game needs at least two players (CR 100.1)"
  | .ok _ => false


#guard
  match Start.start (demoConfig 1 (some 0) elspethJaceLiliana) with
  | .ok g =>
    g.players.size == 3 &&
    (g.player ⟨0⟩).name == "Elspeth" &&
    (g.player ⟨1⟩).name == "Jace" &&
    (g.player ⟨2⟩).name == "Liliana" &&
    g.isMultiplayer &&
    g.freeFirstMulligan &&
    g.objects.any (fun o => o.name == "Bofur, Reliable Guardian") &&
    g.objects.any (fun o => o.name == "Bilbo Baggins, Burglar") &&
    g.objects.any (fun o => o.name == "Gollum, Silent Slinker") &&
    !g.objects.any (fun o => o.name == "Smaug, the Great Calamity")
  | .error _ => false

-- CR 103.5c: three-player Welcome Decks treat the first mulligan as free.

#guard ((helpInteractive false).splitOn "the first player can see").length > 1

#guard ((helpInteractive false).splitOn "scry bottom").length > 1

#guard ((helpInteractive false).splitOn "CR 601.2d").length > 1

#guard ((helpInteractive false).splitOn "activate <id> [n]").length > 1

#guard ((helpInteractive false).splitOn "first <name>").length > 1

#guard ((helpInteractive false).splitOn "CR 704.5j").length > 1

#guard ((helpInteractive false).splitOn "Choose to discard as an additional cost").length > 1

#guard ((helpInteractive false).splitOn "connive").length > 1

#guard ((helpInteractive false).splitOn "autopay").length > 1

#guard ((helpInteractive false).splitOn "main phase").length > 1

#guard ((helpInteractive false).splitOn "attack [id...] [at] <name|opponent>").length > 1

#guard ((helpInteractive false).splitOn "CR 601.2g").length > 1

#guard (usage.splitOn "--output FILE").length > 1

#guard (usage.splitOn "Flags from --input are written first").length > 1

#guard (usage.splitOn "individual pass commands they perform").length > 1

#guard (usage.splitOn "Incorrect commands and session commands").length > 1

#guard (usage.splitOn "--deck FILE").length > 1

#guard (usage.splitOn "--norandom").length > 1

#guard ((helpInteractive false).splitOn "flip heads").length > 1

#guard (helpChooseFirst.splitOn "first <name>").length > 1

#guard parseManaType? "white" == some (.colored .white)

#guard splitAtKeyword "bottom" ["bottom", "3"] == ([], some ["3"])


#guard
  match parseObjectIds ["3", "#7"] attackUsage with
  | .ok ids => ids == #[⟨3⟩, ⟨7⟩]
  | .error _ => false

#guard
  let g := Tests.readyToDeclareAttackers
  let bears := Tests.namedPermanent g "Grizzly Bears"
  match applyAttack g ⟨0⟩ [toString bears.id] with
  | .ok g' =>
    (Tests.namedPermanent g' "Grizzly Bears").status.attacking &&
    (Tests.namedPermanent g' "Grizzly Bears").status.attackingTarget == some (.player ⟨1⟩) &&
    !(Tests.namedPermanent g' "Gray Ogre").status.attacking
  | .error _ => false


#guard
  match applyAttack Tests.readyToDeclareAttackers ⟨0⟩ ["99999"] with
  | .error msg => msg == "no such object"
  | .ok _ => false


#guard
  let g := Tests.threeTwoOgresReady
  let ogres := g.battlefield.filter (·.name == "Gray Ogre")
  match applyAttack g ⟨0⟩
      [toString ogres[0]!.id, "Nissa", toString ogres[1]!.id, "Liliana"] with
  | .ok g' =>
    let after := g'.battlefield.filter (·.name == "Gray Ogre")
    after[0]!.status.attackingTarget == some (.player ⟨1⟩) &&
      after[1]!.status.attackingTarget == some (.player ⟨2⟩)
  | .error _ => false


#guard
  match parseBlockAssignments ["12"] with
  | .error msg => msg == blockUsage
  | .ok _ => false


#guard
  match applyBlock Tests.readyToDeclareBlockers ⟨1⟩ [] with
  | .ok g' =>
    (Tests.namedPermanent g' "Grizzly Bears").status.blocking ==
      #[(Tests.namedPermanent g' "Gray Ogre").id]
  | .error _ => false


#guard
  match blockAssignmentsForCommand Tests.ogreVsCrusherReadyToBlock [] with
  | .ok asgn => asgn.isEmpty
  | .error _ => false


#guard
  match parseCombatAssignments Tests.started ⟨0⟩ [] with
  | .ok asgns => asgns.isEmpty
  | .error _ => false


#guard
  match parseCombatAssignments Tests.giantReadyToAssign ⟨0⟩ ["3", "Chandra", "2"] with
  | .error msg => msg == assignUsage
  | .ok _ => false


#guard
  let g := Tests.giantReadyToAssign
  let giant := Tests.namedPermanent g "Hill Giant"
  let elves := g.battlefield.filter (fun o => o.name == "Llanowar Elves")
  match applyAssign g ⟨0⟩
      [toString giant.id, toString elves[0]!.id, "1",
        toString giant.id, toString elves[1]!.id, "2"] with
  | .ok g' => (g'.battlefield.filter (fun o => o.name == "Llanowar Elves")).isEmpty
  | .error _ => false


#guard
  match applyBottom Tests.afterChandraMulligan ⟨0⟩ ["99999"] with
  | .error msg => msg == "no such object"
  | .ok _ => false


#guard
  match applyVisible [] with
  | .ok none => true
  | _ => false


#guard
  match applyVisible ["on", "off"] with
  | .error msg => msg == visibleUsage
  | .ok _ => false


#guard (currentView Tests.nissaDraw true true) == some ⟨1⟩

#guard
  match actingPlayer Tests.nissaDraw with
  | .ok p => p == ⟨1⟩
  | .error _ => false


#guard
  match applyTap Tests.baubleReady ⟨0⟩ ["nope"] with
  | .error msg => msg == tapUsage
  | .ok _ => false


#guard
  let g := Tests.hiddenLairEntered
  let lair := Tests.namedPermanent g "Hidden Lair"
  match applyTap g ⟨0⟩ [toString lair.id, "U"] with
  | .ok g' =>
    (Tests.namedPermanent g' "Hidden Lair").status.tapped &&
    (g'.player ⟨0⟩).manaPool.canPay (ManaCost.ofColor .blue)
  | .error _ => false


#guard
  let g := Tests.baubleReady
  let lands := (g.permanentsOf ⟨0⟩).filter (·.printed.isLand)
  lands.size == 2 &&
  match applyTap g ⟨0⟩ [toString lands[0]!.id, s!"{lands[1]!.id.raw}"] with
  | .ok g' =>
    (g'.battlefield.filter (fun o => o.printed.isLand && o.status.tapped)).size == 2 &&
    (g'.player ⟨0⟩).manaPool.canPay (ManaCost.ofGeneric 2)
  | .error _ => false


#guard
  match applyPlay Tests.afterDraw ⟨0⟩ ["nope"] with
  | .error msg => msg == playUsage
  | .ok _ => false


#guard
  match applyPayExtra Tests.stirChooseAdditional ⟨0⟩ [] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.log.any (fun s => Tests.mentions s "chooses to pay {4} as an additional cost")
  | .error _ => false


#guard
  match applyPayExtra Tests.proposedTitania ⟨0⟩ [] with
  | .ok g' =>
    match g'.proposedSpell with
    | some prop => !prop.needsDiscardCard &&
        prop.cost.manaValue == Catalog.titaniaRuggedRumbler.manaValue + 2
    | none => false
  | .error _ => false


#guard
  match applyActivate Tests.baubleReady ⟨0⟩ ["1", "0"] with
  | .error msg => msg == activateUsage
  | .ok _ => false


#guard
  let g := Tests.baubleReady
  let bauble := Tests.baubleSource g
  match applyActivate g ⟨0⟩ [toString bauble.id] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
    g'.log.any (fun s => Tests.mentions s "begins activating Wayfarer's Bauble")
  | .error _ => false


#guard
  let g := Tests.dunedainReady
  let blade := Tests.namedPermanent g "Dúnedain Blade"
  match applyActivate g ⟨0⟩ [toString blade.id, "2"] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.log.any (fun s => Tests.mentions s "begins activating Dúnedain Blade")
  | .error _ => false


#guard
  match applySacrifice Tests.hunterReady ⟨0⟩ ["nope"] with
  | .error msg => msg == sacrificeUsage
  | .ok _ => false


#guard
  let g := Tests.paidHunter
  let fodder := Tests.hunterFodder g
  match applySacrifice g ⟨0⟩ [toString fodder.id] with
  | .ok g' =>
    g'.pending == .none &&
    g'.log.any (fun s => Tests.mentions s "sacrifices Raging Goblin") &&
    g'.log.any (fun s => Tests.mentions s "activates Snowslope Hunter")
  | .error _ => false


#guard
  match applyMode Tests.proposedCratermaker ⟨0⟩ ["nope"] with
  | .error msg => msg == modeUsage
  | .ok _ => false


#guard
  match applyMode Tests.proposedCratermaker ⟨0⟩ ["2"] with
  | .error msg => Tests.mentions msg "requires a target"
  | .ok _ => false


#guard
  match applyX Tests.proposedStature ⟨0⟩ ["3"] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
      (g'.object! g'.stack.back!.objectId).chosenX == some 3 &&
      g'.log.any (fun s => Tests.mentions s "chooses X = 3")
  | .error _ => false


#guard
  match applyCast Tests.boltSetup ⟨0⟩ ["nope"] with
  | .error msg => msg == castUsage
  | .ok _ => false


#guard
  match applyCast Tests.boltSetup ⟨0⟩ [toString Tests.boltInHand.id] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.stack.back!.targets.isEmpty &&
    g'.log.any (fun s => Tests.mentions s "begins casting Lightning Bolt") &&
    g'.log.any (fun s => Tests.mentions s "must choose a target (CR 601.2c)")
  | .error _ => false


#guard
  match applyCast Tests.fireOfOrthancSetup ⟨0⟩
      [toString (Tests.handCardNamed Tests.fireOfOrthancSetup ⟨0⟩ "Fire of Orthanc").id] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.stack.back!.targets.isEmpty &&
    g'.log.any (fun s => Tests.mentions s "begins casting Fire of Orthanc") &&
    g'.log.any (fun s => Tests.mentions s "must choose a target (CR 601.2c)")
  | .error _ => false


#guard
  match applyTarget Tests.proposedBolt ⟨0⟩ ["nope"] with
  | .error msg => msg == targetUsage
  | .ok _ => false


#guard
  match applyTarget Tests.proposedBolt ⟨0⟩ ["Nissa"] with
  | .ok g' => g'.stack.back!.targets == #[Target.player ⟨1⟩]
  | .error _ => false


#guard
  match applyTarget Tests.gandalfEntered ⟨0⟩ [] with
  | .error msg => msg == divideTargetUsage
  | .ok _ => false


#guard
  match applyTarget Tests.proposedQuarrel ⟨0⟩ ["Llanowar Elves", "Grizzly Bears"] with
  | .error msg => msg == sequentialTargetUsage
  | .ok _ => false


#guard
  match applyCast Tests.meagerMealSetup ⟨0⟩
      [toString (Tests.handCardNamed Tests.meagerMealSetup ⟨0⟩
        "Gollum, Silent Slinker").id, "adventure"] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    (g'.object! g'.stack.back!.objectId).name == "Meager Meal" &&
    g'.log.any (fun s => Tests.mentions s "begins casting Meager Meal") &&
    g'.log.any (fun s => Tests.mentions s "must choose a target (CR 601.2c)")
  | .error _ => false


#guard
  match applyTarget Tests.proposedMeagerMeal ⟨0⟩ ["Grizzly Bears"] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.stack.back!.targets ==
      #[Target.permanent (Tests.namedPermanent g' "Grizzly Bears").id] &&
    match applyTarget g' ⟨0⟩ ["Chandra"] with
    | .ok g'' =>
      g''.pending == .activateManaAbilities ⟨0⟩ &&
      g''.stack.back!.targets ==
        #[Target.permanent (Tests.namedPermanent g'' "Grizzly Bears").id,
          Target.player ⟨0⟩]
    | .error _ => false
  | .error _ => false


#guard
  match applyMode Tests.proposedWarg ⟨0⟩ ["nope"] with
  | .error msg => msg == modeUsage
  | .ok _ => false


#guard
  match applyMode Tests.proposedWarg ⟨0⟩ ["1"] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.stack.back!.chosenMode == some 0 &&
    g'.log.any (fun s => Tests.mentions s "chooses mode 1")
  | .error _ => false


#guard
  match applyScry Tests.giftScrying ⟨0⟩ ["keep"] with
  | .error msg => msg == scryUsage
  | .ok _ => false


#guard
  let g := Tests.giftKnownScrying
  let looked := g.scryLookedIds ⟨0⟩ 2
  match looked[0]? with
  | some forest =>
    match applyScry g ⟨0⟩ ["top", toString forest] with
    | .ok g' =>
      (g'.object! (g'.player ⟨0⟩).library.back!).name == "Forest" &&
        (g'.object! (g'.player ⟨0⟩).library[0]!).name == "Llanowar Elves"
    | .error _ => false
  | none => false


#guard
  match applyDiscard Tests.spearMayDiscard ⟨0⟩ ["1", "2"] with
  | .error msg => msg == discardUsage
  | .ok _ => false


#guard
  match applyConniveChoice Tests.struckerMayConnive ⟨0⟩ [] with
  | .ok g' =>
    g'.optionalOnceUsedThisTurn (Tests.namedPermanent g' "Baron Strucker, HYDRA Overlord").id &&
      (g'.player ⟨0⟩).hand.size == (Tests.struckerMayConnive.player ⟨0⟩).hand.size + 1 &&
      g'.log.any (fun s => Tests.mentions s "connives")
  | .error _ => false


#guard
  match applyDecline Tests.proposedMeagerMeal ⟨0⟩ [] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.stack.back!.targets.isEmpty &&
    g'.log.any (fun s => Tests.mentions s "chooses no target")
  | .error _ => false


#guard
  match applyAttach Tests.vowMayAttach ⟨0⟩ ["99999"] with
  | .error msg => msg == "no such object"
  | .ok _ => false


#guard
  let g := Tests.vowMayAttach
  let spear := Tests.namedPermanent g "Ragged Short Spear"
  match applyAttach g ⟨0⟩ [toString spear.id] with
  | .ok g' =>
    g'.pending == .none &&
    (Tests.namedPermanent g' "Ragged Short Spear").attachedTo ==
      some (Tests.namedPermanent g' "Bofur, Reliable Guardian").id &&
    g'.log.any (fun s => Tests.mentions s "attaches to Bofur")
  | .error _ => false


#guard
  match applyAutopay Tests.targetedBolt ⟨0⟩ ["extra"] with
  | .error msg => msg == autopayUsage
  | .ok _ => false


#guard
  match applyAutopay Tests.targetedBolt ⟨0⟩ [] with
  | .ok r =>
    r.commands == #[tapCommand Tests.boltMountain.id (.colored .red), "pay"] &&
      r.game.pending == .none &&
      r.game.proposedSpell.isNone &&
      (r.game.player ⟨0⟩).manaPool.isEmpty &&
      r.game.log.any (fun s => Tests.mentions s "casts Lightning Bolt")
  | .error _ => false


#guard
  let g0 := Tests.weavemasterElfSetup.emptyManaPools
  let elves := Tests.handCardNamed g0 ⟨0⟩ "Llanowar Elves"
  match g0.apply ⟨0⟩ (.cast elves.id) with
  | .error _ => false
  | .ok proposed =>
    let w := Tests.namedPermanent proposed "Woodland Weavemaster"
    match applyAutopay proposed ⟨0⟩ [] with
    | .ok r =>
      r.commands == #[tapCommand w.id (.colored .green), "pay"] &&
        (Tests.namedPermanent r.game "Woodland Weavemaster").status.tapped &&
        r.game.log.any (fun s => Tests.mentions s "casts Llanowar Elves")
    | .error _ => false


#guard
  match applyAutopay Tests.delightedHalflingGrowth ⟨0⟩ [] with
  | .error msg =>
    Tests.mentions msg "cannot pay" &&
      !(Tests.namedPermanent Tests.delightedHalflingGrowth "Delighted Halfling").status.tapped
  | .ok _ => false


#guard
  match applyAutopay Tests.hiddenLairPayingDeathlok ⟨0⟩ [] with
  | .ok r =>
    let lair := Tests.namedPermanent Tests.hiddenLairPayingDeathlok "Hidden Lair"
    r.commands == #[tapCommand lair.id (.colored .black), "pay"] &&
      (Tests.namedPermanent r.game "Hidden Lair").status.tapped &&
      r.game.log.any (fun s => Tests.mentions s "casts Project Deathlok Soldier")
  | .error _ => false


#guard nextTurnPlayer Tests.afterDraw == ⟨1⟩

#guard isPassShortcut "main" ["phase"]

#guard !isPassShortcut "attack" []

#guard isPassShortcutCmd "ignore" []

#guard !reachedPassUntil
  (Tests.afterDraw.record (GameEvent.stepBegan Tests.afterDraw.turnNumber .beginningOfCombat Tests.afterDraw.activePlayer))
  Tests.afterDraw.turnNumber Tests.afterDraw.step .nextDeclareAttackers

#guard
  let goal := passUntilGoalAt Tests.afterDraw ⟨0⟩ .ignore
  let gPost :=
    Tests.afterDraw.record (GameEvent.stepBegan Tests.afterDraw.turnNumber .postcombatMain Tests.afterDraw.activePlayer)
  let gT2 :=
    (Tests.afterDraw.record (GameEvent.turnBegan 2 ⟨1⟩)).record (GameEvent.stepBegan 2 .precombatMain ⟨1⟩)
  let gT3 :=
    (Tests.afterDraw.record (GameEvent.turnBegan 3 ⟨0⟩)).record (GameEvent.stepBegan 3 .precombatMain ⟨0⟩)
  !reachedIgnore Tests.afterDraw goal &&
    reachedIgnore gPost goal &&
    !reachedIgnore gT2 goal &&
    reachedIgnore gT3 goal

#guard isPassSequenceCommand "main" ["phase"]

#guard isPassSequenceAction .pass

#guard shortcutKind? "main" ["phase"] == some (.named .nextMain)

#guard passUntilSkipsAttackers .nextTurnMain

#guard passUntilCommand? Tests.readyToDeclareAttackers false true == some "noattack"

#guard (passUntilGoalCommand? Tests.readyToDeclareAttackers
    (passUntilGoalAt Tests.readyToDeclareAttackers ⟨1⟩
      (.named .nextTurnCombat))).isNone

#guard passUntilGoalCommand? Tests.readyToDeclareAttackers
    (passUntilGoalAt Tests.readyToDeclareAttackers ⟨0⟩ .ignore) ==
  some "noattack"

#guard
  let chandra := passUntilGoalAt Tests.afterDraw ⟨0⟩ (.named .nextMain)
  let kept := interruptPassUntilGoals #[chandra] ⟨1⟩
  kept.isEmpty &&
    (interruptPassUntilGoals #[passUntilGoalAt Tests.afterDraw ⟨0⟩ .ignore] ⟨1⟩).size == 1


#guard
  match Tests.twoBofursSBA.pending with
  | .chooseLegend _ _ ids =>
    match applyInteractiveAsActor Tests.twoBofursSBA "keep" [toString ids[0]!] with
    | .ok g' =>
      (g'.battlefield.filter (·.name == "Bofur, Reliable Guardian")).size == 1 &&
      g'.log.any (fun s => Tests.mentions s "704.5j")
    | .error _ => false
  | _ => false


#guard
  match applyInteractiveAsActor Tests.nissaDraw "pass" [] with
  | .ok g' => g'.hasPriority ⟨0⟩ && g'.actor == some ⟨0⟩
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.paidGuttersnipeBolt "pass" [] with
  | .ok g1 =>
    match applyInteractiveAsActor g1 "pass" [] with
    | .ok g' =>
      (g'.player ⟨1⟩).life == 18 &&
      g'.stack.size == 1 &&
      (g'.object! g'.stack.back!.objectId).name == "Lightning Bolt"
    | .error _ => false
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.titanAttackDeclared "target" ["opponent"] with
  | .ok g' =>
    g'.pending == .none &&
    g'.stack.back!.dividedDamage == #[3]
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.proposedDecree "target"
      [toString Tests.paidBolt.stack.back!.objectId] with
  | .ok g' =>
    g'.stack.back!.targets == #[Target.card Tests.paidBolt.stack.back!.objectId]
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.elkEntered "target" ["Llanowar Elves"] with
  | .ok g' =>
    g'.stack.back!.targets ==
      #[Target.card (Tests.namedGraveyardCard Tests.elkEntered ⟨0⟩ "Llanowar Elves").id]
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.passageReady "activate"
      [toString (Tests.passageSource Tests.passageReady).id] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.log.any (fun s => Tests.mentions s "begins activating Rogue's Passage")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.oliphauntCycleReady "activate"
      [toString (Tests.handCardNamed Tests.oliphauntCycleReady ⟨0⟩ "Oliphaunt").id] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
    g'.log.any (fun s => Tests.mentions s "begins activating Oliphaunt")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.oliphauntAttackDeclared "decline" [] with
  | .error msg => Tests.mentions msg "requires a target"
  | .ok _ => false


#guard
  match applyInteractiveAsActor Tests.ogreVsCrusherAndGoblinReadyToBlock "block" [] with
  | .ok g' =>
    (Tests.namedPermanent g' "Olog-hai Crusher").status.blocking ==
      #[(Tests.namedPermanent g' "Gray Ogre").id]
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.gollumVsTwoBearsReadyToBlock "block" [] with
  | .ok g' =>
    (Tests.namedPermanent g' "Gollum, Silent Slinker").status.blocked &&
      (g'.battlefield.filter (fun o =>
        o.name == "Grizzly Bears" && o.status.blocking ==
          #[(Tests.namedPermanent g' "Gollum, Silent Slinker").id])).size == 2
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.giftScrying "scry" [] with
  | .ok g' => g'.pending == .none && g'.hasPriority ⟨0⟩
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.vowMayAttach "attach"
      [toString (Tests.namedPermanent Tests.vowMayAttach "Ragged Short Spear").id] with
  | .ok g' =>
    g'.pending == .none &&
    g'.hasPriority ⟨0⟩ &&
    (Tests.namedPermanent g' "Ragged Short Spear").attachedTo ==
      some (Tests.namedPermanent g' "Bofur, Reliable Guardian").id &&
    g'.log.any (fun s => Tests.mentions s "attaches to Bofur")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.guideScrying "scry" [] with
  | .ok g' =>
    g'.pending == .none && g'.hasPriority ⟨0⟩ &&
      g'.battlefield.any (fun o => o.name == "Galadhrim Guide")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.visionaryKnownLib "pass" [] with
  | .ok g1 =>
    match applyInteractiveAsActor g1 "pass" [] with
    | .ok g' =>
      g'.stack.isEmpty &&
      g'.log.any (fun s => Tests.mentions s "draws Forest") &&
      (g'.handObjects ⟨0⟩).any (fun o => o.name == "Forest")
    | .error _ => false
  | .error _ => false


#guard
  let g := Tests.weavemasterReady
  let w := Tests.namedPermanent g "Woodland Weavemaster"
  match applyTap g ⟨0⟩ [toString w.id, "W"] with
  | .ok g' =>
    (g'.player ⟨0⟩).manaPool.elfWhite == 1 &&
      (g'.player ⟨0⟩).manaPool.green == 0
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.weavemasterAttackDeclared "pass" [] with
  | .ok g' =>
    !(Tests.namedPermanent g' "Woodland Weavemaster").status.tapped &&
      (Tests.namedPermanent g' "Woodland Weavemaster").status.attacking
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.proposedWarg "mode" ["1"] with
  | .ok g' =>
    g'.pending == .chooseTargets ⟨0⟩ &&
    g'.stack.back!.chosenMode == some 0
  | .error _ => false


#guard
  let g := Tests.giftKnownScrying
  let looked := g.scryLookedIds ⟨0⟩ 2
  match looked[0]?, looked[1]? with
  | some forest, some elves =>
    match applyInteractiveAsActor g "scry" ["top", toString elves, toString forest] with
    | .ok g' => (g'.object! (g'.player ⟨0⟩).library.back!).name == "Forest"
    | .error _ => false
  | _, _ => false


#guard
  match applyLoggedAction Tests.drawnHands "keep" [] "keep" with
  | .ok (_, cmds) => cmds == #["keep"]
  | .error _ => false


#guard
  match applyMainPhase Tests.afterDraw ⟨0⟩ ["phase", "now"] with
  | .error msg => msg == mainPhaseUsage
  | .ok _ => false


#guard
  match applyLoggedAction Tests.readyToDeclareAttackers "your" ["turn"] "your turn" with
  | .ok (g', cmds) =>
    cmds == #["noattack", "pass"] &&
      g'.step == .declareAttackers &&
      g'.turnNumber == 1 &&
      g'.activePlayer == ⟨0⟩ &&
      g'.hasPriority ⟨1⟩ &&
      (goalsAfterCommand Tests.readyToDeclareAttackers g' ⟨0⟩ "your" ["turn"] #[]).size == 1
  | .error _ => false


#guard
  match applyLoggedAction Tests.afterDraw "attack" ["step"] "attack step" with
  | .ok (g', cmds) =>
    cmds == #["pass"] &&
      !cmds.contains "attack step" &&
      g'.step == .precombatMain &&
      g'.turnNumber == 1 &&
      g'.activePlayer == ⟨0⟩ &&
      g'.hasPriority ⟨1⟩ &&
      (goalsAfterCommand Tests.afterDraw g' ⟨0⟩ "attack" ["step"] #[]).size == 1
  | .error _ => false


#guard
  match applyLoggedAction Tests.afterDraw "your" ["turn"] "your turn" with
  | .ok (g', cmds) =>
    cmds == #["pass"] &&
      !cmds.contains "your turn" &&
      g'.step == .precombatMain &&
      g'.turnNumber == 1 &&
      g'.activePlayer == ⟨0⟩ &&
      g'.hasPriority ⟨1⟩ &&
      (goalsAfterCommand Tests.afterDraw g' ⟨0⟩ "your" ["turn"] #[]).size == 1
  | .error _ => false


#guard
  match applyIgnore Tests.afterDraw ⟨0⟩ ["now"] with
  | .error msg => msg == ignoreUsage
  | .ok _ => false


#guard
  match applyInteractiveAsActor Tests.norandomOpening "shuffle" [] with
  | .ok g1 =>
    match applyInteractiveAsActor g1 "shuffle" [] with
    | .ok g2 =>
      g2.pending == .declareMulligan ⟨0⟩ &&
        (g2.player ⟨0⟩).hand.size == 7 &&
        (g2.player ⟨1⟩).hand.size == 7
    | .error _ => false
  | .error _ => false


#guard isFlagLine "--name Elspeth --deck white"

#guard commandsFromLines #["keep", "pass"] == ["keep", "pass"]

#guard commandsFromLines #["--visible", "keep", "pass"] == ["keep", "pass"]

#guard (inputScriptFromLines #["keep", "--visible", "pass"]).flags == ["--visible"]

#guard flagTokens ["--seed 42", "--visible"] == ["--seed", "42", "--visible"]

#guard sameInputOutput (some "session.txt") (some "session.txt")

#guard !sameInputOutput none none


#guard !shouldWriteInputFlags false []

#guard shouldRecordCommand true false

#guard isNonStateCommand "exit"

#guard !isNonStateCommand "pass"

#guard isCheckSkipCommand "visible"

#guard
  match takeStartingPlayer demoSeats true 0 ["first Chandra", "keep"] with
  | .ok (0, ["keep"]) => true
  | _ => false


#guard
  match replayCompleteGame Tests.started ["concede"] with
  | .ok g' =>
    match g'.result with
    | some (.won p) => p == ⟨1⟩
    | _ => false
  | .error _ => false


#guard
  match replayCompleteGame Tests.started ["concede", "pass"] with
  | .error msg => msg == "Unused command after the game ended: pass"
  | .ok _ => false


#guard
  match replayCompleteGame Tests.afterDraw ["your turn", "pass", "concede"] with
  | .ok g' =>
    g'.over &&
      g'.log.any (fun s => Tests.mentions s "beginning of combat") &&
      match g'.result with
      | some (.won p) => p == ⟨0⟩
      | _ => false
  | .error _ => false


#guard
  match replayCompleteGame Tests.afterDraw ["ignore", "concede"] with
  | .ok g' =>
    match g'.result with
    | some (.won p) => p == ⟨0⟩ && g'.log.any (fun s => Tests.mentions s "Nissa concedes")
    | _ => false
  | .error _ => false


#guard
  let g0 := passBoth (skipTo Tests.ogreVsBears .precombatMain 80)
  match applyLoggedAction g0 "main" ["phase"] "main phase" with
  | .ok (g1, cmds) =>
    cmds == #["pass"] &&
      g1.step == .beginningOfCombat &&
      g1.hasPriority ⟨1⟩ &&
      (goalsAfterCommand g0 g1 ⟨0⟩ "main" ["phase"] #[]).size == 1 &&
      match replayCompleteGame g0 ["main phase", "pass", "concede"] with
      | .ok g' =>
        g'.over && g'.log.any (fun s => Tests.mentions s "does not attack") &&
          match g'.result with
          | some (.won p) => p == ⟨0⟩
          | _ => false
      | .error _ => false
  | .error _ => false

-- Chandra's `main phase` after declaring attackers only passes for her;
-- Nissa still has priority. Nissa's `main phase` can then accept empty
-- combat and both shortcuts resume to postcombat.

#guard
  match applyLoggedAction Tests.readyToDeclareBlockers "main" ["phase"] "main phase" with
  | .error msg => msg == "A player must take an action other than pass"
  | .ok _ => false


#guard describeCheckResult Tests.started == "Game is not complete"


#guard shouldWriteOutput false true true "pass"

#guard !shouldWriteOutput false false true "exit"

#guard !shouldWriteOutput false false false "first"

#guard !shouldAutoPay Tests.started []

#guard shouldAutoPay Tests.proposedHunter []

#guard
  let g := Tests.addUntappedLand Tests.targetedBolt Catalog.forest
  shouldAutoPay g []

#guard
  match autoPayStep? Tests.targetedBolt [], applyAutopay Tests.targetedBolt ⟨0⟩ [] with
  | some (.ok (g', cmds)), .ok r =>
    cmds == r.commands && g'.pending == .none &&
      cmds == #[tapCommand Tests.boltMountain.id (.colored .red), "pay"] &&
      g'.log.any (fun s => Tests.mentions s "casts Lightning Bolt")
  | _, _ => false

#guard !shouldAutoPass
  (Tests.started.record (GameEvent.stepBegan Tests.started.turnNumber .precombatMain Tests.started.activePlayer)) []

#guard !shouldAutoNoAttack Tests.readyToDeclareAttackers []


#guard shouldAutoNoBlock Tests.gollumVsOneBearReadyToBlock []


#guard !shouldAutoTarget Tests.proposedPassage []

-- Galion's trigger chooses "up to one other target creature you control" (CR 115.1c),
-- so `soleLegalTarget?` must not auto-target it even when only one creature is legal.
#guard !shouldAutoTarget Tests.galionAttackDeclared []

#guard
  let tid := (Tests.namedPermanent Tests.proposedSmite "Grizzly Bears").id
  soleLegalTarget? Tests.proposedSmite == some (Target.permanent tid) &&
    targetCommand Tests.proposedSmite ⟨0⟩ (Target.permanent tid) == s!"target {tid}"

#guard
  let tid := (Tests.namedPermanent Tests.proposedSmite "Grizzly Bears").id
  match autoTargetStep? Tests.proposedSmite [] with
  | some (.ok (g', cmd)) =>
    cmd == s!"target {tid}" &&
      g'.stack.back!.targets == #[Target.permanent tid] &&
      g'.log.any (fun s => Tests.mentions s "chooses Grizzly Bears as a target (CR 601.2c)")
  | _ => false

#guard
  match parseWelcomeDeck "U" with
  | .ok .blue => true
  | _ => false


#guard looksLikeDeckFile "./red"

#guard
  match parseDemoDeck "decks/nissa.txt" with
  | .ok (.file "decks/nissa.txt") => true
  | _ => false


#guard
  match parseArgs ["--interactive", "--visible"] with
  | .ok opt => opt.interactive && !opt.multiplayer && opt.playerView
  | _ => false


#guard
  match parseArgs ["--interactive", "--multiplayer"] with
  | .ok opt => opt.interactive && opt.multiplayer
  | _ => false


#guard
  match parseArgs ["--interactive", "--input", "opening.txt"] with
  | .ok opt => opt.interactive && !opt.multiplayer && opt.inputFile == some "opening.txt"
  | _ => false


#guard
  match parseArgs ["--norandom"] with
  | .ok opt => opt.norandom && !opt.interactive
  | _ => false


#guard
  match parseArgs ["--interactive", "--constructed"] with
  | .ok opt => opt.constructed && opt.interactive
  | _ => false


#guard (demoConfig 1).format == .limited

#guard
  match Start.start {
      seats := #[
        { name := "Alice", deck := Catalog.copies 60 Catalog.mountain },
        { name := "Bob", deck := Catalog.copies 60 Catalog.forest }
      ]
      format := demoFormat true
      seed := 1
      startingPlayer := some 0 } with
  | .ok g => g.format == .constructed
  | .error _ => false


#guard
  match parseArgs ["--check"] with
  | .error msg => msg == "--check requires --input"
  | .ok _ => false


#guard
  match parseArgsWithFlags ["--check", "--input", "foo.txt"] ["--multiplayer"] with
  | .ok opt => opt.check && opt.multiplayer
  | _ => false


#guard
  match parseArgs ["--check", "--input", "foo.txt"] with
  | .ok opt =>
    match checkCompleteGame opt demoSeats ["first Chandra", "keep", "keep"] with
    | .error msg => msg == "Game is not complete"
    | .ok _ => false
  | _ => false


#guard
  match parseArgs ["--interactive", "--output", "session.txt"] with
  | .ok opt => opt.interactive && !opt.multiplayer && opt.outputFile == some "session.txt"
  | _ => false


#guard
  match parseArgs ["--multiplayer", "--input", "session.txt", "--output", "session.txt"] with
  | .ok opt =>
    opt.interactive && opt.multiplayer &&
    sameInputOutput opt.inputFile opt.outputFile
  | _ => false


#guard
  match parseArgs ["--interactive", "--output", "--visible"] with
  | .error msg => msg == "Missing output file path"
  | .ok _ => false


#guard
  match parseArgs ["--name", "Nissa", "--deck", "green", "--name", "Chandra", "--deck", "r"] with
  | .ok opt =>
    opt.players.size == 2 &&
    opt.players[0]!.name == "Nissa" && opt.players[0]!.deck == .welcome .green &&
    opt.players[1]!.name == "Chandra" && opt.players[1]!.deck == .welcome .red
  | _ => false


#guard
  match parseArgs [
      "--name", "Alice", "--deck", "alice.txt",
      "--name", "Bob", "--deck", "red"] with
  | .ok opt =>
    opt.players[0]!.name == "Alice" && opt.players[0]!.deck == .file "alice.txt" &&
    opt.players[1]!.name == "Bob" && opt.players[1]!.deck == .welcome .red
  | _ => false


#guard
  match parseArgs ["--deck"] with
  | .error msg => msg == "Missing deck color, built-in deck ID, or deck list file"
  | .ok _ => false


#guard
  match parseArgs ["--name", "Elspeth", "--name", "Jace", "--deck", "white"] with
  | .error msg =>
    msg == "--name and --deck must be given the same number of times (got 2 names and 1 decks)"
  | .ok _ => false


#guard
  match parseArgs ["--decides", "chandra"] with
  | .ok opt => opt.decides == some 0
  | _ => false


#guard
  match parseArgs [
      "--decides", "Liliana",
      "--name", "Elspeth", "--name", "Jace", "--name", "Liliana",
      "--deck", "W", "--deck", "U", "--deck", "B"] with
  | .ok opt => opt.players == elspethJaceLiliana && opt.decides == some 2
  | _ => false


#guard
  match parseArgs ["--decides", "--seed", "1"] with
  | .error msg => msg == "Missing player name for --decides"
  | .ok _ => false


#guard
  match parseArgsWithFlags
      ["--interactive", "--seed", "99", "--input", "opening.txt"] ["--seed 42"] with
  | .ok opt => opt.seed == 42
  | _ => false


#guard
  match parseArgsWithFlags ["--input", "opening.txt"] [] with
  | .error msg => msg == "--input requires --interactive or --multiplayer"
  | .ok _ => false


#guard
  match parseArgsWithFlags
      ["--interactive", "--input", "opening.txt"] ["--decides Nissa"] with
  | .ok opt => opt.decides == some 1
  | _ => false


#guard ((helpChooseDecider defaultDemoPlayers).splitOn "decides").length > 1
end MtgDemoCheck3

/-! ## Consolidated from `Check4.lean` -/

namespace MtgDemoCheck4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo.Render

#guard !isPassSequenceCommand "cast" ["3"]

#guard isPassSequenceAction (.declareBlockers #[])

#guard (shortcutKind? "cast" ["3"]).isNone

#guard !passUntilSkipsAttackers .nextDeclareAttackers

#guard passUntilGoalCommand? Tests.readyToDeclareAttackers
    (passUntilGoalAt Tests.readyToDeclareAttackers ⟨0⟩ (.named .nextTurnCombat)) ==
  some "noattack"

#guard (passUntilGoalCommand? Tests.readyToDeclareAttackers
    (passUntilGoalAt Tests.readyToDeclareAttackers ⟨1⟩
      (.named .nextTurnMain))).isNone

#guard (passUntilGoalCommand? Tests.readyToDeclareAttackers
    (passUntilGoalAt Tests.readyToDeclareAttackers ⟨1⟩
      (.named .nextDeclareAttackers))).isNone

#guard
  match applyKeep Tests.drawnHands ⟨0⟩ ["1"] with
  | .error msg => msg == keepUsage
  | .ok _ => false


#guard
  match Tests.twoAttercopsLandPending.pending with
  | .chooseTriggerToStack _ =>
    let ids := Tests.twoAttercopsLandPending.defaultTriggerSourceIds ⟨0⟩
    match applyInteractiveAsActor Tests.twoAttercopsLandPending "stack"
        [toString ids[0]!, toString ids[1]!] with
    | .ok g' =>
      g'.stack.size == 2 && g'.waitingTriggers.isEmpty &&
        g'.log.any (fun s => Tests.mentions s "CR 603.3b")
    | .error _ => false
  | _ => false


#guard
  match applyInteractiveAsActor Tests.proposedBolt "target" ["opponent"] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
    g'.stack.back!.targets == #[Target.player ⟨1⟩]
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.gandalfEntered "target" ["opponent"] with
  | .ok g' =>
    g'.pending == .none &&
    g'.stack.back!.dividedDamage == #[3]
  | .error _ => false


#guard
  match applyTarget Tests.proposedDecree ⟨1⟩
      [toString Tests.paidBolt.stack.back!.objectId] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨1⟩ &&
    g'.stack.back!.targets == #[Target.card Tests.paidBolt.stack.back!.objectId] &&
    g'.log.any (fun s => Tests.mentions s "chooses Lightning Bolt as a target (CR 601.2c)")
  | .error _ => false


#guard
  match applyTarget Tests.elkEntered ⟨0⟩ ["Llanowar Elves"] with
  | .ok g' =>
    g'.stack.back!.targets ==
      #[Target.card (Tests.namedGraveyardCard Tests.elkEntered ⟨0⟩ "Llanowar Elves").id]
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.elkAttackDeclared "target" ["Llanowar Elves"] with
  | .ok g' =>
    g'.pending == .none &&
    g'.stack.back!.targets ==
      #[Target.card (Tests.namedGraveyardCard Tests.elkAttackDeclared ⟨0⟩ "Llanowar Elves").id]
  | .error _ => false


#guard
  let g := Tests.dunedainReady
  let blade := Tests.namedPermanent g "Dúnedain Blade"
  let bears := Tests.namedPermanent g "Grizzly Bears"
  match applyActivate g ⟨0⟩ [toString blade.id, "2"] with
  | .error _ => false
  | .ok g' =>
    match applyTarget g' ⟨0⟩ [toString bears.id] with
    | .ok g'' =>
      g''.pending == .activateManaAbilities ⟨0⟩ &&
      g''.log.any (fun s => Tests.mentions s "begins activating Dúnedain Blade")
    | .error _ => false


#guard
  match applyInteractiveAsActor Tests.galionAttackDeclared "decline" [] with
  | .ok g' =>
    g'.pending == .none &&
    g'.hasPriority ⟨0⟩ &&
    g'.stack.back!.targets.isEmpty &&
    g'.stack.back!.targetsAnnounced &&
    g'.log.any (fun s => Tests.mentions s "chooses no target")
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.readyToDeclareBlockers "block" [] with
  | .ok g' =>
    (Tests.namedPermanent g' "Grizzly Bears").status.blocking ==
      #[(Tests.namedPermanent g' "Gray Ogre").id]
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.gollumVsOneBearReadyToBlock "block" [] with
  | .ok g' =>
    (Tests.namedPermanent g' "Grizzly Bears").status.blocking.isEmpty &&
      !(Tests.namedPermanent g' "Gollum, Silent Slinker").status.blocked
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.gollumAndOgreVsOneBearReadyToBlock "block" [] with
  | .ok g' =>
    (Tests.namedPermanent g' "Grizzly Bears").status.blocking ==
      #[(Tests.namedPermanent g' "Gray Ogre").id] &&
      !(Tests.namedPermanent g' "Gollum, Silent Slinker").status.blocked
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.struckerMayConnive "connive" [] with
  | .ok g' =>
    g'.optionalOnceUsedThisTurn (Tests.namedPermanent g' "Baron Strucker, HYDRA Overlord").id &&
      g'.log.any (fun s => Tests.mentions s "connives")
  | .error _ => false


#guard
  let g := Tests.spearKnownMayDiscard
  let forest := Tests.handCardNamed g ⟨0⟩ "Forest"
  match applyInteractiveAsActor g "discard" [toString forest.id] with
  | .ok g' =>
    g'.pending == .none &&
    g'.log.any (fun s => Tests.mentions s "discards Forest")
  | .error _ => false


#guard
  let g := Tests.lookoutKnownScrying
  let looked := g.scryLookedIds ⟨0⟩ 1
  match looked[0]? with
  | some forest =>
    match applyInteractiveAsActor g "scry" ["bottom", toString forest] with
    | .ok g' =>
      (g'.object! (g'.player ⟨0⟩).library[0]!).name == "Forest" &&
        g'.log.any (fun s => Tests.mentions s "puts Forest on the bottom")
    | .error _ => false
  | none => false


/-- Surveil 2 with Grizzly Bears on top of Hill Giant. -/
def surveilBearsGiant : Game :=
  let g := Tests.addToLibraryTop Tests.afterDraw hillGiant ⟨0⟩
  let g := Tests.addToLibraryTop g grizzlyBears ⟨0⟩
  g.beginSurveil ⟨0⟩ 2

def surveilCommand (args : List String) : Except String Game :=
  applyInteractiveAsActor surveilBearsGiant "surveil" args

def surveilIdNamed (name : String) : String :=
  match (surveilBearsGiant.scryLookedIds ⟨0⟩ 2).find?
      (fun id => (surveilBearsGiant.object! id).name == name) with
  | some id => toString id
  | none => "?"

def libraryTopName (g : Game) : String :=
  match (g.player ⟨0⟩).library.back? with
  | some id => (g.object! id).name
  | none => ""

def graveyardHas (g : Game) (name : String) : Bool :=
  (g.player ⟨0⟩).graveyard.any (fun id => (g.object! id).name == name)

#guard surveilBearsGiant.pending == .surveil ⟨0⟩ 2

#guard
  match surveilCommand [] with
  | .ok g => g.pending == .none && libraryTopName g == "Grizzly Bears" &&
      !graveyardHas g "Grizzly Bears" && !graveyardHas g "Hill Giant"
  | .error _ => false

#guard
  match surveilCommand ["graveyard", surveilIdNamed "Grizzly Bears"] with
  | .ok g => g.pending == .none && libraryTopName g == "Hill Giant" &&
      graveyardHas g "Grizzly Bears" &&
      g.log.any (fun s => Tests.mentions s "puts Grizzly Bears into their graveyard (surveil)")
  | .error _ => false

#guard
  match surveilCommand ["top", surveilIdNamed "Hill Giant"] with
  | .ok g => libraryTopName g == "Hill Giant" && graveyardHas g "Grizzly Bears"
  | .error _ => false

#guard
  match surveilCommand ["top", surveilIdNamed "Grizzly Bears", surveilIdNamed "Hill Giant",
      "graveyard"] with
  | .ok g => libraryTopName g == "Hill Giant" && !graveyardHas g "Grizzly Bears"
  | .error _ => false

#guard
  match surveilCommand ["graveyard", surveilIdNamed "Hill Giant",
      surveilIdNamed "Grizzly Bears"] with
  | .ok g =>
    (g.player ⟨0⟩).graveyard.toList.map (fun id => (g.object! id).name) ==
      ["Hill Giant", "Grizzly Bears"]
  | .error _ => false

#guard
  match surveilCommand ["bottom", surveilIdNamed "Hill Giant"] with
  | .error e => e == surveilUsage
  | .ok _ => false

#guard
  match applyInteractiveAsActor surveilBearsGiant "scry" [] with
  | .error e => Tests.mentions e "use surveil"
  | .ok _ => false

#guard
  match applyInteractiveAsActor Tests.lookoutKnownScrying "surveil" [] with
  | .error e => Tests.mentions e "use scry"
  | .ok _ => false

#guard
  match applyInteractiveAsActor Tests.afterDraw "surveil" [] with
  | .error e => Tests.mentions e "Not time to surveil"
  | .ok _ => false

#guard (header surveilBearsGiant).contains "[surveil 2 ("
#guard
  match scryLookBlock surveilBearsGiant with
  | some b => b.startsWith "Surveil (top last):" && (b.splitOn "Grizzly Bears").length == 2
  | none => false
#guard scryLookBlock surveilBearsGiant (some ⟨1⟩) == some s!"{(surveilBearsGiant.player ⟨0⟩).name} is surveilling 2"

/-- Fateseal 2 on opponent's library with Grizzly Bears on top of Hill Giant (CR 701.29a). -/
def fatesealBearsGiant : Game :=
  let g := Tests.addToLibraryTop (Tests.addToLibraryTop Tests.afterDraw Catalog.hillGiant ⟨1⟩) Catalog.grizzlyBears ⟨1⟩
  g.beginFateseal ⟨0⟩ 2

def fatesealCommand (args : List String) : Except String Game :=
  applyInteractiveAsActor fatesealBearsGiant "fateseal" args

def fatesealIdNamed (name : String) : String :=
  match (fatesealBearsGiant.scryLookedIds ⟨1⟩ 2).find?
      (fun id => (fatesealBearsGiant.object! id).name == name) with
  | some id => toString id
  | none => ""

#guard fatesealBearsGiant.pending == .fateseal ⟨0⟩ ⟨1⟩ 2 2
#guard ((helpInteractive false).splitOn "fateseal top").length > 1
#guard ((helpInteractive false).splitOn "fateseal bottom").length > 1
#guard
  match fatesealCommand [] with
  | .ok g => g.pending == .none && (g.scryLookedIds ⟨1⟩ 2).map (fun id => (g.object! id).name) == #["Hill Giant", "Grizzly Bears"]
  | .error _ => false
#guard
  match fatesealCommand ["bottom", fatesealIdNamed "Grizzly Bears"] with
  | .ok g =>
    g.pending == .none &&
    (g.scryLookedIds ⟨1⟩ 1).map (fun id => (g.object! id).name) == #["Hill Giant"] &&
    ((g.player ⟨1⟩).library[0]?.map (fun id => (g.object! id).name)) == some "Grizzly Bears"
  | .error _ => false
#guard
  match fatesealCommand ["top", fatesealIdNamed "Grizzly Bears", "bottom", fatesealIdNamed "Hill Giant"] with
  | .ok g =>
    g.pending == .none &&
    (g.scryLookedIds ⟨1⟩ 1).map (fun id => (g.object! id).name) == #["Grizzly Bears"] &&
    ((g.player ⟨1⟩).library[0]?.map (fun id => (g.object! id).name)) == some "Hill Giant"
  | .error _ => false
#guard
  match fatesealCommand ["graveyard", fatesealIdNamed "Hill Giant"] with
  | .error e => e == fatesealUsage
  | .ok _ => false
#guard
  match applyInteractiveAsActor fatesealBearsGiant "scry" [] with
  | .error e => Tests.mentions e "use fateseal"
  | .ok _ => false
#guard
  match applyInteractiveAsActor fatesealBearsGiant "surveil" [] with
  | .error e => Tests.mentions e "use fateseal"
  | .ok _ => false
#guard
  match applyInteractiveAsActor Tests.afterDraw "fateseal" [] with
  | .error e => Tests.mentions e "Not time to fateseal"
  | .ok _ => false
#guard (header fatesealBearsGiant).contains "[fateseal 2 ("

-- CR 701.56a: Time travel CLI command (`timetravel`), help text, and prompt header rendering.
#guard ((helpInteractive false).splitOn "timetravel [add").length > 1
#guard
  let (g0, permObj) := Tests.afterDraw.allocObject Catalog.grizzlyBears ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { counters := #[(CounterKind.time, 2)] })
  let (g0, perm2Obj) := g0.allocObject Catalog.hillGiant ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { counters := #[(CounterKind.time, 2)] })
  let gTt := g0.continueTimeTravel ⟨0⟩ 2 none
  let hdrOk := (header gTt).contains "[time travel (2 more, CR 701.56,"
  let emptyOk :=
    match applyInteractiveAsActor gTt "timetravel" [] with
    | .ok g1 => g1.pending == .chooseTimeTravel ⟨0⟩ 1 && (g1.object! permObj.id).status.time == 2
    | .error _ => false
  let addRemOk :=
    match applyInteractiveAsActor gTt "timetravel" ["add", toString permObj.id, "remove", toString perm2Obj.id] with
    | .ok g1 =>
      g1.pending == .chooseTimeTravel ⟨0⟩ 1 &&
      (g1.object! permObj.id).status.time == 3 &&
      (g1.object! perm2Obj.id).status.time == 1
    | .error _ => false
  let remAddOk :=
    match applyInteractiveAsActor gTt "timetravel" ["remove", toString permObj.id, "add", toString perm2Obj.id] with
    | .ok g1 =>
      g1.pending == .chooseTimeTravel ⟨0⟩ 1 &&
      (g1.object! permObj.id).status.time == 1 &&
      (g1.object! perm2Obj.id).status.time == 3
    | .error _ => false
  let badUsageOk :=
    match applyInteractiveAsActor gTt "timetravel" ["top", toString permObj.id] with
    | .error e => e == timeTravelUsage
    | .ok _ => false
  let notTimeOk :=
    match applyInteractiveAsActor Tests.afterDraw "timetravel" [] with
    | .error e => Tests.mentions e "Not time to time travel"
    | .ok _ => false
  hdrOk && emptyOk && addRemOk && remAddOk && badUsageOk && notTimeOk
#guard
  match scryLookBlock fatesealBearsGiant (some ⟨0⟩) with
  | some b => b.startsWith "Fateseal (top last):" && (b.splitOn "Grizzly Bears").length == 2
  | none => false
#guard
  match scryLookBlock fatesealBearsGiant (some ⟨1⟩) with
  | some b => Tests.mentions b "is fatesealing 2" && !Tests.mentions b "Grizzly Bears"
  | none => false
-- CR 724.4 & CR 724.5: When P0 controls P1 during P1's fateseal/scry/surveil,
-- rejecting P1 names the controlling player P0, P0 can submit the look, and under
-- CR 724.4 both P0 (controller) and P1 (controlled player) see the looked-at cards.
#guard
  let gCtrlBase :=
    (Tests.addToLibraryTop (Tests.addToLibraryTop Tests.afterDraw Catalog.hillGiant ⟨0⟩) Catalog.grizzlyBears ⟨0⟩).createEffect
      (.playerControl ⟨0⟩ ⟨1⟩)
  let expected :=
    s!"{(gCtrlBase.player ⟨0⟩).name} controls {(gCtrlBase.player ⟨1⟩).name} and makes their choices (CR 724.5)"
  let gCtrlFs := gCtrlBase.beginFateseal ⟨1⟩ 2
  let gCtrlScry := gCtrlBase.beginScry ⟨1⟩ 2
  let gCtrlSurv := gCtrlBase.beginSurveil ⟨1⟩ 2
  let fsRejOk :=
    match applyFateseal gCtrlFs ⟨1⟩ [] with
    | .error e => e == expected
    | .ok _ => false
  let fsAllowOk :=
    match applyFateseal gCtrlFs ⟨0⟩ [] with
    | .ok gDone => gDone.pending == .none
    | .error _ => false
  let scryRejOk :=
    match applyScry gCtrlScry ⟨1⟩ [] with
    | .error e => e == expected
    | .ok _ => false
  let scryAllowOk :=
    match applyScry gCtrlScry ⟨0⟩ [] with
    | .ok gDone => gDone.pending == .none
    | .error _ => false
  let survRejOk :=
    match applySurveil gCtrlSurv ⟨1⟩ [] with
    | .error e => e == expected
    | .ok _ => false
  let survAllowOk :=
    match applySurveil gCtrlSurv ⟨0⟩ [] with
    | .ok gDone => gDone.pending == .none
    | .error _ => false
  -- CR 724.4 visibility: controller P0 AND controlled player P1 both see the cards
  let visCtrlFsOk :=
    canSeeScry gCtrlFs (some ⟨0⟩) ⟨1⟩ &&
    canSeeScry gCtrlFs (some ⟨1⟩) ⟨1⟩ &&
    (match scryLookBlock gCtrlFs (some ⟨0⟩) with
     | some b => b.startsWith "Fateseal (top last):" && Tests.mentions b "Grizzly Bears"
     | none => false) &&
    (match scryLookBlock gCtrlFs (some ⟨1⟩) with
     | some b => b.startsWith "Fateseal (top last):" && Tests.mentions b "Grizzly Bears"
     | none => false) &&
    (match scryLookSection gCtrlFs (gCtrlFs.player ⟨1⟩) (some ⟨0⟩) with
     | some s => Tests.mentions s "Grizzly Bears" && !Tests.mentions s "(hidden)"
     | none => false) &&
    Tests.mentions (zoneBlock gCtrlFs (.library ⟨0⟩) (some ⟨0⟩)) "Grizzly Bears"
  let visCtrlScrySurvOk :=
    (match scryLookBlock gCtrlScry (some ⟨0⟩) with
     | some b => b.startsWith "Scry (top last):"
     | none => false) &&
    (match scryLookBlock gCtrlSurv (some ⟨0⟩) with
     | some b => b.startsWith "Surveil (top last):"
     | none => false)
  let visZonePrivacyOk :=
    Tests.mentions (zoneBlock fatesealBearsGiant (.library ⟨1⟩) (some ⟨0⟩)) "Grizzly Bears" &&
    !Tests.mentions (zoneBlock fatesealBearsGiant (.library ⟨1⟩) (some ⟨1⟩)) "Grizzly Bears" &&
    !Tests.mentions (zoneBlock fatesealBearsGiant (.library ⟨0⟩) (some ⟨0⟩)) "Grizzly Bears"
  -- CR 701.29a / 401.2 / 724.4 resolution log redaction via `newLog`:
  -- 1) Uncontrolled 2P fateseal: acting player (Chandra) and omniscient view keep card names;
  --    fatesealed library owner (Nissa) sees redacted lines without card names.
  let logPrivacy2pOk :=
    let startIdx := fatesealBearsGiant.log.size
    match fatesealCommand ["top", fatesealIdNamed "Grizzly Bears", "bottom", fatesealIdNamed "Hill Giant"] with
    | .ok gDone =>
      let omni := newLog gDone startIdx none
      let p0View := newLog gDone startIdx (some ⟨0⟩)
      let p1View := newLog gDone startIdx (some ⟨1⟩)
      omni.contains "Chandra puts Hill Giant on the bottom of Nissa's library" &&
      omni.contains "Chandra puts Grizzly Bears on top of Nissa's library" &&
      p0View.contains "Chandra puts Hill Giant on the bottom of Nissa's library" &&
      p0View.contains "Chandra puts Grizzly Bears on top of Nissa's library" &&
      p1View.contains "Chandra puts a card on the bottom of Nissa's library" &&
      p1View.contains "Chandra puts a card on top of Nissa's library" &&
      !p1View.any (fun s => Tests.mentions s "Grizzly Bears" || Tests.mentions s "Hill Giant")
    | .error _ => false
  -- 2) Controlled 3P fateseal & scry (Chandra controls Nissa; Nissa fateseals Liliana / scries):
  --    both Nissa and Chandra (CR 724.4 controller) keep card names, while Liliana sees redacted lines.
  let logPrivacy3pCtrlOk :=
    let g3Base :=
      (Tests.addToLibraryTop
        (Tests.addToLibraryTop
          (Tests.addToLibraryTop
            (Tests.addToLibraryTop Tests.threeReadyToAttack Catalog.hillGiant ⟨2⟩)
            Catalog.grizzlyBears ⟨2⟩)
          Catalog.hillGiant ⟨1⟩)
        Catalog.grizzlyBears ⟨1⟩).createEffect (.playerControl ⟨0⟩ ⟨1⟩)
    let g3Fs := g3Base.beginFatesealWithOpponent ⟨1⟩ ⟨2⟩ 2
    let fsIds := g3Fs.scryLookedIds ⟨2⟩ 2
    let fsBear := (fsIds.find? (fun id => (g3Fs.object! id).name == "Grizzly Bears")).getD ⟨0⟩
    let fsGiant := (fsIds.find? (fun id => (g3Fs.object! id).name == "Hill Giant")).getD ⟨0⟩
    let fsStart := g3Fs.log.size
    let fs3Ok :=
      match applyFateseal g3Fs ⟨0⟩ ["top", toString fsBear, "bottom", toString fsGiant] with
      | .ok gDone =>
        let p0View := newLog gDone fsStart (some ⟨0⟩)
        let p1View := newLog gDone fsStart (some ⟨1⟩)
        let p2View := newLog gDone fsStart (some ⟨2⟩)
        p0View.contains "Nissa puts Hill Giant on the bottom of Liliana's library" &&
        p0View.contains "Nissa puts Grizzly Bears on top of Liliana's library" &&
        p1View.contains "Nissa puts Hill Giant on the bottom of Liliana's library" &&
        p1View.contains "Nissa puts Grizzly Bears on top of Liliana's library" &&
        p2View.contains "Nissa puts a card on the bottom of Liliana's library" &&
        p2View.contains "Nissa puts a card on top of Liliana's library" &&
        !p2View.any (fun s => Tests.mentions s "Grizzly Bears" || Tests.mentions s "Hill Giant")
      | .error _ => false
    let g3Scry := g3Base.beginScry ⟨1⟩ 2
    let scryIds := g3Scry.scryLookedIds ⟨1⟩ 2
    let scryBear := (scryIds.find? (fun id => (g3Scry.object! id).name == "Grizzly Bears")).getD ⟨0⟩
    let scryGiant := (scryIds.find? (fun id => (g3Scry.object! id).name == "Hill Giant")).getD ⟨0⟩
    let scryStart := g3Scry.log.size
    let scry3Ok :=
      match applyScry g3Scry ⟨0⟩ ["top", toString scryBear, "bottom", toString scryGiant] with
      | .ok gDone =>
        let p0View := newLog gDone scryStart (some ⟨0⟩)
        let p1View := newLog gDone scryStart (some ⟨1⟩)
        let p2View := newLog gDone scryStart (some ⟨2⟩)
        p0View.contains "Nissa puts Hill Giant on the bottom of their library" &&
        p0View.contains "Nissa puts Grizzly Bears on top of their library" &&
        p1View.contains "Nissa puts Hill Giant on the bottom of their library" &&
        p1View.contains "Nissa puts Grizzly Bears on top of their library" &&
        p2View.contains "Nissa puts a card on the bottom of their library" &&
        p2View.contains "Nissa puts a card on top of their library" &&
        !p2View.any (fun s => Tests.mentions s "Grizzly Bears" || Tests.mentions s "Hill Giant")
      | .error _ => false
    fs3Ok && scry3Ok
  fsRejOk && fsAllowOk && scryRejOk && scryAllowOk && survRejOk && survAllowOk &&
    visCtrlFsOk && visCtrlScrySurvOk && visZonePrivacyOk && logPrivacy2pOk && logPrivacy3pCtrlOk


#guard
  match applyInteractiveAsActor Tests.woodElvesKnownLib "pass" [] with
  | .ok g1 =>
    match applyInteractiveAsActor g1 "pass" [] with
    | .ok g2 =>
      match (g2.player ⟨0⟩).library.find? (fun id => (g2.object! id).name == "Forest") with
      | none => false
      | some fid =>
        match applyInteractiveAsActor g2 "choose" [toString fid] with
        | .ok g' =>
          g'.stack.size == 1 &&
          g'.log.any (fun s => Tests.mentions s "puts Forest onto the battlefield") &&
          g'.battlefield.any (fun o => o.name == "Forest" && !o.status.tapped) &&
          match applyInteractiveAsActor g' "shuffle" [] with
          | .ok g'' => g''.stack.isEmpty
          | .error _ => false
        | .error _ => false
    | .error _ => false
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.weavemasterElfEntered "pass" [] with
  | .ok g1 =>
    match applyInteractiveAsActor g1 "pass" [] with
    | .ok g' =>
      g'.power (Tests.namedPermanent g' "Woodland Weavemaster") == 2 &&
        g'.log.any (fun s => Tests.mentions s "gets +1/+1 until end of turn")
    | .error _ => false
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.paidPathmaker "pass" [] with
  | .ok g1 =>
    match applyInteractiveAsActor g1 "pass" [] with
    | .ok g' =>
      g'.stack.isEmpty &&
      g'.power (Tests.namedPermanent g' "Mirkwood Pathmaker") == 2 &&
        g'.log.any (fun s => Tests.mentions s "enters the battlefield")
    | .error _ => false
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.proposedFireOfOrthanc "target"
      [toString (Tests.namedPermanent Tests.proposedFireOfOrthanc "Forest").id] with
  | .ok g' =>
    g'.pending == .activateManaAbilities ⟨0⟩ &&
    g'.stack.back!.targets ==
      #[Target.permanent (Tests.namedPermanent g' "Forest").id]
  | .error _ => false


#guard
  match applyInteractiveAsActor Tests.targetedBolt "autopay" [] with
  | .ok g' =>
    g'.pending == .none &&
      g'.log.any (fun s => Tests.mentions s "casts Lightning Bolt")
  | .error _ => false


#guard
  match applyYourTurn Tests.afterDraw ⟨0⟩ [] with
  | .error msg => msg == yourTurnUsage
  | .ok _ => false


#guard
  match applyLoggedAction Tests.afterDraw "my" ["turn"] "my turn" with
  | .error msg => msg == "The next turn is not yours"
  | .ok _ => false


#guard
  match applyLoggedAction Tests.readyToDeclareAttackers "ignore" [] "ignore" with
  | .ok (g', cmds) =>
    cmds.contains "noattack" &&
      g'.pending != .declareAttackers
  | .error _ => false


#guard
  match applyLoggedAction (skipTo Tests.afterDraw .beginningOfCombat 80)
      "attack" ["step"] "attack step" with
  | .ok (g', cmds) =>
    cmds == #["pass"] &&
      g'.step == .beginningOfCombat &&
      g'.pending != .declareAttackers &&
      g'.turnNumber == 1 &&
      g'.hasPriority ⟨1⟩
  | .error _ => false


#guard
  let gReady := Tests.addPermanent Tests.nissaDraw grizzlyBears ⟨1⟩ ⟨1⟩
  match gReady.apply ⟨1⟩ .pass with
  | .error _ => false
  | .ok g =>
    match applyLoggedAction g "my" ["turn"] "my turn" with
    | .ok (g', cmds) =>
      cmds == #["pass"] &&
        !cmds.contains "noattack" &&
        g'.step == .precombatMain &&
        g'.turnNumber == 2 &&
        g'.activePlayer == ⟨1⟩ &&
        g'.hasPriority ⟨1⟩
    | .error _ => false

-- Interactive optional search: `decline` skips looking and does not shuffle;
-- `accept` reveals the full library, then `choose <id>` (or `decline`) shuffles.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := Tests.addToLibraryTop (Tests.addToLibraryTop (Tests.emptyLibrary Tests.afterDraw p0)
    ragingGoblin p0) forest p0
  let offered := g0.offerMaySearchBasics p0 1
  let beforeLog := offered.log.size
  match applyInteractiveAsActor offered "decline" [] with
  | .error _ => false
  | .ok gDeclined =>
    gDeclined.pending == .none &&
      !(gDeclined.log.extract beforeLog gDeclined.log.size).any (fun s => Tests.mentions s "shuffles") &&
      match applyInteractiveAsActor offered "accept" [] with
      | .error _ => false
      | .ok gAccepted =>
        let fid := (gAccepted.player p0).library[1]!
        let gid := (gAccepted.player p0).library[0]!
        let block := (librarySearchBlock gAccepted (some p0)).getD ""
        Tests.mentions block "Forest" && Tests.mentions block "Raging Goblin" &&
          (match applyInteractiveAsActor gAccepted "choose" [toString gid] with
           | .error _ => true
           | .ok _ => false) &&
          (match applyInteractiveAsActor gAccepted "choose" [toString fid] with
           | .error _ => false
           | .ok gChosen =>
             gChosen.battlefield.any (fun o => o.name == "Forest" && o.status.tapped) &&
               gChosen.log.any (fun s => Tests.mentions s "shuffles their library"))

-- Interactive 0-match mandatory search: pauses with full library visible,
-- rejects choosing a non-matching card, and shuffles on `decline`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := Tests.addToLibraryTop (Tests.addToLibraryTop (Tests.emptyLibrary Tests.afterDraw p0)
    mountain p0) ragingGoblin p0
  let offered := g0.beginLibrarySearch p0 isForestCard "a Forest card" (.battlefield false)
  let gid := (offered.player p0).library[1]!
  let block := (librarySearchBlock offered (some p0)).getD ""
  Tests.mentions block "Mountain" && Tests.mentions block "Raging Goblin" &&
    (match applyInteractiveAsActor offered "choose" [toString gid] with
     | .error _ => true
     | .ok _ => false) &&
    (match applyInteractiveAsActor offered "decline" [] with
     | .error _ => false
     | .ok gDone =>
       gDone.log.any (fun s => Tests.mentions s "finds no Forest card") &&
         gDone.log.any (fun s => Tests.mentions s "shuffles their library"))

-- Interactive Warp Core optional search to hand: declining leaves library
-- unshuffled; accepting reveals full library, puts chosen basic land into hand,
-- and shuffles.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := Tests.addToLibraryTop (Tests.addToLibraryTop (Tests.emptyHand (Tests.emptyLibrary Tests.afterDraw p0) p0)
    ragingGoblin p0) forest p0
  let offered := g0.applyTriggeredAbility p0 warpCore.triggeredAbilities[0]! none #[]
  let beforeLog := offered.log.size
  match applyInteractiveAsActor offered "decline" [] with
  | .error _ => false
  | .ok gDecl =>
    gDecl.pending == .none &&
      !(gDecl.log.extract beforeLog gDecl.log.size).any (fun s => Tests.mentions s "shuffles") &&
      (gDecl.player p0).hand.isEmpty &&
      match applyInteractiveAsActor offered "accept" [] with
      | .error _ => false
      | .ok gAcc =>
        let fid := (gAcc.player p0).library[1]!
        match applyInteractiveAsActor gAcc "choose" [toString fid] with
        | .error _ => false
        | .ok gChosen =>
          (gChosen.player p0).hand.any (fun id => (gChosen.object! id).name == "Forest") &&
            gChosen.log.any (fun s => Tests.mentions s "shuffles their library")

-- Interactive Fblthp distinct-name search: rejects picking two cards with the
-- same name, accepts picking distinct names, allows failing to find (still
-- shuffles), and handles X = 0 by showing the library and shuffling on decline.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := Tests.addToLibraryTop (Tests.addToLibraryTop (Tests.addToLibraryTop
    (Tests.addToLibraryTop (Tests.emptyHand (Tests.emptyLibrary Tests.afterDraw p0) p0)
      ragingGoblin p0) forest p0) forest p0) island p0
  let g0 := Tests.addPermanent g0 fblthpKnowsTheWay p0 p0
  let srcId := (Tests.namedPermanent g0 "Fblthp, Knows the Way").id
  let gX2 := g0.record (GameEvent.announced g0.turnNumber srcId (x := some 2))
  let offered := gX2.applyAbilityEffect p0 fblthpKnowsTheWay.triggeredAbilities[0]!.effect #[] (some srcId)
  let f1 := (offered.player p0).library[1]!
  let f2 := (offered.player p0).library[2]!
  let isl := (offered.player p0).library[3]!
  let dupRejected :=
    match applyInteractiveAsActor offered "choose" [toString f1, toString f2] with
    | .error msg => Tests.mentions msg "different names"
    | .ok _ => false
  let distinctOk :=
    match applyInteractiveAsActor offered "choose" [toString f1, toString isl] with
    | .error _ => false
    | .ok gDone =>
      (gDone.player p0).hand.size == 2 &&
        gDone.log.any (fun s => Tests.mentions s "shuffles their library")
  let declineOk :=
    let before := offered.log.size
    match applyInteractiveAsActor offered "decline" [] with
    | .error _ => false
    | .ok gDecl =>
      (gDecl.player p0).hand.isEmpty &&
        (gDecl.log.extract before gDecl.log.size).any (fun s => Tests.mentions s "shuffles their library")
  let zeroOk :=
    let gX0 := g0.record (GameEvent.announced g0.turnNumber srcId (x := some 0))
    let off0 := gX0.applyAbilityEffect p0 fblthpKnowsTheWay.triggeredAbilities[0]!.effect #[] (some srcId)
    let before0 := off0.log.size
    (match off0.pending with
     | .resolutionChoice _ (.chooseObjects { candidates := elig, policy := .range _ 0 _ true, action := .finishSearch .hand .., .. }) => elig.isEmpty
     | _ => false) &&
      (match applyInteractiveAsActor off0 "choose" [toString isl] with | .error _ => true | .ok _ => false) &&
      (match applyInteractiveAsActor off0 "decline" [] with
       | .error _ => false
       | .ok gDone0 =>
         gDone0.pending == .resolveRandom (.shuffleLibrary p0) &&
           (gDone0.log.extract before0 gDone0.log.size).any (fun s => Tests.mentions s "shuffles their library"))
  dupRejected && distinctOk && declineOk && zeroOk

-- Interactive Vision Quest-style graveyard-or-library search with 0 matches:
-- decline skips shuffle, accept shows library and shuffles on decline.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := Tests.addToLibraryTop (Tests.emptyHand (Tests.emptyLibrary Tests.afterDraw p0) p0) ragingGoblin p0
  let offered := g0.beginLibrarySearch p0
    (fun c => c.isArtifact && c.isCreature && c.manaValue ≤ 2)
    "an artifact creature card" (.battlefield false #[(.plusOnePlusOne, 2)])
    (alsoGraveyard := true)
  let before := offered.log.size
  match applyInteractiveAsActor offered "decline" [] with
  | .error _ => false
  | .ok gDecl =>
    gDecl.pending == .none &&
      !(gDecl.log.extract before gDecl.log.size).any (fun s => Tests.mentions s "shuffles") &&
      match applyInteractiveAsActor offered "accept" [] with
      | .error _ => false
      | .ok gAcc =>
        match applyInteractiveAsActor gAcc "decline" [] with
        | .error _ => false
        | .ok gDone =>
          gDone.pending == .none &&
            (gDone.log.extract before gDone.log.size).any (fun s => Tests.mentions s "shuffles")

-- Interactive library top-or-bottom placement: `mode 1` puts the card on top,
-- `mode 2` puts it on the bottom, and the prompt lists both commands.
#guard
  let block := (libraryPlacementBlock Tests.ownerLibraryChoice).getD ""
  let topOk :=
    match applyInteractiveAsActor Tests.ownerLibraryChoice "mode" ["1"] with
    | .error _ => false
    | .ok gTop =>
      gTop.pending == .none &&
        ((gTop.player ⟨1⟩).library.back?.map fun id => (gTop.object! id).name) ==
          some "Grizzly Bears"
  let bottomOk :=
    match applyInteractiveAsActor Tests.ownerLibraryChoice "mode" ["2"] with
    | .error _ => false
    | .ok gBot =>
      gBot.pending == .none &&
        ((gBot.player ⟨1⟩).library[0]?.map fun id => (gBot.object! id).name) ==
          some "Grizzly Bears"
  Tests.mentions block "mode 1" && Tests.mentions block "mode 2" && topOk && bottomOk

-- Interactive Hallowed Fountain play: `play <id>` prompts `replacementChoiceBlock`
-- with `accept` (pay 2 life, enters untapped) and `decline` (enters tapped).
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := Tests.addToHand Tests.afterDraw hallowedFountain p0
  let hf := Tests.handCardNamed g0 p0 "Hallowed Fountain"
  let beforeLog := g0.log.size
  match applyInteractiveAsActor g0 "play" [toString hf.id] with
  | .error _ => false
  | .ok gPlayed =>
    let playLogs := gPlayed.log.extract beforeLog gPlayed.log.size
    let block := (replacementChoiceBlock gPlayed).getD ""
    let acceptOk :=
      match applyInteractiveAsActor gPlayed "accept" [] with
      | .error _ => false
      | .ok gAcc =>
        gAcc.pending == .none &&
          (replacementChoiceBlock gAcc).isNone &&
          (gAcc.player p0).life == (g0.player p0).life - 2 &&
          gAcc.battlefield.any (fun o => o.name == "Hallowed Fountain" && !o.status.tapped)
    let declineOk :=
      match applyInteractiveAsActor gPlayed "decline" [] with
      | .error _ => false
      | .ok gDecl =>
        gDecl.pending == .none &&
          (replacementChoiceBlock gDecl).isNone &&
          (gDecl.player p0).life == (g0.player p0).life &&
          gDecl.battlefield.any (fun o => o.name == "Hallowed Fountain" && o.status.tapped)
    playLogs.any (fun s => Tests.mentions s "plays Hallowed Fountain") &&
      Tests.mentions block "Chandra may pay 2 life as Hallowed Fountain enters (if you don't, it enters tapped):" &&
      !Tests.mentions block "so it enters untapped" &&
      Tests.mentions block "accept" &&
      Tests.mentions block "decline" &&
      acceptOk && declineOk

-- Help lists the `gift` command and notes `decline` works for gift.
#guard ((helpInteractive false).splitOn "gift [name|opponent|none]").length > 1
#guard ((helpInteractive false).splitOn "CR 702.174").length > 1
#guard ((helpInteractive false).splitOn "connive, gift, library search").length > 1

-- Interactive gift announcement (CR 702.174): 2-player `gift <name>`, `gift`,
-- `gift opponent`, `decline`, `gift none`, `applyLoggedAction`, `autopay` guard,
-- full resolution of Bilbo's Gambit, 3-player disambiguation, departed opponents,
-- teammates, CR 724.5 player control, multi-word names, and `"None"` / `"Opponent"` names.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let (g0, bolt) := Tests.afterDraw.allocObject lightningBolt p1 .stack (some p1)
  let g0 := g0.putStackEntry p1 bolt.id
  let g0 := Tests.withWhiteMana (Tests.addToHand g0 bilboSGambit p0) p0 2
  let gambit := Tests.handCardNamed g0 p0 "Bilbo's Gambit"
  let notTimeErr :=
    match applyInteractiveAsActor g0 "gift" ["Nissa"] with
    | .error msg => msg == "Not time to promise a gift"
    | .ok _ => false
  let twoPlayerOk :=
    match applyInteractiveAsActor g0 "cast" [toString gambit.id] with
    | .error _ => false
    | .ok gPrompt =>
      let spellId := (gPrompt.stack.back?.map (·.objectId)).getD ⟨0⟩
      let autopayBlocked :=
        match applyAutopayAsActor gPrompt [] with
        | .error msg => Tests.mentions msg "promise a gift first"
        | .ok _ => false
      let selfErr :=
        match applyInteractiveAsActor gPrompt "gift" ["Chandra"] with
        | .error msg => msg == "You must promise the gift to an opponent"
        | .ok _ => false
      let unknownErr :=
        match applyInteractiveAsActor gPrompt "gift" ["Nobody"] with
        | .error msg => msg == "No player named Nobody"
        | .ok _ => false
      let usageErr :=
        match applyInteractiveAsActor gPrompt "gift" ["Nissa", "extra"] with
        | .error msg => msg == giftUsage
        | .ok _ => false
      let wrongActorErr :=
        match applyInteractiveAction gPrompt p1 "gift" ["Nissa"] with
        | .error msg => msg == "Only Chandra may promise a gift"
        | .ok _ => false
      let declineUsageErr :=
        match applyInteractiveAsActor gPrompt "decline" ["extra"] with
        | .error msg => msg == declineUsage
        | .ok _ => false
      let byNameOk :=
        match applyLoggedAction gPrompt "gift" ["nissa"] "gift nissa" with
        | .ok (gGifted, cmds) =>
          cmds == #["gift nissa"] &&
            gGifted.giftPromisedTo? spellId == some p1 &&
            gGifted.pending == .chooseTargets p0 &&
            match applyInteractiveAsActor gGifted "target" [toString bolt.id] with
            | .ok gTgt =>
              match applyInteractiveAsActor gTgt "pay" [] with
              | .ok gPaid =>
                let gRes := Tests.Idle.settle gPaid 40
                gRes.battlefield.any (fun o => o.name == "Treasure" && gRes.controlledBy o p1) &&
                  (gRes.handObjects p1).any (·.name == "Lightning Bolt")
              | .error _ => false
            | .error _ => false
        | .error _ => false
      let bareGiftOk :=
        match applyInteractiveAsActor gPrompt "gift" [] with
        | .ok gG => gG.giftPromisedTo? spellId == some p1 && gG.pending == .chooseTargets p0
        | .error _ => false
      let oppKeywordOk :=
        match applyInteractiveAsActor gPrompt "gift" ["opponent"] with
        | .ok gG => gG.giftPromisedTo? spellId == some p1 && gG.pending == .chooseTargets p0
        | .error _ => false
      let declineOk :=
        match applyLoggedAction gPrompt "decline" [] "decline" with
        | .ok (gDecl, cmds) =>
          cmds == #["decline"] &&
            (gDecl.giftPromisedTo? spellId).isNone &&
            gDecl.pending == .chooseTargets p0 &&
            match applyInteractiveAsActor gDecl "target" [toString bolt.id] with
            | .ok gTgt =>
              match applyInteractiveAsActor gTgt "pay" [] with
              | .ok gPaid =>
                let gRes := Tests.Idle.settle gPaid 40
                !gRes.battlefield.any (fun o => o.name == "Treasure") &&
                  (gRes.handObjects p1).any (·.name == "Lightning Bolt")
              | .error _ => false
            | .error _ => false
        | .error _ => false
      let giftNoneOk :=
        match applyLoggedAction gPrompt "gift" ["none"] "gift none" with
        | .ok (gDecl, cmds) =>
          cmds == #["gift none"] &&
            (gDecl.giftPromisedTo? spellId).isNone &&
            gDecl.pending == .chooseTargets p0
        | .error _ => false
      gPrompt.pending == .chooseGift p0 &&
        autopayBlocked && selfErr && unknownErr && usageErr && wrongActorErr && declineUsageErr &&
        byNameOk && bareGiftOk && oppKeywordOk && declineOk && giftNoneOk
  -- 3-player game (Alice, Bob, Charlie) with Into the Flood Maw targeting Charlie's Sol Ring.
  let g3Base := Tests.emptyHand (Tests.emptyHand (Tests.emptyHand (skipTo Tests.miniThreePlayer .precombatMain 60) p0) p1) p2
  let g3 := Tests.addPermanent (Tests.withBlueMana (Tests.addToHand g3Base intoTheFloodMaw p0) p0 1) solRing p2 p2
  let ifm := Tests.handCardNamed g3 p0 "Into the Flood Maw"
  let ring := Tests.namedPermanent g3 "Sol Ring"
  let threePlayerOk :=
    match applyInteractiveAsActor g3 "cast" [toString ifm.id] with
    | .error _ => false
    | .ok g3Prompt =>
      let spellId := (g3Prompt.stack.back?.map (·.objectId)).getD ⟨0⟩
      let bareAmbig :=
        match applyInteractiveAsActor g3Prompt "gift" [] with
        | .error msg => Tests.mentions msg "Multiple opponents" && Tests.mentions msg "Bob or Charlie"
        | .ok _ => false
      let oppAmbig :=
        match applyInteractiveAsActor g3Prompt "gift" ["opponent"] with
        | .error msg => Tests.mentions msg "Multiple opponents" && Tests.mentions msg "Bob or Charlie"
        | .ok _ => false
      let giftBobOk :=
        match applyInteractiveAsActor g3Prompt "gift" ["Bob"] with
        | .ok gB =>
          gB.giftPromisedTo? spellId == some p1 &&
            match applyInteractiveAsActor gB "target" [toString ring.id] with
            | .ok gT =>
              match applyInteractiveAsActor gT "pay" [] with
              | .ok gP =>
                let gRes := Tests.Idle.settle gP 60
                gRes.battlefield.any (fun o => gRes.hasSubtype o .fish && o.status.tapped && gRes.controlledBy o p1) &&
                  (gRes.handObjects p2).any (·.name == "Sol Ring")
              | .error _ => false
            | .error _ => false
        | .error _ => false
      let giftCharlieOk :=
        match applyInteractiveAsActor g3Prompt "gift" ["Charlie"] with
        | .ok gC => gC.giftPromisedTo? spellId == some p2
        | .error _ => false
      let g3BobLeft := g3Prompt.concede p1
      let departedErr :=
        match applyInteractiveAsActor g3BobLeft "gift" ["Bob"] with
        | .error msg => msg == "You must promise the gift to an opponent"
        | .ok _ => false
      let afterLeaveSoleOk :=
        (match applyInteractiveAsActor g3BobLeft "gift" [] with
         | .ok gC => gC.giftPromisedTo? spellId == some p2
         | .error _ => false) &&
        (match applyInteractiveAsActor g3BobLeft "gift" ["opponent"] with
         | .ok gC => gC.giftPromisedTo? spellId == some p2
         | .error _ => false)
      bareAmbig && oppAmbig && giftBobOk && giftCharlieOk &&
        departedErr && afterLeaveSoleOk
  -- Two-Headed Giant (CR 810): Chandra & Nissa vs Liliana & Jace.
  let twoHgOk :=
    let g2hgBase := Tests.emptyHand (Tests.emptyHand (Tests.emptyHand (Tests.emptyHand
      (skipTo Tests.miniTwoHeadedGiant .precombatMain 80) p0) p1) p2) ⟨3⟩
    let g2hg := Tests.addPermanent (Tests.withBlueMana (Tests.addToHand g2hgBase intoTheFloodMaw p0) p0 1) solRing p2 p2
    let ifm2 := Tests.handCardNamed g2hg p0 "Into the Flood Maw"
    match applyInteractiveAsActor g2hg "cast" [toString ifm2.id] with
    | .error _ => false
    | .ok gTeam =>
      let spellId := (gTeam.stack.back?.map (·.objectId)).getD ⟨0⟩
      let teammateErr :=
        match applyInteractiveAsActor gTeam "gift" ["Nissa"] with
        | .error msg => msg == "You must promise the gift to an opponent"
        | .ok _ => false
      let teamAmbig :=
        match applyInteractiveAsActor gTeam "gift" [] with
        | .error msg => Tests.mentions msg "Multiple opponents" && Tests.mentions msg "Liliana or Jace"
        | .ok _ => false
      let giftOppOk :=
        match applyInteractiveAsActor gTeam "gift" ["Liliana"] with
        | .ok gL => gL.giftPromisedTo? spellId == some p2
        | .error _ => false
      teammateErr && teamAmbig && giftOppOk
  -- CR 724.5 player control: Nissa controls Chandra while Chandra casts Bilbo's Gambit.
  let ctrlOk :=
    match applyInteractiveAsActor g0 "cast" [toString gambit.id] with
    | .error _ => false
    | .ok gPrompt =>
      let spellId := (gPrompt.stack.back?.map (·.objectId)).getD ⟨0⟩
      let gCtrl := gPrompt.createEffect (.playerControl p1 p0)
      let ctrlIsActor :=
        match actingPlayer gCtrl with
        | .ok pid => pid == p1
        | .error _ => false
      let ctrlGiftNissa :=
        match applyInteractiveAsActor gCtrl "gift" ["Nissa"] with
        | .ok gG => gG.giftPromisedTo? spellId == some p1
        | .error _ => false
      let ctrlGiftOpp :=
        match applyInteractiveAsActor gCtrl "gift" ["opponent"] with
        | .ok gG => gG.giftPromisedTo? spellId == some p1
        | .error _ => false
      let ctrlGiftBare :=
        match applyInteractiveAsActor gCtrl "gift" [] with
        | .ok gG => gG.giftPromisedTo? spellId == some p1
        | .error _ => false
      let ctrlGiftSelfRejected :=
        match applyInteractiveAsActor gCtrl "gift" ["Chandra"] with
        | .error msg => msg == "You must promise the gift to an opponent"
        | .ok _ => false
      let ctrlDeclineOk :=
        match applyInteractiveAsActor gCtrl "decline" [] with
        | .ok gD => (gD.giftPromisedTo? spellId).isNone && gD.pending == .chooseTargets p0
        | .error _ => false
      let victimRejected :=
        (match applyInteractiveAction gCtrl p0 "gift" ["Nissa"] with
         | .error msg => Tests.mentions msg "CR 724.5"
         | .ok _ => false) &&
        (match applyInteractiveAction gCtrl p0 "decline" [] with
         | .error msg => Tests.mentions msg "CR 724.5"
         | .ok _ => false)
      ctrlIsActor && ctrlGiftNissa && ctrlGiftOpp && ctrlGiftBare &&
        ctrlGiftSelfRejected && ctrlDeclineOk && victimRejected
  -- Multi-word player names and adversarial `"None"` / `"Opponent"` player names.
  let renamePlayer (g : Game) (pid : PlayerId) (nm : String) : Game :=
    { g with players := g.players.map fun pl => if pl.id == pid then { pl with name := nm } else pl }
  let namesOk :=
    match applyInteractiveAsActor g0 "cast" [toString gambit.id] with
    | .error _ => false
    | .ok gPrompt =>
      let spellId := (gPrompt.stack.back?.map (·.objectId)).getD ⟨0⟩
      let gMulti := renamePlayer gPrompt p1 "Player Two"
      let multiWordOk :=
        match applyInteractiveAsActor gMulti "gift" ["Player", "Two"] with
        | .ok gG => gG.giftPromisedTo? spellId == some p1
        | .error _ => false
      let gNamedNone := renamePlayer gPrompt p1 "None"
      let namedNoneOk :=
        (match applyInteractiveAsActor gNamedNone "gift" ["none"] with
         | .ok gG => gG.giftPromisedTo? spellId == some p1
         | .error _ => false) &&
        (match applyInteractiveAsActor gNamedNone "decline" [] with
         | .ok gD => (gD.giftPromisedTo? spellId).isNone
         | .error _ => false)
      let gNamedOpp := renamePlayer gPrompt p0 "Opponent"
      let namedOppOk :=
        (match applyInteractiveAsActor gNamedOpp "gift" ["opponent"] with
         | .error msg => msg == "You must promise the gift to an opponent"
         | .ok _ => false) &&
        (match applyInteractiveAsActor gNamedOpp "gift" [] with
         | .ok gG => gG.giftPromisedTo? spellId == some p1
         | .error _ => false)
      multiWordOk && namedNoneOk && namedOppOk
  notTimeErr && twoPlayerOk && threePlayerOk && twoHgOk && ctrlOk && namesOk

-- Help lists the `kick` command and notes `decline` works for kicker.
#guard ((helpInteractive false).splitOn "kick [<n>|none]").length > 1
#guard ((helpInteractive false).splitOn "CR 702.33").length > 1
#guard ((helpInteractive false).splitOn "library search, kicker").length > 1

-- Interactive kicker and multikicker announcements (CR 702.33a–c):
-- Sun-Blessed Healer (unkicked via `decline` / `kick none` / `kick 0`, kicked via
-- `kick` / `kick 1` returning a graveyard permanent), dual kicker (Wastescape
-- Battlemage), non-mana kicker (Vayne's Treachery), `{X}. X can't be 0` kicker
-- (Thieving Skydiver), multikicker (Everflowing Chalice), `autopay` guards,
-- usage / wrong-actor / game-over errors, and CR 724.5 player control.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let addColorless (g : Game) (p : PlayerId) (n : Nat) : Game :=
    g.record (GameEvent.manaAdded g.turnNumber p (Array.replicate n { mana := .colorless }))
  let gHealerBase := Tests.addToGraveyard (Tests.addToHand Tests.afterDraw sunBlessedHealer p0) grizzlyBears p0
  let notTimeErr :=
    match applyInteractiveAsActor gHealerBase "kick" [] with
    | .error msg => msg == "Not time to announce kicker"
    | .ok _ => false
  let gameOverErr :=
    match applyInteractiveAction (gHealerBase.concede p1) p0 "kick" [] with
    | .error msg => msg == "The game is over"
    | .ok _ => false
  -- 1. Sun-Blessed Healer with only `{1}{W}` available: `decline`, `kick none`, `kick 0`
  --    cast it unkicked (no ETB reanimation), and `kick` / `kick 1` with `{2}{W}{W}` kicks it
  --    so the ETB trigger returns Grizzly Bears from the graveyard to the battlefield.
  let gTwoMana := Tests.withWhiteMana gHealerBase p0 2
  let healer2 := Tests.handCardNamed gTwoMana p0 "Sun-Blessed Healer"
  let unkickedOk :=
    match applyInteractiveAsActor gTwoMana "cast" [toString healer2.id] with
    | .error _ => false
    | .ok gPrompt =>
      let spellId := (gPrompt.stack.back?.map (·.objectId)).getD ⟨0⟩
      let autopayBlocked :=
        match applyAutopayAsActor gPrompt [] with
        | .error msg => Tests.mentions msg "kick the spell first"
        | .ok _ => false
      let kickTwiceErr :=
        match applyInteractiveAsActor gPrompt "kick" ["2"] with
        | .error msg => Tests.mentions msg "more than once"
        | .ok _ => false
      let usageErr :=
        (match applyInteractiveAsActor gPrompt "kick" ["foo"] with
         | .error msg => msg == kickUsage
         | .ok _ => false) &&
        (match applyInteractiveAsActor gPrompt "kick" ["1", "extra"] with
         | .error msg => msg == kickUsage
         | .ok _ => false) &&
        (match applyInteractiveAsActor gPrompt "decline" ["extra"] with
         | .error msg => msg == declineUsage
         | .ok _ => false)
      let wrongActorErr :=
        (match applyInteractiveAction gPrompt p1 "kick" [] with
         | .error msg => msg == "Only Chandra may announce kicker"
         | .ok _ => false) &&
        (match applyInteractiveAction gPrompt p1 "decline" [] with
         | .error msg => msg == "Only Chandra may announce kicker"
         | .ok _ => false)
      let declineResolvesUnkicked :=
        match applyLoggedAction gPrompt "decline" [] "decline" with
        | .ok (gDecl, cmds) =>
          cmds == #["decline"] &&
            !gDecl.wasKicked spellId &&
            gDecl.pending == .activateManaAbilities p0 &&
            match applyInteractiveAsActor gDecl "pay" [] with
            | .ok gPaid =>
              let gRes := Tests.Idle.settle gPaid 40
              gRes.battlefield.any (fun o => o.name == "Sun-Blessed Healer" && gRes.controlledBy o p0) &&
                !gRes.battlefield.any (·.name == "Grizzly Bears") &&
                (gRes.objects.any fun o => o.zone == .graveyard p0 && o.name == "Grizzly Bears")
            | .error _ => false
        | .error _ => false
      let kickNoneOk :=
        match applyLoggedAction gPrompt "kick" ["None"] "kick None" with
        | .ok (gDecl, cmds) =>
          cmds == #["kick None"] && !gDecl.wasKicked spellId && gDecl.pending == .activateManaAbilities p0
        | .error _ => false
      let kickZeroOk :=
        match applyLoggedAction gPrompt "kick" ["0"] "kick 0" with
        | .ok (gDecl, cmds) =>
          cmds == #["kick 0"] && !gDecl.wasKicked spellId && gDecl.pending == .activateManaAbilities p0
        | .error _ => false
      gPrompt.pending == .chooseKicker p0 &&
        autopayBlocked && kickTwiceErr && usageErr && wrongActorErr &&
        declineResolvesUnkicked && kickNoneOk && kickZeroOk
  let gFourMana := Tests.withWhiteMana gHealerBase p0 4
  let healer4 := Tests.handCardNamed gFourMana p0 "Sun-Blessed Healer"
  let bearsGy := (gFourMana.objects.find? fun o => o.zone == .graveyard p0 && o.name == "Grizzly Bears").map (·.id)
  let kickedOk :=
    match bearsGy, applyInteractiveAsActor gFourMana "cast" [toString healer4.id] with
    | some bearsId, .ok gPrompt =>
      let spellId := (gPrompt.stack.back?.map (·.objectId)).getD ⟨0⟩
      let bareKickResolves :=
        match applyLoggedAction gPrompt "kick" [] "kick" with
        | .ok (gKicked, cmds) =>
          cmds == #["kick"] &&
            gKicked.wasKicked spellId &&
            gKicked.pending == .activateManaAbilities p0 &&
            match applyInteractiveAsActor gKicked "pay" [] with
            | .ok gPaid =>
              match applyInteractiveAsActor gPaid "pass" [] with
              | .ok gP1 =>
                match applyInteractiveAsActor gP1 "pass" [] with
                | .ok gTrig =>
                  gTrig.pending == .chooseTargets p0 &&
                    match applyInteractiveAsActor gTrig "target" [toString bearsId] with
                    | .ok gTargeted =>
                      let gRes := Tests.Idle.settle gTargeted 40
                      gRes.battlefield.any (fun o => o.name == "Sun-Blessed Healer" && gRes.controlledBy o p0) &&
                        gRes.battlefield.any (fun o => o.name == "Grizzly Bears" && gRes.controlledBy o p0)
                    | .error _ => false
                | .error _ => false
              | .error _ => false
            | .error _ => false
        | .error _ => false
      let kickOneOk :=
        match applyInteractiveAsActor gPrompt "kick" ["1"] with
        | .ok gK => gK.wasKicked spellId && gK.pending == .activateManaAbilities p0
        | .error _ => false
      bareKickResolves && kickOneOk
    | _, _ => false
  -- 2. Dual kicker (CR 702.33b): Wastescape Battlemage (`Kicker {G} and/or {1}{U}`).
  let gWaste0 := Tests.withBlueMana (Tests.withGreenMana (addColorless (Tests.addToHand Tests.afterDraw wastescapeBattlemage p0) p0 2) p0 2) p0 2
  let waste := Tests.handCardNamed gWaste0 p0 "Wastescape Battlemage"
  let dualKickerOk :=
    match applyInteractiveAsActor gWaste0 "cast" [toString waste.id] with
    | .error _ => false
    | .ok g1 =>
      let sid := (g1.stack.back?.map (·.objectId)).getD ⟨0⟩
      let secondOnly :=
        match applyInteractiveAsActor g1 "decline" [] with
        | .ok g2 =>
          g2.pending == .chooseKicker p0 &&
            match applyInteractiveAsActor g2 "kick" [] with
            | .ok g3 =>
              g3.pending == .activateManaAbilities p0 &&
                GameEvent.timesKicked g3.events sid == 1 &&
                !GameEvent.wasKickedWith g3.events sid (ManaCost.ofColor .green) &&
                GameEvent.wasKickedWith g3.events sid (ManaCost.ofGenericAndColor 1 .blue)
            | .error _ => false
        | .error _ => false
      let bothKicked :=
        match applyInteractiveAsActor g1 "kick" [] with
        | .ok g2 =>
          g2.pending == .chooseKicker p0 &&
            match applyInteractiveAsActor g2 "kick" [] with
            | .ok g3 =>
              g3.pending == .activateManaAbilities p0 &&
                GameEvent.timesKicked g3.events sid == 2
            | .error _ => false
        | .error _ => false
      let neitherKicked :=
        match applyInteractiveAsActor g1 "decline" [] with
        | .ok g2 =>
          match applyInteractiveAsActor g2 "decline" [] with
          | .ok g3 =>
            g3.pending == .activateManaAbilities p0 && !g3.wasKicked sid
          | .error _ => false
        | .error _ => false
      secondOnly && bothKicked && neitherKicked
  -- 3. Non-mana kicker (Vayne's Treachery) and `{X}. X can't be 0` kicker (Thieving Skydiver).
  let gVayne0 := Tests.addPermanent (Tests.addPermanent (Tests.withBlackMana (Tests.addToHand Tests.afterDraw vaynesTreachery p0) p0 2) grizzlyBears p0 p0) grizzlyBears p1 p1
  let vayne := Tests.handCardNamed gVayne0 p0 "Vayne's Treachery"
  let nonManaOk :=
    match applyInteractiveAsActor gVayne0 "cast" [toString vayne.id] with
    | .ok gPrompt =>
      let sid := (gPrompt.stack.back?.map (·.objectId)).getD ⟨0⟩
      (match applyInteractiveAsActor gPrompt "decline" [] with
       | .ok gD => !gD.wasKicked sid && gD.pending == .chooseTargets p0
       | .error _ => false) &&
      (match applyInteractiveAsActor gPrompt "kick" [] with
       | .ok gK => gK.wasKicked sid && gK.pending == .chooseTargets p0
       | .error _ => false)
    | .error _ => false
  let gSky0 := Tests.withBlueMana (Tests.addToHand Tests.afterDraw thievingSkydiver p0) p0 4
  let sky := Tests.handCardNamed gSky0 p0 "Thieving Skydiver"
  let xKickerOk :=
    match applyInteractiveAsActor gSky0 "cast" [toString sky.id] with
    | .ok gPrompt =>
      (match applyInteractiveAsActor gPrompt "decline" [] with
       | .ok gD => gD.pending == .activateManaAbilities p0
       | .error _ => false) &&
      (match applyInteractiveAsActor gPrompt "kick" [] with
       | .ok gK =>
         gK.pending == .chooseX p0 &&
           !(applyInteractiveAsActor gK "x" ["0"]).isOk &&
           (match applyInteractiveAsActor gK "x" ["2"] with
            | .ok gX => gX.pending == .activateManaAbilities p0
            | .error _ => false)
       | .error _ => false)
    | .error _ => false
  -- 4. Multikicker (CR 702.33c): Everflowing Chalice (`Multikicker {2}`).
  let gChal0 := Tests.withWhiteMana (Tests.addToHand Tests.afterDraw everflowingChalice p0) p0 4
  let chal := Tests.handCardNamed gChal0 p0 "Everflowing Chalice"
  let multikickerOk :=
    match applyInteractiveAsActor gChal0 "cast" [toString chal.id] with
    | .error _ => false
    | .ok gPrompt =>
      let autopayBlocked :=
        match applyAutopayAsActor gPrompt [] with
        | .error msg => Tests.mentions msg "pay multikicker first"
        | .ok _ => false
      let wrongActor :=
        match applyInteractiveAction gPrompt p1 "kick" ["2"] with
        | .error msg => msg == "Only Chandra may announce multikicker"
        | .ok _ => false
      let badArg :=
        match applyInteractiveAsActor gPrompt "kick" ["foo"] with
        | .error msg => msg == kickUsage
        | .ok _ => false
      let kickTwoOk :=
        match applyLoggedAction gPrompt "kick" ["2"] "kick 2" with
        | .ok (g2, cmds) =>
          cmds == #["kick 2"] &&
            g2.pending == .activateManaAbilities p0 &&
            match applyInteractiveAsActor g2 "pay" [] with
            | .ok gPaid =>
              let gRes := Tests.Idle.settle gPaid 40
              gRes.battlefield.any fun o =>
                o.name == "Everflowing Chalice" && o.status.counterCount .charge == 2
            | .error _ => false
        | .error _ => false
      let bareKickOk :=
        match applyInteractiveAsActor gPrompt "kick" [] with
        | .ok g1 =>
          g1.pending == .activateManaAbilities p0 &&
            match applyInteractiveAsActor g1 "pay" [] with
            | .ok gPaid =>
              let gRes := Tests.Idle.settle gPaid 40
              gRes.battlefield.any fun o =>
                o.name == "Everflowing Chalice" && o.status.counterCount .charge == 1
            | .error _ => false
        | .error _ => false
      let declineZeroOk :=
        (match applyLoggedAction gPrompt "decline" [] "decline" with
         | .ok (g0, cmds) =>
           cmds == #["decline"] &&
             let gRes := Tests.Idle.settle g0 40
             gRes.battlefield.any fun o =>
               o.name == "Everflowing Chalice" && o.status.counterCount .charge == 0
         | .error _ => false) &&
        (match applyInteractiveAsActor gPrompt "kick" ["0"] with
         | .ok g0 =>
           let gRes := Tests.Idle.settle g0 40
           gRes.battlefield.any fun o =>
             o.name == "Everflowing Chalice" && o.status.counterCount .charge == 0
         | .error _ => false) &&
        (match applyInteractiveAsActor gPrompt "kick" ["none"] with
         | .ok g0 =>
           let gRes := Tests.Idle.settle g0 40
           gRes.battlefield.any fun o =>
             o.name == "Everflowing Chalice" && o.status.counterCount .charge == 0
         | .error _ => false)
      let squadNotKicker :=
        match applyInteractiveAsActor (Tests.afterDraw.change (.pending (.chooseRepeatableCost p0 .squad))) "kick" ["1"] with
        | .error msg => msg == "Not time to announce kicker"
        | .ok _ => false
      gPrompt.pending == .chooseRepeatableCost p0 .multikicker &&
        autopayBlocked && wrongActor && badArg && kickTwoOk && bareKickOk && declineZeroOk && squadNotKicker
  -- 5. CR 724.5 player control: controlling player (`p1`) makes kicker and multikicker choices for `p0`.
  let ctrlOk :=
    match applyInteractiveAsActor gFourMana "cast" [toString healer4.id],
          applyInteractiveAsActor gChal0 "cast" [toString chal.id] with
    | .ok gKPrompt, .ok gMkPrompt =>
      let gKCtrl := gKPrompt.setPlayerControl p1 p0
      let gMkCtrl := gMkPrompt.setPlayerControl p1 p0
      let sidK := (gKCtrl.stack.back?.map (·.objectId)).getD ⟨0⟩
      let sidMk := (gMkCtrl.stack.back?.map (·.objectId)).getD ⟨0⟩
      gKCtrl.actor == some p1 &&
        gMkCtrl.actor == some p1 &&
        (match applyInteractiveAsActor gKCtrl "kick" [] with
         | .ok g => g.wasKicked sidK
         | .error _ => false) &&
        (match applyInteractiveAsActor gKCtrl "decline" [] with
         | .ok g => !g.wasKicked sidK && g.pending == .activateManaAbilities p0
         | .error _ => false) &&
        (match applyInteractiveAction gKCtrl p0 "kick" [] with
         | .error msg => Tests.mentions msg "CR 724.5"
         | .ok _ => false) &&
        (match applyInteractiveAction gKCtrl p0 "decline" [] with
         | .error msg => Tests.mentions msg "CR 724.5"
         | .ok _ => false) &&
        (match applyInteractiveAsActor gMkCtrl "kick" ["2"] with
         | .ok g => GameEvent.timesKicked g.events sidMk == 2
         | .error _ => false) &&
        (match applyInteractiveAsActor gMkCtrl "decline" [] with
         | .ok g => GameEvent.timesKicked g.events sidMk == 0
         | .error _ => false) &&
        (match applyInteractiveAction gMkCtrl p0 "kick" ["2"] with
         | .error msg => Tests.mentions msg "CR 724.5"
         | .ok _ => false) &&
        (match applyInteractiveAction gMkCtrl p0 "decline" [] with
         | .error msg => Tests.mentions msg "CR 724.5"
         | .ok _ => false)
    | _, _ => false
  notTimeErr && gameOverErr && unkickedOk && kickedOk && dualKickerOk &&
    nonManaOk && xKickerOk && multikickerOk && ctrlOk
end MtgDemoCheck4

/-! ## Consolidated from `Check5.lean` -/

section
/-! ## Consolidated from `Check5.lean` -/

namespace MtgDemoCheck5

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

#guard
  match applyIgnore Tests.afterDraw ⟨0⟩ [] with
  | .error _ => false
  | .ok r =>
    match r.game.apply ⟨1⟩ .pass with
    | .error _ => false
    | .ok g2 =>
      g2.step == .beginningOfCombat &&
        match applyIgnore g2 ⟨0⟩ [] with
        | .ok r2 =>
          r2.commands == #["pass"] && r2.game.hasPriority ⟨1⟩
        | .error _ => false


#guard isFlagLine "--visible"

#guard !isFlagLine "first Chandra"

#guard commandsFromLines #["", "  \t  "] == []

#guard (inputScriptFromLines #["--visible", "keep", "pass"]).commands == ["keep", "pass"]

#guard (inputScriptFromLines #["  --visible  ", "", "keep"]).flags == ["--visible"]

#guard flagTokens ["--decides", "Nissa"] == ["--decides", "Nissa"]

#guard !sameInputOutput none (some "session.txt")

#guard shouldWriteInputFlags false ["--seed 42", "--visible"]

#guard shouldRecordCommand false false

#guard isNonStateCommand "state"

#guard isNonStateCommand "visible"

#guard !isNonStateCommand "play"


#guard !isCheckSkipCommand "keep"


#guard
  match takeStartingPlayer demoSeats true 0 [] with
  | .error msg => msg == "Missing first <name> (CR 103.1)"
  | _ => false


#guard
  match replayCompleteGame Tests.started [] with
  | .error msg => msg == "Game is not complete"
  | .ok _ => false


#guard
  match replayCompleteGame Tests.started ["not-a-command"] with
  | .error msg => msg == "Invalid command `not-a-command`: Unknown command: not-a-command"
  | .ok _ => false


#guard
  match replayCompleteGame Tests.afterDraw ["attack step", "concede"] with
  | .ok g' =>
    match g'.result with
    | some (.won p) =>
      p == ⟨0⟩ && g'.log.any (fun s => Tests.mentions s "Nissa concedes") &&
        !g'.log.any (fun s => Tests.mentions s "declare attackers")
    | _ => false
  | .error _ => false


#guard
  match replayCompleteGame Tests.afterDraw ["ignore now"] with
  | .error msg => msg == s!"Invalid command `ignore now`: {ignoreUsage}"
  | .ok _ => false


#guard
  let g0 := Tests.ogreDeclaredAttacker
  let ogre := Tests.namedPermanent g0 "Gray Ogre"
  let bears := Tests.namedPermanent g0 "Grizzly Bears"
  match replayCompleteGame g0
      ["main phase", "pass", s!"block {bears.id} {ogre.id}", "concede"] with
  | .ok g' =>
    g'.over && !g'.log.any (fun s => Tests.mentions s "postcombat main")
  | .error _ => false

-- `ignore` is not cancelled when the other player uses `main phase`.

#guard describeCheckResult (Tests.started.record (GameEvent.gameEnded Tests.started.turnNumber (.won ⟨0⟩))) == "Winner: Chandra"

#guard shouldWriteOutput false false true "first"

#guard !shouldWriteOutput false false true "state"

#guard !shouldWriteOutput false false true "visible"

#guard shouldAutoPay Tests.targetedBolt []

#guard !shouldAutoPay Tests.paidHunter []

#guard shouldAutoPay Tests.proposedBauble []

#guard shouldAutoPay Tests.titaniaPaidDiscard []


#guard shouldAutoPass Tests.started []

#guard
  let g := Tests.readyToDeclareAttackers.objects.foldl
    (fun g o => Tests.setTapped g o.id true)
    Tests.readyToDeclareAttackers
  shouldAutoNoAttack g []

#guard
  let g := Tests.readyToDeclareBlockers.objects.foldl (fun g o =>
    if g.controlledBy o ⟨1⟩ then Tests.setTapped g o.id true else g)
    Tests.readyToDeclareBlockers
  !shouldAutoNoBlock g ["noblock"]

#guard !shouldAutoTarget Tests.proposedSmite ["target opponent"]

end MtgDemoCheck5

/-! ## Consolidated from `Check6.lean` -/

namespace MtgDemoCheck6

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

#guard shouldAutoTarget Tests.proposedEquip []

#guard targetCommand Tests.proposedBolt ⟨0⟩ (Target.player ⟨1⟩) == "target opponent"

#guard (autoTargetStep? Tests.proposedBolt []).isNone

#guard
  let tid := (Tests.namedPermanent Tests.proposedSmite "Grizzly Bears").id
  match autoTargetStep? Tests.proposedSmite [] with
  | some (.ok (_, cmd)) =>
    let parts := cmd.splitOn " "
    match applyInteractiveAsActor Tests.proposedSmite (parts.headD "") (parts.drop 1) with
    | .ok g' => g'.stack.back!.targets == #[Target.permanent tid]
    | .error _ => false
  | _ => false


#guard looksLikeDeckFile "alice.txt"

#guard !looksLikeDeckFile "red"


#guard deckAssignmentLine { name := "Chandra", deck := .welcome .red } ==
  "Chandra uses the red Hobbit Welcome Deck."

#guard
  match parseArgs ["--multiplayer"] with
  | .ok opt => opt.interactive && opt.multiplayer && !opt.playerView
  | _ => false


#guard
  match parseArgs ["--visible"] with
  | .error msg => msg == "--visible requires --interactive or --multiplayer"
  | .ok _ => false


#guard
  match parseArgs ["--input", "opening.txt"] with
  | .error msg => msg == "--input requires --interactive or --multiplayer"
  | .ok _ => false


#guard
  match parseArgs [] with
  | .ok opt => !opt.constructed
  | _ => false


#guard
  match parseArgsWithFlags [] ["--constructed"] with
  | .ok opt => opt.constructed
  | _ => false


#guard
  match Start.start (demoConfig 1) with
  | .ok g => g.format == .limited
  | .error _ => false


#guard
  match parseArgsWithFlags ["--norandom", "--input", "opening.txt"] ["--norandom"] with
  | .ok opt => opt.norandom
  | _ => false


#guard
  match parseArgs ["--check", "--multiplayer", "--input", "foo.txt"] with
  | .ok opt => opt.check && opt.interactive && opt.multiplayer
  | _ => false

end MtgDemoCheck6

/-! ## Consolidated from `Check7.lean` -/

namespace MtgDemoCheck7

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

#guard
  match parseArgs ["--check", "--input", "foo.txt"] with
  | .ok opt =>
    match checkCompleteGame opt demoSeats ["first Chandra", "keep", "keep", "concede"] with
    | .ok g => g.over && describeCheckResult g == "Winner: Nissa"
    | .error _ => false
  | _ => false


#guard
  match parseArgs ["--interactive", "--input", "--visible"] with
  | .error msg => msg == "Missing input file path"
  | .ok _ => false


#guard
  match parseArgs ["--interactive", "--input", "opening.txt", "--output", "session.txt"] with
  | .ok opt => opt.inputFile == some "opening.txt" && opt.outputFile == some "session.txt"
  | _ => false


#guard
  match parseArgs ["--auto", "--output", "session.txt"] with
  | .error msg => msg == "--output requires --interactive or --multiplayer"
  | .ok _ => false

end MtgDemoCheck7

/-! ## Consolidated from `Check8.lean` -/

namespace MtgDemoCheck8

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

#guard
  match parseArgs ["--deck", "--seed", "1"] with
  | .error msg => msg == "Missing deck color, built-in deck ID, or deck list file"
  | .ok _ => false


#guard
  match parseArgs ["--chandra", "white"] with
  | .error msg => msg == "Unknown argument: --chandra"
  | .ok _ => false


#guard
  match parseArgs ["--multiplayer", "--decides", "Chandra"] with
  | .ok opt => opt.interactive && opt.multiplayer && opt.decides == some 0
  | _ => false


#guard
  match parseArgs [
      "--name", "Elspeth", "--deck", "white",
      "--name", "Jace", "--deck", "blue",
      "--decides", "Nissa"] with
  | .error msg => msg == "No player named Nissa"
  | .ok _ => false


#guard
  match parseArgsWithFlags
      ["--interactive", "--input", "opening.txt"] ["--visible"] with
  | .ok opt => opt.interactive && opt.playerView && opt.inputFile == some "opening.txt"
  | _ => false


#guard
  match parseArgsWithFlags ["--input", "opening.txt"] ["--interactive"] with
  | .ok opt => opt.interactive && !opt.multiplayer && opt.inputFile == some "opening.txt"
  | _ => false


#guard
  match parseArgsWithFlags
      ["--interactive", "--input", "opening.txt"]
      ["--name Elspeth --deck white", "--name Jace --deck blue"] with
  | .ok opt => opt.players == elspethJace
  | _ => false


#guard
  match parseDecider defaultDemoPlayers ["Nissa"] with
  | .ok 1 => true
  | _ => false

end MtgDemoCheck8

/-! ## Player-action parity checks -/

namespace MtgDemoActionParity

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

private def addColorless (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.record (GameEvent.manaAdded g.turnNumber p (Array.replicate n { mana := .colorless }))

-- 1. `play <id> back`, `cast <id> back`, `cast <id> prototype`, `cast <id> omen`,
--    `cast <id> right`, `cast <id> fuse`, and `suspend <id>`.
#guard
  let p0 : PlayerId := ⟨0⟩
  -- 1a. `play <id> back` (MDFC land back face: Sink into Stupor // Soporific Springs).
  let gLand0 := Tests.addToHand Tests.afterDraw sinkIntoStupor p0
  let mdfcLandId := (Tests.handCardNamed gLand0 p0 "Sink into Stupor").id
  let playBackOk :=
    (match applyInteractiveAsActor gLand0 "play" [toString mdfcLandId, "extra"] with
     | .error msg => msg == playUsage
     | .ok _ => false) &&
    (match applyLoggedAction gLand0 "play" [toString mdfcLandId, "back"] s!"play {mdfcLandId} back" with
     | .ok (g1, cmds) =>
       let gFinal :=
         match g1.pending with
         | .chooseReplacement .. => (applyInteractiveAsActor g1 "decline" []).toOption.getD g1
         | _ => g1
       cmds == #[s!"play {mdfcLandId} back"] &&
         gFinal.battlefield.any fun o => gFinal.isLand o && gFinal.controlledBy o p0
     | .error _ => false)
  -- 1b. `cast <id> back` (MDFC spell back face).
  let backSpell : CardDef := {
    name := "Back Bolt"
    manaCost := ManaCost.ofColor .red
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let frontSpell : CardDef := {
    name := "Front Card"
    manaCost := ManaCost.ofColor .blue
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
    otherFace := some backSpell
    isModalDfc := true
  }
  let gBack0 := Tests.withRedMana (Tests.addToHand Tests.afterDraw frontSpell p0) p0 1
  let backCardId := (Tests.handCardNamed gBack0 p0 "Front Card").id
  let castBackOk :=
    match applyInteractiveAsActor gBack0 "cast" [toString backCardId, "back"] with
    | .ok g1 =>
      match applyInteractiveAsActor g1 "pay" [] with
      | .ok g2 =>
        let gRes := Tests.Idle.settle g2 40
        (gRes.player p0).life == (gBack0.player p0).life + 2
      | .error _ => false
    | .error _ => false
  -- 1c. `cast <id> prototype`.
  let protoCard : CardDef := {
    name := "Proto Golem"
    manaCost := ManaCost.ofGeneric 6
    types := #[.artifact, .creature]
    subtypes := #[.golem]
    power := some (.fixed 6)
    toughness := some (.fixed 6)
    keywords := #[.prototype (ManaCost.ofColor .white) 2 2]
  }
  let gProto0 := Tests.withWhiteMana (Tests.addToHand Tests.afterDraw protoCard p0) p0 1
  let protoId := (Tests.handCardNamed gProto0 p0 "Proto Golem").id
  let castProtoOk :=
    match applyInteractiveAsActor gProto0 "cast" [toString protoId, "prototype"] with
    | .ok g1 =>
      match applyInteractiveAsActor g1 "pay" [] with
      | .ok g2 =>
        let gRes := Tests.Idle.settle g2 40
        gRes.battlefield.any fun o =>
          o.name == "Proto Golem" && gRes.power o == 2 && gRes.toughness o == 2
      | .error _ => false
    | .error _ => false
  -- 1d. `cast <id> omen`.
  let omenCard : CardDef := {
    grizzlyBears with
    name := "Omen Bear"
    manaCost := ManaCost.ofGenericAndColor 3 .green
    subFaces := #[{
      kind := .omen
      name := "Bear's Omen"
      manaCost := ManaCost.ofColor .white
      types := #[.sorcery]
      subtypes := #[.omen]
      spellAbility := some { effect := Effect.gainLife 3 }
    }]
  }
  let gOmen0 := Tests.withWhiteMana (Tests.addToHand Tests.afterDraw omenCard p0) p0 1
  let omenId := (Tests.handCardNamed gOmen0 p0 "Omen Bear").id
  let castOmenOk :=
    match applyInteractiveAsActor gOmen0 "cast" [toString omenId, "omen"] with
    | .ok g1 =>
      match applyInteractiveAsActor g1 "pay" [] with
      | .ok g2 =>
        let gRes := Tests.Idle.settle g2 40
        (gRes.player p0).life == (gOmen0.player p0).life + 3
      | .error _ => false
    | .error _ => false
  -- 1e. `cast <id> right` and `cast <id> fuse`.
  let fuseCard : CardDef := {
    name := "LifeLeft"
    manaCost := ManaCost.ofColor .white
    types := #[.sorcery]
    keywords := #[.simple (.mechanic .fuse)]
    spellAbility := some { effect := Effect.gainLife 2 }
    subFaces := #[{
      kind := .split
      name := "LifeRight"
      manaCost := ManaCost.ofColor .green
      types := #[.sorcery]
      keywords := #[.simple (.mechanic .fuse)]
      spellAbility := some { effect := Effect.gainLife 3 }
    }]
  }
  let gFuse0 := Tests.withGreenMana (Tests.withWhiteMana (Tests.addToHand Tests.afterDraw fuseCard p0) p0 1) p0 1
  let fuseId := (Tests.handCardNamed gFuse0 p0 "LifeLeft").id
  let castRightOk :=
    match applyInteractiveAsActor gFuse0 "cast" [toString fuseId, "right"] with
    | .ok g1 =>
      match applyInteractiveAsActor g1 "pay" [] with
      | .ok g2 =>
        let gRes := Tests.Idle.settle g2 40
        (gRes.player p0).life == (gFuse0.player p0).life + 3
      | .error _ => false
    | .error _ => false
  let castFuseOk :=
    match applyInteractiveAsActor gFuse0 "cast" [toString fuseId, "fuse"] with
    | .ok g1 =>
      match applyInteractiveAsActor g1 "pay" [] with
      | .ok g2 =>
        let gRes := Tests.Idle.settle g2 40
        (gRes.player p0).life == (gFuse0.player p0).life + 5
      | .error _ => false
    | .error _ => false
  -- 1f. `suspend <id>`.
  let susCard : CardDef := {
    name := "Suspended Spell"
    manaCost := ManaCost.ofGenericAndColor 4 .blue
    types := #[.sorcery]
    keywords := #[.suspend 2 (CostSpec.ofMana (ManaCost.ofColor .blue))]
    spellAbility := some { effect := Effect.gainLife 4 }
  }
  let gSus0 := Tests.withBlueMana (Tests.addToHand Tests.afterDraw susCard p0) p0 1
  let susId := (Tests.handCardNamed gSus0 p0 "Suspended Spell").id
  let suspendOk :=
    (match applyInteractiveAsActor gSus0 "suspend" [] with
     | .error msg => msg == "usage: suspend <id>"
     | .ok _ => false) &&
    (match applyInteractiveAsActor gSus0 "suspend" [toString susId] with
     | .ok g1 =>
       g1.objects.any fun o =>
         o.zone == .exile && o.name == "Suspended Spell" && o.status.counterCount .time == 2
     | .error _ => false)
  playBackOk && castBackOk && castProtoOk && castOmenOk && castRightOk && castFuseOk && suspendOk

-- 2. `unlock <id> [left|right]` for Room permanents (CR 116.2m / 709.5).
#guard
  let p0 : PlayerId := ⟨0⟩
  let roomCard : CardDef := {
    name := "Left Room"
    manaCost := ManaCost.ofColor .white
    types := #[.enchantment]
    subtypes := #[.room]
    subFaces := #[{
      kind := .split
      name := "Right Room"
      manaCost := ManaCost.ofColor .blue
      types := #[.enchantment]
      subtypes := #[.room]
    }]
  }
  let g0 := Tests.withBlueMana (Tests.withWhiteMana (Tests.addPermanent Tests.afterDraw roomCard p0 p0) p0 1) p0 1
  let rid := (g0.permanentsOf p0).find? (·.name == "Left Room") |>.get!.id
  -- Both doors locked: bare `unlock <id>` asks for left/right; `unlock <id> left` unlocks left.
  let bothLockedErr :=
    match applyInteractiveAsActor g0 "unlock" [toString rid] with
    | .error msg => Tests.mentions msg "left" && Tests.mentions msg "right"
    | .ok _ => false
  let badArgErr :=
    match applyInteractiveAsActor g0 "unlock" [toString rid, "middle"] with
    | .error msg => msg == unlockUsage
    | .ok _ => false
  let unlockSequenceOk :=
    match applyInteractiveAsActor g0 "unlock" [toString rid, "left"] with
    | .ok g1 =>
      match applyInteractiveAsActor g1 "pay" [] with
      | .ok g2 =>
        let leftDone := (g2.object! rid).status.leftDoorUnlocked && !(g2.object! rid).status.rightDoorUnlocked
        -- Now only right door is locked, so bare `unlock <id>` picks right automatically!
        match applyInteractiveAsActor g2 "unlock" [toString rid] with
        | .ok g3 =>
          match applyInteractiveAsActor g3 "pay" [] with
          | .ok g4 =>
            leftDone && (g4.object! rid).status.leftDoorUnlocked && (g4.object! rid).status.rightDoorUnlocked
          | .error _ => false
        | .error _ => false
      | .error _ => false
    | .error _ => false
  bothLockedErr && badArgErr && unlockSequenceOk

-- 3. `pay-life [<n>]`, `forage`, `behold`, and `blight`.
#guard
  let p0 : PlayerId := ⟨0⟩
  -- 3a. Channel `pay-life` and `pay-life <n>`.
  let gChan := Tests.afterDraw.createEffect (.playerRule p0 .payLifeForColorlessAsManaAbility .untilEndOfTurn)
  let baseLife := (gChan.player p0).life
  let payLifeManaOk :=
    (match applyInteractiveAsActor gChan "pay-life" [] with
     | .ok g1 => (g1.player p0).life == baseLife - 1 && (g1.player p0).manaPool.colorless == 1
     | .error _ => false) &&
    (match applyInteractiveAsActor gChan "pay-life" ["3"] with
     | .ok g3 => (g3.player p0).life == baseLife - 3 && (g3.player p0).manaPool.colorless == 3
     | .error _ => false) &&
    (match applyInteractiveAsActor gChan "pay-life" ["0"] with
     | .error _ => true
     | .ok _ => false) &&
    (match applyInteractiveAsActor gChan "pay-life" ["abc"] with
     | .error msg => msg == payLifeUsage
     | .ok _ => false)
  -- 3b. Additional-cost choices: `pay-life`, `forage`, `behold`, `blight`.
  let mkAddSpell (nm : String) (altItem : CostItem) : CardDef := {
    name := nm
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[{
        cost := { items := #[.or #[CostSpec.ofGeneric 2, { items := #[altItem] }]] }
      }]
    }
  }
  let gPl0 := addColorless (Tests.addToHand Tests.afterDraw (mkAddSpell "Life Add" (.payLife (.const 3))) p0) p0 2
  let plId := (Tests.handCardNamed gPl0 p0 "Life Add").id
  let addPayLifeOk :=
    match applyInteractiveAsActor gPl0 "cast" [toString plId] with
    | .ok gPrompt =>
      gPrompt.pending == .chooseAdditionalCost p0 &&
        (match applyInteractiveAsActor gPrompt "pay-life" [] with
         | .ok gChosen =>
           match applyInteractiveAsActor gChosen "pay" [] with
           | .ok gPaid =>
             let gRes := Tests.Idle.settle gPaid 40
             (gRes.player p0).life == (gPl0.player p0).life - 3 + 1
           | .error _ => false
         | .error _ => false) &&
        (match applyInteractiveAsActor gPrompt "forage" [] with
         | .error _ => true
         | .ok _ => false)
    | .error _ => false
  -- Forage additional cost (with 3 cards in graveyard).
  let gFor0 :=
    Tests.insertObject
      (Tests.insertObject
        (Tests.insertObject
          (addColorless (Tests.addToHand Tests.afterDraw (mkAddSpell "Forage Add" .forage) p0) p0 2)
          forest p0 (.graveyard p0))
        mountain p0 (.graveyard p0))
      island p0 (.graveyard p0)
  let forId := (Tests.handCardNamed gFor0 p0 "Forage Add").id
  let addForageOk :=
    match applyInteractiveAsActor gFor0 "cast" [toString forId] with
    | .ok gPrompt =>
      gPrompt.pending == .chooseAdditionalCost p0 &&
        (match applyInteractiveAsActor gPrompt "forage" [] with
         | .ok gChosen => gChosen.pending != .chooseAdditionalCost p0
         | .error _ => false) &&
        (match applyInteractiveAsActor gPrompt "behold" [] with
         | .error _ => true
         | .ok _ => false)
    | .error _ => false
  -- Behold additional cost (with a Dragon creature on battlefield) and optionalBehold.
  let dragonDef : CardDef := { grizzlyBears with name := "Mini Dragon", subtypes := #[.dragon] }
  let gBeh0 := Tests.addPermanent (addColorless (Tests.addToHand Tests.afterDraw (mkAddSpell "Behold Add" (.behold .dragon 1 false)) p0) p0 2) dragonDef p0 p0
  let behId := (Tests.handCardNamed gBeh0 p0 "Behold Add").id
  let addBeholdOk :=
    match applyInteractiveAsActor gBeh0 "cast" [toString behId] with
    | .ok gPrompt =>
      gPrompt.pending == .chooseAdditionalCost p0 &&
        (match applyInteractiveAsActor gPrompt "behold" [] with
         | .ok gChosen => gChosen.pending != .chooseAdditionalCost p0
         | .error _ => false)
    | .error _ => false
  -- Blight additional cost (with a creature on battlefield).
  let gBli0 := Tests.addPermanent (addColorless (Tests.addToHand Tests.afterDraw (mkAddSpell "Blight Add" (.blight (.const 1))) p0) p0 2) grizzlyBears p0 p0
  let bliId := (Tests.handCardNamed gBli0 p0 "Blight Add").id
  let addBlightOk :=
    match applyInteractiveAsActor gBli0 "cast" [toString bliId] with
    | .ok gPrompt =>
      gPrompt.pending == .chooseAdditionalCost p0 &&
        (match applyInteractiveAsActor gPrompt "blight" [] with
         | .ok gChosen => gChosen.pending != .chooseAdditionalCost p0
         | .error _ => false)
    | .error _ => false
  payLifeManaOk && addPayLifeOk && addForageOk && addBeholdOk && addBlightOk

-- 4. `alt [none]`, `squad [<n>|none]`, `replicate [<n>|none]`, `repeat [<n>|none]`,
--    `teamwork [none]`, `accept`/`decline`, `autopay` blockers, and CR 724.5 player control.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  -- 4a. `alt` / `accept` / `decline` on Morph (`chooseAlternativeCast`).
  let morphDef : CardDef := {
    grizzlyBears with
    name := "Morph Parity"
    manaCost := ManaCost.ofGenericAndColor 3 .green
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gM0 := Tests.withGreenMana (addColorless (Tests.addToHand Tests.afterDraw morphDef p0) p0 4) p0 2
  let mId := (Tests.handCardNamed gM0 p0 "Morph Parity").id
  let altOk :=
    match applyInteractiveAsActor gM0 "cast" [toString mId] with
    | .ok gP =>
      let autopayErr :=
        match applyAutopayAsActor gP [] with
        | .error msg => Tests.mentions msg "alternative cost"
        | .ok _ => false
      let badArg :=
        match applyInteractiveAsActor gP "alt" ["foo"] with
        | .error msg => msg == altUsage
        | .ok _ => false
      let payAlt :=
        match applyInteractiveAsActor gP "alt" [] with
        | .ok g1 => g1.pending == .activateManaAbilities p0 && g1.proposedSpell.any (·.chosenAltCast == some .morph)
        | .error _ => false
      let acceptAlt :=
        match applyInteractiveAsActor gP "accept" [] with
        | .ok g1 => g1.proposedSpell.any (·.chosenAltCast == some .morph)
        | .error _ => false
      let altNone :=
        match applyInteractiveAsActor gP "alt" ["none"] with
        | .ok g1 => g1.proposedSpell.any (·.chosenAltCast.isNone)
        | .error _ => false
      let declineAlt :=
        match applyInteractiveAsActor gP "decline" [] with
        | .ok g1 => g1.proposedSpell.any (·.chosenAltCast.isNone)
        | .error _ => false
      let ctrl :=
        let gC := gP.setPlayerControl p1 p0
        gC.actor == some p1 &&
          (applyInteractiveAsActor gC "alt" []).isOk &&
          (match applyInteractiveAction gC p0 "alt" [] with
           | .error msg => Tests.mentions msg "CR 724.5"
           | .ok _ => false)
      autopayErr && badArg && payAlt && acceptAlt && altNone && declineAlt && ctrl
    | .error _ => false
  -- 4b. `squad` / `repeat` / `decline` on `.chooseRepeatableCost p0 .squad`.
  let squadDef : CardDef := {
    grizzlyBears with
    name := "Squad Parity"
    manaCost := ManaCost.ofColor .white
    keywords := #[.squad (CostSpec.ofGeneric 2)]
  }
  let gS0 := Tests.withWhiteMana (addColorless (Tests.addToHand Tests.afterDraw squadDef p0) p0 4) p0 1
  let sId := (Tests.handCardNamed gS0 p0 "Squad Parity").id
  let squadOk :=
    match applyInteractiveAsActor gS0 "cast" [toString sId] with
    | .ok gP =>
      let autopayErr :=
        match applyAutopayAsActor gP [] with
        | .error msg => Tests.mentions msg "squad"
        | .ok _ => false
      let wrongCmd :=
        match applyInteractiveAsActor gP "replicate" ["1"] with
        | .error msg => msg == "Not time to announce replicate"
        | .ok _ => false
      let sq2 :=
        match applyInteractiveAsActor gP "squad" ["2"] with
        | .ok g1 =>
          match applyInteractiveAsActor g1 "pay" [] with
          | .ok g2 =>
            let gRes := Tests.Idle.settle g2 40
            (gRes.battlefield.filter (fun o => o.name == "Squad Parity")).size == 3
          | .error _ => false
        | .error _ => false
      let sqBare := (applyInteractiveAsActor gP "squad" []).isOk
      let sqNone := (applyInteractiveAsActor gP "squad" ["none"]).isOk
      let repAlias := (applyInteractiveAsActor gP "repeat" ["1"]).isOk
      let decl := (applyInteractiveAsActor gP "decline" []).isOk
      autopayErr && wrongCmd && sq2 && sqBare && sqNone && repAlias && decl
    | .error _ => false
  -- 4c. `replicate` / `repeat` / `decline` on `.chooseRepeatableCost p0 .replicate`.
  let repDef : CardDef := {
    name := "Replicate Parity"
    manaCost := ManaCost.ofColor .red
    types := #[.sorcery]
    keywords := #[.replicate (CostSpec.ofGeneric 1)]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gR0 := Tests.withRedMana (addColorless (Tests.addToHand Tests.afterDraw repDef p0) p0 2) p0 1
  let rId := (Tests.handCardNamed gR0 p0 "Replicate Parity").id
  let replicateOk :=
    match applyInteractiveAsActor gR0 "cast" [toString rId] with
    | .ok gP =>
      let autopayErr :=
        match applyAutopayAsActor gP [] with
        | .error msg => Tests.mentions msg "replicate"
        | .ok _ => false
      let wrongCmd :=
        match applyInteractiveAsActor gP "squad" ["1"] with
        | .error msg => msg == "Not time to announce squad"
        | .ok _ => false
      let rep2 :=
        match applyInteractiveAsActor gR0 "cast" [toString rId] with
        | .ok gP2 =>
          match applyInteractiveAsActor gP2 "replicate" ["2"] with
          | .ok g1 =>
            match applyInteractiveAsActor g1 "pay" [] with
            | .ok g2 =>
              let gRes := Tests.Idle.settle g2 40
              (gRes.player p0).life == (gR0.player p0).life + 6
            | .error _ => false
          | .error _ => false
        | .error _ => false
      let repBare := (applyInteractiveAsActor gP "replicate" []).isOk
      let repNone := (applyInteractiveAsActor gP "replicate" ["none"]).isOk
      autopayErr && wrongCmd && rep2 && repBare && repNone
    | .error _ => false
  -- 4d. `teamwork` / `accept` / `decline` on `.chooseTeamwork p0`.
  let twDef : CardDef := {
    name := "Teamwork Parity"
    manaCost := ManaCost.ofColor .white
    types := #[.sorcery]
    keywords := #[.teamwork 2]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gT0 := Tests.addPermanent (Tests.withWhiteMana (Tests.addToHand Tests.afterDraw twDef p0) p0 1) grizzlyBears p0 p0
  let tId := (Tests.handCardNamed gT0 p0 "Teamwork Parity").id
  let twBearId := (gT0.permanentsOf p0).find? (·.name == grizzlyBears.name) |>.get!.id
  let teamworkOk :=
    match applyInteractiveAsActor gT0 "cast" [toString tId] with
    | .ok gP =>
      let autopayErr :=
        match applyAutopayAsActor gP [] with
        | .error msg => Tests.mentions msg "teamwork"
        | .ok _ => false
      let badArg :=
        match applyInteractiveAsActor gP "teamwork" ["2"] with
        | .error msg => msg == teamworkUsage
        | .ok _ => false
      let twYes :=
        match applyInteractiveAsActor gP "teamwork" [] with
        | .ok g1 =>
          match g1.pending with
          | .resolutionChoice _ (.payProposalCost _ (.teamworkCreatures 2)) =>
            match applyInteractiveAsActor g1 "choose" [toString twBearId] with
            | .ok g2 => g2.proposedSpell.any (·.teamworkPaid)
            | .error _ => false
          | _ => false
        | .error _ => false
      let twAcc :=
        match applyInteractiveAsActor gP "accept" [] with
        | .ok g1 =>
          match g1.pending with
          | .resolutionChoice _ (.payProposalCost _ (.teamworkCreatures 2)) => true
          | _ => false
        | .error _ => false
      let twNone :=
        match applyInteractiveAsActor gP "teamwork" ["none"] with
        | .ok g1 => g1.pending == .activateManaAbilities p0 && g1.proposedSpell.any (!·.teamworkPaid)
        | .error _ => false
      let twDecl :=
        match applyInteractiveAsActor gP "decline" [] with
        | .ok g1 => g1.pending == .activateManaAbilities p0 && g1.proposedSpell.any (!·.teamworkPaid)
        | .error _ => false
      autopayErr && badArg && twYes && twAcc && twNone && twDecl
    | .error _ => false
  altOk && squadOk && replicateOk && teamworkOk

-- 5a. `attack` onto a Battle & with `exert`, and `assign` onto a Battle.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let exertBear : CardDef := {
    grizzlyBears with
    name := "Exert Bear"
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    keywords := #[.simple .trample]
    staticAbilities := #[.ruleModifying none (.combat (.mayExertAsItAttacks .self false))]
  }
  let battleDef : CardDef := {
    name := "Parity Siege"
    types := #[.battle]
    subtypes := #[.siege]
    defense := some 5
  }
  let gAtkPre :=
    Tests.addPermanent
      (Tests.addPermanent
        (Tests.addPermanent Tests.readyToDeclareAttackers exertBear p0 p0)
        battleDef p1 p1)
      grizzlyBears p1 p1
  let exId := (gAtkPre.permanentsOf p0).find? (·.name == "Exert Bear") |>.get!.id
  let batId := (gAtkPre.permanentsOf p1).find? (·.name == "Parity Siege") |>.get!.id
  let blkId := (gAtkPre.permanentsOf p1).find? (·.name == grizzlyBears.name) |>.get!.id
  let gAtk0 := gAtkPre.record (GameEvent.counters gAtkPre.turnNumber (some p1)
    (gAtkPre.snapshot (gAtkPre.object! batId)) .defense 5 false (.gameRule .staticAbility))
  match applyInteractiveAsActor gAtk0 "attack" [toString exId, "at", toString batId, "exert", toString exId] with
  | .ok g1 =>
    let (lo, hi) := g1.turnEventRange g1.turnNumber
    let exerted := GameEvent.exertedThisTurn g1.events g1.turnNumber exId lo hi
    let atkBattle := (g1.object! exId).status.attackingTarget == some (.battle batId)
    let parsedAssign :=
      match parseCombatAssignments g1 p0 [toString exId, toString blkId, "2", toString exId, toString batId, "2"] with
      | .ok asgns => asgns == #[{ source := exId, toCreatures := #[(blkId, 2)], toPlayer := 2 }]
      | .error _ => false
    exerted && atkBattle && parsedAssign
  | .error _ => false

-- 5b. `parseTarget` returns `.card` for non-battlefield objects (e.g. exile) and
--     `applyTarget` works during `.retargetStackObjects` (both player and permanent).
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gEx := Tests.insertObject Tests.afterDraw grizzlyBears p0 .exile
  let exCardId := (gEx.objects.filter (·.zone == .exile)).back!.id
  let exileTargetOk :=
    match parseTarget gEx p0 (toString exCardId) with
    | .ok t => t == Target.card exCardId
    | .error _ => false
  let gRet0 := Tests.addPermanent (Tests.withRedMana (Tests.addToHand Tests.afterDraw lightningBolt p0) p0 1) grizzlyBears p1 p1
  let boltId := (Tests.handCardNamed gRet0 p0 "Lightning Bolt").id
  let p1BearId := (gRet0.permanentsOf p1).find? (·.name == grizzlyBears.name) |>.get!.id
  let gRetCast := mustApply (mustApply (mustApply gRet0 p0 (.cast boltId)) p0 (.target (.player p1))) p0 .pay
  let stackBoltId := gRetCast.stack.back!.objectId
  let gRetPrompt := gRetCast.change (.pending (.resolutionChoice p0 (.retargetStackObjects #[stackBoltId])))
  let retargetOk :=
    (match applyInteractiveAsActor gRetPrompt "target" [toString p1BearId] with
     | .ok g1 => g1.stack.back!.targets == #[Target.permanent p1BearId]
     | .error _ => false) &&
    (match applyInteractiveAsActor gRetPrompt "target" ["Chandra"] with
     | .ok g1 => g1.stack.back!.targets == #[Target.player p0]
     | .error _ => false)
  exileTargetOk && retargetOk

-- 5c. Zero-mana activated mana ability (`mana <id> 1` and `mana <id> 1 none`).
#guard
  let p0 : PlayerId := ⟨0⟩
  let zeroManaDef : CardDef := {
    name := "Zero Mana Rock"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[])]
  }
  let gZm0 := Tests.addPermanent Tests.afterDraw zeroManaDef p0 p0
  let zmId := (gZm0.permanentsOf p0).find? (·.name == "Zero Mana Rock") |>.get!.id
  (applyInteractiveAsActor gZm0 "mana" [toString zmId, "1"]).isOk &&
    (applyInteractiveAsActor gZm0 "mana" [toString zmId, "1", "none"]).isOk

-- 5d. `pay` on non-mana `chooseBool`, `choose none` / `waterbend` / `pay` on waterbend.
#guard
  let p0 : PlayerId := ⟨0⟩
  let gBoolLife :=
    Tests.afterDraw.change (.pending (.resolutionChoice p0
      (.chooseBool "pay 2 life?" (some { items := #[.payLife (.const 2)] }) 1 .decline .interp)))
  let payBoolLifeOk :=
    match applyInteractiveAsActor gBoolLife "pay" [] with
    | .ok g1 => (g1.player p0).life == (gBoolLife.player p0).life - 2
    | .error _ => false
  let gWbRes0 := Tests.addPermanent (addColorless Tests.afterDraw p0 2) grizzlyBears p0 p0
  let wbBearId := (gWbRes0.permanentsOf p0).find? (·.name == grizzlyBears.name) |>.get!.id
  let gWbRes :=
    gWbRes0.change (.pending (.resolutionChoice p0
      (.chooseObjects {
        candidates := #[wbBearId]
        prompt := "waterbend {2}"
        policy := .range 0 1 true
        action := .waterbendResolutionTap p0 (ManaCost.ofGeneric 2) 2 .noop .noop (.gameRule .spellCast)
      })))
  let wbResOk :=
    (applyInteractiveAsActor gWbRes "pay" []).isOk &&
    (applyInteractiveAsActor gWbRes "choose" ["none"]).isOk &&
    (applyInteractiveAsActor gWbRes "waterbend" ["none"]).isOk &&
    (match applyInteractiveAsActor gWbRes "waterbend" [toString wbBearId] with
     | .ok g1 => (g1.object! wbBearId).status.tapped
     | .error _ => false)
  payBoolLifeOk && wbResOk

-- 5e. Numeric `x <n>` and `mode <n>` (including `0`), while indexed `.chooseMode` rejects `mode 0`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let gNumRange :=
    Tests.afterDraw.change (.pending (.resolutionChoice p0 (.chooseOption (.numberRange 0 5 "choose 0-5"))))
  let gDrawUpTo :=
    Tests.afterDraw.change (.pending (.resolutionChoice p0 (.chooseOption (.drawUpTo 3 #[] (.gameRule .spellCast)))))
  let gIndexedMode := Tests.afterDraw.change (.pending (.chooseMode p0))
  (applyInteractiveAsActor gNumRange "x" ["0"]).isOk &&
    (applyInteractiveAsActor gNumRange "mode" ["0"]).isOk &&
    (applyInteractiveAsActor gNumRange "x" ["3"]).isOk &&
    (applyInteractiveAsActor gDrawUpTo "x" ["0"]).isOk &&
    (applyInteractiveAsActor gDrawUpTo "mode" ["2"]).isOk &&
    (match applyInteractiveAsActor gIndexedMode "mode" ["0"] with
     | .error msg => msg == modeUsage
     | .ok _ => false)

-- 5f. `top`, bare `bottom` (library placement & clash placement), `scry bottom ... top ...`, and blank `name`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let tuckDef : CardDef := { grizzlyBears with name := "Tuck Bear" }
  let gTuck0 := Tests.addPermanent Tests.afterDraw tuckDef p0 p0
  let tuckId := (gTuck0.permanentsOf p0).find? (·.name == "Tuck Bear") |>.get!.id
  let gLibPlace :=
    gTuck0.change (.pending (.resolutionChoice p0
      (.chooseOption (.mode (.interp true "top" (some tuckId)) #[0, 1] "top or bottom"))))
  let topLibId := (Tests.afterDraw.player p0).library.back!
  let gClashPlace :=
    Tests.afterDraw.change (.pending (.resolutionChoice p0
      (.chooseOption (.clashPlacement #[(p0, topLibId)] #[] p0 true (.gameRule .spellCast)))))
  let topBottomOk :=
    (match applyInteractiveAsActor gLibPlace "top" [] with
     | .ok g1 => ((g1.player p0).library.back?.bind g1.findObject?).any (·.name == "Tuck Bear")
     | .error _ => false) &&
    (match applyInteractiveAsActor gLibPlace "bottom" [] with
     | .ok g1 => ((g1.player p0).library[0]?.bind g1.findObject?).any (·.name == "Tuck Bear")
     | .error _ => false) &&
    (match applyInteractiveAsActor gClashPlace "top" [] with
     | .ok g1 => (g1.player p0).library.back? == some topLibId
     | .error _ => false) &&
    (match applyInteractiveAsActor gClashPlace "bottom" [] with
     | .ok g1 =>
       (g1.player p0).library.back? != some topLibId &&
         (g1.followMovedToZone? topLibId (· == .library p0)).any fun o =>
           (g1.player p0).library[0]? == some o.id
     | .error _ => false) &&
    (match applyInteractiveAsActor gLibPlace "top" ["extra"] with
     | .error msg => msg == topUsage
     | .ok _ => false)
  let lib := (Tests.afterDraw.player p0).library
  let scryA := lib[lib.size - 1]!
  let scryB := lib[lib.size - 2]!
  let gScry := Tests.afterDraw.change (.pending (.scry p0 2 2))
  let scryBottomFirstOk :=
    match applyInteractiveAsActor gScry "scry" ["bottom", toString scryA, "top", toString scryB] with
    | .ok g1 =>
      (g1.player p0).library[0]? == some scryA && (g1.player p0).library.back? == some scryB
    | .error _ => false
  let nameBlankOk :=
    match applyInteractiveAsActor Tests.afterDraw "name" ["   "] with
    | .error msg => msg == "usage: name <card name>"
    | .ok _ => false
  topBottomOk && scryBottomFirstOk && nameBlankOk

-- 6. Multi-branch non-mana additional-cost choice (Dusk Mangler: sacrifice a creature,
--    discard a card, or pay 4 life).
private def duskManglerDef : CardDef :=
  fromOracle [
    "Dusk Mangler",
    "{5}{B}{B}",
    "Creature — Horror",
    "5/4",
    "As an additional cost to cast this spell, sacrifice a creature, discard a card, or pay 4 life.",
    "When this creature enters, each opponent sacrifices a creature of their choice, discards a card, and loses 4 life."
  ]

private def duskManglerSetup : Game × ObjectId × ObjectId × ObjectId × Int :=
  let p0 : PlayerId := ⟨0⟩
  let g0 :=
    Tests.addPermanent
      (Tests.addToHand
        (Tests.withBlackMana (addColorless (Tests.addToHand (Tests.emptyHand Tests.afterDraw p0) duskManglerDef p0) p0 5) p0 2)
        forest p0)
      grizzlyBears p0 p0
  let dmId := (Tests.handCardNamed g0 p0 "Dusk Mangler").id
  let handCardId := (Tests.handCardNamed g0 p0 "Forest").id
  let bearId := (g0.permanentsOf p0).find? (·.name == grizzlyBears.name) |>.get!.id
  (g0, dmId, handCardId, bearId, (g0.player p0).life)

-- 6a. `cast` opens `.chooseAdditionalCost` and rejects `pay-extra` (no `{0}` bypass).
#guard
  let p0 : PlayerId := ⟨0⟩
  let (g0, dmId, _, _, _) := duskManglerSetup
  match applyInteractiveAsActor g0 "cast" [toString dmId] with
  | .ok gPrompt =>
    gPrompt.pending == .chooseAdditionalCost p0 &&
      match applyInteractiveAsActor gPrompt "pay-extra" [] with
      | .error msg => Tests.mentions msg "no extra-mana additional cost option"
      | .ok _ => false
  | .error _ => false

-- 6b. `sacrifice` selects branch 0 (sacrifice a creature), NOT pay 4 life.
#guard
  let p0 : PlayerId := ⟨0⟩
  let (g0, dmId, _, bearId, baseLife) := duskManglerSetup
  match applyInteractiveAsActor g0 "cast" [toString dmId] with
  | .ok gPrompt =>
    match applyInteractiveAsActor gPrompt "sacrifice" [] with
    | .ok gChosen =>
      gChosen.pending == .activateManaAbilities p0 &&
        gChosen.proposedSpell.any (fun pr => pr.needsSacrificeOther && pr.payLife == 0) &&
        match applyInteractiveAsActor gChosen "pay" [] with
        | .ok gSacPrompt =>
          match applyInteractiveAsActor gSacPrompt "sacrifice" [toString bearId] with
          | .ok gCast =>
            (gCast.player p0).life == baseLife &&
              gCast.stack.any (fun e => (gCast.findObject? e.objectId).any (·.name == "Dusk Mangler")) &&
              !(gCast.permanentsOf p0).any (·.id == bearId)
          | .error _ => false
        | .error _ => false
    | .error _ => false
  | .error _ => false

-- 6c. `discard` selects branch 1 (discard a card), NOT pay 4 life.
#guard
  let p0 : PlayerId := ⟨0⟩
  let (g0, dmId, handCardId, _, baseLife) := duskManglerSetup
  match applyInteractiveAsActor g0 "cast" [toString dmId] with
  | .ok gPrompt =>
    match applyInteractiveAsActor gPrompt "discard" [] with
    | .ok gChosen =>
      gChosen.pending == .activateManaAbilities p0 &&
        gChosen.proposedSpell.any (fun pr => pr.needsDiscardCard && pr.payLife == 0) &&
        match applyInteractiveAsActor gChosen "pay" [] with
        | .ok gDiscPrompt =>
          match applyInteractiveAsActor gDiscPrompt "discard" [toString handCardId] with
          | .ok gCast =>
            (gCast.player p0).life == baseLife &&
              gCast.stack.any (fun e => (gCast.findObject? e.objectId).any (·.name == "Dusk Mangler")) &&
              !(gCast.player p0).hand.contains handCardId
          | .error _ => false
        | .error _ => false
    | .error _ => false
  | .error _ => false

-- 6d. `pay-life` selects branch 2 (pay 4 life) without requiring sacrifice or discard.
#guard
  let p0 : PlayerId := ⟨0⟩
  let (g0, dmId, handCardId, bearId, baseLife) := duskManglerSetup
  match applyInteractiveAsActor g0 "cast" [toString dmId] with
  | .ok gPrompt =>
    match applyInteractiveAsActor gPrompt "pay-life" [] with
    | .ok gChosen =>
      gChosen.pending == .activateManaAbilities p0 &&
        gChosen.proposedSpell.any (fun pr => pr.payLife == 4 && !pr.needsSacrificeOther && !pr.needsDiscardCard) &&
        match applyInteractiveAsActor gChosen "pay" [] with
        | .ok gCast =>
          (gCast.player p0).life == baseLife - 4 &&
            gCast.stack.any (fun e => (gCast.findObject? e.objectId).any (·.name == "Dusk Mangler")) &&
            (gCast.permanentsOf p0).any (·.id == bearId) &&
            (gCast.player p0).hand.contains handCardId
        | .error _ => false
    | .error _ => false
  | .error _ => false

-- 6e. 1-based `mode 1` / `mode 2` / `mode 3` select the corresponding branches, and `Agent.choose` succeeds.
#guard
  let p0 : PlayerId := ⟨0⟩
  let (g0, dmId, _, _, _) := duskManglerSetup
  match applyInteractiveAsActor g0 "cast" [toString dmId] with
  | .ok gPrompt =>
    (match applyInteractiveAsActor gPrompt "mode" ["1"] with
     | .ok g1 => g1.proposedSpell.any (·.needsSacrificeOther)
     | .error _ => false) &&
    (match applyInteractiveAsActor gPrompt "mode" ["2"] with
     | .ok g2 => g2.proposedSpell.any (·.needsDiscardCard)
     | .error _ => false) &&
    (match applyInteractiveAsActor gPrompt "mode" ["3"] with
     | .ok g3 => g3.proposedSpell.any (fun pr => pr.payLife == 4)
     | .error _ => false) &&
    (match Agent.choose gPrompt p0 with
     | some act => (gPrompt.apply p0 act).isOk
     | none => false)
  | .error _ => false

-- 6f. Soaring Stoneglider (`exile two cards from your graveyard or pay {1}{W}`):
--     `mode 1` announces exile -> `pay` -> `choose <g1> <g2>` exiles both cards from graveyard;
--     `pay-extra` pays `{1}{W}` without exiling graveyard cards; `Agent.choose` succeeds.
private def soaringStonegliderDef : CardDef :=
  fromOracle [
    "Soaring Stoneglider",
    "{2}{W}",
    "Creature — Elephant Cleric",
    "4/3",
    "As an additional cost to cast this spell, exile two cards from your graveyard or pay {1}{W}.",
    "Flying, vigilance"
  ]

#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 :=
    Tests.addToGraveyard
      (Tests.addToGraveyard
        (Tests.withWhiteMana (addColorless (Tests.addToHand (Tests.emptyHand Tests.afterDraw p0) soaringStonegliderDef p0) p0 3) p0 2)
        forest p0)
      grizzlyBears p0
  let ssId := (Tests.handCardNamed g0 p0 "Soaring Stoneglider").id
  let gyIds := (g0.player p0).graveyard
  match gyIds[0]?, gyIds[1]? with
  | some gy1, some gy2 =>
    match applyInteractiveAsActor g0 "cast" [toString ssId] with
    | .ok gPrompt =>
      let mode1Ok :=
        match applyInteractiveAsActor gPrompt "mode" ["1"] with
        | .ok gChosen =>
          match applyInteractiveAsActor gChosen "pay" [] with
          | .ok gExilePrompt =>
            match applyInteractiveAsActor gExilePrompt "choose" [toString gy1, toString gy2] with
            | .ok gCast =>
              gCast.stack.any (fun e => (gCast.findObject? e.objectId).any (·.name == "Soaring Stoneglider")) &&
                (gCast.player p0).graveyard.isEmpty &&
                (gCast.zoneObjects .exile).size ≥ 2
            | .error _ => false
          | .error _ => false
        | .error _ => false
      let payExtraOk :=
        match applyInteractiveAsActor gPrompt "pay-extra" [] with
        | .ok gChosen =>
          match applyInteractiveAsActor gChosen "pay" [] with
          | .ok gCast =>
            gCast.stack.any (fun e => (gCast.findObject? e.objectId).any (·.name == "Soaring Stoneglider")) &&
              (gCast.player p0).graveyard.size == 2
          | .error _ => false
        | .error _ => false
      let agentOk :=
        match Agent.choose gPrompt p0 with
        | some act => (gPrompt.apply p0 act).isOk
        | none => false
      mode1Ok && payExtraOk && agentOk
    | .error _ => false
  | _, _ => false

-- 6g. Thunderherd Migration (`reveal a Dinosaur card from your hand or pay {1}`):
--     `mode 1` succeeds with a Dinosaur in hand and reveals it on payment, rejects without a Dinosaur,
--     and `Agent.choose` picks `pay-extra` when no Dinosaur is in hand.
private def thunderherdMigrationDef : CardDef :=
  fromOracle [
    "Thunderherd Migration",
    "{1}{G}",
    "Sorcery",
    "As an additional cost to cast this spell, reveal a Dinosaur card from your hand or pay {1}.",
    "Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

private def testDinoDef : CardDef :=
  fromOracle [
    "Test Dinosaur",
    "{3}{G}",
    "Creature — Dinosaur",
    "4/4"
  ]

#guard
  let p0 : PlayerId := ⟨0⟩
  let gWithDino :=
    Tests.addToHand
      (Tests.withGreenMana (addColorless (Tests.addToHand (Tests.emptyHand Tests.afterDraw p0) thunderherdMigrationDef p0) p0 2) p0 1)
      testDinoDef p0
  let tmId := (Tests.handCardNamed gWithDino p0 "Thunderherd Migration").id
  let withDinoOk :=
    match applyInteractiveAsActor gWithDino "cast" [toString tmId] with
    | .ok gPrompt =>
      match applyInteractiveAsActor gPrompt "mode" ["1"] with
      | .ok gChosen =>
        match applyInteractiveAsActor gChosen "pay" [] with
        | .ok gCast =>
          gCast.stack.any (fun e => (gCast.findObject? e.objectId).any (·.name == "Thunderherd Migration")) &&
            gCast.log.any (fun l => Tests.mentions l "reveals Test Dinosaur from their hand")
        | .error _ => false
      | .error _ => false
    | .error _ => false
  let gNoDino :=
    Tests.withGreenMana (addColorless (Tests.addToHand (Tests.emptyHand Tests.afterDraw p0) thunderherdMigrationDef p0) p0 2) p0 1
  let tmId2 := (Tests.handCardNamed gNoDino p0 "Thunderherd Migration").id
  let noDinoOk :=
    match applyInteractiveAsActor gNoDino "cast" [toString tmId2] with
    | .ok gPrompt =>
      (match applyInteractiveAsActor gPrompt "mode" ["1"] with
       | .error msg => Tests.mentions msg "reveal a Dinosaur card from your hand"
       | .ok _ => false) &&
      (match Agent.choose gPrompt p0 with
       | some act => (gPrompt.apply p0 act).isOk
       | none => false)
    | .error _ => false
  withDinoOk && noDinoOk

-- 6h. Monstrous Emergence (`choose a creature you control or reveal a creature card from your hand`):
--     `pay-extra` is rejected, both `mode 1` (choose creature on battlefield) and `mode 2`
--     (reveal creature card from hand) complete and deal that creature's power as damage on resolution,
--     and `Agent.choose` selects a playable `chooseMode` branch that succeeds.
private def monstrousEmergenceDef : CardDef :=
  fromOracle [
    "Monstrous Emergence",
    "{1}{G}",
    "Sorcery",
    "As an additional cost to cast this spell, choose a creature you control or reveal a creature card from your hand.",
    "Monstrous Emergence deals damage equal to the power of the creature you chose or the card you revealed to target creature."
  ]

private def testWurmDef : CardDef :=
  fromOracle [
    "Test Wurm",
    "{4}{G}{G}",
    "Creature — Wurm",
    "6/4"
  ]

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gBase :=
    Tests.addPermanent
      (Tests.withGreenMana (addColorless (Tests.addToHand (Tests.emptyHand Tests.afterDraw p0) monstrousEmergenceDef p0) p0 1) p0 1)
      grizzlyBears p1 p1
  let oppBearId := (gBase.permanentsOf p1).find? (·.name == grizzlyBears.name) |>.get!.id
  -- Branch 1 (`mode 1`: choose a creature you control):
  let g1 := Tests.addPermanent gBase testWurmDef p0 p0
  let meId1 := (Tests.handCardNamed g1 p0 "Monstrous Emergence").id
  let mode1Ok :=
    match applyInteractiveAsActor g1 "cast" [toString meId1] with
    | .ok gPrompt =>
      !(applyInteractiveAsActor gPrompt "pay-extra" []).isOk &&
      (match applyInteractiveAsActor gPrompt "mode" ["1"] with
       | .ok gTarg =>
         match applyInteractiveAsActor gTarg "target" [toString oppBearId] with
         | .ok gMana =>
           match applyInteractiveAsActor gMana "pay" [] with
           | .ok gCast =>
             let gRes := passBoth gCast
             gCast.stack.any (fun e => (gCast.findObject? e.objectId).any (·.name == "Monstrous Emergence")) &&
               !(gRes.permanentsOf p1).any (·.id == oppBearId)
           | .error _ => false
         | .error _ => false
       | .error _ => false)
    | .error _ => false
  -- Branch 2 (`mode 2`: reveal a creature card from your hand; no creature controlled by p0):
  let g2 := Tests.addToHand gBase testWurmDef p0
  let meId2 := (Tests.handCardNamed g2 p0 "Monstrous Emergence").id
  let mode2Ok :=
    match applyInteractiveAsActor g2 "cast" [toString meId2] with
    | .ok gPrompt =>
      (match Agent.choose gPrompt p0 with
       | some act@(.chooseMode 1) => (gPrompt.apply p0 act).isOk
       | _ => false) &&
      (match applyInteractiveAsActor gPrompt "mode" ["2"] with
       | .ok gTarg =>
         match applyInteractiveAsActor gTarg "target" [toString oppBearId] with
         | .ok gMana =>
           match applyInteractiveAsActor gMana "pay" [] with
           | .ok gCast =>
             let gRes := passBoth gCast
             gCast.log.any (fun l => Tests.mentions l "reveals Test Wurm from their hand") &&
               !(gRes.permanentsOf p1).any (·.id == oppBearId)
           | .error _ => false
         | .error _ => false
       | .error _ => false)
    | .error _ => false
  mode1Ok && mode2Ok

-- 6i. Lethal Throwdown (`sacrifice a creature or sacrifice a modified creature`):
--     `mode 2` is rejected when only unmodified creatures exist, and once announced
--     only a modified creature may be sacrificed at payment time (rejecting an unmodified bear
--     and drawing a card when the modified creature is sacrificed).
private def lethalThrowdownDef : CardDef :=
  fromOracle [
    "Lethal Throwdown",
    "{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature or sacrifice a modified creature. (Equipment, Auras you control, and counters are modifications.)",
    "Destroy target creature or planeswalker. If the modified creature was sacrificed, draw a card."
  ]

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gUnmod :=
    Tests.addPermanent
      (Tests.addPermanent
        (Tests.withBlackMana (Tests.addToHand (Tests.emptyHand Tests.afterDraw p0) lethalThrowdownDef p0) p0 1)
        grizzlyBears p0 p0)
      grizzlyBears p1 p1
  let ltId1 := (Tests.handCardNamed gUnmod p0 "Lethal Throwdown").id
  let rejectNoModOk :=
    match applyInteractiveAsActor gUnmod "cast" [toString ltId1] with
    | .ok gPrompt =>
      match applyInteractiveAsActor gPrompt "mode" ["2"] with
      | .error msg => Tests.mentions msg "requires sacrificing a modified creature"
      | .ok _ => false
    | .error _ => false
  let gWithBothPre := Tests.addPermanent gUnmod testWurmDef p0 p0
  let unmodBearId := (gWithBothPre.permanentsOf p0).find? (·.name == grizzlyBears.name) |>.get!.id
  let modWurmId := (gWithBothPre.permanentsOf p0).find? (·.name == "Test Wurm") |>.get!.id
  let oppBearId := (gWithBothPre.permanentsOf p1).find? (·.name == grizzlyBears.name) |>.get!.id
  let gWithBoth :=
    gWithBothPre.record (GameEvent.counters gWithBothPre.turnNumber (some p0)
      (gWithBothPre.snapshot (gWithBothPre.object! modWurmId)) .plusOnePlusOne 1 false (.gameRule .staticAbility))
  let ltId2 := (Tests.handCardNamed gWithBoth p0 "Lethal Throwdown").id
  let handBefore := (gWithBoth.player p0).hand.size
  let honorModFilterOk :=
    match applyInteractiveAsActor gWithBoth "cast" [toString ltId2] with
    | .ok gPrompt =>
      match applyInteractiveAsActor gPrompt "mode" ["2"] with
      | .ok gTarg =>
        match applyInteractiveAsActor gTarg "target" [toString oppBearId] with
        | .ok gMana =>
          match applyInteractiveAsActor gMana "pay" [] with
          | .ok gSacPrompt =>
            !(applyInteractiveAsActor gSacPrompt "sacrifice" [toString unmodBearId]).isOk &&
            match applyInteractiveAsActor gSacPrompt "sacrifice" [toString modWurmId] with
            | .ok gCast =>
              let gRes := passBoth gCast
              !(gRes.permanentsOf p1).any (·.id == oppBearId) &&
                !(gRes.permanentsOf p0).any (·.id == modWurmId) &&
                (gRes.permanentsOf p0).any (·.id == unmodBearId) &&
                (gRes.player p0).hand.size == handBefore
            | .error _ => false
          | .error _ => false
        | .error _ => false
      | .error _ => false
    | .error _ => false
  rejectNoModOk && honorModFilterOk

-- 6j. Demand Answers (`sacrifice an artifact or discard a card`):
--     choosing `sacrifice` with only a creature on board reports `"requires sacrificing an artifact"`
--     (using the branch's actual sacrifice phrase rather than `"an artifact or creature"`).
private def demandAnswersDef : CardDef :=
  fromOracle [
    "Demand Answers",
    "{1}{R}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice an artifact or discard a card.",
    "Draw two cards."
  ]

#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 :=
    Tests.addPermanent
      (Tests.addToHand
        (Tests.withRedMana (addColorless (Tests.addToHand (Tests.emptyHand Tests.afterDraw p0) demandAnswersDef p0) p0 1) p0 1)
        forest p0)
      grizzlyBears p0 p0
  let daId := (Tests.handCardNamed g0 p0 "Demand Answers").id
  match applyInteractiveAsActor g0 "cast" [toString daId] with
  | .ok gPrompt =>
    (match applyInteractiveAsActor gPrompt "sacrifice" [] with
     | .error msg => Tests.mentions msg "requires sacrificing an artifact" && !Tests.mentions msg "artifact or creature"
     | .ok _ => false) &&
    (applyInteractiveAsActor gPrompt "discard" []).isOk
  | .error _ => false

end MtgDemoActionParity
end
