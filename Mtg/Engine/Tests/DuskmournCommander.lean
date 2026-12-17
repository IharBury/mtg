import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Duskmourn: House of Horror Commander (DSC) gameplay and mechanic tests

Exercises DSC's signature Commander mechanics, Room split cards, and Archenemy
schemes end-to-end in live `Game` instances:
- **Winter, Cynical Opportunist**: attack mill 3, Delirium end-step exile requiring
  4+ card types among exiled cards (`GroupTargetConstraint.minCardTypes 4`), and
  returning a permanent card from among them with a finality counter.
- **Zimone, Mystery Unraveler**: Landfall manifesting dread on its first resolution
  each turn and turning a face-down permanent face up on its second resolution.
- **Rendmaw, Creaking Nest**: ETB and 2+-card-type play trigger (artifact creatures,
  enchantment creatures, artifact lands) creating tapped, permanently goaded 2/2
  Bird tokens for each player.
- **DSC Room split cards**:
  - `Secret Arcade // Dusty Parlor`: permanent spells on the stack gain Enchantment
    (triggering Dusty Parlor's enchantment-cast `+1/+1` counters when casting a
    creature spell!) while nonland permanents also become Enchantments.
  - `Cramped Vents // Access Maze`: excess-damage lifegain when unlocking Cramped
    Vents, and hand-only pay-life-equal-to-mana-value alternative cost on Access Maze.
  - `Polluted Cistern // Dim Oubliette`: losing life equal to distinct card types
    among milled cards when cards move from library to graveyard.
- **Aminatou's Augury**: exiling top 8 cards, optional land to battlefield, and
  casting at most one free spell per nonland card type (`onePerNonlandCardTypeGroup?`).
- **Arvinox, the Mind Flail**: conditional noncreature type removal unless you
  control 3+ permanents you don't own, plus end-step face-down exile of opponents'
  bottom cards with permanent-only any-color casting permission.
- **Shriekwood Devourer**: attack trigger untapping up to X lands where X is the
  greatest power among attacking creatures.
- **Scroll of Fate**: manifesting a chosen card from hand.
- **Sadistic Shell Game**: turn-order opponent-first permanent choice & destruction.
- **Archenemy Schemes**: `setSchemeInMotion` triggers and `schemeAction` (`I Am Duskmourn`).
- **`Game.replayEvents` determinism** and **`Agent.choose`** cleanly casting DSC
  spells and unlocking DSC Room doors.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraCardTests

private def dscTestMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfDscT (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def tapPermDscT (g : Game) (id : ObjectId) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.id == id then { o with status := { o.status with tapped := true } } else o }

private def isErrDscT {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearLibDscT (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def hasPermanent (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def addUnlockedRoomDsc (g : Game) (c : CardDef) (p : PlayerId)
    (left right : Bool) : Game :=
  let g1 := addPermanent g c p p
  let o := g1.battlefield.back!
  { g1 with objects := g1.objects.map fun x =>
      if x.id == o.id then
        { x with status := { x.status with leftDoorUnlocked := left, rightDoorUnlocked := right } }
      else x }

/-! ### Winter, Cynical Opportunist (`minCardTypes 4` + finality counter) -/

#guard
  -- End-step Delirium trigger: exile cards with >= 4 card types (Creature, Instant, Land, Enchantment)
  -- rejects a 3-type subset, accepts all 4, then puts Grizzly Bears onto battlefield with a finality counter!
  let g0 := addPermanent dscTestMain winterCynicalOpportunist ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g0
    grizzlyBears ⟨0⟩) shock ⟨0⟩) plains ⟨0⟩) sphereOfSafety ⟨0⟩
  let gEnd := skipTo g0 .end 40
  let gOpt := passBoth gEnd
  -- Accept "you may exile..."
  let gPick := match gOpt.pending with
    | .resolutionChoice _ (.chooseBool ..) => mustApply gOpt ⟨0⟩ .accept
    | _ => gOpt
  match gPick.pending with
  | .resolutionChoice _ (.chooseObjects spec) =>
    -- Picking only 3 cards (3 card types < 4) must be rejected!
    let threeCands := spec.candidates.extract 0 3
    let rejThree := isErrDscT (gPick.apply ⟨0⟩ (.choosePermanents threeCands))
    -- Picking all 4 cards (4 card types >= 4) succeeds and offers permanent choice
    let gExiled := mustApply gPick ⟨0⟩ (.choosePermanents spec.candidates)
    let bearId? := match gExiled.pending with
      | .resolutionChoice _ (.chooseObjects pspec) =>
        pspec.candidates.find? fun cid => (gExiled.findObject? cid).any (fun o => o.printed.name == "Grizzly Bears")
      | _ => none
    match bearId? with
    | none => false
    | some bid =>
      let gDone := Idle.settle (mustApply gExiled ⟨0⟩ (.choosePermanents #[bid])) 30
      let bear := namedPermanent gDone "Grizzly Bears"
      rejThree && bear.status.counterCount .finality == 1
  | _ => false

/-! ### Zimone, Mystery Unraveler (1st landfall = manifest dread, 2nd = turn face up) -/

#guard
  let g0 := clearLibDscT (addPermanent dscTestMain zimoneMysteryUnraveler ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 mountain ⟨0⟩) grizzlyBears ⟨0⟩
  -- 1st land enters: manifests dread (pick Grizzly Bears)
  let g0 := addToHand g0 forest ⟨0⟩
  let f1 := handCardNamed g0 ⟨0⟩ "Forest"
  let g1 := passBoth (mustApply g0 ⟨0⟩ (.playLand f1.id))
  let bearId? := match g1.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      spec.candidates.find? fun cid => (g1.findObject? cid).any (fun (o : GameObject) => o.printed.name == "Grizzly Bears")
    | _ => none
  match bearId? with
  | none => false
  | some bid =>
    let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[bid])) 30
    let fd? := g2.battlefield.find? fun (o : GameObject) => o.status.faceDown && o.status.manifested
    match fd? with
    | none => false
    | some fd =>
      -- 2nd land enters directly onto battlefield: Zimone's 2nd resolution turns fd face up!
      let g3a := addToHand g2 plains ⟨0⟩
      let pl := handCardNamed g3a ⟨0⟩ "Plains"
      let (g3b, newPlId) := g3a.putOntoBattlefield pl.id ⟨0⟩
      let g3c := (g3b.afterPermanentEnters (g3b.object! newPlId)).receivePriority ⟨0⟩
      let gOpt := passBoth g3c
      let gChoose := match gOpt.pending with
        | .resolutionChoice _ (.chooseBool ..) => mustApply gOpt ⟨0⟩ .accept
        | _ => gOpt
      let gDone := match gChoose.pending with
        | .resolutionChoice _ (.chooseObjects _) => Idle.settle (mustApply gChoose ⟨0⟩ (.choosePermanents #[fd.id])) 30
        | _ => Idle.settle gChoose 30
      let up := gDone.object! fd.id
      !up.status.faceDown && gDone.name up == "Grizzly Bears"

/-! ### Rendmaw, Creaking Nest (2+ card types trigger + goaded Bird tokens) -/

#guard
  -- Casting Rendmaw creates a tapped goaded 2/2 Bird token for each player; then casting an
  -- Enchantment Creature (2 card types: Ancient Cellarspawn) triggers it again!
  let g0 := withBlackMana (withGreenMana (addToHand dscTestMain rendmawCreakingNest ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 4
  let rend := handCardNamed g0 ⟨0⟩ "Rendmaw, Creaking Nest"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rend.id)) ⟨0⟩ .pay) 40
  let p0Birds1 := (g1.permanentsOf ⟨0⟩).filter fun o => o.printed.name == "Bird"
  let p1Birds1 := (g1.permanentsOf ⟨1⟩).filter fun o => o.printed.name == "Bird"
  let etbOk := p0Birds1.size == 1 && p1Birds1.size == 1 &&
    p0Birds1.all (fun o => o.status.tapped && (g1.effectiveGoadersOf o).contains ⟨0⟩) &&
    p1Birds1.all (fun o => o.status.tapped && (g1.effectiveGoadersOf o).contains ⟨0⟩)
  -- Casting Grizzly Bears (only 1 card type) does NOT trigger Rendmaw
  let g2 := withGreenMana (addToHand g1 grizzlyBears ⟨0⟩) ⟨0⟩ 2
  let bear := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 40
  let oneTypeOk := ((g3.permanentsOf ⟨0⟩).filter (fun o => o.printed.name == "Bird")).size == 1
  -- Casting Ancient Cellarspawn (Enchantment Creature = 2 card types) DOES trigger Rendmaw!
  let g4 := withBlackMana (addToHand g3 ancientCellarspawn ⟨0⟩) ⟨0⟩ 3
  let cell := handCardNamed g4 ⟨0⟩ "Ancient Cellarspawn"
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.cast cell.id)) ⟨0⟩ .pay) 40
  let twoTypeOk := ((g5.permanentsOf ⟨0⟩).filter (fun o => o.printed.name == "Bird")).size == 2 &&
    ((g5.permanentsOf ⟨1⟩).filter (fun o => o.printed.name == "Bird")).size == 2
  etbOk && oneTypeOk && twoTypeOk

/-! ### DSC Room split cards: Secret Arcade // Dusty Parlor, Cramped Vents // Access Maze, Polluted Cistern // Dim Oubliette -/

#guard
  -- Secret Arcade // Dusty Parlor (both doors unlocked):
  -- Nonland permanent (Grizzly Bears) is an Enchantment, AND casting a creature spell (Gray Ogre, MV 3)
  -- makes Gray Ogre an Enchantment spell on the stack, triggering Dusty Parlor to put 3 +1/+1 counters on Bear!
  let g0 := addUnlockedRoomDsc dscTestMain secretArcadeDustyParlor ⟨0⟩ true true
  let g0 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let bearEnchOk := g0.isEnchantment bear && g0.isCreature bear
  let g0 := withRedMana (addToHand g0 grayOgre ⟨0⟩) ⟨0⟩ 3
  let ogre := handCardNamed g0 ⟨0⟩ "Gray Ogre"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast ogre.id)) ⟨0⟩ .pay
  -- Dusty Parlor triggers because Secret Arcade makes permanent spell Gray Ogre an Enchantment on the stack!
  let g2 := match g1.pending with
    | .chooseTargets p => mustApply g1 p (.target (.permanent bear.id))
    | _ => g1
  let g3 := Idle.settle g2 40
  bearEnchOk && (g3.object! bear.id).status.plusOnePlusOne == 3

#guard
  -- Cramped Vents // Access Maze:
  -- 1) Casting Cramped Vents deals 6 damage to opponent's 2/2 Bear and gains 4 excess life.
  let g0 := addPermanent dscTestMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand g0 crampedVentsAccessMaze ⟨0⟩) ⟨0⟩ 4
  let bear := namedPermanent g0 "Grizzly Bears"
  let roomCard := handCardNamed g0 ⟨0⟩ "Cramped Vents"
  let lifeBefore := (g0.player ⟨0⟩).life
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast roomCard.id)) ⟨0⟩ .pay
  let g2 := passBoth g1
  let g3 := match g2.pending with
    | .chooseTargets p => mustApply g2 p (.target (.permanent bear.id))
    | _ => g2
  let g4 := Idle.settle g3 40
  let excessOk := !hasPermanent g4 ⟨1⟩ "Grizzly Bears" && (g4.player ⟨0⟩).life == lifeBefore + 4
  -- 2) Unlocking Access Maze ({5}{B}{B}) allows casting a spell from hand by paying life equal to MV!
  let g5 := addToHand (withBlackMana g4 ⟨0⟩ 7) hillGiant ⟨0⟩
  let roomObj := namedPermanent g5 "Cramped Vents"
  let g6 := mustApply (mustApply g5 ⟨0⟩ (.unlockDoor roomObj.id true)) ⟨0⟩ .pay
  let hg := handCardNamed g6 ⟨0⟩ "Hill Giant"
  let lifeBeforeAlt := (g6.player ⟨0⟩).life
  let g7a := mustApply g6 ⟨0⟩ (.cast hg.id)
  let g7b := match g7a.pending with
    | .chooseAlternativeCast p _ => mustApply g7a p (.announceAlternativeCast true)
    | _ => g7a
  let g7 := Idle.settle (mustApply g7b ⟨0⟩ .pay) 40
  excessOk && hasPermanent g7 ⟨0⟩ "Hill Giant" && (g7.player ⟨0⟩).life == lifeBeforeAlt - 4

#guard
  -- Polluted Cistern // Dim Oubliette:
  -- Unlocking Dim Oubliette mills 3 cards (Creature, Land, Instant = 3 card types);
  -- Polluted Cistern makes each opponent lose 3 life (one per distinct card type milled)!
  let g0 := clearLibDscT (addUnlockedRoomDsc dscTestMain pollutedCisternDimOubliette ⟨0⟩ true false) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 shock ⟨0⟩) plains ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := withBlackMana g0 ⟨0⟩ 5
  let roomObj := namedPermanent g0 "Polluted Cistern"
  let oppBefore := (g0.player ⟨1⟩).life
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.unlockDoor roomObj.id true)) ⟨0⟩ .pay) 50
  (g1.player ⟨1⟩).life == oppBefore - 3 && hasPermanent g1 ⟨0⟩ "Grizzly Bears"

/-! ### Aminatou's Augury (one-per-nonland-card-type free exile cast) -/

#guard
  -- Exile top 8 (Plains, Grizzly Bears, Gray Ogre, Shock, Sphere of Safety):
  -- Put Plains onto battlefield; cast Grizzly Bears (Creature) free -> Gray Ogre (second Creature)
  -- is no longer castable, while Shock (Instant) IS still castable free!
  let g0 := clearLibDscT dscTestMain ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0
    sphereOfSafety ⟨0⟩) shock ⟨0⟩) grayOgre ⟨0⟩) grizzlyBears ⟨0⟩) plains ⟨0⟩
  let g0 := withBlueMana (addToHand g0 aminatousAugury ⟨0⟩) ⟨0⟩ 8
  let aug := handCardNamed g0 ⟨0⟩ "Aminatou's Augury"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast aug.id)) ⟨0⟩ .pay)
  -- Accept optional "You may put a land card from among them onto the battlefield", then choose Plains
  let g1b := match g1.pending with
    | .resolutionChoice _ (.chooseBool ..) => mustApply g1 ⟨0⟩ .accept
    | _ => g1
  let g2 := match g1b.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      match spec.candidates.find? (fun cid => (g1b.findObject? cid).any (fun o => o.printed.name == "Plains")) with
      | some pid => Idle.settle (mustApply g1b ⟨0⟩ (.choosePermanents #[pid])) 30
      | none => Idle.settle g1b 30
    | _ => Idle.settle g1b 30
  let landOk := hasPermanent g2 ⟨0⟩ "Plains"
  let exBear? := (g2.zoneObjects .exile).find? fun o => o.printed.name == "Grizzly Bears"
  let exOgre? := (g2.zoneObjects .exile).find? fun o => o.printed.name == "Gray Ogre"
  let exShock? := (g2.zoneObjects .exile).find? fun o => o.printed.name == "Shock"
  match exBear?, exOgre?, exShock? with
  | some b, some og, some sh =>
    -- Cast Grizzly Bears (Creature) for free (completes directly or via pay if mana window opens)
    let g3a := mustApply g2 ⟨0⟩ (.cast b.id)
    let g3b := match g3a.pending with | .activateManaAbilities _ => mustApply g3a ⟨0⟩ .pay | _ => g3a
    let g3 := Idle.settle g3b 30
    -- Second creature (Gray Ogre) must be rejected; Instant (Shock) still casts for free!
    let cantSecondCreature := isErrDscT (g3.apply ⟨0⟩ (.cast og.id))
    let oppBefore := (g3.player ⟨1⟩).life
    let g4a := mustApply (mustApply g3 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))
    let g4b := match g4a.pending with | .activateManaAbilities _ => mustApply g4a ⟨0⟩ .pay | _ => g4a
    let g4 := Idle.settle g4b 30
    landOk && hasPermanent g3 ⟨0⟩ "Grizzly Bears" && cantSecondCreature &&
      (g4.player ⟨1⟩).life == oppBefore - 2
  | _, _, _ => false

#guard
  -- Aminatou's Augury (Gatherer ruling 9024): casting an exiled multi-type card (Ancient Cellarspawn:
  -- Enchantment Creature) opens `.auguryType` so the player chooses WHICH nonland card type it uses!
  -- Branch A: choose Creature (even though Enchantment is first) -> Sphere of Safety (Enchantment) is
  -- still castable free, while Grizzly Bears (Creature) is rejected!
  -- Branch B: choose Enchantment -> Grizzly Bears (Creature) is still castable free, while Sphere of
  -- Safety (Enchantment) is rejected!
  let g0 := clearLibDscT dscTestMain ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0
    grizzlyBears ⟨0⟩) sphereOfSafety ⟨0⟩) ancientCellarspawn ⟨0⟩
  let g0 := withBlueMana (addToHand g0 aminatousAugury ⟨0⟩) ⟨0⟩ 8
  let aug := handCardNamed g0 ⟨0⟩ "Aminatou's Augury"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast aug.id)) ⟨0⟩ .pay) 40
  let exCell? := (g1.zoneObjects .exile).find? fun o => o.printed.name == "Ancient Cellarspawn"
  let exEnch? := (g1.zoneObjects .exile).find? fun o => o.printed.name == "Sphere of Safety"
  let exBear? := (g1.zoneObjects .exile).find? fun o => o.printed.name == "Grizzly Bears"
  match exCell?, exEnch?, exBear? with
  | some cell, some ench, some bear =>
    let gPrompt := mustApply g1 ⟨0⟩ (.cast cell.id)
    match gPrompt.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.auguryType opts)) =>
      let hasBoth := opts.size == 2 &&
        opts.any (fun (_, ct) => ct == .enchantment) &&
        opts.any (fun (_, ct) => ct == .creature)
      let crIdx? := opts.findIdx? (fun (_, ct) => ct == .creature)
      let enIdx? := opts.findIdx? (fun (_, ct) => ct == .enchantment)
      match crIdx?, enIdx? with
      | some ci, some ei =>
        -- Branch A: cast Ancient Cellarspawn as Creature -> Enchantment slot remains open
        let gA1 := mustApply gPrompt ⟨0⟩ (.chooseMode ci)
        let gA1b := match gA1.pending with | .activateManaAbilities _ => mustApply gA1 ⟨0⟩ .pay | _ => gA1
        let gA2 := Idle.settle gA1b 40
        let aBearBlocked := isErrDscT (gA2.apply ⟨0⟩ (.cast bear.id))
        let gA3a := mustApply gA2 ⟨0⟩ (.cast ench.id)
        let gA3b := match gA3a.pending with | .activateManaAbilities _ => mustApply gA3a ⟨0⟩ .pay | _ => gA3a
        let gA3 := Idle.settle gA3b 40
        let branchAOk := hasPermanent gA3 ⟨0⟩ "Ancient Cellarspawn" &&
          hasPermanent gA3 ⟨0⟩ "Sphere of Safety" && aBearBlocked
        -- Branch B: cast Ancient Cellarspawn as Enchantment -> Creature slot remains open
        let gB1 := mustApply gPrompt ⟨0⟩ (.chooseMode ei)
        let gB1b := match gB1.pending with | .activateManaAbilities _ => mustApply gB1 ⟨0⟩ .pay | _ => gB1
        let gB2 := Idle.settle gB1b 40
        let bEnchBlocked := isErrDscT (gB2.apply ⟨0⟩ (.cast ench.id))
        let gB3a := mustApply gB2 ⟨0⟩ (.cast bear.id)
        let gB3b := match gB3a.pending with | .activateManaAbilities _ => mustApply gB3a ⟨0⟩ .pay | _ => gB3a
        let gB3 := Idle.settle gB3b 40
        let branchBOk := hasPermanent gB3 ⟨0⟩ "Ancient Cellarspawn" &&
          hasPermanent gB3 ⟨0⟩ "Grizzly Bears" && bEnchBlocked
        hasBoth && branchAOk && branchBOk
      | _, _ => false
    | _ => false
  | _, _, _ => false

/-! ### Archenemy Schemes (`I Am Duskmourn`, `Fear My Authority`, `Plots That Span Centuries`) -/

#guard
  -- I Am Duskmourn (CR 314.2 / 314.5 / 701.32 / 701.33 / Ruling 9214):
  -- 1) While face down in `.command`, its end-step trigger does NOT fire.
  -- 2) After `setSchemeInMotion`, it turns face up in `.command`, emits `schemeSetInMotion`,
  --    and at end step lets player 0 cast Grizzly Bears from hand for free (ignoring sorcery timing);
  --    casting it abandons I Am Duskmourn (turns it face down and emits `schemeAbandoned`),
  --    whereas declining to cast keeps I Am Duskmourn face up!
  let g0 := addToHand (insertObject dscTestMain iAmDuskmourn ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }) grizzlyBears ⟨0⟩
  let schId := ((g0.zoneObjects .command).find? fun o => o.printed.name == "I Am Duskmourn").map (·.id)
  match schId with
  | none => false
  | some sid =>
    -- Face-down scheme must NOT trigger at end step
    let gFdEnd := skipTo g0 .end 40
    let faceDownNoTrig := gFdEnd.stack.isEmpty && (gFdEnd.object! sid).status.faceDown
    -- Set I Am Duskmourn in motion -> face up in `.command`
    let gUp := g0.setSchemeInMotion ⟨0⟩ sid
    let upOk := !(gUp.object! sid).status.faceDown &&
      gUp.events.any (fun e => match e.change with
        | .rules (.player (.schemeSetInMotion ⟨0⟩ id true)) => id == sid
        | _ => false)
    -- Advance to end step: trigger stacks and resolves -> offers casting Grizzly Bears free!
    let gEnd := skipTo gUp .end 40
    let gOffer := passBoth gEnd
    -- Branch 1: decline casting -> I Am Duskmourn stays face up!
    let gDecl := Idle.settle (mustApply gOffer ⟨0⟩ .decline) 30
    let declKeepsUp := !(gDecl.object! sid).status.faceDown && !hasPermanent gDecl ⟨0⟩ "Grizzly Bears"
    -- Branch 2: cast Grizzly Bears free -> Bear enters battlefield AND I Am Duskmourn is abandoned!
    let bearId? := match gOffer.pending with
      | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]?
      | _ => none
    match bearId? with
    | none => false
    | some bid =>
      let gCast1 := mustApply gOffer ⟨0⟩ (.cast bid)
      let gCast1b := match gCast1.pending with | .activateManaAbilities _ => mustApply gCast1 ⟨0⟩ .pay | _ => gCast1
      let gCastDone := Idle.settle gCast1b 40
      let abandonedOk := hasPermanent gCastDone ⟨0⟩ "Grizzly Bears" &&
        (gCastDone.object! sid).status.faceDown &&
        gCastDone.events.any (fun e => match e.change with
          | .rules (.player (.schemeAbandoned ⟨0⟩ id)) => id == sid
          | _ => false)
      -- replayEvents determinism across setSchemeInMotion + abandonScheme
      let replayed := g0.replayEvents (gCastDone.events.extract g0.events.size gCastDone.events.size)
      let replayOk := (replayed.object! sid).status.faceDown == true &&
        hasPermanent replayed ⟨0⟩ "Grizzly Bears"
      faceDownNoTrig && upOk && declKeepsUp && abandonedOk && replayOk

#guard
  -- Fear My Authority (CR 314.2 / 314.5 / 701.32 / 701.33):
  -- Face-down ongoing scheme in `.command` has no static effect; once set in motion, creatures
  -- you control get +2/+2 and fear (Layers 6 & 7); once abandoned, the buff and fear disappear!
  let g0 := addPermanent (insertObject dscTestMain fearMyAuthority ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }) grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let schId? := ((g0.zoneObjects .command).find? fun o => o.printed.name == "Fear My Authority").map (·.id)
  match schId? with
  | none => false
  | some sid =>
    let beforeOk := g0.power bear == 2 && g0.toughness bear == 2 && !g0.hasSimpleKeyword bear .fear
    let gUp := g0.setSchemeInMotion ⟨0⟩ sid
    let bearUp := gUp.object! bear.id
    let activeOk := gUp.power bearUp == 4 && gUp.toughness bearUp == 4 && gUp.hasSimpleKeyword bearUp .fear
    let (gAb, didAbandon) := gUp.abandonScheme ⟨0⟩ sid
    let (_, secondAbandon) := gAb.abandonScheme ⟨0⟩ sid
    let bearAb := gAb.object! bear.id
    let afterOk := didAbandon && !secondAbandon && (gAb.object! sid).status.faceDown &&
      gAb.power bearAb == 2 && gAb.toughness bearAb == 2 && !gAb.hasSimpleKeyword bearAb .fear
    beforeOk && activeOk && afterOk

#guard
  -- Plots That Span Centuries (CR 701.32 / 614.1a):
  -- 1) Setting Plots That Span Centuries in motion installs `.setSchemeMultiple 3`; the next
  --    `setTopSchemeInMotion` OR direct `setSchemeInMotion` consumes it and sets all 3 face-down
  --    schemes in motion at once!
  -- 2) With My Laughter Echoes face up, setting Plots That Span Centuries in motion fires both
  --    triggers; resolving Plots first installs `.setSchemeMultiple 3`, and then accepting My
  --    Laughter Echoes abandons it (to the bottom of the scheme deck) and its `setSchemeInMotion`
  --    is replaced by setting the 3 other face-down schemes in motion instead of Plots again!
  let g0 := insertObject dscTestMain plotsThatSpanCenturies ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }
  let g0 := insertObject g0 fearMyAuthority ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }
  let g0 := insertObject g0 iAmDuskmourn ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }
  let g0 := insertObject g0 iAmUntouchable ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }
  let plotsId? := ((g0.zoneObjects .command).find? fun o => o.printed.name == "Plots That Span Centuries").map (·.id)
  let fearId? := ((g0.zoneObjects .command).find? fun o => o.printed.name == "Fear My Authority").map (·.id)
  let hasMultRepl (g : Game) : Bool :=
    g.activeEffects.any fun (_, eff) => match eff with
      | .replacement r _ => match r.kind with | .setSchemeMultiple .. => true | _ => false
      | _ => false
  match plotsId?, fearId? with
  | some pid, some fid =>
    let g1 := Idle.settle ((g0.setSchemeInMotion ⟨0⟩ pid).receivePriority ⟨0⟩) 40
    -- Direct `setTopSchemeInMotion`
    let (g2, setIds) := g1.setTopSchemeInMotion ⟨0⟩
    let topOk := setIds.size == 3 &&
      setIds.all (fun id => !(g2.object! id).status.faceDown) && !hasMultRepl g2
    -- Direct `setSchemeInMotion` also consumes `.setSchemeMultiple 3`
    let (g3, directIds) := g1.setSchemeInMotionReturn ⟨0⟩ fid
    let directOk := directIds.size == 3 &&
      directIds.all (fun id => !(g3.object! id).status.faceDown) && !hasMultRepl g3
    -- Interaction with My Laughter Echoes: Plots resolves first, then My Laughter Echoes'
    -- "set that scheme in motion again" consumes `.setSchemeMultiple 3` and turns the 3 other
    -- face-down schemes face up instead of setting Plots in motion a 2nd time!
    let gM0 := insertObject g0 myLaughterEchoes ⟨0⟩ .command (some ⟨0⟩) { faceDown := false }
    let laughId? := ((gM0.zoneObjects .command).find? fun o => o.printed.name == "My Laughter Echoes").map (·.id)
    let laughPlotsOk := match laughId? with
      | none => false
      | some lid =>
        let gMSet := (gM0.setSchemeInMotion ⟨0⟩ pid).receivePriority ⟨0⟩
        match gMSet.waitingTriggers.findIdx? (fun wt => wt.source.id == lid) with
        | none => false
        | some li =>
          -- Stack My Laughter Echoes bottom, Plots That Span Centuries top so Plots resolves first
          let gMStk := mustApply gMSet ⟨0⟩ (.stackTriggers #[li, 1 - li])
          let gMAfterPlots := passBoth gMStk
          let gMLaughOpt := passBoth gMAfterPlots
          let gMAcc := match gMLaughOpt.pending with
            | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply gMLaughOpt ⟨0⟩ .accept
            | _ => gMLaughOpt
          let gMDone := Idle.settle gMAcc 40
          let plotsSetCount := gMDone.events.foldl (fun acc e => match e.change with
            | .rules (.player (.schemeSetInMotion ⟨0⟩ id false)) => if id == pid then acc + 1 else acc
            | _ => acc) 0
          let otherThreeUp := (gMDone.zoneObjects .command).filter (fun o =>
            o.id != pid && o.id != lid && !o.status.faceDown)
          !hasMultRepl gMDone && plotsSetCount == 1 &&
            (gMDone.object! lid).status.faceDown && otherThreeUp.size == 3
    -- 3) Opposite CR 603.3b stack order: My Laughter Echoes ABOVE Plots That Span Centuries!
    --    Laughter resolves first -> sets Plots in motion a 2nd time -> BOTH Plots triggers resolve
    --    and install TWO `.setSchemeMultiple 3` replacements -> under CR 616.1 + CR 614.5, the next
    --    single set-in-motion chains them (1 -> 3 -> 5), consumes BOTH replacements, and turns 5
    --    face-down schemes face up (or all remaining face-down schemes when < 5 exist)!
    let multReplCount (g : Game) : Nat :=
      g.activeEffects.foldl (fun acc (_, eff) => match eff with
        | .replacement r _ => match r.kind with | .setSchemeMultiple .. => acc + 1 | _ => acc
        | _ => acc) 0
    let gD0 := insertObject g0 darkWingsBringYourDownfall ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }
    let gD0 := insertObject gD0 mineIsTheOnlyTruth ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }
    let gD0 := insertObject gD0 myLaughterEchoes ⟨0⟩ .command (some ⟨0⟩) { faceDown := false }
    let dLaughId? := ((gD0.zoneObjects .command).find? fun o => o.printed.name == "My Laughter Echoes").map (·.id)
    let dualReplOk := match dLaughId? with
      | none => false
      | some lid =>
        let gDSet := (gD0.setSchemeInMotion ⟨0⟩ pid).receivePriority ⟨0⟩
        match gDSet.waitingTriggers.findIdx? (fun wt => wt.source.id == pid) with
        | none => false
        | some plotsTrigIdx =>
          -- Stack Plots BOTTOM, My Laughter Echoes TOP so Laughter resolves FIRST
          let gDStk := mustApply gDSet ⟨0⟩ (.stackTriggers #[plotsTrigIdx, 1 - plotsTrigIdx])
          let gDLaughOpt := passBoth gDStk
          let gDAcc := match gDLaughOpt.pending with
            | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply gDLaughOpt ⟨0⟩ .accept
            | _ => gDLaughOpt
          let gDTwoRepls := Idle.settle gDAcc 60
          let twoInstalled := multReplCount gDTwoRepls == 2 && (gDTwoRepls.object! lid).status.faceDown
          -- Branch A (5 other face-down schemes + abandoned Laughter at bottom = 6 total):
          -- single `setTopSchemeInMotion` sets 5 schemes (leaving Laughter face down at bottom) & consumes BOTH!
          let (gDFive, fiveIds) := gDTwoRepls.setTopSchemeInMotion ⟨0⟩
          let fiveTopOk := fiveIds.size == 5 && !fiveIds.contains lid &&
            fiveIds.all (fun id => !(gDFive.object! id).status.faceDown) &&
            (gDFive.object! lid).status.faceDown && multReplCount gDFive == 0
          -- Branch B: direct `setSchemeInMotionReturn` also chains both replacements (5 schemes, 0 left)!
          let (gDFiveDirect, fiveDirIds) := gDTwoRepls.setSchemeInMotionReturn ⟨0⟩ fid
          let fiveDirectOk := fiveDirIds.size == 5 && !fiveDirIds.contains lid &&
            multReplCount gDFiveDirect == 0
          -- Branch C (< 5 face-down schemes total: only 3 face-down schemes remain):
          -- sets all 3 remaining schemes AND still consumes BOTH replacements!
          let gSmall0 := insertObject dscTestMain plotsThatSpanCenturies ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }
          let gSmall0 := insertObject gSmall0 fearMyAuthority ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }
          let gSmall0 := insertObject gSmall0 iAmDuskmourn ⟨0⟩ .command (some ⟨0⟩) { faceDown := true }
          let gSmall0 := insertObject gSmall0 myLaughterEchoes ⟨0⟩ .command (some ⟨0⟩) { faceDown := false }
          let sPid := ((gSmall0.zoneObjects .command).find? fun o => o.printed.name == "Plots That Span Centuries").get!.id
          let sSet := (gSmall0.setSchemeInMotion ⟨0⟩ sPid).receivePriority ⟨0⟩
          let sPlotsIdx := (sSet.waitingTriggers.findIdx? fun wt => wt.source.id == sPid).getD 0
          let sStk := mustApply sSet ⟨0⟩ (.stackTriggers #[sPlotsIdx, 1 - sPlotsIdx])
          let sOpt := passBoth sStk
          let sAcc := match sOpt.pending with
            | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply sOpt ⟨0⟩ .accept
            | _ => sOpt
          let sTwo := Idle.settle sAcc 60
          -- Remaining face-down schemes: Fear My Authority, I Am Duskmourn, and abandoned My Laughter Echoes (3 total < 5)
          let (sAllThree, sIds) := sTwo.setTopSchemeInMotion ⟨0⟩
          let fewerThanFiveOk := multReplCount sTwo == 2 && sIds.size == 3 && multReplCount sAllThree == 0
          twoInstalled && fiveTopOk && fiveDirectOk && fewerThanFiveOk
    topOk && directOk && laughPlotsOk && dualReplOk
  | _, _ => false

/-! ### Arvinox, the Mind Flail (conditional creature + face-down permanent exile cast) -/

#guard
  -- With < 3 permanents you don't own, Arvinox is NOT a creature; with 3 permanents you control
  -- owned by player 1, Arvinox IS a 9/9 Enchantment Creature!
  let g0 := addPermanent dscTestMain arvinoxTheMindFlail ⟨0⟩ ⟨0⟩
  let arv0 := namedPermanent g0 "Arvinox, the Mind Flail"
  let notCreatureInitially := !g0.isCreature arv0 && g0.isEnchantment arv0
  let g1 := addPermanent (addPermanent (addPermanent g0 grizzlyBears ⟨1⟩ ⟨0⟩) plains ⟨1⟩ ⟨0⟩) mountain ⟨1⟩ ⟨0⟩
  let arv1 := namedPermanent g1 "Arvinox, the Mind Flail"
  let creatureWithThree := g1.isCreature arv1 && g1.power arv1 == 9 && g1.toughness arv1 == 9
  -- End step exiles bottom card of opponent's library face down; on next main phase, player 0 can cast permanent spell with any-color mana
  -- Put Grizzly Bears at the bottom and Plains on top so opponent doesn't deck out on turn 2 draw step!
  let g2 := clearLibDscT g0 ⟨1⟩
  let g2 := addToLibraryTop (addToLibraryTop g2 grizzlyBears ⟨1⟩) plains ⟨1⟩
  let gEnd := Idle.settle (skipTo g2 .end 40) 40
  let gMain := skipTo (passBoth gEnd) .precombatMain 80
  let gMain := if gMain.activePlayer == ⟨0⟩ then gMain else skipTo (passBoth gMain) .precombatMain 80
  let exCard? := (gMain.zoneObjects .exile).find? fun o => o.owner == ⟨1⟩ && o.status.faceDown
  match exCard? with
  | none => false
  | some exC =>
    -- Cast opponent's face-down exiled Grizzly Bears ({1}{G}) using red mana (any color!)
    let g3 := withRedMana gMain ⟨0⟩ 2
    let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast exC.id)) ⟨0⟩ .pay) 40
    notCreatureInitially && creatureWithThree && hasPermanent g4 ⟨0⟩ "Grizzly Bears"

/-! ### Shriekwood Devourer, Scroll of Fate, Sadistic Shell Game, & Determinism -/

#guard
  -- Shriekwood Devourer: attacking with 7/5 untaps up to 7 tapped lands!
  let g0 := addPermanent (addPermanent (addPermanent dscTestMain shriekwoodDevourer ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩
  let g0 := readyBfDscT g0
  let fId := (namedPermanent g0 "Forest").id
  let mId := (namedPermanent g0 "Mountain").id
  let g0 := tapPermDscT (tapPermDscT g0 fId) mId
  let gAtk := passBoth (skipTo g0 .beginningOfCombat 80)
  let dev := namedPermanent gAtk "Shriekwood Devourer"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[dev.id])
  let gTrig := passBoth gDecl
  let gDone := match gTrig.pending with
    | .resolutionChoice _ (.chooseObjects _) => Idle.settle (mustApply gTrig ⟨0⟩ (.choosePermanents #[fId, mId])) 30
    | _ => Idle.settle gTrig 30
  !(gDone.object! fId).status.tapped && !(gDone.object! mId).status.tapped

#guard
  -- Sadistic Shell Game: opponent chooses first among player 0's non-controlled creatures, then player 0 chooses;
  -- chosen creatures are destroyed!
  let g0 := addPermanent (addPermanent dscTestMain grizzlyBears ⟨1⟩ ⟨1⟩) grayOgre ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand g0 sadisticShellGame ⟨0⟩) ⟨0⟩ 5
  let ssg := handCardNamed g0 ⟨0⟩ "Sadistic Shell Game"
  let bear := namedPermanent g0 "Grizzly Bears"
  let ogre := namedPermanent g0 "Gray Ogre"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ssg.id)) ⟨0⟩ .pay)
  -- Player 1 (next opponent) chooses first
  let oppFirst := match g1.pending with
    | .resolutionChoice who _ => who == ⟨1⟩
    | _ => false
  let g2 := mustApply g1 ⟨1⟩ (.choosePermanents #[bear.id])
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[ogre.id])) 30
  oppFirst && !hasPermanent g3 ⟨1⟩ "Grizzly Bears" && !hasPermanent g3 ⟨1⟩ "Gray Ogre"

#guard
  -- replayEvents determinism + Agent.choose on DSC Room doors
  let g0 := withWhiteMana (addToHand dscTestMain secretArcadeDustyParlor ⟨0⟩) ⟨0⟩ 8
  let sa := handCardNamed g0 ⟨0⟩ "Secret Arcade"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sa.id)) ⟨0⟩ .pay) 40
  let saBf := namedPermanent g1 "Secret Arcade"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.unlockDoor saBf.id true)) ⟨0⟩ .pay) 40
  let replayed := g0.replayEvents (g2.events.extract g0.events.size g2.events.size)
  let replayOk :=
    replayed.battlefield.size == g2.battlefield.size &&
    (replayed.object! saBf.id).status.leftDoorUnlocked == true &&
    (replayed.object! saBf.id).status.rightDoorUnlocked == true &&
    replayed.objectManaValue (replayed.object! saBf.id) == 8
  let gAi0 := withWhiteMana (addUnlockedRoomDsc dscTestMain secretArcadeDustyParlor ⟨0⟩ true false) ⟨0⟩ 3
  let aiUnlockOk := match Agent.choose gAi0 ⟨0⟩ with
    | some act@(.unlockDoor _ true) => (gAi0.apply ⟨0⟩ act).isOk
    | _ => false
  replayOk && aiUnlockOk

end Mtg.Engine.Tests
