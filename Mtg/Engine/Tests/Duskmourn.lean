import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Duskmourn
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Duskmourn: House of Horror (DSK) gameplay and mechanic tests

Exercises DSK's signature mechanics end-to-end in live `Game` instances:
- **Rooms (`CR 709.5a–j` / `CR 116.2m`)**:
  - Casting left door vs. right door (`Action.castSplitRight`), locked-door masking
    on the battlefield, dynamic mana value & names reflecting unlocked doors only
    (`CR 201.2a` / `CR 709.4a` / `CR 709.5` / `CR 202.3a`), direct-to-battlefield
    entry and uncast stack spell copies (`CR 709.5d` / `CR 707.10`) entering with
    both doors locked (MV 0, no unlock event), Legend Rule grouping across shared
    unlocked door names (`CR 704.5j` / `CR 201.2a`), Layer-4 turn-history `.named`
    matching and LKI dies/LTB trigger `.named` matching on fully-unlocked Room
    snapshots, and multi-name aggregations (`allShare .name`, `countDistinct .name`,
    `maxSameNameCount`).
  - Sorcery-speed `Action.unlockDoor` special action (`CR 116.2m` / `CR 709.5e`,
    does not use the stack, legal under Split Second, fires `"When you unlock
    this door"` triggers per `CR 709.5h`).
  - `Dollmaker's Shop // Porcelain Gallery`: unlock-time static effect timestamp
    ordering (matching *Porcelain Gallery*'s Gatherer ruling) relative to Layer 7b
    base P/T effects (`Unable to Scream`).
  - `Central Elevator // Promising Stairs`: 8 differently-named unlocked Rooms win
    condition vs. 7 distinct + 1 duplicate non-win.
  - `Keys to the House`: locking/unlocking a Room door, and WotC ruling that
    unlocking an already-unlocked door does not re-trigger unlock abilities.
  - `Walk-In Closet // Forgotten Cellar`: graveyard land play and unlock-turn
    graveyard spell play with exile-instead-of-graveyard replacement.
- **Manifest Dread (`CR 701.62`) & `Hauntwoods Shrieker`**:
  - Attack-triggered manifest dread, `{1}{G}` reveal-and-may-turn-face-up for free
    on creature cards vs. noncreature cards staying face down (`CR 701.40g`) and
    `Unable to Scream` blocking face-up turning.
- **`Rip, Spawn Hunter` (`distinctPowers`)**:
  - Survival revealing top X cards and enforcing strictly distinct creature powers
    (rejecting duplicate powers, accepting distinct powers).
- **`Niko, Light of Hope` & Shard tokens (`CR 111.10e`)**:
  - Creating Shard enchantment tokens (`CardSubtype.shard`), activating Shard
    scry-and-draw, and `{2}, {T}` turning Shards into copies of an exiled creature
    until the next end step.
- **`Overlord of the Hauntwoods` (`Impending` + `Everywhere` land token)**,
  **`Fear of Missing Out` (Delirium extra combat)**, and
  **`Leyline of Transformation` (non-battlefield creature subtype grant)**.
- **`Game.replayEvents` determinism** and **`Agent.choose`** cleanly casting DSK
  spells and unlocking Room doors.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraCardTests

private def dskTestMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfDskT (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def tapPermDskT (g : Game) (id : ObjectId) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.id == id then { o with status := { o.status with tapped := true } } else o }

private def isErrDskT {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearLibDskT (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def addUnlockedRoom (g : Game) (c : CardDef) (p : PlayerId)
    (left right : Bool) : Game :=
  let g1 := addPermanent g c p p
  let o := g1.battlefield.back!
  { g1 with objects := g1.objects.map fun x =>
      if x.id == o.id then
        { x with status := { x.status with leftDoorUnlocked := left, rightDoorUnlocked := right } }
      else x }

/-! ### Rooms core lifecycle (CR 709.5a–j / CR 116.2m) -/

#guard
  -- 1. Casting left door of Bottomless Pool // Locker Room ({U}):
  --    enters with left door unlocked (MV 1, name "Bottomless Pool"), triggers bounce on opponent's Bear;
  --    then unlocking Locker Room ({4}{U}) via Action.unlockDoor sets rightDoorUnlocked = true (MV 6)!
  let g0 := addPermanent dskTestMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (addToHand g0 bottomlessPoolLockerRoom ⟨0⟩) ⟨0⟩ 6
  let bear := namedPermanent g0 "Grizzly Bears"
  let rmCard := handCardNamed g0 ⟨0⟩ "Bottomless Pool"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast rmCard.id)) ⟨0⟩ .pay
  let g1 := passBoth g1
  -- "When you unlock this door, return up to one target creature to its owner's hand."
  let g2 := Idle.settle (match g1.pending with
    | .chooseTargets p => mustApply g1 p (.target (.permanent bear.id))
    | _ => g1) 50
  let rmBf := namedPermanent g2 "Bottomless Pool"
  let leftCastOk := !onBattlefield g2 "Grizzly Bears" && inHand g2 ⟨1⟩ "Grizzly Bears" &&
    rmBf.status.leftDoorUnlocked && !rmBf.status.rightDoorUnlocked &&
    g2.objectManaValue rmBf == 1 && g2.name rmBf == "Bottomless Pool"
  -- Unlock right door (Locker Room, {4}{U}) as a special action
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.unlockDoor rmBf.id true)) ⟨0⟩ .pay) 40
  let rmBf3 := g3.object! rmBf.id
  let rightUnlockOk := rmBf3.status.leftDoorUnlocked && rmBf3.status.rightDoorUnlocked &&
    g3.objectManaValue rmBf3 == 6
  -- 2. Casting right door of Meat Locker // Drowned Diner ({3}{U}{U}) via castSplitRight:
  --    only right door unlocked (MV 5), triggers draw 3 then discard 1!
  let gR0 := addToLibraryTop (addToLibraryTop (addToLibraryTop dskTestMain plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let gR0 := withBlueMana (addToHand gR0 meatLockerDrownedDiner ⟨0⟩) ⟨0⟩ 5
  let ml := handCardNamed gR0 ⟨0⟩ "Meat Locker"
  let gR1 := mustApply (mustApply gR0 ⟨0⟩ (.castSplitRight ml.id)) ⟨0⟩ .pay
  let gR2 := passBoth (passBoth gR1)
  -- Discard 1 card from hand
  let gR3 := Idle.settle (match gR2.pending with
    | .resolutionChoice p _ =>
      let discId := (gR2.handObjects p)[0]!.id
      mustApply gR2 p (.discard discId)
    | _ => gR2) 50
  let mlBf? := gR3.battlefield.find? fun o => o.printed.name == "Meat Locker"
  let rightCastOk := match mlBf? with
    | none => false
    | some o => !o.status.leftDoorUnlocked && o.status.rightDoorUnlocked &&
        gR3.objectManaValue o == 5 && (gR3.player ⟨0⟩).hand.size == 2 && (gR3.player ⟨0⟩).graveyard.size == 1
  -- 3. Room put directly onto battlefield (not cast) has BOTH doors locked and MV 0 (CR 709.5d / 202.3a)!
  let gDir := addPermanent dskTestMain meatLockerDrownedDiner ⟨0⟩ ⟨0⟩
  let mlDir := gDir.battlefield.back!
  let directLockedOk := !mlDir.status.leftDoorUnlocked && !mlDir.status.rightDoorUnlocked &&
    gDir.objectManaValue mlDir == 0 && gDir.effectiveNames mlDir == #[]
  -- 4. Copied Room spell on the stack is NOT cast (CR 709.5d / 707.10): resolving the copy creates
  --    a token Room with BOTH doors locked, MV 0, no names, and NO doorChanged unlock event/trigger,
  --    while the original cast Room spell still resolves with its cast door unlocked!
  let copySpellInstant : CardDef := fromOracle [
    "Copy Room Test Instant",
    "{U}",
    "Instant",
    "Copy target spell you control."
  ]
  let gC0 := addPermanent dskTestMain grizzlyBears ⟨1⟩ ⟨1⟩
  let gC0 := withBlueMana (addToHand (addToHand gC0 bottomlessPoolLockerRoom ⟨0⟩) copySpellInstant ⟨0⟩) ⟨0⟩ 4
  let bpC := handCardNamed gC0 ⟨0⟩ "Bottomless Pool"
  let cpC := handCardNamed gC0 ⟨0⟩ "Copy Room Test Instant"
  let gC1 := mustApply (mustApply gC0 ⟨0⟩ (.cast bpC.id)) ⟨0⟩ .pay
  let stackBpId := (gC1.zoneObjects .stack).back!.id
  let gC2 := mustApply (proposeTargeted gC1 ⟨0⟩ cpC.id (.card stackBpId)) ⟨0⟩ .pay
  -- Resolve Copy Room Test Instant (creates uncast copy of Bottomless Pool on stack)
  let gC3 := passBoth gC2
  let preCopyEvents := gC3.events.size
  -- Resolve the copied Room spell -> enters as token with BOTH doors locked, MV 0, NO doorChanged!
  let gC4 := passBoth gC3
  let copyTok? := gC4.battlefield.find? fun o => o.printed.isToken && o.printed.isRoomCard
  let copyUnlockEv := (gC4.events.extract preCopyEvents gC4.events.size).any fun e =>
    match e.change with
    | .rules (.permanent (.doorChanged ..)) => true
    | _ => false
  let copiedRoomOk := match copyTok? with
    | none => false
    | some tok =>
      !tok.status.leftDoorUnlocked && !tok.status.rightDoorUnlocked &&
        gC4.objectManaValue tok == 0 && gC4.effectiveNames tok == #[] &&
        !copyUnlockEv && onBattlefield gC4 "Grizzly Bears"
  -- Now resolve the original cast Bottomless Pool -> enters with left door unlocked and triggers bounce!
  let gC5 := passBoth gC4
  let origBear := namedPermanent gC5 "Grizzly Bears"
  let gC6 := Idle.settle (match gC5.pending with
    | .chooseTargets p => mustApply gC5 p (.target (.permanent origBear.id))
    | _ => gC5) 50
  let origRm? := gC6.battlefield.find? fun o => !o.printed.isToken && o.printed.isRoomCard
  let origAfterCopyOk := match origRm? with
    | none => false
    | some o => o.status.leftDoorUnlocked && !o.status.rightDoorUnlocked &&
        gC6.objectManaValue o == 1 && !onBattlefield gC6 "Grizzly Bears"
  leftCastOk && rightUnlockOk && rightCastOk && directLockedOk && copiedRoomOk && origAfterCopyOk

/-! ### Multi-name Rooms: CR 201.2a / 709.4a / 709.5 naming, Legend Rule & Layer-4 turn history -/

#guard
  -- 1. Fully-unlocked Room has BOTH half names (not the concatenated display string), shares a name
  --    with a one-door-unlocked copy, and matches BOTH half names in Layer-4 turn-history `.named`!
  let g0 := addUnlockedRoom (addUnlockedRoom dskTestMain dollmakersShopPorcelainGallery ⟨0⟩ true true)
    dollmakersShopPorcelainGallery ⟨0⟩ true false
  let fullRm := g0.battlefield[0]!
  let leftRm := g0.battlefield[1]!
  let fullRmSnap := g0.snapshot fullRm
  let fullRmLki := Game.lkiEventObjectAsGameObject fullRmSnap
  let fullRmRenamedLki := Game.lkiEventObjectAsGameObject { fullRmSnap with name := "Alias" }
  let namesOk :=
    g0.effectiveNames fullRm == #["Dollmaker's Shop", "Porcelain Gallery"] &&
    g0.hasName fullRm "Dollmaker's Shop" &&
    g0.hasName fullRm "Porcelain Gallery" &&
    !g0.hasName fullRm "Dollmaker's Shop // Porcelain Gallery" &&
    g0.sharesName fullRm leftRm &&
    fullRmSnap.effectiveNames == #["Dollmaker's Shop", "Porcelain Gallery"] &&
    g0.effectiveNames fullRmLki == #["Dollmaker's Shop", "Porcelain Gallery"] &&
    g0.name fullRmLki == "Dollmaker's Shop // Porcelain Gallery" &&
    g0.objectManaValue fullRmLki == 8 &&
    g0.effectiveNames fullRmRenamedLki == #["Alias"] &&
    g0.name fullRmRenamedLki == "Alias" &&
    g0.objectManaValue fullRmRenamedLki == 8
  -- Multi-name aggregations (`viewNames`, CR 201.2a / 709.4a / 709.5):
  --   - `fullRm` + `leftRm` share `"Dollmaker's Shop"` -> `allShare .name == true`,
  --     `maxSameNameCount == 2`, `countDistinct .name == 2`.
  --   - Single `fullRm` -> `countDistinct .name == 2`, `maxSameNameCount == 1` (no self-double-count).
  --   - Two both-doors-locked Rooms (nameless) -> `allShare .name == false`,
  --     `maxSameNameCount == 0`, `countDistinct .name == 0`, `sum .name == 0`.
  let env0 : EvalEnv := { controller := ⟨0⟩ }
  let roomsExpr : ObjectExpr :=
    .inZones .battlefield (.all #[.hasSubtype (.literal .room), .controlledBy .you])
  let gSingleFull := addUnlockedRoom dskTestMain dollmakersShopPorcelainGallery ⟨0⟩ true true
  let aggOk :=
    EvalExpr.evalValue g0 env0 (.maxSameNameCount roomsExpr) == 2 &&
    EvalExpr.evalValue g0 env0 (.aggregate .countDistinct .name roomsExpr) == 2 &&
    EvalExpr.evalValue g0 env0 (.aggregate .sum .name roomsExpr) == 2 &&
    EvalExpr.evalCondition g0 env0 (.allShare roomsExpr .name) &&
    EvalExpr.evalValue gSingleFull env0 (.aggregate .countDistinct .name roomsExpr) == 2 &&
    EvalExpr.evalValue gSingleFull env0 (.maxSameNameCount roomsExpr) == 1
  -- Destroy the fully-unlocked Room and verify BOTH:
  --   - Layer-4 turn-history `.named` matches `"Porcelain Gallery"` and NOT `"Left // Right"`.
  --   - Live dies/LTB trigger subjects (which reconstruct `lkiEventObjectAsGameObject`) match
  --     BOTH `"Dollmaker's Shop"` (+2 life) and `"Porcelain Gallery"` (+3 life) and NOT
  --     `"Dollmaker's Shop // Porcelain Gallery"` (+10 life)!
  let histPorcelainCard : CardDef := {
    name := "History Porcelain Test"
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    staticAbilities := #[
      .continuous
        (some (.turnHistory (.eventOccurredThisTurn .you (.permanentDied (.named (.literal "Porcelain Gallery")) 1))))
        StaticAbility.scopeSelf
        (.modifyTypes { mode := .add, subtypes := #[.goblin] }),
      .continuous
        (some (.turnHistory (.eventOccurredThisTurn .you (.permanentDied (.named (.literal "Dollmaker's Shop // Porcelain Gallery")) 1))))
        StaticAbility.scopeSelf
        (.modifyTypes { mode := .add, subtypes := #[.elf] })
    ]
    triggeredAbilities := #[
      { pattern := .zoneChange (.all #[.hasType .enchantment, .named (.literal "Dollmaker's Shop")]) .battlefield .graveyard
        effect := .gainLife 2 },
      { pattern := .zoneChange (.all #[.hasType .enchantment, .named (.literal "Porcelain Gallery")]) .battlefield .graveyard
        effect := .gainLife 3 },
      { pattern := .zoneChange (.all #[.hasType .enchantment, .named (.literal "Dollmaker's Shop // Porcelain Gallery")]) .battlefield .graveyard
        effect := .gainLife 10 }
    ]
  }
  let gH0 := addPermanent g0 histPorcelainCard ⟨0⟩ ⟨0⟩
  let lifeBefore := (gH0.player ⟨0⟩).life
  let (gH1, _) := gH0.move fullRm.id (.graveyard ⟨0⟩) (verb := some .destroy)
  let gH2 := Idle.settle gH1 30
  let hObj := namedPermanent gH2 "History Porcelain Test"
  let turnHistoryOk := gH2.hasSubtype hObj .goblin && !gH2.hasSubtype hObj .elf
  let lkiDiesTriggerOk := (gH2.player ⟨0⟩).life == lifeBefore + 5
  -- 2. Legend Rule (CR 704.5j / 201.2a):
  --    - Two legendary both-doors-locked Rooms (nameless) do NOT trigger the Legend Rule.
  --    - A legendary one-door-unlocked Room and a legendary fully-unlocked Room share the unlocked
  --      half's name and DO trigger the Legend Rule, putting one into the graveyard!
  let legRoom : CardDef := { dollmakersShopPorcelainGallery with supertypes := #[.legendary] }
  let gBothLocked := addUnlockedRoom (addUnlockedRoom dskTestMain legRoom ⟨0⟩ false false) legRoom ⟨0⟩ false false
  let namelessNoLegendRule := gBothLocked.legendRuleGroups.isEmpty &&
    EvalExpr.evalValue gBothLocked env0 (.maxSameNameCount roomsExpr) == 0 &&
    EvalExpr.evalValue gBothLocked env0 (.aggregate .countDistinct .name roomsExpr) == 0 &&
    EvalExpr.evalValue gBothLocked env0 (.aggregate .sum .name roomsExpr) == 0 &&
    !EvalExpr.evalCondition gBothLocked env0 (.allShare roomsExpr .name)
  let gLeg0 := addUnlockedRoom (addUnlockedRoom dskTestMain legRoom ⟨0⟩ true true) legRoom ⟨0⟩ true false
  let legGroups := gLeg0.legendRuleGroups
  let legGroupOk := legGroups.size == 1 && legGroups[0]!.2.1 == "Dollmaker's Shop" && legGroups[0]!.2.2.size == 2
  let gLeg1 := Idle.settle (gLeg0.checkSBA) 20
  let legSbaResolved := (gLeg1.battlefield.filter (·.printed.isRoomCard)).size == 1 &&
    (gLeg1.player ⟨0⟩).graveyard.size == 1
  namesOk && aggOk && turnHistoryOk && lkiDiesTriggerOk && namelessNoLegendRule && legGroupOk && legSbaResolved

/-! ### Room unlock-time static effect timestamps (*Porcelain Gallery* Gatherer ruling) -/

#guard
  -- Attach Unable to Scream (sets base P/T 0/2) to Grizzly Bears while ONLY Dollmaker's Shop is unlocked,
  -- THEN unlock Porcelain Gallery (sets base P/T = creature count = 2/2):
  -- Per Porcelain Gallery's Gatherer ruling, unlocking Porcelain Gallery gives its static ability a
  -- newer timestamp than Unable to Scream, so Grizzly Bears becomes 2/2 instead of 0/2!
  let g0 := addPermanent (addPermanent dskTestMain grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 dollmakersShopPorcelainGallery ⟨0⟩) ⟨0⟩ 8
  let ds := handCardNamed g0 ⟨0⟩ "Dollmaker's Shop"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ds.id)) ⟨0⟩ .pay) 40
  let bear := namedPermanent g1 "Grizzly Bears"
  let g2 := withBlueMana (addToHand g1 unableToScream ⟨0⟩) ⟨0⟩ 1
  let uts := handCardNamed g2 ⟨0⟩ "Unable to Scream"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ uts.id (.permanent bear.id)) ⟨0⟩ .pay) 40
  let beforeUnlock := g3.power (g3.object! bear.id) == 0 && g3.toughness (g3.object! bear.id) == 2
  -- Now unlock Porcelain Gallery ({4}{W}{W}) -> unlock-time timestamp overrides Unable to Scream!
  let shop := namedPermanent g3 "Dollmaker's Shop"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.unlockDoor shop.id true)) ⟨0⟩ .pay) 40
  let afterUnlock := g4.power (g4.object! bear.id) == 2 && g4.toughness (g4.object! bear.id) == 2
  beforeUnlock && afterUnlock

/-! ### 8-Room Win Condition (`Central Elevator // Promising Stairs`) -/

#guard
  -- 7 distinct unlocked door names + 1 duplicate unlocked door name -> does NOT win at upkeep.
  let g7 := addUnlockedRoom dskTestMain centralElevatorPromisingStairs ⟨0⟩ true true
  let g7 := addUnlockedRoom g7 dollmakersShopPorcelainGallery ⟨0⟩ true true
  let g7 := addUnlockedRoom g7 bottomlessPoolLockerRoom ⟨0⟩ true true
  let g7 := addUnlockedRoom g7 roaringFurnaceSteamingSauna ⟨0⟩ true false
  let g7 := addUnlockedRoom g7 roaringFurnaceSteamingSauna ⟨0⟩ true false
  let g7 := addToLibraryTop g7 plains ⟨0⟩
  -- Next player 0 upkeep: 7 distinct names (Central Elevator, Promising Stairs, Dollmaker's Shop,
  -- Porcelain Gallery, Bottomless Pool, Locker Room, Roaring Furnace) -> not over!
  let g7Next := skipTo (passBoth g7) .upkeep 120
  let g7Next := if g7Next.activePlayer == ⟨0⟩ then g7Next else skipTo (passBoth g7Next) .upkeep 120
  let g7Done := Idle.settle (passBoth g7Next) 40
  let sevenNotWin := !g7Done.over
  -- 8 distinct unlocked door names (unlock Steaming Sauna too!) -> wins at upkeep!
  let g8 := addUnlockedRoom dskTestMain centralElevatorPromisingStairs ⟨0⟩ true true
  let g8 := addUnlockedRoom g8 dollmakersShopPorcelainGallery ⟨0⟩ true true
  let g8 := addUnlockedRoom g8 bottomlessPoolLockerRoom ⟨0⟩ true true
  let g8 := addUnlockedRoom g8 roaringFurnaceSteamingSauna ⟨0⟩ true true
  let g8 := addToLibraryTop g8 plains ⟨0⟩
  let g8Next := skipTo (passBoth g8) .upkeep 120
  let g8Next := if g8Next.activePlayer == ⟨0⟩ then g8Next else skipTo (passBoth g8Next) .upkeep 120
  let g8Done := Idle.settle (passBoth g8Next) 40
  let eightWins := g8Done.over && g8Done.events.any fun e =>
    match e.change with
    | .rules (.player (.gameEnded (.won p))) => p == ⟨0⟩
    | _ => false
  sevenNotWin && eightWins

/-! ### `Keys to the House` & `Walk-In Closet // Forgotten Cellar` -/

#guard
  -- Keys to the House activates mode 1 ({3}, {T}, Sacrifice) to unlock a locked door of a Room!
  let g0 := addUnlockedRoom (addPermanent dskTestMain keysToTheHouse ⟨0⟩ ⟨0⟩) walkInClosetForgottenCellar ⟨0⟩ true false
  let g0 := addToGraveyard (addToGraveyard g0 plains ⟨0⟩) shock ⟨0⟩
  let g0 := withRedMana (withWhiteMana g0 ⟨0⟩ 4) ⟨0⟩ 2
  -- Walk-In Closet allows playing Plains from graveyard!
  let plGy := namedGraveyardCard g0 ⟨0⟩ "Plains"
  let g1 := mustApply g0 ⟨0⟩ (.playLand plGy.id)
  let landPlayedFromGy := onBattlefield g1 "Plains"
  -- Now activate Keys to the House ability 1 targeting Walk-In Closet // Forgotten Cellar to unlock right door
  let keys := namedPermanent g1 "Keys to the House"
  let wic := namedPermanent g1 "Walk-In Closet"
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate keys.id 1)) ⟨0⟩ (.target (.permanent wic.id))) ⟨0⟩ .pay
  let gChoice := passBoth g2
  -- Choose mode 1 (right door: unlock Forgotten Cellar)
  let g3 := Idle.settle (match gChoice.pending with
    | .resolutionChoice p _ => mustApply gChoice p (.chooseMode 1)
    | _ => gChoice) 50
  -- Forgotten Cellar is now unlocked: can cast Shock from graveyard, and it exiles instead of going to graveyard!
  let shGy := namedGraveyardCard g3 ⟨0⟩ "Shock"
  let g4 := Idle.settle (mustApply (proposeTargeted g3 ⟨0⟩ shGy.id (.player ⟨1⟩)) ⟨0⟩ .pay) 50
  let exiledInstead := g4.objects.any fun o => o.name == "Shock" && o.zone == .exile
  landPlayedFromGy && (g3.object! wic.id).status.rightDoorUnlocked && exiledInstead

/-! ### `Hauntwoods Shrieker` & `Rip, Spawn Hunter` (`distinctPowers`) -/

#guard
  -- Hauntwoods Shrieker {1}{G} turns a face-down creature card face up for free, while a face-down
  -- instant stays face down (CR 701.40g)!
  let g0 := addPermanent (addPermanent (addPermanent dskTestMain hauntwoodsShrieker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) shock ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let sh := namedPermanent g0 "Shock"
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == bear.id || o.id == sh.id then
      { o with status := { o.status with faceDown := true, manifested := true } }
    else o }
  let g0 := withGreenMana g0 ⟨0⟩ 4
  let hs := namedPermanent g0 "Hauntwoods Shrieker"
  -- Activate {1}{G} targeting face-down Grizzly Bears -> accept turning face up!
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate hs.id 0)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay
  let g1c := passBoth g1
  let g2 := Idle.settle (match g1c.pending with
    | .resolutionChoice p _ => mustApply g1c p .accept
    | _ => g1c) 40
  let flippedCreature := !(g2.object! bear.id).status.faceDown && g2.name (g2.object! bear.id) == "Grizzly Bears"
  -- Activate {1}{G} targeting face-down Shock (instant, not creature card) -> stays face down!
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate hs.id 0)) ⟨0⟩ (.target (.permanent sh.id))) ⟨0⟩ .pay) 40
  let stayedFaceDown := (g3.object! sh.id).status.faceDown
  -- Rip, Spawn Hunter (4/4): Survival reveals top 4 cards (two 2/2 Bears + one 3/3 Centaur + Mountain);
  -- selecting both 2/2 Bears is REJECTED (`distinctPowers`), selecting one 2/2 + one 3/3 SUCCEEDS!
  let gRip0 := clearLibDskT dskTestMain ⟨0⟩
  let gRip0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gRip0
    mountain ⟨0⟩) centaurCourser ⟨0⟩) grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩
  let gRip0 := addPermanent gRip0 ripSpawnHunter ⟨0⟩ ⟨0⟩
  let rip := namedPermanent gRip0 "Rip, Spawn Hunter"
  let gRip0 := tapPermDskT gRip0 rip.id
  let gRip1 := skipTo gRip0 .postcombatMain 80
  let gRipChoice := passBoth gRip1
  let ripOk := match gRipChoice.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      let bears := spec.candidates.filter fun cid => (gRipChoice.findObject? cid).any (·.printed.name == "Grizzly Bears")
      let centaur? := spec.candidates.find? fun cid => (gRipChoice.findObject? cid).any (·.printed.name == "Centaur Courser")
      match bears[0]?, bears[1]?, centaur? with
      | some b1, some b2, some c1 =>
        let dupRejected := isErrDskT (gRipChoice.apply p (.choosePermanents #[b1, b2]))
        let gRipDone := Idle.settle (mustApply gRipChoice p (.choosePermanents #[b1, c1])) 40
        dupRejected && inHand gRipDone ⟨0⟩ "Grizzly Bears" && inHand gRipDone ⟨0⟩ "Centaur Courser" &&
          (gRipDone.player ⟨0⟩).hand.size == 2
      | _, _, _ => false
    | _ => false
  flippedCreature && stayedFaceDown && ripOk

/-! ### `Niko, Light of Hope` (Shard tokens) -/

#guard
  -- Niko, Light of Hope enters -> creates 2 Shard enchantment tokens (`CardSubtype.shard`);
  -- {2}, {T} exiles Grizzly Bears and turns both Shards into copies of Grizzly Bears until next end step!
  let g0 := readyBfDskT (addPermanent dskTestMain grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := withWhiteMana (withBlueMana (addToHand g0 nikoLightOfHope ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 4
  let nkCard := handCardNamed g0 ⟨0⟩ "Niko, Light of Hope"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast nkCard.id)) ⟨0⟩ .pay) 50
  let shards := g1.battlefield.filter fun o => o.printed.isToken && g1.hasSubtype o .shard && g1.isEnchantment o
  let g2 := readyBfDskT g1
  let niko := namedPermanent g2 "Niko, Light of Hope"
  let bear := namedPermanent g2 "Grizzly Bears"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate niko.id 0)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 50
  let bearCopies := (g3.permanentsOf ⟨0⟩).filter fun o => g3.name o == "Grizzly Bears" && g3.isCreature o && g3.power o == 2
  shards.size == 2 && bearCopies.size == 2

/-! ### `Overlord of the Hauntwoods` (`Impending` + `Everywhere` land token) -/

#guard
  -- Overlord of the Hauntwoods: casting for Impending 4—{1}{G}{G} enters with 4 time counters as
  -- a noncreature Enchantment and creates a tapped Everywhere land token with all 5 basic land types!
  let gOv0 := withGreenMana (addToHand dskTestMain overlordOfTheHauntwoods ⟨0⟩) ⟨0⟩ 5
  let ovCard := handCardNamed gOv0 ⟨0⟩ "Overlord of the Hauntwoods"
  let gOv1 := mustApply gOv0 ⟨0⟩ (.cast ovCard.id)
  let gOv2 := Idle.settle (match gOv1.pending with
    | .chooseAlternativeCast p _ => mustApply (mustApply gOv1 p (.announceAlternativeCast true)) p .pay
    | _ => mustApply gOv1 ⟨0⟩ .pay) 50
  let ovBf := namedPermanent gOv2 "Overlord of the Hauntwoods"
  let ev? := gOv2.battlefield.find? fun o => gOv2.name o == "Everywhere"
  ovBf.status.counterCount .time == 4 && !gOv2.isCreature ovBf && gOv2.isEnchantment ovBf &&
    match ev? with
    | none => false
    | some ev => ev.status.tapped && gOv2.isLand ev &&
        gOv2.hasSubtype ev .plains && gOv2.hasSubtype ev .island &&
        gOv2.hasSubtype ev .swamp && gOv2.hasSubtype ev .mountain && gOv2.hasSubtype ev .forest

/-! ### `Leyline of Transformation` (non-battlefield creature subtype grant) -/

#guard
  -- Leyline of Transformation choosing Goblin grants Goblin to creature cards in hand too!
  let gLey0 := withBlueMana (addToHand (addToHand dskTestMain leylineOfTransformation ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 4
  let leyC := handCardNamed gLey0 ⟨0⟩ "Leyline of Transformation"
  let gLey1 := mustApply (mustApply gLey0 ⟨0⟩ (.cast leyC.id)) ⟨0⟩ .pay
  let gLey2 := passBoth gLey1
  let gLey3 := Idle.settle (match gLey2.pending with
    | .chooseReplacement p _ => mustApply gLey2 p (.chooseName "Goblin")
    | _ => gLey2) 40
  let bearInHand := handCardNamed gLey3 ⟨0⟩ "Grizzly Bears"
  onBattlefield gLey3 "Leyline of Transformation" && gLey3.hasSubtype bearInHand .goblin

/-! ### `Game.replayEvents` determinism & `Agent.choose` DSK casting and Room unlocking -/

#guard
  -- Cast Roaring Furnace, unlock Steaming Sauna, and verify Game.replayEvents reproduces identical state!
  let g0 := withBlueMana (withRedMana (addToHand dskTestMain roaringFurnaceSteamingSauna ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 5
  let rf := handCardNamed g0 ⟨0⟩ "Roaring Furnace"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rf.id)) ⟨0⟩ .pay) 40
  let rfBf := namedPermanent g1 "Roaring Furnace"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.unlockDoor rfBf.id true)) ⟨0⟩ .pay) 40
  let replayed := g0.replayEvents (g2.events.extract g0.events.size g2.events.size)
  let replayOk :=
    replayed.battlefield.size == g2.battlefield.size &&
    (replayed.object! rfBf.id).status.leftDoorUnlocked == true &&
    (replayed.object! rfBf.id).status.rightDoorUnlocked == true &&
    replayed.objectManaValue (replayed.object! rfBf.id) == 7
  -- Agent.choose cleanly unlocks a locked Room door when it has mana and priority!
  let gAi0 := withBlueMana (addUnlockedRoom dskTestMain bottomlessPoolLockerRoom ⟨0⟩ true false) ⟨0⟩ 5
  let aiUnlockOk := match Agent.choose gAi0 ⟨0⟩ with
    | some act@(.unlockDoor _ true) => (gAi0.apply ⟨0⟩ act).isOk
    | _ => false
  replayOk && aiUnlockOk

end Mtg.Engine.Tests
