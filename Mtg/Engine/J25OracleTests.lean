import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Foundations Jumpstart (J25) Oracle rulings table invariants and engine behavior tests

Every official Gatherer judge ruling for *Foundations Jumpstart* (J25) is
recorded in `uniqueOracleRulings`. Full J25 catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks and verbatim ruling checks cover J25's core mechanics and
official rulings:
- **Averna, the Chaos Bloom (`CR 702.85a`)** (`7276`, `7543`, `68`, `101`, `113`):
  - Puts an exiled land onto the battlefield tapped during cascade before casting the cascaded spell (without using a land play), and still puts an exiled land onto the battlefield tapped when no cheaper nonland card is found.
- **Undergrowth Champion (`CR 615.12`)** (`7402`, `7442`, `19`, `20`):
  - Prevents noncombat and simultaneous multi-source combat damage by removing only a single `+1/+1` counter per damage batch; under unpreventable damage (`CR 615.12`), damage is still dealt AND a `+1/+1` counter is still removed; with zero `+1/+1` counters, damage is dealt normally.
- **Obstinate Baloth (`CR 614.1 / 616.1`)** (`7421`, `7540`, `7541`):
  - Opponent-controlled discard effects put it onto the battlefield instead of the graveyard, triggering its ETB 4-life gain and still counting as discarded; self-discard effects and discard costs go to the graveyard; interacts via `CR 616.1` affected-player choice with `Rest in Peace`.
- **Remand (`CR 701.6`)** (`7571`, `7654`):
  - Counters target spell to its owner's hand and draws a card; an uncounterable spell stays on the stack while `Remand` still draws; a spell cast with Flashback is still exiled instead of returning to hand while `Remand` draws.
- **Frontline Heroism (`CR 707.10c`)** (`7345`, `7420`, `7524`, `7700`, `7751`):
  - ETB creates a `1/1` red Soldier with haste; casting a spell targeting only a single creature you control creates another Soldier and copies the spell targeting that token (including via LKI if the original spell is countered before the trigger resolves); multi-target spells do not trigger.
- **Brimaz, King of Oreskos (`CR 508.4 / 509.4`)** (`7254`, `7342`, `7368`):
  - Attacking creates an untapped `1/1` white Cat Soldier token with vigilance that's attacking; blocking creates a `1/1` white Cat Soldier token with vigilance blocking that attacker (participating in combat damage without firing declared-blocker triggers; entering blocking an unblocked attacker emits `CombatEvent.becameBlocked` per `CR 509.4 / 509.1h`).
- **Mogg Flunkies (`CR 508.1c / 509.1b`)** (`7250`, `7433`, `7533`, `7582`, `7623`):
  - Cannot attack alone and cannot block alone; may attack or block alongside another creature.
- **Maraleaf Rider (`CR 509.1c`)** (`7478`, `7479`):
  - Sacrificing a Food forces an eligible untapped target creature to block `Maraleaf Rider` if able; a tapped target creature is exempt.
- **Carnelian Orb of Dragonkind (`CR 106.6`)** (`7260`, `7471`, `7472`, `7730`):
  - Mana spent on a Dragon creature spell grants haste until end of turn (expiring next turn); mana spent on a non-Dragon creature spell does not grant haste.
- **Whirlwind Denial** (`7255`, `7271`):
  - Asks opponents to pay `{4}` for each of their spells and abilities on the stack, countering all unpaid objects simultaneously while leaving controller's own stack objects untouched.
- **Dragon Whelp (`CR 513.2 / 603.7b`)** (`7467`, `7468`, `7717`, `7766`):
  - Three activations survive end step; a fourth activation schedules sacrifice at the beginning of the next end step (and activating a fourth time during the end step delays sacrifice until the next turn's end step).
- **Play with Fire**:
  - Dealing damage to a player triggers scry 1; dealing damage to a creature or having player damage prevented does not scry.
- **Treasure Keeper** (`7523`, `7542`, `7576`):
  - Dies trigger reveals from library without exiling, casts a cheaper nonland free directly from library (bottoming the rest), or bottoms all revealed cards on decline.
- **Neerdiv, Devious Diver** (`7389`, `7619`):
  - Becoming tapped mills equal to power; casting a spell from your graveyard or activating an ability of a card in your graveyard draws a card and puts a `+1/+1` counter on `Neerdiv`; casting from hand does not.
- **Godsend** (`7350`, `7351`, `7381`, `7382`):
  - Non-targeting exile of a creature blocking or blocked by equipped creature (works through hexproof), locking opponents out of casting spells with the exiled card's name.
- **Brothers Yamazaki** (`7427`, `7761`, `7765`):
  - Two copies survive the Legend Rule and buff each other `+2/+2` and haste; a third copy re-enables the Legend Rule SBA.
- **Blood Beckoning**, **Dragon's Fire**, **Sudden Insight**, **Padeem, Consul of Innovation**, **Plagon, Lord of the Beach**, **Zada, Hedron Grinder**, **Time to Feed**, **Basri's Lieutenant**, **Goblin Rabblemaster**, and **Isareth the Awakener**.
-/

namespace Mtg.Engine.J25RulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 7873
#guard uniqueJ25OracleRulingCount == 904
#guard uniqueJ25OracleRulings.all (fun r => (j25Ruling r.id).id == r.id)
#guard uniqueJ25OracleRulings.all (fun r => r.sets.any (· == "j25"))
#guard (uniqueJ25OracleRulings.filter (fun r => r.id ≥ 7229)).size == 645

end Mtg.Engine.J25RulingTests.Part1

namespace Mtg.Engine.J25RulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def j25Main : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def skipUntilPending (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending (applyIdle g) pred n

private def skipToNextTurnMain (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def clearLibrary (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def opponentDiscardSpell : CardDef :=
  fromOracle [
    "Forced Discard Test",
    "{B}",
    "Instant",
    "Target player discards a card.",
  ]

private def unpreventableBurnSpell : CardDef :=
  fromOracle [
    "Unpreventable Test",
    "{R}",
    "Instant",
    "Damage can't be prevented this turn.",
  ]

private def uncounterableBearSpell : CardDef :=
  fromOracle [
    "Uncounterable Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "This spell can't be countered.",
  ]

private def dualTargetPump : CardDef :=
  fromOracle [
    "Dual Pump Test",
    "{1}{G}",
    "Instant",
    "Up to two target creatures each get +1/+1 until end of turn.",
  ]

private def discardWatcher : CardDef :=
  fromOracle [
    "Discard Watcher",
    "{1}{B}",
    "Creature — Human",
    "1/1",
    "Whenever you discard a card, you gain 1 life.",
  ]

private def blockWatcher : CardDef :=
  fromOracle [
    "Block Watcher",
    "{1}{W}",
    "Creature — Human",
    "1/1",
    "Whenever a creature you control blocks, you gain 1 life.",
  ]

private def hexproofBear : CardDef :=
  fromOracle [
    "Hexproof Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof",
  ]

private def gyActivator : CardDef :=
  fromOracle [
    "GY Activator Test",
    "{1}{B}",
    "Creature — Skeleton",
    "1/1",
    "{1}{B}: Return this card from your graveyard to your hand.",
  ]

/-! ## Averna, the Chaos Bloom (`CR 702.85a`, `7276`, `7543`) -/

#guard
  -- 7276, 7543: Averna lets P0 put an exiled Forest onto the battlefield tapped BEFORE deciding
  -- whether to cast the cascaded Grizzly Bears, without consuming P0's land play for the turn!
  let g0 := clearLibrary (addPermanent (addToHand j25Main bloodbraidElf ⟨0⟩) avernaTheChaosBloom ⟨0⟩ ⟨0⟩) ⟨0⟩
  -- Top of library (pushed last): Mountain (top), Forest, Grizzly Bears (bottom-most hit, MV 2 < 4)
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) forest ⟨0⟩) mountain ⟨0⟩
  let g0 := withRedMana (withGreenMana g0 ⟨0⟩ 2) ⟨0⟩ 2
  let bbe := handCardNamed g0 ⟨0⟩ "Bloodbraid Elf"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast bbe.id)) ⟨0⟩ .pay
  -- Cascade resolves -> Averna chooseObjects prompt for exiled lands (Mountain, Forest)
  let gAverna := skipUntilPending gCast (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let forestEx := (gAverna.objects.find? (fun o => o.zone == .exile && o.printed.name == "Forest")).get!
  let gLandPut := mustApply gAverna ⟨0⟩ (.choosePermanents #[forestEx.id])
  -- Forest is already on the battlefield tapped before casting Grizzly Bears!
  let fOnBf := match gLandPut.battlefield.find? (·.printed.name == "Forest") with
    | some f => f.status.tapped
    | none => false
  let landPlayUnused := GameEvent.landsPlayed gLandPut.events gLandPut.turnNumber ⟨0⟩ == 0
  -- Next pending choice is cascade cast choice for Grizzly Bears
  let gCastChoice := skipUntilPending gLandPut (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 10
  let gDone := Idle.settle (mustApply gCastChoice ⟨0⟩ .accept) 40
  let bothResolved := onBattlefield gDone "Bloodbraid Elf" && onBattlefield gDone "Grizzly Bears" &&
    onBattlefield gDone "Forest"
  -- 7276: Also works when library contains ONLY lands (no cheaper nonland card found)!
  let gE0 := clearLibrary (addPermanent (addToHand j25Main bloodbraidElf ⟨0⟩) avernaTheChaosBloom ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gE0 := addToLibraryTop (addToLibraryTop gE0 island ⟨0⟩) plains ⟨0⟩
  let gE0 := withRedMana (withGreenMana gE0 ⟨0⟩ 2) ⟨0⟩ 2
  let bbe2 := handCardNamed gE0 ⟨0⟩ "Bloodbraid Elf"
  let gECast := mustApply (mustApply gE0 ⟨0⟩ (.cast bbe2.id)) ⟨0⟩ .pay
  let gEAverna := skipUntilPending gECast (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let plainsEx := (gEAverna.objects.find? (fun o => o.zone == .exile && o.printed.name == "Plains")).get!
  let gEDone := Idle.settle (mustApply gEAverna ⟨0⟩ (.choosePermanents #[plainsEx.id])) 40
  let emptyCaseOk := onBattlefield gEDone "Plains" &&
    (gEDone.battlefield.find? (·.printed.name == "Plains")).any (·.status.tapped)
  fOnBf && landPlayUnused && bothResolved && emptyCaseOk

/-! ## Undergrowth Champion (`CR 615.12`, `7402`, `7442`) -/

#guard
  -- 7402: Noncombat damage prevented by removing 1 +1/+1 counter; simultaneous multi-source combat
  -- damage removes ONLY 1 +1/+1 counter total for the entire batch!
  -- 7442 (CR 615.12): Under "Damage can't be prevented this turn", damage is NOT prevented AND
  -- 1 +1/+1 counter is STILL removed!
  let g0 := readyBf (addPermanent j25Main undergrowthChampion ⟨0⟩ ⟨0⟩)
  let uc0 := namedPermanent g0 "Undergrowth Champion"
  let g2c := g0.addCounters uc0 .plusOnePlusOne 2
  -- (A) Lightning Bolt deals 3 damage -> prevented, 2 -> 1 counter, 0 marked damage
  let gBolt := withRedMana (addToHand g2c lightningBolt ⟨0⟩) ⟨0⟩ 1
  let lb := handCardNamed gBolt ⟨0⟩ "Lightning Bolt"
  let gAfterBolt := Idle.settle (mustApply (mustApply (mustApply gBolt ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent uc0.id))) ⟨0⟩ .pay) 40
  let uc1 := namedPermanent gAfterBolt "Undergrowth Champion"
  let boltOk := uc1.status.counterCount .plusOnePlusOne == 1 && uc1.status.damage == 0
  -- (B) Simultaneous multi-blocker combat damage: UC (with 2 counters -> 4/4) attacked and blocked by
  -- TWO Grizzly Bears (2/2 + 2/2 = 4 simultaneous damage): removes ONLY ONE counter (2 -> 1), 0 damage!
  let gC0 := readyBf (addPermanent (addPermanent (addPermanent j25Main undergrowthChampion ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let ucC := namedPermanent gC0 "Undergrowth Champion"
  let gC0 := gC0.addCounters ucC .plusOnePlusOne 2
  let gAtk := skipToPending gC0 .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[ucC.id])) .declareBlockers 40
  let bears := gBlk.battlefield.filter (·.printed.name == "Grizzly Bears")
  let gPostCombat := skipTo (mustApply gBlk ⟨1⟩ (.declareBlockers #[(bears[0]!.id, ucC.id), (bears[1]!.id, ucC.id)])) .postcombatMain 60
  let ucPost := namedPermanent gPostCombat "Undergrowth Champion"
  let multiBatchOk := ucPost.status.counterCount .plusOnePlusOne == 1 && ucPost.status.damage == 0
  -- (C) 7442 (CR 615.12): Unpreventable damage still removes 1 counter AND deals lethal damage!
  let gU0 := addPermanent j25Main undergrowthChampion ⟨0⟩ ⟨0⟩
  let ucU := namedPermanent gU0 "Undergrowth Champion"
  let gU0 := (gU0.addCounters ucU .plusOnePlusOne 1)
  let gU0 := withRedMana (addToHand (addToHand gU0 unpreventableBurnSpell ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 2
  let unp := handCardNamed gU0 ⟨0⟩ "Unpreventable Test"
  let gU1 := Idle.settle (mustApply (mustApply gU0 ⟨0⟩ (.cast unp.id)) ⟨0⟩ .pay) 40
  let lbU := handCardNamed gU1 ⟨0⟩ "Lightning Bolt"
  let gU2 := Idle.settle (mustApply (mustApply (mustApply gU1 ⟨0⟩ (.cast lbU.id)) ⟨0⟩ (.target (.permanent ucU.id))) ⟨0⟩ .pay) 40
  -- Before Bolt: 3/3 with 1 counter; Bolt deals 3 unpreventable + removes 1 counter -> becomes 2/2 with 3 damage -> dies!
  let unprevOk := !onBattlefield gU2 "Undergrowth Champion" && inGraveyard gU2 ⟨0⟩ "Undergrowth Champion"
  -- (D) Zero counters: takes lethal damage normally
  let gZ0 := withRedMana (addToHand (addPermanent j25Main undergrowthChampion ⟨0⟩ ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 1
  let ucZ := namedPermanent gZ0 "Undergrowth Champion"
  let lbZ := handCardNamed gZ0 ⟨0⟩ "Lightning Bolt"
  let gZ1 := Idle.settle (mustApply (mustApply (mustApply gZ0 ⟨0⟩ (.cast lbZ.id)) ⟨0⟩ (.target (.permanent ucZ.id))) ⟨0⟩ .pay) 40
  boltOk && multiBatchOk && unprevOk && !onBattlefield gZ1 "Undergrowth Champion"

/-! ## Obstinate Baloth (`CR 614.1 / 616.1`, `7421`, `7540`, `7541`) -/

#guard
  -- 7421, 7540, 7541: Opponent-controlled discard effect puts Obstinate Baloth onto battlefield,
  -- gains 4 life from ETB AND still triggers discard watcher (+1 life -> 25 total)!
  let g0 := addPermanent (addToHand (addToHand j25Main obstinateBaloth ⟨0⟩) opponentDiscardSpell ⟨1⟩) discardWatcher ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana g0 ⟨1⟩ 1
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let discSp := handCardNamed gP1 ⟨1⟩ "Forced Discard Test"
  let gCast := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast discSp.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let gPrompt := skipUntilPending gCast (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let bal := handCardNamed gPrompt ⟨0⟩ "Obstinate Baloth"
  let gDone := Idle.settle (mustApply gPrompt ⟨0⟩ (.choosePermanents #[bal.id])) 40
  let oppDiscOk := onBattlefield gDone "Obstinate Baloth" &&
    !inGraveyard gDone ⟨0⟩ "Obstinate Baloth" && (gDone.player ⟨0⟩).life == 25
  -- Own discard effect (P0 casts Forced Discard Test targeting P0) -> goes to graveyard, no ETB!
  let gSelf := withBlackMana (addToHand (addToHand j25Main obstinateBaloth ⟨0⟩) opponentDiscardSpell ⟨0⟩) ⟨0⟩ 1
  let discSelf := handCardNamed gSelf ⟨0⟩ "Forced Discard Test"
  let gSPrompt := skipUntilPending (mustApply (mustApply (mustApply gSelf ⟨0⟩ (.cast discSelf.id)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let balS := handCardNamed gSPrompt ⟨0⟩ "Obstinate Baloth"
  let gSDone := Idle.settle (mustApply gSPrompt ⟨0⟩ (.choosePermanents #[balS.id])) 40
  let selfDiscOk := !onBattlefield gSDone "Obstinate Baloth" &&
    inGraveyard gSDone ⟨0⟩ "Obstinate Baloth" && (gSDone.player ⟨0⟩).life == 20
  -- 7421: CR 616.1 choice with Rest in Peace on the battlefield: P0 chooses Obstinate Baloth over Rest in Peace!
  let gRip := addPermanent (addToHand (addToHand j25Main obstinateBaloth ⟨0⟩) opponentDiscardSpell ⟨1⟩) restInPeace ⟨1⟩ ⟨1⟩
  let gRip := withBlackMana gRip ⟨1⟩ 1
  let gRipP1 := mustApply gRip ⟨0⟩ .pass
  let discRip := handCardNamed gRipP1 ⟨1⟩ "Forced Discard Test"
  let gRipPrompt := skipUntilPending (mustApply (mustApply (mustApply gRipP1 ⟨1⟩ (.cast discRip.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay)
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let balR := handCardNamed gRipPrompt ⟨0⟩ "Obstinate Baloth"
  let gRipRepl := mustApply gRipPrompt ⟨0⟩ (.choosePermanents #[balR.id])
  let hasChoice := match gRipRepl.pending with | .chooseReplacement p _ => p == ⟨0⟩ | _ => false
  let pickBalothId : ReplacementId := match gRipRepl.pending with
    | .chooseReplacement _ opts =>
      (opts.find? (fun r => r.kind == .discardSelfToBattlefield)).getD opts[0]!
    | _ => { kind := .discardSelfToBattlefield, object := some balR.id }
  let gRipDone := Idle.settle (mustApply gRipRepl ⟨0⟩ (.chooseReplacement pickBalothId)) 40
  oppDiscOk && selfDiscOk && hasChoice && onBattlefield gRipDone "Obstinate Baloth" && (gRipDone.player ⟨0⟩).life == 24

/-! ## Remand (`CR 701.6`, `7571`, `7654`) -/

#guard
  -- 7571, 7654: Remand counters target spell to owner's hand and draws a card;
  -- against an uncounterable spell, the spell resolves AND Remand still draws;
  -- against a Flashback spell, the spell is exiled instead of returning to hand AND Remand draws!
  let g0 := addToHand (addToHand j25Main grizzlyBears ⟨0⟩) remand ⟨1⟩
  let g0 := withGreenMana (withBlueMana (addToLibraryTop g0 plains ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 2
  let bears := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let gOnStack := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let rem := handCardNamed gOnStack ⟨1⟩ "Remand"
  let spellId := (gOnStack.stack.back?).get!.objectId
  let gDone := Idle.settle (mustApply (mustApply (mustApply gOnStack ⟨1⟩ (.cast rem.id)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  let normalOk := inHand gDone ⟨0⟩ "Grizzly Bears" && !inGraveyard gDone ⟨0⟩ "Grizzly Bears" &&
    !onBattlefield gDone "Grizzly Bears" && inHand gDone ⟨1⟩ "Plains"
  -- 7654: Uncounterable spell stays on stack, resolves onto battlefield, and P1 still draws!
  let gU := addToHand (addToHand j25Main uncounterableBearSpell ⟨0⟩) remand ⟨1⟩
  let gU := withGreenMana (withBlueMana (addToLibraryTop gU island ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 2
  let ub := handCardNamed gU ⟨0⟩ "Uncounterable Bear"
  let gUStack := mustApply (mustApply (mustApply gU ⟨0⟩ (.cast ub.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let remU := handCardNamed gUStack ⟨1⟩ "Remand"
  let uId := (gUStack.stack.back?).get!.objectId
  let gUDone := Idle.settle (mustApply (mustApply (mustApply gUStack ⟨1⟩ (.cast remU.id)) ⟨1⟩ (.target (.card uId))) ⟨1⟩ .pay) 40
  let uncntOk := onBattlefield gUDone "Uncounterable Bear" && inHand gUDone ⟨1⟩ "Island"
  -- 7571: Flashback spell countered by Remand goes to exile (NOT hand), and P1 still draws!
  let gF := addToHand (addToGraveyard j25Main thinkTwice ⟨0⟩) remand ⟨1⟩
  let gF := withBlueMana (withBlueMana (addToLibraryTop gF mountain ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 3
  let tt := namedGraveyardCard gF ⟨0⟩ "Think Twice"
  let gFStack := mustApply (mustApply (mustApply gF ⟨0⟩ (.cast tt.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let remF := handCardNamed gFStack ⟨1⟩ "Remand"
  let fId := (gFStack.stack.back?).get!.objectId
  let gFDone := Idle.settle (mustApply (mustApply (mustApply gFStack ⟨1⟩ (.cast remF.id)) ⟨1⟩ (.target (.card fId))) ⟨1⟩ .pay) 40
  let fbOk := inExile gFDone "Think Twice" && !inHand gFDone ⟨0⟩ "Think Twice" && inHand gFDone ⟨1⟩ "Mountain"
  normalOk && uncntOk && fbOk

/-! ## Frontline Heroism (`CR 707.10c`, `7345`, `7420`, `7524`, `7700`, `7751`) -/

#guard
  -- 7345, 7524, 7751: ETB makes a 1/1 red Soldier with haste; Giant Growth targeting only Grizzly Bears
  -- makes another Soldier and copies Giant Growth targeting that new Soldier (4/4);
  -- countering the original spell before trigger resolves STILL copies via LKI onto the new Soldier;
  -- casting a two-target spell does NOT trigger Frontline Heroism!
  let g0 := addPermanent (addToHand j25Main frontlineHeroism ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (withGreenMana (addToHand g0 giantGrowth ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let fhCard := handCardNamed g0 ⟨0⟩ "Frontline Heroism"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast fhCard.id)) ⟨0⟩ .pay) 40
  let etbSoldiers := (gEtb.battlefield.filter (·.printed.name == "Soldier")).size == 1
  let bears := namedPermanent gEtb "Grizzly Bears"
  let gg := handCardNamed gEtb ⟨0⟩ "Giant Growth"
  let gCast := Idle.settle (mustApply (mustApply (mustApply gEtb ⟨0⟩ (.cast gg.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let soldiersAfter := gCast.battlefield.filter (·.printed.name == "Soldier")
  let pumpedSoldier := soldiersAfter.any (fun s => gCast.power s == 4 && gCast.toughness s == 4)
  let bearsPumped := let b := namedPermanent gCast "Grizzly Bears"; gCast.power b == 5 && gCast.toughness b == 5
  -- 7345: Countering Giant Growth BEFORE Frontline Heroism trigger resolves still creates Soldier + copies via LKI!
  let gL0 := addPermanent (addPermanent j25Main frontlineHeroism ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gL0 := withGreenMana (withBlueMana (addToHand (addToHand gL0 giantGrowth ⟨0⟩) counterspell ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 1
  let bearsL := namedPermanent gL0 "Grizzly Bears"
  let ggL := handCardNamed gL0 ⟨0⟩ "Giant Growth"
  -- Cast Giant Growth -> Frontline Heroism triggers on top of stack; pass to P1 to counter Giant Growth!
  let gLStack := mustApply (mustApply (mustApply (mustApply gL0 ⟨0⟩ (.cast ggL.id)) ⟨0⟩ (.target (.permanent bearsL.id))) ⟨0⟩ .pay) ⟨0⟩ .pass
  let cs := handCardNamed gLStack ⟨1⟩ "Counterspell"
  let ggStackId := (gLStack.stack.find? (fun e => (gLStack.findObject? e.objectId).any (·.printed.name == "Giant Growth"))).get!.objectId
  let gLDone := Idle.settle (mustApply (mustApply (mustApply gLStack ⟨1⟩ (.cast cs.id)) ⟨1⟩ (.target (.card ggStackId))) ⟨1⟩ .pay) 60
  let lkiSoldiers := gLDone.battlefield.filter (·.printed.name == "Soldier")
  let lkiOk := lkiSoldiers.size == 1 && lkiSoldiers.any (fun s => gLDone.power s == 4 && gLDone.toughness s == 4) &&
    (let b := namedPermanent gLDone "Grizzly Bears"; gLDone.power b == 2)
  -- 7751: Two-target spell does NOT trigger Frontline Heroism!
  let g2T := addPermanent (addPermanent (addPermanent j25Main frontlineHeroism ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g2T := withGreenMana (addToHand g2T dualTargetPump ⟨0⟩) ⟨0⟩ 2
  let dp := handCardNamed g2T ⟨0⟩ "Dual Pump Test"
  let b2 := namedPermanent g2T "Grizzly Bears"
  let h2 := namedPermanent g2T "Hill Giant"
  let g2Done := Idle.settle (mustApply (mustApply (mustApply g2T ⟨0⟩ (.cast dp.id)) ⟨0⟩ (.targets #[.permanent b2.id, .permanent h2.id])) ⟨0⟩ .pay) 40
  let noMultiTrig := (g2Done.battlefield.filter (·.printed.name == "Soldier")).isEmpty
  etbSoldiers && soldiersAfter.size == 2 && pumpedSoldier && bearsPumped && lkiOk && noMultiTrig

/-! ## Brimaz, King of Oreskos (`CR 508.4 / 509.4`, `7254`, `7342`, `7368`) -/

#guard
  -- 7254, 7342, 7368: Attacking creates an untapped attacking 1/1 Cat Soldier with vigilance;
  -- blocking creates a 1/1 Cat Soldier with vigilance blocking that attacker (dealing combat
  -- damage together: 3+1=4 kills a 4/4 Rumbling Baloth!) without firing declared-blocker triggers!
  let gA0 := readyBf (addPermanent j25Main brimazKingOfOreskos ⟨0⟩ ⟨0⟩)
  let brimA := namedPermanent gA0 "Brimaz, King of Oreskos"
  let gAAtk := skipToPending gA0 .declareAttackers 40
  let gADone := skipTo (mustApply gAAtk ⟨0⟩ (.declareAttackers #[brimA.id])) .postcombatMain 60
  let atkCats := gADone.battlefield.filter (·.printed.name == "Cat Soldier")
  let atkTokOk := atkCats.size == 1 &&
    atkCats.all (fun c => !c.status.tapped && gADone.hasVigilance c) &&
    (gADone.player ⟨1⟩).life == 16 -- 3 from Brimaz + 1 from Cat Soldier
  -- Blocking test (P0 attacks with 4/4 Rumbling Baloth; P1 blocks with 3/4 Brimaz + Block Watcher on P1 side)
  let gB0 := readyBf (addPermanent (addPermanent (addPermanent j25Main rumblingBaloth ⟨0⟩ ⟨0⟩) brimazKingOfOreskos ⟨1⟩ ⟨1⟩) blockWatcher ⟨1⟩ ⟨1⟩)
  let baloth := namedPermanent gB0 "Rumbling Baloth"
  let brimB := namedPermanent gB0 "Brimaz, King of Oreskos"
  let gBAtk := skipToPending gB0 .declareAttackers 40
  let gBBlk := skipToPending (mustApply gBAtk ⟨0⟩ (.declareAttackers #[baloth.id])) .declareBlockers 40
  let gBDone := skipTo (mustApply gBBlk ⟨1⟩ (.declareBlockers #[(brimB.id, baloth.id)])) .postcombatMain 60
  -- 7254, 7368: Block Watcher only triggered ONCE (for Brimaz declaring block, NOT for the entering-blocking token)!
  -- And 3 (Brimaz) + 1 (Cat Soldier) = 4 combat damage kills 4/4 Rumbling Baloth!
  let blkTokOk := !onBattlefield gBDone "Rumbling Baloth" && (gBDone.player ⟨1⟩).life == 21
  -- CR 509.4 / 509.1h: A token entering blocking an UNBLOCKED attacking creature causes it to
  -- become blocked (firing "whenever ~ becomes blocked") without firing declared-blocker triggers!
  let becameBlockedWatcher : CardDef := fromOracle [
    "Blocked Watcher", "{1}{G}", "Creature — Elf", "2/2",
    "Whenever this creature becomes blocked, you gain 2 life."
  ]
  let flashBlockSpell : CardDef := fromOracle [
    "Flash Block Test", "{G}", "Instant",
    "Create a 1/1 green Saproling creature token that's blocking target attacking creature."
  ]
  let gF0 := readyBf (addPermanent (addPermanent (addToHand j25Main flashBlockSpell ⟨1⟩) becameBlockedWatcher ⟨0⟩ ⟨0⟩) blockWatcher ⟨1⟩ ⟨1⟩)
  let bw := namedPermanent gF0 "Blocked Watcher"
  let gFAtk := skipToPending gF0 .declareAttackers 40
  let gFBlk := skipToPending (mustApply gFAtk ⟨0⟩ (.declareAttackers #[bw.id])) .declareBlockers 40
  let gFAfterDecl := mustApply (mustApply gFBlk ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ .pass
  let gFAfterDecl := withGreenMana gFAfterDecl ⟨1⟩ 1
  let fbCard := handCardNamed gFAfterDecl ⟨1⟩ "Flash Block Test"
  let gFCast := Idle.settle (mustApply (mustApply (mustApply gFAfterDecl ⟨1⟩ (.cast fbCard.id)) ⟨1⟩ (.target (.permanent bw.id))) ⟨1⟩ .pay) 40
  let gFPost := skipTo gFCast .postcombatMain 60
  -- Blocked Watcher became blocked (+2 life for P0 -> 22); Block Watcher did NOT trigger (P1 stays 20);
  -- 2/2 attacker blocked by 1/1 Saproling deals no combat damage to P1 (P1 stays 20)!
  let firstBlockerOk := (gFPost.player ⟨0⟩).life == 22 && (gFPost.player ⟨1⟩).life == 20 &&
    !onBattlefield gFPost "Saproling"
  atkTokOk && blkTokOk && firstBlockerOk

#guard
  -- CR 509.4 / 509.3c / 509.3d / 509.3e / 506.3e:
  -- (A) CR 509.3c: Plain "becomes blocked" does NOT re-trigger when Brimaz's Cat Soldier enters
  --     blocking an already-blocked attacker (triggers once for Brimaz -> +2 life, NOT +4!).
  let becameBlockedWatcher : CardDef := fromOracle [
    "Blocked Watcher", "{1}{G}", "Creature — Elf", "2/2",
    "Whenever this creature becomes blocked, you gain 2 life."
  ]
  let gC0 := readyBf (addPermanent (addPermanent j25Main becameBlockedWatcher ⟨0⟩ ⟨0⟩) brimazKingOfOreskos ⟨1⟩ ⟨1⟩)
  let bwC := namedPermanent gC0 "Blocked Watcher"
  let brimC := namedPermanent gC0 "Brimaz, King of Oreskos"
  let gCAtk := skipToPending gC0 .declareAttackers 40
  let gCBlk := skipToPending (mustApply gCAtk ⟨0⟩ (.declareAttackers #[bwC.id])) .declareBlockers 40
  let gCPost := skipTo (mustApply gCBlk ⟨1⟩ (.declareBlockers #[(brimC.id, bwC.id)])) .postcombatMain 60
  let noRetrigger5093c := (gCPost.player ⟨0⟩).life == 22
  -- (B) CR 509.3d: Flanking ("becomes blocked by a creature without flanking") DOES trigger for
  --     Brimaz's Cat Soldier entering blocking an already-blocked attacker (1/1 Cat Soldier gets
  --     -1/-1 and dies as 0/0 SBA; 3/4 Brimaz gets -1/-1 to 2/3!).
  let flankingKnight : CardDef := fromOracle [
    "Flanking Knight Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "Flanking"
  ]
  let gD0 := readyBf (addPermanent (addPermanent j25Main flankingKnight ⟨0⟩ ⟨0⟩) brimazKingOfOreskos ⟨1⟩ ⟨1⟩)
  let fk := namedPermanent gD0 "Flanking Knight Test"
  let brimD := namedPermanent gD0 "Brimaz, King of Oreskos"
  let gDAtk := skipToPending gD0 .declareAttackers 40
  let gDBlk := skipToPending (mustApply gDAtk ⟨0⟩ (.declareAttackers #[fk.id])) .declareBlockers 40
  let gDSettle := Idle.settle (mustApply gDBlk ⟨1⟩ (.declareBlockers #[(brimD.id, fk.id)])) 60
  let brimAfterFlank := namedPermanent gDSettle "Brimaz, King of Oreskos"
  let flanking5093d := !onBattlefield gDSettle "Cat Soldier" &&
    gDSettle.power brimAfterFlank == 2 && gDSettle.toughness brimAfterFlank == 3
  -- (C) CR 509.3e: "becomes blocked by two or more creatures" triggers when Brimaz's Cat Soldier
  --     raises the total from 1 to 2 (+3 life -> 23), and does NOT re-trigger when a 3rd blocking
  --     token enters afterward (stays 23, NOT 26!).
  let twoBlockedWatcher : CardDef := fromOracle [
    "Two-Blocked Watcher", "{2}{G}", "Creature — Beast", "4/4",
    "Whenever this creature becomes blocked by two or more creatures, you gain 3 life."
  ]
  let flashBlockSpell : CardDef := fromOracle [
    "Flash Block Test", "{G}", "Instant",
    "Create a 1/1 green Saproling creature token that's blocking target attacking creature."
  ]
  let gE0 := readyBf (addPermanent (addPermanent (addToHand j25Main flashBlockSpell ⟨1⟩) twoBlockedWatcher ⟨0⟩ ⟨0⟩) brimazKingOfOreskos ⟨1⟩ ⟨1⟩)
  let tbw := namedPermanent gE0 "Two-Blocked Watcher"
  let brimE := namedPermanent gE0 "Brimaz, King of Oreskos"
  let gEAtk := skipToPending gE0 .declareAttackers 40
  let gEBlk := skipToPending (mustApply gEAtk ⟨0⟩ (.declareAttackers #[tbw.id])) .declareBlockers 40
  let gEAfterBrim := Idle.settle (mustApply gEBlk ⟨1⟩ (.declareBlockers #[(brimE.id, tbw.id)])) 60
  let reachedTwo := (gEAfterBrim.player ⟨0⟩).life == 23
  -- Now P1 casts Flash Block Test to add a 3rd blocker (2 -> 3): must NOT re-trigger!
  let gEPass := withGreenMana (mustApply gEAfterBrim ⟨0⟩ .pass) ⟨1⟩ 1
  let fbE := handCardNamed gEPass ⟨1⟩ "Flash Block Test"
  let gEAfter3rd := Idle.settle (mustApply (mustApply (mustApply gEPass ⟨1⟩ (.cast fbE.id)) ⟨1⟩ (.target (.permanent tbw.id))) ⟨1⟩ .pay) 40
  let noRetrigger3rd := (gEAfter3rd.player ⟨0⟩).life == 23 && onBattlefield gEAfter3rd "Saproling"
  -- (D) CR 509.4a / 506.3e: Non-defending player (attacking player P0) creating a token
  --     "blocking target attacking creature" targeting P0's own attacker: token enters NOT blocking,
  --     attacker remains unblocked, "becomes blocked" does NOT fire, and P1 takes 2 combat damage!
  let gN0 := readyBf (addPermanent (addToHand j25Main flashBlockSpell ⟨0⟩) becameBlockedWatcher ⟨0⟩ ⟨0⟩)
  let bwN := namedPermanent gN0 "Blocked Watcher"
  let gNAtk := skipToPending gN0 .declareAttackers 40
  let gNBlk := skipToPending (mustApply gNAtk ⟨0⟩ (.declareAttackers #[bwN.id])) .declareBlockers 40
  let gNAfterDecl := withGreenMana (mustApply gNBlk ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 1
  let fbN := handCardNamed gNAfterDecl ⟨0⟩ "Flash Block Test"
  let gNCast := Idle.settle (mustApply (mustApply (mustApply gNAfterDecl ⟨0⟩ (.cast fbN.id)) ⟨0⟩ (.target (.permanent bwN.id))) ⟨0⟩ .pay) 40
  let sapN := namedPermanent gNCast "Saproling"
  let bwNAfter := namedPermanent gNCast "Blocked Watcher"
  let gNPost := skipTo gNCast .postcombatMain 60
  let nonDefender5094a := sapN.status.blocking.isEmpty && !bwNAfter.status.blocked &&
    (gNPost.player ⟨0⟩).life == 20 && (gNPost.player ⟨1⟩).life == 18
  noRetrigger5093c && flanking5093d && reachedTwo && noRetrigger3rd && nonDefender5094a

/-! ## Mogg Flunkies (`CR 508.1c / 509.1b`, `7250`, `7582`) -/

#guard
  -- 7250, 7582: Mogg Flunkies cannot attack alone and cannot block alone,
  -- but can attack or block alongside another creature!
  let g0 := readyBf (addPermanent (addPermanent j25Main moggFlunkies ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let mf := namedPermanent g0 "Mogg Flunkies"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gAtk := skipToPending g0 .declareAttackers 40
  let soloAtkErr := isErr (gAtk.apply ⟨0⟩ (.declareAttackers #[mf.id]))
  let duoAtkOk := !isErr (gAtk.apply ⟨0⟩ (.declareAttackers #[mf.id, gb.id]))
  -- Blocking: P0 attacks with Hill Giant; P1 controls Mogg Flunkies + Grizzly Bears
  let gB0 := readyBf (addPermanent (addPermanent (addPermanent j25Main hillGiant ⟨0⟩ ⟨0⟩) moggFlunkies ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let hg := namedPermanent gB0 "Hill Giant"
  let mfB := namedPermanent gB0 "Mogg Flunkies"
  let gbB := namedPermanent gB0 "Grizzly Bears"
  let gBAtk := skipToPending gB0 .declareAttackers 40
  let gBBlk := skipToPending (mustApply gBAtk ⟨0⟩ (.declareAttackers #[hg.id])) .declareBlockers 40
  let soloBlkErr := isErr (gBBlk.apply ⟨1⟩ (.declareBlockers #[(mfB.id, hg.id)]))
  let duoBlkOk := !isErr (gBBlk.apply ⟨1⟩ (.declareBlockers #[(mfB.id, hg.id), (gbB.id, hg.id)]))
  soloAtkErr && duoAtkOk && soloBlkErr && duoBlkOk

/-! ## Maraleaf Rider (`CR 509.1c`, `7478`, `7479`) -/

#guard
  -- 7478, 7479: Sacrificing a Food forces an untapped target creature to block Maraleaf Rider if able;
  -- a tapped target creature is exempt and P1 may declare no blockers!
  let g0 := readyBf (addPermanent (addPermanent (addPermanent j25Main maraleafRider ⟨0⟩ ⟨0⟩) foodToken ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let mr := namedPermanent g0 "Maraleaf Rider"
  let fd := namedPermanent g0 "Food"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate mr.id 0)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩ (.choosePermanents #[fd.id])
  let gRes := Idle.settle gAct 40
  let gAtk := skipToPending gRes .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[mr.id])) .declareBlockers 40
  let skipBlkErr := isErr (gBlk.apply ⟨1⟩ (.declareBlockers #[]))
  let obeyBlkOk := !isErr (gBlk.apply ⟨1⟩ (.declareBlockers #[(gb.id, mr.id)]))
  -- 7478: If Grizzly Bears is tapped, it is unable to block so empty blockers is legal!
  let gT0 := { gRes with objects := gRes.objects.map fun o =>
    if o.id == gb.id then { o with status := { o.status with tapped := true } } else o }
  let gTAtk := skipToPending gT0 .declareAttackers 40
  let gTBlk := skipToPending (mustApply gTAtk ⟨0⟩ (.declareAttackers #[mr.id])) .declareBlockers 40
  let tappedExempt := !isErr (gTBlk.apply ⟨1⟩ (.declareBlockers #[]))
  skipBlkErr && obeyBlkOk && tappedExempt

/-! ## Carnelian Orb of Dragonkind (`CR 106.6`, `7260`, `7471`, `7472`, `7730`) -/

#guard
  -- 7260, 7471, 7472: Tapping Carnelian Orb for {R} and spending it on Dragon Whelp grants haste
  -- until end of turn (expires next turn); spending it on non-Dragon Hill Giant does NOT grant haste!
  let g0 := readyBf (addPermanent (addToHand j25Main dragonWhelp ⟨0⟩) carnelianOrbOfDragonkind ⟨0⟩ ⟨0⟩)
  let g0 := withRedMana g0 ⟨0⟩ 3 -- 3 normal {R} + 1 Carnelian Orb {R} = {2}{R}{R}
  let orb := namedPermanent g0 "Carnelian Orb of Dragonkind"
  let dw := handCardNamed g0 ⟨0⟩ "Dragon Whelp"
  let gTap := mustApply g0 ⟨0⟩ (.activate orb.id 0)
  let gEtb := Idle.settle (mustApply (mustApply gTap ⟨0⟩ (.cast dw.id)) ⟨0⟩ .pay) 40
  let dwBf := namedPermanent gEtb "Dragon Whelp"
  let dragonHasHaste := gEtb.hasHaste dwBf && gEtb.canAttack dwBf
  let gNext := skipToNextTurnMain gEtb ⟨1⟩ 140
  let dwNext := namedPermanent gNext "Dragon Whelp"
  let hasteExpired := !gNext.hasHaste dwNext
  -- Non-Dragon creature spell (Hill Giant) does NOT get haste!
  let gN0 := readyBf (addPermanent (addToHand j25Main hillGiant ⟨0⟩) carnelianOrbOfDragonkind ⟨0⟩ ⟨0⟩)
  let gN0 := gN0.addMana ⟨0⟩ .colorless 3 -- 3 colorless + 1 Orb {R} = {3}{R}
  let orbN := namedPermanent gN0 "Carnelian Orb of Dragonkind"
  let hg := handCardNamed gN0 ⟨0⟩ "Hill Giant"
  let gNTap := mustApply gN0 ⟨0⟩ (.activate orbN.id 0)
  let gNEtb := Idle.settle (mustApply (mustApply gNTap ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) 40
  let hgBf := namedPermanent gNEtb "Hill Giant"
  dragonHasHaste && hasteExpired && !gNEtb.hasHaste hgBf

/-! ## Whirlwind Denial (`7255`, `7271`) -/

#guard
  -- 7255, 7271: P0 casts Shock + P0 casts Lightning Bolt; P1 responds with Whirlwind Denial.
  -- P0 has only 4 mana -> pays {4} for one spell and declines the other: paid spell resolves,
  -- unpaid spell is countered! And P1's own stack spell is unaffected.
  let g0 := addToHand (addToHand (addToHand j25Main shock ⟨0⟩) lightningBolt ⟨0⟩) whirlwindDenial ⟨1⟩
  let g0 := withRedMana (withBlueMana g0 ⟨1⟩ 3) ⟨0⟩ 6 -- 2 for Shock+Bolt, 4 left to pay for one!
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let lb := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let g2 := mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ .pass
  let wd := handCardNamed g2 ⟨1⟩ "Whirlwind Denial"
  let g3 := mustApply (mustApply g2 ⟨1⟩ (.cast wd.id)) ⟨1⟩ .pay
  -- Branch A: P0 pays {4} for Shock (first) and declines Lightning Bolt -> Shock deals 2 (20 -> 18)
  let gPay1 := skipUntilPending g3 (fun | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩ | _ => false) 30
  let gAfter1A := mustApply gPay1 ⟨0⟩ .accept
  let gPay2A := skipUntilPending gAfter1A (fun | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩ | _ => false) 30
  let gDoneA := Idle.settle (mustApply gPay2A ⟨0⟩ .decline) 50
  -- Branch B: P0 declines Shock (first) and pays {4} for Lightning Bolt -> Bolt deals 3 (20 -> 17)
  let gAfter1B := mustApply gPay1 ⟨0⟩ .decline
  let gPay2B := skipUntilPending gAfter1B (fun | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩ | _ => false) 30
  let gDoneB := Idle.settle (mustApply gPay2B ⟨0⟩ .accept) 50
  (gDoneA.player ⟨1⟩).life == 18 && (gDoneB.player ⟨1⟩).life == 17 &&
    inGraveyard gDoneA ⟨0⟩ "Shock" && inGraveyard gDoneA ⟨0⟩ "Lightning Bolt"

end Mtg.Engine.J25RulingTests.Part2

namespace Mtg.Engine.J25RulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def j25Main : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def skipUntilPending (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending (applyIdle g) pred n

private def skipToNextTurnMain (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def clearLibrary (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def hexproofBear : CardDef :=
  fromOracle [
    "Hexproof Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof",
  ]

private def gyActivator : CardDef :=
  fromOracle [
    "GY Activator Test",
    "{1}{B}",
    "Creature — Skeleton",
    "1/1",
    "{1}{B}: Return this card from your graveyard to your hand.",
  ]

/-! ## Dragon Whelp (`CR 513.2 / 603.7b`, `7467`, `7468`) -/

#guard
  -- 7467: 3 activations give +3/+0 and Dragon Whelp survives end step;
  -- 4th activation sacrifices it at the beginning of this turn's end step;
  -- 7468: 4th activation DURING the end step delays sacrifice until the NEXT turn's end step!
  let g0 := withRedMana (addPermanent j25Main dragonWhelp ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let dw := namedPermanent g0 "Dragon Whelp"
  let act1 (g : Game) : Game := Idle.settle (mustApply (mustApply g ⟨0⟩ (.activate dw.id 0)) ⟨0⟩ .pay) 20
  let g3 := act1 (act1 (act1 g0))
  let powerAfter3 := g3.power (namedPermanent g3 "Dragon Whelp") == 5
  let g3Next := skipToNextTurnMain g3 ⟨1⟩ 140
  let survives3 := onBattlefield g3Next "Dragon Whelp"
  -- 4th activation in main phase -> sacrificed at this turn's end step
  let g4 := act1 g3
  let g4Next := skipToNextTurnMain g4 ⟨1⟩ 140
  let diesOn4 := !onBattlefield g4Next "Dragon Whelp" && inGraveyard g4Next ⟨0⟩ "Dragon Whelp"
  -- 7468: 3 activations in main phase, then advance to end step and activate 4th time DURING end step!
  let gEnd := skipTo g3 .end 60
  let gEnd4 := Idle.settle (mustApply (mustApply (withRedMana gEnd ⟨0⟩ 1) ⟨0⟩ (.activate dw.id 0)) ⟨0⟩ .pay) 20
  let gEndNextMain := skipToNextTurnMain gEnd4 ⟨1⟩ 140
  let survivesEndStep := onBattlefield gEndNextMain "Dragon Whelp"
  let gEndTurnAfter := skipToNextTurnMain gEndNextMain ⟨0⟩ 140
  let diesNextEnd := !onBattlefield gEndTurnAfter "Dragon Whelp" && inGraveyard gEndTurnAfter ⟨0⟩ "Dragon Whelp"
  powerAfter3 && survives3 && diesOn4 && survivesEndStep && diesNextEnd

/-! ## Play with Fire -/

#guard
  -- Dealing 2 damage to P1 triggers scry 1; dealing 2 damage to a creature does NOT scry!
  let gP := withRedMana (addToLibraryTop (addToHand j25Main playWithFire ⟨0⟩) plains ⟨0⟩) ⟨0⟩ 1
  let pwfP := handCardNamed gP ⟨0⟩ "Play with Fire"
  let gScry := skipUntilPending (mustApply (mustApply (mustApply gP ⟨0⟩ (.cast pwfP.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)
    (fun | .scry _ 1 _ => true | _ => false) 30
  let playerScryOk := (gScry.player ⟨1⟩).life == 18 &&
    match gScry.pending with | .scry p 1 _ => p == ⟨0⟩ | _ => false
  -- Targeting Grizzly Bears: kills Bears and settles directly with NO scry!
  let gC := withRedMana (addPermanent (addToHand j25Main playWithFire ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 1
  let pwfC := handCardNamed gC ⟨0⟩ "Play with Fire"
  let gb := namedPermanent gC "Grizzly Bears"
  let gCDone := Idle.settle (mustApply (mustApply (mustApply gC ⟨0⟩ (.cast pwfC.id)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩ .pay) 40
  playerScryOk && !onBattlefield gCDone "Grizzly Bears" && gCDone.pending == .none

/-! ## Treasure Keeper (`7523`, `7542`, `7576`) -/

#guard
  -- 7523, 7542, 7576: When Treasure Keeper dies, reveals from library WITHOUT exiling until
  -- nonland MV <= 3 (Grizzly Bears); accepting casts directly from library and bottoms other revealed cards;
  -- declining bottoms all revealed cards (including Grizzly Bears)!
  let g0 := clearLibrary (addPermanent (addToHand j25Main lightningBolt ⟨0⟩) treasureKeeper ⟨0⟩ ⟨0⟩) ⟨0⟩
  -- Top of library (pushed last): Forest (top), Craw Wurm (MV 6 > 3), Grizzly Bears (MV 2 <= 3)
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) crawWurm ⟨0⟩) forest ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 1
  let tk := namedPermanent g0 "Treasure Keeper"
  let lb := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let gCastPrompt := skipUntilPending (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent tk.id))) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  -- None of the revealed cards were exiled!
  let notExiled := !inExile gCastPrompt "Forest" && !inExile gCastPrompt "Craw Wurm" && !inExile gCastPrompt "Grizzly Bears"
  -- Branch A: cast Grizzly Bears free from library, bottoms Forest & Craw Wurm
  let gbLib := (gCastPrompt.objects.find? (fun o => o.zone == Zone.library ⟨0⟩ && o.printed.name == "Grizzly Bears")).get!
  let gAcc := Idle.settle (mustApply gCastPrompt ⟨0⟩ (.cast gbLib.id)) 40
  let accOk := onBattlefield gAcc "Grizzly Bears" && (gAcc.objects.filter (·.zone == Zone.library ⟨0⟩)).size == 2
  -- Branch B: decline -> bottoms all 3 revealed cards
  let gDec := Idle.settle (mustApply gCastPrompt ⟨0⟩ .decline) 40
  let decOk := !onBattlefield gDec "Grizzly Bears" && (gDec.objects.filter (·.zone == Zone.library ⟨0⟩)).size == 3
  notExiled && accOk && decOk

/-! ## Neerdiv, Devious Diver (`7389`, `7619`) -/

#guard
  -- 7389, 7619: Casting Think Twice from graveyard OR activating an ability of a card in graveyard
  -- draws a card and puts a +1/+1 counter on Neerdiv; casting from hand does NOT trigger!
  let g0 := addToLibraryTop (addToLibraryTop (addPermanent j25Main neerdivDeviousDiver ⟨0⟩ ⟨0⟩) plains ⟨0⟩) island ⟨0⟩
  let g0 := withBlueMana (withBlackMana (addToGraveyard (addToGraveyard (addToHand g0 shock ⟨0⟩) thinkTwice ⟨0⟩) gyActivator ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let g0 := withRedMana g0 ⟨0⟩ 1
  -- (A) Casting Shock from hand does NOT trigger Neerdiv
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let noHandTrig := (namedPermanent g1 "Neerdiv, Devious Diver").status.counterCount .plusOnePlusOne == 0
  -- (B) Casting Think Twice from graveyard via Flashback triggers Neerdiv (+1/+1 counter + draw)!
  let tt := namedGraveyardCard g1 ⟨0⟩ "Think Twice"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast tt.id)) ⟨0⟩ .pay) 40
  let gyCastOk := (namedPermanent g2 "Neerdiv, Devious Diver").status.counterCount .plusOnePlusOne == 1
  -- (C) 7619: Activating GY Activator's ability from graveyard ALSO triggers Neerdiv (+1/+1 counter + draw)!
  let g2 := addToLibraryTop g2 mountain ⟨0⟩
  let gya := namedGraveyardCard g2 ⟨0⟩ "GY Activator Test"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate gya.id 0)) ⟨0⟩ .pay) 40
  let gyActOk := (namedPermanent g3 "Neerdiv, Devious Diver").status.counterCount .plusOnePlusOne == 2 &&
    inHand g3 ⟨0⟩ "Mountain" && inHand g3 ⟨0⟩ "GY Activator Test"
  noHandTrig && gyCastOk && gyActOk

/-! ## Godsend (`7350`, `7351`, `7381`, `7382`) -/

#guard
  -- 7350, 7351, 7382: Equipped creature gets +3/+3; when blocked by Hexproof Bear, Godsend's
  -- non-targeting trigger exiles Hexproof Bear; then opponent CANNOT cast another Hexproof Bear!
  let g0 := readyBf (addPermanent (addPermanent (addPermanent j25Main grizzlyBears ⟨0⟩ ⟨0⟩) godsend ⟨0⟩ ⟨0⟩) hexproofBear ⟨1⟩ ⟨1⟩)
  let g0 := addToHand (withGreenMana (g0.addMana ⟨0⟩ .colorless 3) ⟨1⟩ 2) hexproofBear ⟨1⟩
  let hero := namedPermanent g0 "Grizzly Bears"
  let gs := namedPermanent g0 "Godsend"
  let hb := namedPermanent g0 "Hexproof Bear"
  -- Equip Godsend to Grizzly Bears (5/5)
  let gEq := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate gs.id 0)) ⟨0⟩ (.target (.permanent hero.id))) ⟨0⟩ .pay) 40
  let buffOk := let h := namedPermanent gEq "Grizzly Bears"; gEq.power h == 5 && gEq.toughness h == 5
  -- Attack with equipped Grizzly Bears, P1 blocks with Hexproof Bear -> Godsend trigger prompts exile!
  let gAtk := skipToPending gEq .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[hero.id])) .declareBlockers 40
  let gPrompt := skipUntilPending (mustApply gBlk ⟨1⟩ (.declareBlockers #[(hb.id, hero.id)]))
    (fun | .resolutionChoice p (.chooseObjects ..) => p == ⟨0⟩ | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩ | _ => false) 30
  let gExiled := Idle.settle (match gPrompt.pending with
    | .resolutionChoice _ (.chooseObjects ..) => mustApply gPrompt ⟨0⟩ (.choosePermanents #[hb.id])
    | _ => mustApply gPrompt ⟨0⟩ .accept) 50
  let exiledOk := inExile gExiled "Hexproof Bear" && !onBattlefield gExiled "Hexproof Bear"
  -- 7382: Advance to P1's main phase -> P1 CANNOT cast Hexproof Bear from hand!
  let gP1 := withGreenMana (skipToNextTurnMain gExiled ⟨1⟩ 140) ⟨1⟩ 2
  let hbHand := handCardNamed gP1 ⟨1⟩ "Hexproof Bear"
  let oppLocked := isErr (gP1.apply ⟨1⟩ (.cast hbHand.id))
  buffOk && exiledOk && oppLocked

/-! ## Brothers Yamazaki (`7427`, `7761`, `7765`) -/

#guard
  -- 7427, 7761, 7765: Two Brothers Yamazaki survive the Legend Rule and each get +2/+2 and haste (4/3);
  -- a third Brothers Yamazaki re-enables the Legend Rule SBA!
  let g0 := addPermanent (addToHand j25Main brothersYamazaki ⟨0⟩) brothersYamazaki ⟨0⟩ ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 3
  let byHand := handCardNamed g0 ⟨0⟩ "Brothers Yamazaki"
  let gTwo := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast byHand.id)) ⟨0⟩ .pay) 40
  let bys := gTwo.battlefield.filter (·.printed.name == "Brothers Yamazaki")
  let twoOk := bys.size == 2 && bys.all (fun b => gTwo.power b == 4 && gTwo.toughness b == 3 && gTwo.hasHaste b)
  -- Cast a THIRD Brothers Yamazaki -> Legend Rule SBA triggers!
  let gThree0 := withRedMana (addToHand gTwo brothersYamazaki ⟨0⟩) ⟨0⟩ 3
  let by3 := handCardNamed gThree0 ⟨0⟩ "Brothers Yamazaki"
  let gLegend := skipUntilPending (mustApply (mustApply gThree0 ⟨0⟩ (.cast by3.id)) ⟨0⟩ .pay)
    (fun | .chooseLegend _ _ _ => true | _ => false) 30
  let threeTriggersLegend := match gLegend.pending with
    | .chooseLegend p "Brothers Yamazaki" ids => p == ⟨0⟩ && ids.size == 3
    | _ => false
  twoOk && threeTriggersLegend

/-! ## Blood Beckoning, Dragon's Fire, Sudden Insight, Padeem, Plagon, Zada, Time to Feed, Basri's Lieutenant, Goblin Rabblemaster -/

#guard
  -- Blood Beckoning: unkicked returns 1 creature from GY; kicked returns 2 creatures from GY!
  let g0 := addToGraveyard (addToGraveyard (addToHand j25Main bloodBeckoning ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let g0 := withBlackMana g0 ⟨0⟩ 4
  let bb := handCardNamed g0 ⟨0⟩ "Blood Beckoning"
  let gb := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let hg := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  -- Branch A: unkicked ({B}) -> 1 target
  let gUnk := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bb.id)) ⟨0⟩ (.announceKicker false)) ⟨0⟩ (.target (.card gb.id))) ⟨0⟩ .pay) 40
  let unkOk := inHand gUnk ⟨0⟩ "Grizzly Bears" && inGraveyard gUnk ⟨0⟩ "Hill Giant"
  -- Branch B: kicked ({3}{B}) -> 2 targets simultaneously!
  let gKic := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bb.id)) ⟨0⟩ (.announceKicker true)) ⟨0⟩ (.targets #[.card gb.id, .card hg.id])) ⟨0⟩ .pay) 40
  let kicOk := inHand gKic ⟨0⟩ "Grizzly Bears" && inHand gKic ⟨0⟩ "Hill Giant"
  unkOk && kicOk

#guard
  -- 7233, 7532: Dragon's Fire beholding a 5/5 Dragon deals 5 damage instead of 3 (kills 4/4 Rumbling Baloth)!
  let bigDragon : CardDef := fromOracle ["Big Dragon", "{4}{R}{R}", "Creature — Dragon", "5/5", "Flying"]
  let g0 := withRedMana (addPermanent (addToHand (addToHand j25Main dragonsFire ⟨0⟩) bigDragon ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩) ⟨0⟩ 2
  let df := handCardNamed g0 ⟨0⟩ "Dragon's Fire"
  let rb := namedPermanent g0 "Rumbling Baloth"
  let gCast := mustApply g0 ⟨0⟩ (.cast df.id)
  let gOpt := mustApply gCast ⟨0⟩ .accept -- announce optional behold Dragon (CR 601.2b)
  let gTgt := mustApply gOpt ⟨0⟩ (.target (.permanent rb.id))
  let gDone := Idle.settle (mustApply gTgt ⟨0⟩ .pay) 40
  -- Also test declining behold -> deals 3 damage (4/4 Rumbling Baloth survives with 3 marked damage!)
  let gDecl := Idle.settle (mustApply (mustApply (mustApply gCast ⟨0⟩ .decline) ⟨0⟩ (.target (.permanent rb.id))) ⟨0⟩ .pay) 40
  !onBattlefield gDone "Rumbling Baloth" && inHand gDone ⟨0⟩ "Big Dragon" &&
    onBattlefield gDecl "Rumbling Baloth" && (namedPermanent gDecl "Rumbling Baloth").status.damage == 3

#guard
  -- 7251, 7408: Sudden Insight counts distinct mana values among NONLAND cards in graveyard!
  -- GY has: Forest (land - ignored), Shock (MV 1), Lightning Bolt (MV 1 - dup), Grizzly Bears (MV 2), Craw Wurm (MV 6) -> 3 distinct MVs!
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard j25Main forest ⟨0⟩) shock ⟨0⟩) lightningBolt ⟨0⟩) grizzlyBears ⟨0⟩) crawWurm ⟨0⟩
  let g0 := withBlueMana (addToHand g0 suddenInsight ⟨0⟩) ⟨0⟩ 6
  let si := handCardNamed g0 ⟨0⟩ "Sudden Insight"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast si.id)) ⟨0⟩ .pay) 40
  (gDone.handObjects ⟨0⟩).size == 3

#guard
  -- 7429, 7564: Padeem grants artifacts you control hexproof and draws at upkeep when controlling
  -- the artifact with greatest MV (or tied); does NOT draw when opponent has strictly higher MV artifact!
  let g0 := addPermanent (addPermanent j25Main padeemConsulOfInnovation ⟨0⟩ ⟨0⟩) carnelianOrbOfDragonkind ⟨0⟩ ⟨0⟩
  let orb := namedPermanent g0 "Carnelian Orb of Dragonkind"
  let hexOk := g0.hasHexproof orb
  -- Next P0 upkeep: P0 controls MV 3 artifact (highest) -> draws 1 extra card (upkeep + draw step = 2 cards)
  let gWin := skipToNextTurnMain (skipToNextTurnMain g0 ⟨1⟩ 140) ⟨0⟩ 140
  -- Compare with opponent controlling Treasure Keeper (MV 4 > 3): P0 only draws 1 card (draw step only)!
  let gLose0 := addPermanent g0 treasureKeeper ⟨1⟩ ⟨1⟩
  let gLose := skipToNextTurnMain (skipToNextTurnMain gLose0 ⟨1⟩ 140) ⟨0⟩ 140
  hexOk && (gWin.handObjects ⟨0⟩).size == 2 && (gLose.handObjects ⟨0⟩).size == 1

#guard
  -- 7642: Plagon, Lord of the Beach draws for each creature with toughness > power on ETB
  -- (0/3 Plagon + 2/4 Giant Spider = 2; 2/2 Grizzly Bears excluded), and activated ability makes
  -- Plagon assign combat damage equal to its toughness (3) rather than its power (0)!
  let g0 := addPermanent (addPermanent (addToHand j25Main plagonLordOfTheBeach ⟨0⟩) giantSpider ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana g0 ⟨0⟩ 4
  let plCard := handCardNamed g0 ⟨0⟩ "Plagon, Lord of the Beach"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast plCard.id)) ⟨0⟩ .pay) 40
  let drew2 := (gEtb.handObjects ⟨0⟩).size == 2
  let gReady := readyBf gEtb
  let pl := namedPermanent gReady "Plagon, Lord of the Beach"
  let gAct := Idle.settle (mustApply (mustApply (mustApply gReady ⟨0⟩ (.activate pl.id 0)) ⟨0⟩ (.target (.permanent pl.id))) ⟨0⟩ .pay) 40
  let gAtk := skipToPending gAct .declareAttackers 40
  let gDone := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[pl.id])) .postcombatMain 60
  drew2 && (gDone.player ⟨1⟩).life == 17

#guard
  -- 7263, 7527: Zada, Hedron Grinder copies Giant Growth for each other creature P0 controls!
  let g0 := addPermanent (addPermanent (addPermanent j25Main zadaHedronGrinder ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand g0 giantGrowth ⟨0⟩) ⟨0⟩ 1
  let zada := namedPermanent g0 "Zada, Hedron Grinder"
  let gg := handCardNamed g0 ⟨0⟩ "Giant Growth"
  let gDone := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gg.id)) ⟨0⟩ (.target (.permanent zada.id))) ⟨0⟩ .pay) 60
  gDone.power (namedPermanent gDone "Zada, Hedron Grinder") == 6 &&
    gDone.power (namedPermanent gDone "Grizzly Bears") == 5 &&
    gDone.power (namedPermanent gDone "Hill Giant") == 6

#guard
  -- 7448, 7466: Time to Feed fights target opponent creature with target controlled creature
  -- and gains 3 life when the opponent's creature dies this turn!
  let g0 := addPermanent (addPermanent (addToHand j25Main timeToFeed ⟨0⟩) rumblingBaloth ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana g0 ⟨0⟩ 3
  let ttf := handCardNamed g0 ⟨0⟩ "Time to Feed"
  let rb := namedPermanent g0 "Rumbling Baloth"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gDone := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ttf.id)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩ (.target (.permanent rb.id))) ⟨0⟩ .pay) 40
  !onBattlefield gDone "Grizzly Bears" && onBattlefield gDone "Rumbling Baloth" && (gDone.player ⟨0⟩).life == 23

#guard
  -- 7279, 7414: Basri's Lieutenant puts +1/+1 counter on target creature on ETB; when a creature with
  -- a +1/+1 counter dies, creates a 2/2 white Knight token with vigilance!
  let g0 := addPermanent (addToHand j25Main basrisLieutenant ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 4
  let blCard := handCardNamed g0 ⟨0⟩ "Basri's Lieutenant"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast blCard.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending gCast (fun | .chooseTargets .. => true | _ => false) 30
  let gEtb := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent gb.id))) 40
  let gbBuff := namedPermanent gEtb "Grizzly Bears"
  let hasCounter := gbBuff.status.counterCount .plusOnePlusOne == 1
  -- Kill 3/3 Grizzly Bears with Lightning Bolt -> Basri's Lieutenant makes 2/2 Knight with vigilance!
  let lb := handCardNamed gEtb ⟨0⟩ "Lightning Bolt"
  let gDead := Idle.settle (mustApply (mustApply (mustApply gEtb ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent gbBuff.id))) ⟨0⟩ .pay) 40
  let knightOk := match gDead.battlefield.find? (·.printed.name == "Knight") with
    | some k => gDead.power k == 2 && gDead.toughness k == 2 && gDead.hasVigilance k
    | none => false
  hasCounter && knightOk

#guard
  -- 7249, 7577: Goblin Rabblemaster creates a 1/1 Goblin token with haste at beginning of combat,
  -- forces other Goblins to attack each combat if able, and pumps +1/+0 per other attacking Goblin!
  let g0 := readyBf (addPermanent j25Main goblinRabblemaster ⟨0⟩ ⟨0⟩)
  let gr := namedPermanent g0 "Goblin Rabblemaster"
  let gAtk := skipToPending g0 .declareAttackers 40
  let tok := (gAtk.battlefield.find? (·.printed.name == "Goblin")).get!
  -- Declaring no attackers is illegal because the Goblin token must attack if able!
  let mustAtkErr := isErr (gAtk.apply ⟨0⟩ (.declareAttackers #[]))
  -- Attacking with both Rabblemaster and the Goblin token pumps Rabblemaster to 3/2 (3+1 = 4 damage)!
  let gDone := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[gr.id, tok.id])) .postcombatMain 60
  mustAtkErr && (gDone.player ⟨1⟩).life == 16

#guard
  -- 7284, 7409: Isareth the Awakener returns target MV-X creature from graveyard with a corpse counter;
  -- if that creature would leave the battlefield, it is exiled instead of going to graveyard!
  let g0 := readyBf (addPermanent (addToGraveyard j25Main grizzlyBears ⟨0⟩) isarethTheAwakener ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 lightningBolt ⟨0⟩
  let isa := namedPermanent g0 "Isareth the Awakener"
  let gbGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gPayX := skipUntilPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[isa.id]))
    (fun | .resolutionChoice _ (.chooseOption ..) => true | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gPayX := withBlackMana gPayX ⟨0⟩ 2
  let gPaid := match gPayX.pending with
    | .resolutionChoice _ (.chooseOption ..) => mustApply gPayX ⟨0⟩ (.chooseX 2) -- X = 2 for Grizzly Bears
    | _ => mustApply gPayX ⟨0⟩ .accept
  let gTgt := skipUntilPending gPaid (fun | .chooseTargets .. => true | _ => false) 30
  let gRet := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.card gbGy.id))) 40
  let gbBf := namedPermanent gRet "Grizzly Bears"
  let hasCorpse := gbBf.status.counterCount .corpse == 1
  -- Kill returned Grizzly Bears with Lightning Bolt -> exiled instead of graveyard!
  let gRet := withRedMana gRet ⟨0⟩ 1
  let lb := handCardNamed gRet ⟨0⟩ "Lightning Bolt"
  let gKilled := Idle.settle (mustApply (mustApply (mustApply gRet ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent gbBf.id))) ⟨0⟩ .pay) 40
  hasCorpse && !onBattlefield gKilled "Grizzly Bears" && inExile gKilled "Grizzly Bears" && !inGraveyard gKilled ⟨0⟩ "Grizzly Bears"

end Mtg.Engine.J25RulingTests.Part3

namespace Mtg.Engine.J25RulingTests.Part4
open Mtg.Engine

#guard checkRulingComments #[
  (7229, "\"Do this only once each turn\" refers only to the ability it is attached to, not other"),
  (7230, "\"Do this only once each turn\" refers to putting +1/+1 counters on your creatures using"),
  (7231, "\"Each Angel you already control\" means each Angel you control other than the Angel"),
  (7232, "A \"Dragon spell\" refers only to a spell that has the Dragon subtype, regardless of its"),
  (7233, "A Dragon card is a card with the creature type Dragon in its type line. Similarly, a"),
  (7234, "A creature gaining flying after it has been blocked by a creature without flying or"),
  (7235, "A creature or planeswalker dealt damage this way will be exiled instead of dying if it"),
  (7236, "A creature spell that doesn't have flying won't cost less even if an effect will cause"),
  (7237, "A creature spell that's both an Angel and a Human will cost {1} less to cast for each"),
  (7238, "A permanent that enters tapped doesn't \"become tapped.\" As such, if it has the ability"),
  (7239, "A player loses life if they pay life."),
  (7240, "A spell or ability that counters spells can still target spells you control with mana"),
  (7241, "A split card that's both an instant and a sorcery is counted only once for Cyclops"),
  (7242, "Abilities that apply \"as [this creature] enters the battlefield,\" such as choosing a"),
  (7243, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect].\" Some"),
  (7244, "Activating Gingerbrute's middle ability after it has become blocked by a creature"),
  (7245, "Activating the last ability of Guardian Idol while it's already a creature will"),
  (7246, "After Mu Yanling's first ability has resolved, the target creature will have flying"),
  (7247, "After the ability returns Ojutai Exemplars to the battlefield, it will be a new object"),
  (7248, "All players get to see which card you chose at random as it's returned to your hand."),
  (7249, "Although Goblin Rabblemaster doesn't force itself to attack, if you control two of"),
  (7250, "Although Mogg Flunkies can't attack alone, other attacking creatures don't have to"),
  (7251, "Although land cards aren't considered, nonland cards with mana value 0 are. For example"),
  (7252, "Although the Ninja is attacking, it was never declared as an attacking creature (for"),
  (7253, "Although the token created by General Kreat's first ability enters attacking, it was"),
  (7254, "Although the tokens enter the battlefield attacking or blocking, they were never"),
  (7255, "Among abilities, only activated and triggered abilities use the stack. Activated"),
  (7256, "An Island is a land with the subtype Island, not any land with a mana ability that"),
  (7257, "An ability that triggers when you cast a spell resolves before the spell that caused it"),
  (7258, "An effect that changes a permanent's colors overwrites all its old colors unless it"),
  (7259, "An effect that instructs you to \"cast\" a card doesn't allow you to play lands."),
  (7260, "An instant or sorcery spell is not a creature spell, even if that spell creates Dragon"),
  (7261, "Angelic Cub's first ability will resolve before the spell or ability that caused it to"),
  (7262, "Any Beasts that enter at the same time as Slinza won't enter with an additional +1/+1"),
  (7263, "Any creature you control that couldn't be targeted by the original spell (due to"),
  (7264, "Any enters abilities of the copied creature will trigger when the token enters. Any \"as"),
  (7265, "Argivian Phalanx's first ability can't reduce the {W} in its cost."),
  (7266, "Armorcraft Judge's ability counts the number of creatures, not the number of counters."),
  (7267, "Arrogant Outlaw's ability cares whether an opponent lost life this turn, not how their"),
  (7268, "As Dusk Mangler's triggered ability resolves, each opponent, starting with the next"),
  (7269, "As Goremand's triggered ability resolves, first the next opponent in turn order (or, if"),
  (7270, "As Tough Cookie's second ability resolves, the target permanent keeps any other types"),
  (7271, "As Whirlwind Denial resolves, first the opponent whose turn it is (or, if it's your"),
  (7272, "As the triggered ability resolves, first the next opponent in turn order (or, if it's"),
  (7273, "As you activate a ninjutsu ability, you reveal the Ninja card in your hand and return"),
  (7274, "As you activate a ninjutsu ability, you reveal the Ninja card in your hand and return"),
  (7275, "Attaching an Equipment with its enters-the-battlefield triggered ability isn't the same"),
  (7276, "Averna's ability isn't the same as playing a land. You may do this even if you've"),
  (7277, "Basic landcycling is a form of cycling. Any ability that triggers on a card being"),
  (7278, "Basic landcycling is an activated ability. Effects that interact with activated"),
  (7279, "Basri's Lieutenant can be the target of its own enters-the-battlefield triggered"),
  (7280, "Battle Cry Goblin's activated ability will affect only Goblins you control as it"),
  (7281, "Battle-Rattle Shaman's ability triggers when the beginning of combat step starts during"),
  (7282, "Because Mowu's replacement effect affects only Mowu, it will apply if Mowu somehow"),
  (7283, "Because Teferi's Ageless Insight is legendary, it's unlikely that one player will"),
  (7284, "Because all attacking creatures are chosen at once, a creature returned this way can't"),
  (7285, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7286, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7287, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7288, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7289, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7290, "Because damage remains marked on a creature until it's removed as the turn ends, the"),
  (7291, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (7292, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (7293, "Because damage remains marked on creatures until the damage is removed as the turn"),
  (7294, "Because it doesn't modify the characteristics of creatures, Pyrophobia can affect"),
  (7295, "Because it's a loyalty ability, Sarkhan's second ability isn't a mana ability. It can"),
  (7296, "Because targets are chosen before costs are paid, Doomed Necromancer can't be the"),
  (7297, "Because the first ability doesn't target the instant or sorcery card, any instants or"),
  (7298, "Because to die means to be put into a graveyard from the battlefield, a creature that"),
  (7299, "Because tokens aren't cards, they never count for undergrowth abilities."),
  (7300, "Blood Feud can target two creatures with the same controller."),
  (7301, "Bloodtithe Collector's triggered ability cares whether an opponent lost life this turn,"),
  (7302, "Bonecaller Cleric can't be the target of its own ability. This is because targets are"),
  (7303, "Brightmare's ability can target a tapped creature. If the target creature is already"),
  (7304, "Brigone's second ability resolves before the spell that caused it to trigger. It"),
  (7305, "Brineborn Cutthroat must be on the battlefield for its last ability to function."),
  (7306, "Brineborn Cutthroat's ability resolves before the spell that caused it to trigger. It"),
  (7307, "Cartouche is an enchantment subtype with no special meaning. Other cards may care about"),
  (7308, "Casting Stalwart Valkyrie for its alternative cost doesn't change when you can cast it."),
  (7309, "Casting an instant or sorcery spell after Haunting Figment has become blocked will not"),
  (7310, "Changing a permanent's color won't change its text. If you turn Wilt-Leaf Liege blue,"),
  (7311, "Cleon's second ability resolves before the spell that caused it to trigger. It resolves"),
  (7312, "Colorless is not a color."),
  (7313, "Combat damage is the damage that's dealt automatically by attacking and blocking"),
  (7314, "Count the number of creature cards in your graveyard as the ability resolves to"),
  (7315, "Count the number of creatures you control as Outflank resolves to determine how much"),
  (7316, "Creature cards with other types, such as artifact creature cards, count for undergrowth"),
  (7317, "Delightful Discovery's first ability can't reduce its cost below {U}."),
  (7318, "Dionus's ability grants a triggered ability to itself as well as other Elves you"),
  (7319, "During the turn Cherished Hatchling dies, you may cast any number of Dinosaurs as"),
  (7320, "Dwynen's Elite's ability checks at the moment it would trigger to see if you control"),
  (7321, "Each Cartouche is an Aura with \"Enchant creature you control.\" If another player gains"),
  (7322, "Each Trial has an ability to return to your hand when a Cartouche enters the"),
  (7323, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7324, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7325, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7326, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7327, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7328, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7329, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7330, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7331, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7332, "Each of the activated abilities replaces all creature types the affected creature may"),
  (7333, "Effects that modify the target creatures' power or toughness (such as the effects of"),
  (7334, "Equipped creatures will get just +1/+1 from Stone Haven Outfitter, no matter how many"),
  (7335, "Expedition Champion gets just +2/+0, no matter how many other Warriors you control"),
  (7336, "Expedition Diviner has just one instance of its triggered ability, no matter how many"),
  (7337, "Faith's Fetters doesn't stop static abilities, triggered abilities, or mana abilities"),
  (7338, "Felidar Sovereign's triggered ability checks to see if you have 40 or more life as your"),
  (7339, "Firespitter Whelp's last ability resolves before the spell that caused it to trigger."),
  (7340, "Flutterfox gaining flying after it becomes blocked won't remove the blocking creature"),
  (7341, "For the first mode, the owner of the card chooses whether it goes on the top or bottom"),
  (7342, "For the first triggered ability, you declare which player, planeswalker, or battle the"),
  (7343, "For the triggered ability that the entering Dinosaur gains, if the target is illegal"),
  (7344, "For the triggered ability that the entering Dinosaur gains, you choose a target when"),
  (7345, "Frontline Heroism's last ability resolves before the spell that caused it to trigger."),
  (7346, "Frost Trickster's ability can target a creature that's already tapped. That creature"),
  (7347, "Generous Pup's last ability puts only one +1/+1 counter on each other creature you"),
  (7348, "Giving a creature first strike after creatures with first strike deal combat damage"),
  (7349, "Goblin Researcher's effect doesn't change when you can play the exiled card. For"),
  (7350, "Godsend's triggered ability doesn't target any creature. You could exile a creature"),
  (7351, "Godsend's triggered ability will trigger only once no matter how many creatures the"),
  (7352, "Gorex's first ability can't reduce its cost below {B}{B}. You can exile any number of"),
  (7353, "Gornog's third ability doesn't have a duration. It will remain in effect until the game"),
  (7354, "Gornog's third ability overwrites the target's existing creature types. Once the"),
  (7355, "Gust of Wind is unaffected if you no longer control a creature with flying after you've"),
  (7356, "Having more than one land enter the battlefield under your control this turn provides"),
  (7357, "Heroic abilities will resolve before the spell that caused them to trigger."),
  (7358, "Heroic abilities will trigger only once per spell, even if that spell targets the"),
  (7359, "Heroic abilities won't trigger when a copy of a spell is created on the stack or when a"),
  (7360, "Hooded Blightfang's triggered abilities trigger when it attacks and when it deals"),
  (7361, "If Angel of Vitality is dealt damage and your life total is increased above 25 before"),
  (7362, "If Anje's Ravager can't attack for any reason (such as being tapped or having come"),
  (7363, "If Archfiend's Vessel leaves the battlefield while its triggered ability is on the"),
  (7364, "If Banisher Priest leaves the battlefield before its triggered ability resolves, the"),
  (7365, "If Basri's Lieutenant dies at the same time as other creatures, its last ability will"),
  (7366, "If Bleed Dry resolves, its effect causes the creature to be exiled any time it would"),
  (7367, "If Bloodthirsty Aerialist is dealt lethal damage at the same time that you gain life,"),
  (7368, "If Brimaz somehow blocks two or more creatures (note it can't naturally do this), its"),
  (7369, "If Celestial Unicorn is dealt lethal damage at the same time that you gain life, it"),
  (7370, "If Conclave Tribunal leaves the battlefield before its triggered ability resolves, the"),
  (7371, "If Dionus leaves the battlefield and returns to the battlefield in the same turn, or if"),
  (7372, "If Dionus leaves the battlefield while one or more triggered abilities generated by the"),
  (7373, "If Dreadful Apathy leaves the battlefield while its last ability is on the stack, the"),
  (7374, "If Dreadhorde Arcanist leaves the battlefield before its triggered ability resolves,"),
  (7375, "If Drowsing Tyrannodon's power is raised to 4 or greater, it will allow itself to"),
  (7376, "If Eidolon of Astral Winds enters at the same time as one or more other enchantments"),
  (7377, "If Expedition Diviner dies at the same time that each other Wizard you control leaves"),
  (7378, "If Falkenrath Noble and another creature die at the same time, Falkenrath Noble's"),
  (7379, "If Garruk's Packleader and another creature with power 3 or greater enter under your"),
  (7380, "If General Kreat enters at the same time as one or more other creatures you control,"),
  (7381, "If Godsend exiles a land card (perhaps because it was turned into a creature and then"),
  (7382, "If Godsend leaves the battlefield, and later another Godsend enters the battlefield, it"),
  (7383, "If Guardian Idol has any +1/+1 counters on it, those counters will remain on it after"),
  (7384, "If Hinterland Sanctifier enters at the same time as one or more other creatures you"),
  (7385, "If Isareth leaves the battlefield, the replacement effect continues to apply. If one of"),
  (7386, "If Krenko leaves the battlefield after its ability has triggered but before it"),
  (7387, "If Nadir Kraken leaves the battlefield after its ability has triggered, you can still"),
  (7388, "If Nazar isn't on the battlefield as its last ability resolves, you can't remove three"),
  (7389, "If Neerdiv leaves the battlefield while its first ability is still on the stack, use"),
  (7390, "If Ojutai Exemplars leaves the battlefield in response to its ability with the third"),
  (7391, "If Qala is dealt lethal damage at the same time that you gain life, it won't receive a"),
  (7392, "If Realm Seekers enters the battlefield directly from a player's hand without being"),
  (7393, "If Scion of the Swarm is dealt lethal damage at the same time that you gain life, it"),
  (7394, "If Slinza enters at the same time as one or more other creatures with power 4 or"),
  (7395, "If Squad Captain somehow enters the battlefield at the same time as another creature"),
  (7396, "If Star Pupil has -1/-1 counters on it when it dies, the last ability will include"),
  (7397, "If Starlit Mantle leaves the battlefield before its enters-the-battlefield triggered"),
  (7398, "If Taborax is dealt lethal damage at the same time as one or more nontoken creatures"),
  (7399, "If Taeko leaves the battlefield or dies at the same time as one or more other creatures"),
  (7400, "If Thieves' Guild Enforcer gains deathtouch only after dealing damage (most likely"),
  (7401, "If Thryx enters the battlefield while a spell with mana value 5 or greater that you"),
  (7402, "If Undergrowth Champion is dealt damage from multiple sources at the same time (for"),
  (7403, "If Vampire Scrivener is dealt lethal damage at the same time that you gain or lose life"),
  (7404, "If Warbriar Blessing leaves the battlefield before its enters-the-battlefield triggered"),
  (7405, "If Woodland Liege enters at the same time as one or more Beasts you control, its"),
  (7406, "If Woodland Liege is itself a Beast when it enters (probably because of a static"),
  (7407, "If a Wizard entering the battlefield at the same time as Naban (including Naban itself)"),
  (7408, "If a card in your graveyard has {X} in its mana cost, X is 0 when determining that"),
  (7409, "If a card in your graveyard has {X} in its mana cost, X is considered to be 0."),
  (7410, "If a creature attacks a planeswalker or battle, that permanent's controller is the"),
  (7411, "If a creature in combat has first strike or double strike, you can activate the"),
  (7412, "If a creature in combat has first strike or double strike, you can activate the"),
  (7413, "If a creature is somehow both a Fungus and a Saproling, Sporecrown Thallid's ability"),
  (7414, "If a creature with +1/+1 counters on it receives a greater or equal number of -1/-1"),
  (7415, "If a creature with ward is equipped with Plate Armor, becoming the target of a spell or"),
  (7416, "If a creature you control is dealt lethal damage at the same time that you gain life,"),
  (7417, "If a creature's power is less than 0 when it's doubled, instead that creature gets"),
  (7418, "If a mode requires a target and there are no legal targets available, that mode can't"),
  (7419, "If a nontoken creature is sacrificed to pay a cost of a spell or ability, Fumulus's"),
  (7420, "If a permanent spell is copied, the copy is put onto the battlefield as a token as the"),
  (7421, "If a spell or ability an opponent controls causes you to discard Obstinate Baloth, and"),
  (7422, "If a spell or ability causes you to put a card into your hand without specifically"),
  (7423, "If a spell or ability causes you to put cards into your hand without specifically using"),
  (7424, "If a spell or ability causes you to put cards into your hand without specifically using"),
  (7425, "If a spell or ability causes your turn to have multiple combat phases, Battle Rattle"),
  (7426, "If a spell or ability has one or more of its targets changed to Angelic Cub, Angelic"),
  (7427, "If a third Brothers Yamazaki enters the battlefield, the legend rule will apply. If one"),
  (7428, "If all Equipment attached to Sunspear Shikari somehow becomes unequipped after it deals"),
  (7429, "If an artifact has {X} in its mana cost, X is considered to be 0."),
  (7430, "If an effect instructs you to \"double\" a creature's power, that creature gets +X/+0,"),
  (7431, "If an effect instructs you to \"double\" a creature's power, that creature gets +X/+0,"),
  (7432, "If an effect instructs you to draw multiple cards, the ability triggers after you draw"),
  (7433, "If an effect says that Mogg Flunkies attacks or blocks if able and you control another"),
  (7434, "If an exerted permanent is already untapped during your next untap step (most likely"),
  (7435, "If an instant or sorcery card you cast this way goes to a zone other than exile or a"),
  (7436, "If an instant or sorcery card you cast this way is countered, it will be exiled."),
  (7437, "If another creature is dealt lethal damage at the same time as Steadfast Sentry,"),
  (7438, "If another nontoken Cleric dies at the same time as Taborax, you won't put a +1/+1"),
  (7439, "If another nontoken creature dies at the same time as Harvester of Souls, its ability"),
  (7440, "If another white creature you control is dealt lethal damage at the same time as Light"),
  (7441, "If any of the cards you discard have madness, you'll choose whether to cast them after"),
  (7442, "If damage that can't be prevented is dealt to Undergrowth Champion while it has a +1/+1"),
  (7443, "If either creature is an illegal target as Hunter's Edge tries to resolve, the creature"),
  (7444, "If either target is an illegal target as Bite Down tries to resolve, the creature you"),
  (7445, "If either target is an illegal target as Savage Stomp resolves, neither creature will"),
  (7446, "If multiple instances of the ability are on the stack, you will be able to put +1/+1"),
  (7447, "If multiple players are instructed to scry at once, such as while resolving Eager"),
  (7448, "If neither creature is a legal target when Time to Feed tries to resolve, the spell"),
  (7449, "If one of the cards is Dryad Arbor (a creature land card), you may reveal Dryad Arbor"),
  (7450, "If one of the two target creatures you control is an illegal target as Band Together"),
  (7451, "If one or more creatures an opponent controls are put into the graveyard at the same"),
  (7452, "If one or more static abilities that apply to a creature entering change its power,"),
  (7453, "If some of the creatures are illegal targets as Biogenic Upgrade tries to resolve, the"),
  (7454, "If some of the creatures are illegal targets as the second triggered ability tries to"),
  (7455, "If some, but not all, of the target creatures are illegal targets as Defend the"),
  (7456, "If that creature deals combat damage to a player at the same time it's dealt lethal"),
  (7457, "If the Rebel is destroyed, the Equipment stays on the battlefield. Similarly, you may"),
  (7458, "If the ability causes two Rebel tokens to be created (due to an effect such as that of"),
  (7459, "If the chosen target becomes an illegal target for Agonizing Syphon, the spell won't"),
  (7460, "If the creature Audacity would enchant is an illegal target by the time the Aura spell"),
  (7461, "If the creature targeted by Divine Favor is an illegal target when Divine Favor tries"),
  (7462, "If the creature you control is an illegal target as Savage Stomp tries to resolve, you"),
  (7463, "If the creature you don't control is an illegal target as Hunter's Edge tries to"),
  (7464, "If the creature's power is greater than 2 as the activated ability tries to resolve,"),
  (7465, "If the equipped creature has menace, it can't be blocked at all."),
  (7466, "If the first target creature dies that turn, you'll gain 3 life no matter what caused"),
  (7467, "If the fourth (or more) time Dragon Whelp's ability is activated during the same turn"),
  (7468, "If the fourth (or subsequent) time Dragon Whelp's ability is activated during the same"),
  (7469, "If the instant or sorcery card has {X} in its mana cost, you must choose 0 as its value."),
  (7470, "If the last target creature is an illegal target as Band Together resolves, or if both"),
  (7471, "If the mana from Carnelian Orb of Dragonkind is spent to pay any part of the Dragon"),
  (7472, "If the mana is spent on a non-Dragon spell that becomes a Dragon later in the turn,"),
  (7473, "If the spell that's copied has an X whose value was determined as it was cast (like"),
  (7474, "If the spell that's copied has damage divided as it was cast, the division can't be"),
  (7475, "If the spell that's copied is modal (that is, it says \"Choose one —\" or the like), the"),
  (7476, "If the spell that's copied is modal (that is, it says \"Choose one —\" or the like), the"),
  (7477, "If the target creature becomes an illegal target before a Cartouche spell resolves, the"),
  (7478, "If the target creature can block other creatures but can't block Maraleaf Rider, it's"),
  (7479, "If the target creature can't block for any reason (such as being tapped), then it"),
  (7480, "If the target creature card is an illegal target as Revoke Demise tries to resolve, it"),
  (7481, "If the target creature is a legal target but can't be destroyed, most likely because it"),
  (7482, "If the target creature is a token, the ability still triggers when it dies. Its"),
  (7483, "If the target creature is an illegal target as Deadly Riposte tries to resolve, it"),
  (7484, "If the target creature is an illegal target by the time Angelic Gift tries to resolve,"),
  (7485, "If the target creature is an illegal target by the time Battlefield Promotion tries to"),
  (7486, "If the target creature is an illegal target by the time Brightmare's ability tries to"),
  (7487, "If the target creature is an illegal target by the time Chilling Trap tries to resolve,"),
  (7488, "If the target creature is an illegal target by the time Contract Killing resolves, the"),
  (7489, "If the target creature is an illegal target by the time Defiant Strike tries to"),
  (7490, "If the target creature is an illegal target by the time Desperate Lunge tries to"),
  (7491, "If the target creature is an illegal target by the time Fire Prophecy tries to resolve,"),
  (7492, "If the target creature is an illegal target by the time Insatiable Appetite tries to"),
  (7493, "If the target creature is an illegal target by the time Moment of Craving tries to"),
  (7494, "If the target creature is an illegal target by the time Moment of Triumph tries to"),
  (7495, "If the target creature is an illegal target by the time Pigment Storm tries to resolve,"),
  (7496, "If the target creature is an illegal target by the time Pyrophobia tries to resolve,"),
  (7497, "If the target creature is an illegal target by the time Renegade Tactics tries to"),
  (7498, "If the target creature is an illegal target by the time Severed Strands tries to"),
  (7499, "If the target creature is an illegal target by the time Stolen by the Fae tries to"),
  (7500, "If the target creature is an illegal target when Warbriar Blessing's triggered ability"),
  (7501, "If the target creature is no longer a legal target as Resistance Reunited tries to"),
  (7502, "If the target creature's controller has zero cards left in their library when Bury in"),
  (7503, "If the target creature's power is greater than 2 as the activated ability tries to"),
  (7504, "If the target is illegal as Jaya's Firenado tries to resolve, you won't get to scry."),
  (7505, "If the target is not legal as Grim Bounty tries to resolve, perhaps because the"),
  (7506, "If the target nonland permanent is an illegal target by the time Blink of an Eye tries"),
  (7507, "If the target nonland permanent is an illegal target by the time Gust of Wind tries to"),
  (7508, "If the target of an Aura is illegal when it tries to resolve, the Aura won't resolve."),
  (7509, "If the target permanent is an illegal target by the time Faith's Fetters tries to"),
  (7510, "If the target player has no land cards in their library, all cards from that library"),
  (7511, "If the targeted creature becomes an illegal target before Drag Under resolves, you"),
  (7512, "If the targeted creature is an illegal target by the time Urge to Feed resolves, the"),
  (7513, "If the triggered ability causes two Soldiers to be created (due to an effect such as"),
  (7514, "If there are additional costs to cast a creature spell, such as a kicker cost, apply"),
  (7515, "If there are fewer than three cards in your library when Augur of Bolas's ability"),
  (7516, "If there are no creature cards in your graveyard, the target creature just gains menace"),
  (7517, "If there's no equipped creature as Skyclave Pick-Axe's landfall ability resolves, no"),
  (7518, "If this card destroys a creature in combat and at the same time (using its Trample"),
  (7519, "If this creature deals combat damage to multiple players simultaneously, perhaps"),
  (7520, "If you can't cast the target instant or sorcery card, perhaps because there are no"),
  (7521, "If you cast Urge to Feed targeting an untapped Vampire creature you control with"),
  (7522, "If you cast a card \"without paying its mana cost,\" you can't pay alternative costs such"),
  (7523, "If you cast a spell \"without paying its mana cost,\" you can't choose to cast it for any"),
  (7524, "If you cast a spell that has multiple targets but all of them are the same creature you"),
  (7525, "If you cast a spell that targets this creature multiple times, this ability triggers"),
  (7526, "If you cast an enchantment spell during a turn before Psemilla is on the battlefield,"),
  (7527, "If you cast an instant or sorcery spell that has multiple targets, but it's targeting"),
  (7528, "If you cast the card, you do so as part of the resolution of Dreadhorde Arcanist's"),
  (7529, "If you choose Invigorated Rampage's second mode and one target becomes an illegal"),
  (7530, "If you choose both modes and one target becomes illegal before Subtle Strike resolves,"),
  (7531, "If you choose both modes, they happen in the listed order and nothing happens in"),
  (7532, "If you chose a Dragon you control, use that Dragon's power as Dragon's Fire resolves to"),
  (7533, "If you control more than one Mogg Flunkies, they can attack or block together, even if"),
  (7534, "If you control more than one Wizard, Academy Journeymage's cost is reduced by only {1}."),
  (7535, "If you control more than one card named Goblin Researcher, each one's effect is"),
  (7536, "If you control no other creatures when the triggered ability resolves, you simply don't"),
  (7537, "If you control two Angels of Vitality and you would gain life, you gain that much life"),
  (7538, "If you control two or more Kargan Intimidators, track which modes have been chosen each"),
  (7539, "If you create a copy of a spell on the stack and target Angelic Cub, Angelic Cub's"),
  (7540, "If you discard Obstinate Baloth and put it onto the battlefield, you've still discarded"),
  (7541, "If you discard Obstinate Baloth and put it onto the battlefield, you've still discarded"),
  (7542, "If you don't cast the nonland card with mana value 3 or less, it'll be put on the"),
  (7543, "If you don't cast the nonland card you reveal, or if you don't reveal any nonland cards"),
  (7544, "If you don't control an artifact with the highest mana value as your upkeep begins,"),
  (7545, "If you don't control any Beast creatures as your end step begins, the ability will be"),
  (7546, "If you don't control three or more creatures as Leonin Vanguard's ability resolves, the"),
  (7547, "If you don't control three or more creatures as your combat phase begins, Leonin"),
  (7548, "If you draw a card this way, that card is the next one in your library after putting"),
  (7549, "If you exile a land card with Goblin Researcher's enters-the-battlefield ability, you"),
  (7550, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of")
] == none

#guard checkRulingComments #[
  (7551, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (7552, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (7553, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (7554, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (7555, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (7556, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (7557, "If you gain control of another player's permanent until end of turn and exert it, and"),
  (7558, "If you have Garruk's emblem, the creature card you search for will be put onto the"),
  (7559, "If you have fewer than three cards in your library, you put them all into your hand and"),
  (7560, "If you have more than one opponent, this ability can trigger once during each of those"),
  (7561, "If you have no creature cards in your graveyard, the target creature gets -0/-0, and it"),
  (7562, "If you haven't gained 4 life by the time an end step begins, Valkyrie Harbinger's"),
  (7563, "If you leave the game, cards exiled face down with Rev's last ability remain exiled"),
  (7564, "If you no longer control an artifact with the highest mana value as Padeem's triggered"),
  (7565, "If you pay life to cast a spell or activate an ability, you don't draw cards until"),
  (7566, "If you reveal a nonland card the first time Jadelight Ranger explores and leave it on"),
  (7567, "If you sacrifice Fumulus, its thirdsecond ability will still trigger."),
  (7568, "If you somehow control multiple copies of Dionus, each permanent you control will have"),
  (7569, "If you somehow control two Nabans, a Wizard entering the battlefield causes abilities"),
  (7570, "If you somehow remove a corpse counter from a creature Isareth has returned to the"),
  (7571, "If you target a card that was cast with flashback with Remand, the card will still be"),
  (7572, "If you target a creature you control with Might of the Masses, remember to count that"),
  (7573, "If you target one creature and that target is illegal as Repel the Darkness resolves,"),
  (7574, "If you target two creatures and they're both illegal as Repel the Darkness resolves,"),
  (7575, "If you target zero creatures, all that happens is you draw a card."),
  (7576, "If your library has no nonland cards in it with mana value 3 or less, you'll reveal all"),
  (7577, "If, during your declare attackers step, a creature that must attack if able is tapped,"),
  (7578, "In a Two-Headed Giant game, Angel of Vitality's last ability applies as long as your"),
  (7579, "In a Two-Headed Giant game, Epicure of Blood's ability causes the opposing team to lose"),
  (7580, "In a Two-Headed Giant game, Hellkite Whelp's triggered ability can target only a"),
  (7581, "In a Two-Headed Giant game, Hooded Blightfang's middle ability causes the opposing team"),
  (7582, "In a Two-Headed Giant game, Mogg Flunkies can attack or block with a creature"),
  (7583, "In a Two-Headed Giant game, Sanctum Seeker's ability causes the opposing team to lose 2"),
  (7584, "In a Two-Headed Giant game, life gained by your teammate won't cause Ajani's"),
  (7585, "In a Two-Headed Giant game, life gained by your teammate won't cause Angel of"),
  (7586, "In a Two-Headed Giant game, life gained by your teammate won't cause Celestial"),
  (7587, "In a Two-Headed Giant game, life gained by your teammate won't cause Nazar's second"),
  (7588, "In a Two-Headed Giant game, life gained by your teammate won't cause Qala's second"),
  (7589, "In a Two-Headed Giant game, life gained by your teammate won't cause Scion of the"),
  (7590, "In a Two-Headed Giant game, life gained or lost by your teammate during your turn won't"),
  (7591, "In a Two-Headed Giant game, this ability triggers no more than once during each"),
  (7592, "In a Two-Headed Giant game, you can activate the ability only if your team's life total"),
  (7593, "In a Two-Headed Giant game, your life total is the same as your team's life total. As"),
  (7594, "In a multiplayer game, if a source deals damage to multiple opponents at the same time,"),
  (7595, "In a multiplayer game, if a source deals damage to multiple opponents at the same time,"),
  (7596, "In a multiplayer game, if you leave the game after Mu Yanling's first ability resolves"),
  (7597, "In formats where your life total doesn't start at 20, Angel of Vitality's last ability"),
  (7598, "In some unusual cases, you may end up putting the appropriate counters on more than one"),
  (7599, "In the unusual situation that you control no other creatures or lands, the last ability"),
  (7600, "In this context, \"equipped creatures you control\" and \"equipped creature you control\""),
  (7601, "Include any additional costs to cast Gorex before applying its own cost reduction. For"),
  (7602, "Isareth's triggered ability goes on the stack without a target. While that ability is"),
  (7603, "It doesn't matter who controls the creature with flying or which player or planeswalker"),
  (7604, "Ivy Lane Denizen can be chosen as the target of its own ability."),
  (7605, "Kiln Fiend's triggered ability resolves before the spell that causes it to trigger. The"),
  (7606, "Kujar Seedsculptor can be the target of its own triggered ability."),
  (7607, "Look at each permanent as it exists on the battlefield, taking into account continuous"),
  (7608, "Majestic Metamorphosis overwrites all previous effects that set the creature's base"),
  (7609, "Marwyn's activated ability is a mana ability. It doesn't use the stack and can't be"),
  (7610, "Militant Inquisitor's ability applies in addition to any effects from those Equipment"),
  (7611, "Militant Inquisitor's ability counts all Equipment you control, regardless of whether"),
  (7612, "Mu Yanling's first ability can target a creature that doesn't have flying. The creature"),
  (7613, "Multiple instances of double strike on the same creature are redundant."),
  (7614, "Multiple instances of vigilance or lifelink on the same creature are redundant."),
  (7615, "Naban affects a Wizard's own enters-the-battlefield triggered abilities as well as"),
  (7616, "Naban's effect doesn't copy the triggered ability; it just causes the ability to"),
  (7617, "Nazar's second ability triggers just once for each life-gaining event, whether it's 1"),
  (7618, "Necrotic Wound's replacement effect will exile the target creature if it would die this"),
  (7619, "Neerdiv's last ability resolves before the spell or ability that caused it to trigger."),
  (7620, "No player may take any actions between the time you create the Soldier token and the"),
  (7621, "No player may take any actions between the time you create the Wolf token and the time"),
  (7622, "Once Drowsing Tyrannodon has attacked, it will remain an attacking creature even if you"),
  (7623, "Once Mogg Flunkies has attacked or blocked, it will remain in combat even if you no"),
  (7624, "Once a creature has blocked a Warrior, turning that creature into a Coward won't remove"),
  (7625, "Once a creature has blocked a Warrior, turning that creature into a Coward won't remove"),
  (7626, "Once a creature with power 2 or less has blocked a creature, activating Ghirapur"),
  (7627, "Once a creature with power 3 or greater has blocked the target creature, changing the"),
  (7628, "Once an attacking creature with menace is legally blocked by two or more creatures,"),
  (7629, "Once the spell resolves, having a land enter under your control provides no further"),
  (7630, "Once you announce that you're casting Academy Journeymage, no player may take other"),
  (7631, "Once you announce that you're casting Gust of Wind, no player may take actions until"),
  (7632, "Once you announce that you're casting Stalwart Valkyrie using its alternative cost, no"),
  (7633, "Once you announce that you're casting Winged Words, no player may take actions until"),
  (7634, "Once you begin activating Celestial Enforcer's ability, players can't take any other"),
  (7635, "Once you have chosen to put +1/+1 counters on your creatures, further instances of"),
  (7636, "Only Vampires you control when Vampiric Fury resolves will receive the bonus. Creatures"),
  (7637, "Oran-Rief Ooze can be the target of its own first ability."),
  (7638, "Overcome affects only creatures you control at the time it resolves. Creatures you"),
  (7639, "Phantasmal Form overwrites all previous effects that set the target creatures' power"),
  (7640, "Phantasmal Shieldback's first ability resolves before the spell or ability that caused"),
  (7641, "Pigment Storm's replacement effect is a self-replacement effect. It is applied before"),
  (7642, "Plagon's last ability doesn't actually change the target creature's power. It changes"),
  (7643, "Players can only respond once this spell has been cast and all its costs have been"),
  (7644, "Players can only respond once this spell has been cast and all its costs have been"),
  (7645, "Players can't attempt to remove Thryx to raise the cost of a spell you wish to cast,"),
  (7646, "Playing a card this way follows all the normal timing rules for that card. For example,"),
  (7647, "Pridemalkin can be the target of its own first ability."),
  (7648, "Pridemalkin's second ability applies to Pridemalkin as long as it has a +1/+1 counter"),
  (7649, "Primeval Bounty's first and second abilities will each resolve before the spell that"),
  (7650, "Psemilla's last ability checks at the moment it would trigger to see if you control"),
  (7651, "Puff of smoke not included."),
  (7652, "Qala's second ability triggers just once for each life-gaining event, whether it's 1"),
  (7653, "Rally of Wings affects only creatures you control at the time it resolves. Creatures"),
  (7654, "Remand can target a spell that can't be countered. That spell won't be countered or"),
  (7655, "Replacement effects are unaffected by Naban's first ability. For example, a Wizard that"),
  (7656, "Resolving Arena Athlete's ability after a creature has blocked won't remove the"),
  (7657, "Sarkhan's Rage checks whether you control a Dragon as it resolves."),
  (7658, "Scry appears on some spells and abilities with one or more targets. If all of the spell"),
  (7659, "Slinza's first ability can't reduce the amount of colored mana you pay for a spell. It"),
  (7660, "Slinza's first ability doesn't change the mana cost or mana value of any spell. It"),
  (7661, "Slinza's last ability triggers whenever any creature with power 4 or greater enters,"),
  (7662, "Slinza's second ability applies to all Beasts creatures you control as they enter, even"),
  (7663, "Some cards have abilities that trigger whenever you exert any creature. These abilities"),
  (7664, "Soul Sear can target a creature or planeswalker that doesn't have indestructible."),
  (7665, "Sporemound's ability triggers whenever you play a land and also whenever a land enters"),
  (7666, "Stalwart Valkyrie has mana value 4, no matter what you actually paid to cast it."),
  (7667, "Star Pupil puts all of its counters onto the target creature, not just its +1/+1"),
  (7668, "Star Pupil's ability doesn't cause you to move counters from itself to the target"),
  (7669, "Stony Strength can target any creature you control, even one that's already untapped."),
  (7670, "Support can target a creature you don't control."),
  (7671, "Tapping an Island for mana is an activated ability. You can't activate that ability and"),
  (7672, "The +1/+1 counter is put on Herald of War before blockers are declared and combat"),
  (7673, "The +1/+1 counter isn't put on Markov Blademaster in time to increase the amount of"),
  (7674, "The Angel Warrior creature token enters the battlefield as a 4/4 creature. Any"),
  (7675, "The Rebel enters the battlefield as a 2/2 creature, then the Equipment becomes attached"),
  (7676, "The Soldier token that you create enters the battlefield as a 1/1 creature. Any"),
  (7677, "The Treasure token is created by the creature's controller, who may be different from"),
  (7678, "The Treasures you sacrifice to activate Ruthless Knave's last ability can't also be"),
  (7679, "The Wolf token that you create enters the battlefield as a 2/2 creature. Any abilities"),
  (7680, "The ability checks the power of each creature as it enters. It will take into account"),
  (7681, "The ability of Ajani's Pridemate triggers just once for each life-gaining event,"),
  (7682, "The ability of Bloodthirsty Aerialist triggers just once for each life-gaining event,"),
  (7683, "The ability of Celestial Unicorn triggers just once for each life-gaining event,"),
  (7684, "The ability of Epicure of Blood triggers just once for each life-gaining event, whether"),
  (7685, "The ability that defines Braulios's power and toughness works in all zones, not just"),
  (7686, "The ability that defines Filigree Attendant's power works in all zones, not just the"),
  (7687, "The ability that defines Syr Elenora's power works in all zones, not just the"),
  (7688, "The ability to return Cage of Hands to its owner's hand can only be activated if Cage"),
  (7689, "The amount of life gained is equal to the sacrificed creature's toughness as it last"),
  (7690, "The amount of life lost or gained is calculated as the triggered ability resolves based"),
  (7691, "The amount of life you gain is equal to the Angel or Cleric's toughness as the"),
  (7692, "The artifact you control has to have the highest mana value only among artifacts on the"),
  (7693, "The bonus from Skyclave Pick-Axe's landfall ability applies to the creature it's"),
  (7694, "The bonus granted by Gornog's last ability changes as the number of Cowards your"),
  (7695, "The bonuses gained from Stone Haven Outfitter's abilities are in addition to any"),
  (7696, "The card Goblin Researcher exiles is exiled face up."),
  (7697, "The choice of creature type is made as Pol Jamaar's last ability resolves. Players"),
  (7698, "The copies that Twinferno's ability creates are created on the stack, so they're not"),
  (7699, "The copies that the ability creates are created on the stack, so they're not cast."),
  (7700, "The copy created by Frontline Heroism's last ability is created on the stack, so it's"),
  (7701, "The cost reduction applies only to generic mana in the costs of artifact and"),
  (7702, "The cost reduction is based on the total number of +1/+1 counters on Herald of War, not"),
  (7703, "The creature must have flying immediately after being declared as an attacking creature"),
  (7704, "The creature put onto the battlefield with ninjutsu enters the battlefield attacking"),
  (7705, "The creature that's exiled is the creature Dreadful Apathy enchants as its last ability"),
  (7706, "The creature with ninjutsu enters the battlefield attacking the same player or"),
  (7707, "The creature's power is checked only to see if the ability triggers. It doesn't matter"),
  (7708, "The creatures can't block any creatures that turn, not just Markov Warlord."),
  (7709, "The effect of Eidolon of Astral Winds's last ability will overwrite any previous"),
  (7710, "The effect of this spell's landfall ability replaces its normal effect. If you had a"),
  (7711, "The emblem will cause the Elf spell to gain haste. That change carries through to the"),
  (7712, "The enchanted creature can still be untapped in other ways. Locked in the Cemetery will"),
  (7713, "The equipped creature has vigilance even if Mace of the Valiant has no charge counters"),
  (7714, "The equipped creature's power is checked only during the declare blockers step. If its"),
  (7715, "The first ability of Vampire Scrivener triggers just once for each life-gaining or"),
  (7716, "The first loyalty ability can target an Elf that's already untapped."),
  (7717, "The first three times Dragon Whelp's ability is activated in a turn will do nothing"),
  (7718, "The green creature that entered the battlefield can be chosen as the target of Ivy Lane"),
  (7719, "The group of creatures that receive a +1/+1 counter from Oran-Rief Ooze's second"),
  (7720, "The instant or sorcery card returned to your hand is chosen at random as Charmbreaker"),
  (7721, "The instant or sorcery card you target must have mana value less than or equal to"),
  (7722, "The land card they reveal, if any, is included in the cards put into their graveyard."),
  (7723, "The landfall ability checks for an action that has happened in the past. It doesn't"),
  (7724, "The last ability of Chandra's Spitfire triggers just once for each event in which an"),
  (7725, "The last ability of Scion of the Swarm triggers just once for each life-gaining event,"),
  (7726, "The last ability of Warden of Evos Isle can't reduce the colored mana requirement of a"),
  (7727, "The last ability of Wildfire Elemental triggers once for each event in which an"),
  (7728, "The loss of life is part of the spell's effect. It's not an additional cost. If Read"),
  (7729, "The loss of life isn't a cost. If the target creature is an illegal target when"),
  (7730, "The mana created by Carnelian Orb of Dragonkind can be spent on anything, not just"),
  (7731, "The middle ability of Angel of Vitality applies just once to each life-gaining event,"),
  (7732, "The morbid ability is mandatory. If you control the only non-Demon creature when the"),
  (7733, "The ninjutsu ability can be activated during the declare blockers step, combat damage"),
  (7734, "The ninjutsu ability can be activated during the declare blockers step, combat damage"),
  (7735, "The number of +1/+1 counters you put on Woodland Champion is the number of tokens that"),
  (7736, "The number of Goblins you control is counted only as Volley Veteran's ability resolves."),
  (7737, "The number of attacking Goblins is counted as the last ability resolves, and the bonus"),
  (7738, "The number of creatures you control with +1/+1 counters on them is counted only as"),
  (7739, "The number of instant and sorcery cards in your graveyard is counted only as Cyclops"),
  (7740, "The power of the target creature and the number of Warriors you control are checked"),
  (7741, "The power of the target creature is checked both as you target it and as Killing Glare"),
  (7742, "The second triggered ability of Basri's Lieutenant triggers just once if the dying"),
  (7743, "The set of creatures affected by Sprite Noble's last ability is determined as the"),
  (7744, "The set of creatures affected by Tenacity is determined as the spell resolves."),
  (7745, "The set of creatures that gains indestructible is determined as Resistance Reunited"),
  (7746, "The size of the bonus is determined as Might of the Masses resolves; it won't change if"),
  (7747, "The target artifact or creature retains its original abilities and colors, if any."),
  (7748, "The target creature is restricted from blocking anything, not just Goma Fada Vanguard."),
  (7749, "The target creature will still be on the battlefield when you gain life, even if its"),
  (7750, "The token created by the reflexive triggered ability copies exactly what was printed on"),
  (7751, "The token that a resolving copy of a permanent spell becomes isn't \"created\" and won't"),
  (7752, "The token that a resolving copy of a permanent spell becomes isn't \"created.\" Abilities"),
  (7753, "The tokens created by Krenko's triggered ability aren't attacking. Because all"),
  (7754, "The trigger event doesn't have to specifically refer to \"Wizards.\" For example, an"),
  (7755, "The triggered ability can trigger only once each turn. It doesn't matter if Mystic"),
  (7756, "The triggered ability can trigger only once each turn. It doesn't matter whether the"),
  (7757, "The triggered ability created by Aphelia's last ability triggers and resolves after"),
  (7758, "The triggered ability is on the Aura, not the creature. It triggers at the beginning of"),
  (7759, "The triggered ability isn't a mana ability. It uses the stack and can be responded to."),
  (7760, "The triggered ability will trigger for any creature entering the battlefield under your"),
  (7761, "The two Brothers could be controlled by different players."),
  (7762, "The value of X is calculated only once, as Qala's first ability resolves."),
  (7763, "The value of X is determined as Realm Seekers enters the battlefield. Players can cast"),
  (7764, "The value of X is determined only as the undergrowth ability resolves. If the number of"),
  (7765, "There are two versions of this card, each with different art. The cards are numbered"),
  (7766, "There's no limit to the number of times you can activate Dragon Whelp's ability in a"),
  (7767, "Thieves' Guild Enforcer gets +2/+1 just once, no matter how many opponents have eight"),
  (7768, "This ability doesn't trigger if you copy a spell that targets it, or if a spell's"),
  (7769, "This ability triggers only on your very first spell during an opponent's turn, not the"),
  (7770, "This effect affects only creatures you control at the time the ability resolves."),
  (7771, "Thryx's last ability doesn't apply to itself while it's a spell."),
  (7772, "Thurid's triggered ability and the copy it creates will resolve before the spell that"),
  (7773, "Thurid's triggered ability doesn't trigger if a Pegasus, Unicorn, or Horse creature is"),
  (7774, "Thurid's triggered ability will copy only creature spells, not noncreature kindred"),
  (7775, "Tide Skimmer's ability triggers just once, no matter how many creatures with flying"),
  (7776, "Time to Feed has two targets: a creature an opponent controls and a creature you"),
  (7777, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (7778, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (7779, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (7780, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (7781, "To determine the total cost of an opponent's spell that targets Syr Elenora, start with"),
  (7782, "Tyvar may look like an Elf, but he's not a creature with the creature type Elf, so he"),
  (7783, "Unless the spell or ability targeting Phantasmal Shieldback has one or more other"),
  (7784, "Unlike the normal cycling ability, basic landcycling doesn't allow you to draw a card."),
  (7785, "Use Evereth's power as it last existed on the battlefield to determine how much damage"),
  (7786, "Use the sacrificed creature's power as it last existed on the battlefield to determine"),
  (7787, "Valkyrie Harbinger's ability looks at how much life you've gained in the turn, even if"),
  (7788, "Verdeloth won't give himself +1/+1 unless he somehow becomes a Saproling."),
  (7789, "Weaver of Lightning's triggered ability resolves before the spell that caused it to"),
  (7790, "When Morkrut Necropod attacks, its trigger doesn't resolve until after all attackers"),
  (7791, "When you scry, you may put all the cards you look at back on top of your library, you"),
  (7792, "Whether or not you control another Dinosaur is checked only as Armored Kincaller's"),
  (7793, "Whether you had a land enter the battlefield under your control this turn is checked as"),
  (7794, "While resolving Fire Prophecy, you can't put more than one card on the bottom of your"),
  (7795, "While resolving Fissure Wizard's ability, you can't discard more than one card."),
  (7796, "While resolving Nadir Kraken's ability, you can't pay {1} multiple times to create"),
  (7797, "While resolving Tolarian Kraken's ability, you can't pay more than {1} to tap or untap"),
  (7798, "While resolving the second triggered ability, you can't pay {1} multiple times to look"),
  (7799, "While resolving the triggered ability of Torment of Scarabs, the enchanted player"),
  (7800, "Wildfire Elemental's triggered ability affects only creatures you control at the time"),
  (7801, "Windreader Sphinx's ability will trigger when it itself attacks."),
  (7802, "Winged Words costs only {1} less to cast if you control multiple creatures with flying."),
  (7803, "X is the total amount of life you gained this turn, regardless of any life lost. For"),
  (7804, "You can activate the last ability of Waker of Waves only if it's in your hand."),
  (7805, "You can cast Voracious Greatshark without a target for its enters-the-battlefield"),
  (7806, "You can choose not to find a basic land card, even if there is one in your library."),
  (7807, "You can choose which and how many of the three zones (graveyard, hand, and library) you"),
  (7808, "You can exert Anep as you declare it as an attacking creature. You can't do so later in"),
  (7809, "You can exert Sandstorm Crasher as you declare it as an attacking creature. You can't"),
  (7810, "You can play the exiled card if Goblin Researcher attacked and is still in combat, has"),
  (7811, "You can sacrifice Nantuko Husk itself to activate its own ability. However, the only"),
  (7812, "You can sacrifice Ruthless Knave to pay the cost for its first ability."),
  (7813, "You can't cast Hunter's Edge unless you choose both a creature you control and a"),
  (7814, "You can't cast Savage Stomp unless you choose both a creature you control and a"),
  (7815, "You can't choose to pay any additional costs for the copy created by Twinferno's"),
  (7816, "You can't pay {2}{B} more than once each time Eternal Taskmaster's ability resolves."),
  (7817, "You can't sacrifice more than two Foods to create more than one Giant token."),
  (7818, "You can't tap more creatures to convoke Venerated Loxodon than it takes to pay for its"),
  (7819, "You can't target the same creature twice to give it two +1/+1 counters."),
  (7820, "You can't target the same creature twice to have it get +2/+0."),
  (7821, "You can't target the same creature twice with the triggered ability of Basri's Acolyte"),
  (7822, "You can't target the same permanent or player twice to have one recipient be dealt 4"),
  (7823, "You cast the card during the resolution of the enters-the-battlefield ability, not"),
  (7824, "You choose a target creature as you cast Insatiable Appetite, but you don't choose"),
  (7825, "You choose how many targets Biogenic Upgrade has and how the counters are distributed"),
  (7826, "You choose how to order cards returned to your library after scrying no matter where"),
  (7827, "You choose the target creatures to support when Jubilant Mascot's triggered ability is"),
  (7828, "You choose the targets and announce how the +1/+1 counters will be distributed as you"),
  (7829, "You choose what green creature card to put onto the battlefield, if any, when the"),
  (7830, "You choose whether to pay {1} after drawing the card and seeing what it is. If you draw"),
  (7831, "You choose whether to sacrifice two Foods as Giant Opportunity resolves, not as you"),
  (7832, "You choose which mode the triggered ability has as you put that ability on the stack."),
  (7833, "You choose which mode you're using as you put the ability on the stack, after the"),
  (7834, "You choose which player, planeswalker, or battle the token is attacking. It doesn't"),
  (7835, "You control Auras that you put onto the battlefield attached to a permanent you don't"),
  (7836, "You control all the copies. You choose the order the copies are put onto the stack. The"),
  (7837, "You create just one Angel token, no matter how much life you've gained past 4 life."),
  (7838, "You decide how to distribute the counters as you cast Defend the Celestus. You must"),
  (7839, "You decide whether to pay {4}{W} as the enters-the-battlefield ability resolves. If you"),
  (7840, "You divide the damage as you cast Flames of the Firebrand, not as it resolves. Each"),
  (7841, "You don't choose a target for Hurska's last ability at the time it triggers. Rather, a"),
  (7842, "You don't choose a target for Slinza's last ability at the time it triggers. Rather, a"),
  (7843, "You don't choose a target for Sparktongue Dragon's last ability at the time it"),
  (7844, "You don't choose a target for Spiked Tyrranax's ability at the time it triggers."),
  (7845, "You don't choose a target for Sutina's last ability at the time it triggers. Rather, a"),
  (7846, "You don't choose a target for Taeko's last ability at the time it triggers. Rather, a"),
  (7847, "You don't choose which untapped Vampire creatures you control to tap (if any) until"),
  (7848, "You don't have to choose a target for Razorgrass Invoker's last ability. However, if"),
  (7849, "You don't reveal the other two cards, nor do you reveal their order on the bottom of"),
  (7850, "You draw a card even if some or all of the attacking creatures lose flying or leave"),
  (7851, "You draw three cards while resolving the triggered ability, even if you discarded zero"),
  (7852, "You gain 3 life even if you don't reveal a permanent card from among the top three"),
  (7853, "You get the mana whether you want it or not. If you don't spend it, it will disappear"),
  (7854, "You lose 1 life even if you can't put a +1/+1 counter on Fretwork Colony, perhaps"),
  (7855, "You may cast Phantasmal Form without choosing any target creatures. You'll just draw a"),
  (7856, "You may look at and cast cards exiled face down with Rev's last ability even if Rev"),
  (7857, "You may pay 2 life only once for each Vampire that dies. You can't pay multiple times"),
  (7858, "You may reveal a creature card, or you may reveal a land card, or you may reveal both a"),
  (7859, "You may sacrifice Dross Hopper to pay for its own ability. If you do, however, it won't"),
  (7860, "You may tap any untapped permanents you control with the appropriate creature type"),
  (7861, "You may target a creature that's already tapped with Gilded Scuttler's last ability. In"),
  (7862, "You may target yourself with Screaming Swarm's triggered ability."),
  (7863, "You may target zero, one, or two creatures with Markov Warlord's \"enters\" triggered"),
  (7864, "You may target zero, one, or two creatures. The creatures don't need to be untapped."),
  (7865, "You must exile exactly one creature card from your graveyard to cast this spell; you"),
  (7866, "You must pay the costs for spells you cast this way. If there's an alternative cost you"),
  (7867, "You only shuffle your library if you choose to search it."),
  (7868, "You pay all costs and follow all timing rules for cards played with the permission"),
  (7869, "You pay all costs and follow all timing rules for cards played with the permission"),
  (7870, "You pay all costs and follow all timing rules for spells cast with the permission"),
  (7871, "You pay all costs and follow all timing rules for the instant or sorcery card cast with"),
  (7872, "You perform the actions stated on a card in sequence. For some spells and abilities,"),
  (7873, "Zada's ability triggers whenever you cast an instant or sorcery spell that targets only")
] == none

end Mtg.Engine.J25RulingTests.Part4
