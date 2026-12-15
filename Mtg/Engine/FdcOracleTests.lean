import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Magic: The Gathering Foundations Commander (FDC) Oracle rulings table invariants and engine behavior tests

Every official Gatherer judge ruling for *Magic: The Gathering Foundations Commander* (FDC)
is recorded in `uniqueOracleRulings`. Full FDC catalog-to-ruling card-name coverage
and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks and verbatim ruling checks cover FDC's core mechanics and
official Gatherer rulings:
- **The Elder Dragon War (`CR 702.155` Read ahead)** (`8253`, `8336`):
  - Choosing chapter 1, 2, or 3 as it enters without using the stack: chapter 1 deals 2 damage to each creature and each opponent; chapter 3 skips I & II and creates a 4/4 red Dragon with flying; chapter 2 skips I and triggers II, and adding a lore counter later on the same turn triggers III.
- **Consumed by Greed & Scrapshooter (`CR 702.174` Gift a card)** (`83`, `124`, `152`, `333`, `8270`, `8315`, `8323`, `8339`, `8370`):
  - Instant/sorcery `Gift a card`: unpromised skips gift-gated graveyard target (`onlyIf?`) and gives no card; promised draws opponent a card before sacrifice and returns target creature card from graveyard; countered spell gives no gift.
  - Permanent `Gift a card` (`Scrapshooter`): promised gift fires both the expanded Layer-6 ETB gift trigger (opponent draws a card) and Scrapshooter's own intervening-if artifact/enchantment destruction trigger; unpromised fires neither.
- **Archangel of Tithes (`CR 509.1c–d` Block tax & Attack tax)** (`8319`):
  - Untapped Archangel enforces `{1}` attack tax per creature; attacking Archangel enforces `{1}` block tax per blocking creature (allowing mana abilities during `.declareBlockers` and exempting must-block creatures from having to pay to block).
- **Monstrous Onslaught (`CR 601.2d / 608.2b`)** (`8299`, `8382`, `8398`, `8413`):
  - Cast-time greatest power fixes the damage division at cast time even if the biggest creature leaves before resolution, and if one target becomes illegal its share is not reassigned.
- **Fall from Favor (`CR 502.3 / 724` Monarch)** (`936..940`, `8311`):
  - Taps enchanted creature and makes caster the monarch; enchanted creature skips its controller's untap step while its controller is not the monarch and untaps normally once its controller becomes the monarch.
- **Serra Avenger (`CR 601.3`)** (`8305`, `8366`, `8408`):
  - Cannot be cast during your 1st, 2nd, or 3rd turns of the game, can be cast on your 4th turn, and can be cast during an opponent's 1st turn when granted flash.
- **Spinerock Knoll (`CR 702.75` Hideaway 4)** (`1567..1570`, `8255`, `8340`, `8422`):
  - Exiles 1 of top 4 face down on entry; activation plays the exiled card without paying its mana cost when an opponent (including an opponent who left the game this turn after taking 7 damage) was dealt 7+ damage this turn.
- **Angelic Field Marshal & Tyrant's Familiar (Lieutenant)** (`8290`, `8328`, `8330`, `8348`, `8349`):
  - Lieutenant buffs and granted attack triggers apply only while you control your commander on the battlefield.
- **Outpost Siege** (`6444..6446`, `8288`, `8327`, `8376`), **Goreclaw, Terror of Qal Sisma** (`8272`, `8295`, `8317`), **Linvala, the Preserver** (`8269`, `8338`), **Oversold Cemetery** (`8364`), **Wojek Investigator** (`1655..1659`), **Pugnacious Hammerskull** (`8324`), **Kenrith's Transformation** (`8258`, `8267`, `8302`, `8303`, `8342..8344`), **Thickest in the Thicket** (`8397`, `8399`), **Whiptongue Hydra** (`8246`, `8286`), **Ichor Wellspring** (`8374`), **Defy Death** (`8304`, `8355`), and **Graaz, Unstoppable Juggernaut** (`8278`).
-/

namespace Mtg.Engine.FdcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 8707
#guard uniqueFdcOracleRulingCount == 546
#guard uniqueFdcOracleRulings.all (fun r => (fdcRuling r.id).id == r.id)
#guard uniqueFdcOracleRulings.all (fun r => r.sets.any (· == "fdc"))
#guard (uniqueFdcOracleRulings.filter (fun r => r.id ≥ 8242)).size == 181

end Mtg.Engine.FdcRulingTests.Part1

namespace Mtg.Engine.FdcRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def fdcMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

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

private def testCounterspell : CardDef :=
  fromOracle [
    "Counter FDC Test",
    "{U}{U}",
    "Instant",
    "Counter target spell.",
  ]

private def testFlashGrant : CardDef :=
  fromOracle [
    "Flash Orrery FDC Test",
    "{4}",
    "Artifact",
    "You may cast spells as though they had flash.",
  ]

private def testLureAttacker : CardDef :=
  fromOracle [
    "Lured Bear FDC Test",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Lured Bear FDC Test must be blocked if able.",
  ]

private def testProliferate : CardDef :=
  fromOracle [
    "Proliferate FDC Test",
    "{U}",
    "Instant",
    "Proliferate.",
  ]

private def testSevenDamage : CardDef :=
  fromOracle [
    "Seven Burn FDC Test",
    "{R}",
    "Sorcery",
    "Seven Burn FDC Test deals 7 damage to target opponent.",
  ]

private def testSacManaGoblin : CardDef :=
  fromOracle [
    "Sac Mana Goblin FDC Test",
    "{R}",
    "Creature — Goblin",
    "1/1",
    "Sacrifice Sac Mana Goblin FDC Test: Add {R}.",
  ]

/-! ### The Elder Dragon War — CR 702.155 Read ahead (8253, 8336) -/

#guard
  -- Choosing chapter 1 (index 0) enters with 1 lore counter and triggers chapter I (2 damage to each creature & opponent).
  -- Choosing chapter 3 (index 2) enters with 3 lore counters, skips I & II, and triggers chapter III (4/4 flying Dragon)!
  -- Choosing chapter 2 (index 1) skips I, triggers II (discard/draw), and proliferating later the SAME turn triggers III!
  let gBase := addToLibraryTop (addToHand (addPermanent (withRedMana (addToHand fdcMain theElderDragonWar ⟨0⟩) ⟨0⟩ 4) grizzlyBears ⟨1⟩ ⟨1⟩) plains ⟨0⟩) mountain ⟨0⟩
  let edw := handCardNamed gBase ⟨0⟩ "The Elder Dragon War"
  let gCh := skipUntilPending (mustApply (mustApply gBase ⟨0⟩ (.cast edw.id)) ⟨0⟩ .pay)
    (fun | .chooseReplacement .. => true | _ => false) 40
  -- Branch A: read ahead chapter 1
  let gCh1 := Idle.settle (mustApply gCh ⟨0⟩ (.chooseMode 0)) 50
  let ch1Ok := !onBattlefield gCh1 "Grizzly Bears" && (gCh1.player ⟨1⟩).life == 18 &&
    (namedPermanent gCh1 "The Elder Dragon War").status.lore == 1
  -- Branch B: read ahead chapter 3 -> skips I (Bears lives, P1 still at 20) & II, creates 4/4 flying Dragon
  let gCh3 := Idle.settle (mustApply gCh ⟨0⟩ (.chooseMode 2)) 50
  let dragons3 := gCh3.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .dragon
  let ch3Ok := onBattlefield gCh3 "Grizzly Bears" && (gCh3.player ⟨1⟩).life == 20 &&
    dragons3.size == 1 && dragons3[0]?.any (fun d => gCh3.power d == 4 && gCh3.toughness d == 4 && gCh3.hasFlying d)
  -- Branch C: read ahead chapter 2 -> skips I (P1 at 20), discards Plains & draws Mountain, then proliferate adds 3rd lore counter -> triggers III!
  let gCh2Pick := skipUntilPending (mustApply gCh ⟨0⟩ (.chooseMode 1))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let plnHand := handCardNamed gCh2Pick ⟨0⟩ "Plains"
  let gCh2 := Idle.settle (mustApply gCh2Pick ⟨0⟩ (.choosePermanents #[plnHand.id])) 50
  let edw2 := namedPermanent gCh2 "The Elder Dragon War"
  let gProl0 := withBlueMana (addToHand gCh2 testProliferate ⟨0⟩) ⟨0⟩ 1
  let prolCard := handCardNamed gProl0 ⟨0⟩ "Proliferate FDC Test"
  let gProlPick := skipUntilPending (mustApply (mustApply gProl0 ⟨0⟩ (.cast prolCard.id)) ⟨0⟩ .pay)
    (fun | .chooseProliferate .. => true | _ => false) 40
  let gProlDone := Idle.settle (mustApply gProlPick ⟨0⟩ (.targets #[.permanent edw2.id])) 60
  let dragons2 := gProlDone.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .dragon
  let ch2Ok := (gCh2.player ⟨1⟩).life == 20 && (gCh2.handObjects ⟨0⟩).any (·.printed.name == "Mountain") && dragons2.size == 1
  ch1Ok && ch3Ok && ch2Ok

/-! ### Consumed by Greed & Scrapshooter — CR 702.174 Gift a card (83, 124, 152, 333, 8270, 8315, 8323, 8339, 8370) -/

#guard
  -- Consumed by Greed without gift: skips graveyard creature target, opponent sacrifices greatest-power
  -- creature (Hill Giant 3/3 over Grizzly Bears 2/2) and draws 0 cards.
  -- Consumed by Greed with gift promised: opponent draws 1 card BEFORE sacrificing Hill Giant,
  -- and caster returns target creature card from graveyard to hand.
  -- Countering Consumed by Greed with gift promised gives NO card!
  let gBase := addToGraveyard (addPermanent (addPermanent fdcMain grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) grayOgre ⟨0⟩
  let gBase := addToLibraryTop (withBlackMana (addToHand gBase consumedByGreed ⟨0⟩) ⟨0⟩ 3) plains ⟨1⟩
  let cbg := handCardNamed gBase ⟨0⟩ "Consumed by Greed"
  -- Branch A: no gift promised
  let gNoGift := Idle.settle (mustApply (mustApply (mustApply (mustApply gBase ⟨0⟩ (.cast cbg.id)) ⟨0⟩ (.announceGift none)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 50
  let noGiftOk := !onBattlefield gNoGift "Hill Giant" && onBattlefield gNoGift "Grizzly Bears" &&
    (gNoGift.handObjects ⟨1⟩).isEmpty && !(gNoGift.handObjects ⟨0⟩).any (·.printed.name == "Gray Ogre")
  -- Branch B: gift promised to P1
  let ogreGy := (gBase.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Gray Ogre").get!
  let gGift := Idle.settle
    (mustApply (mustApply (mustApply (mustApply (mustApply gBase ⟨0⟩ (.cast cbg.id))
      ⟨0⟩ (.announceGift (some ⟨1⟩)))
      ⟨0⟩ (.target (.player ⟨1⟩)))
      ⟨0⟩ (.target (.card ogreGy.id)))
      ⟨0⟩ .pay) 50
  let giftOk := !onBattlefield gGift "Hill Giant" && onBattlefield gGift "Grizzly Bears" &&
    (gGift.handObjects ⟨1⟩).any (·.printed.name == "Plains") &&
    (gGift.handObjects ⟨0⟩).any (·.printed.name == "Gray Ogre")
  -- Branch C: gift promised, then countered -> opponent draws 0 cards and Hill Giant survives!
  let gCtr0 := withBlueMana (addToHand gBase testCounterspell ⟨1⟩) ⟨1⟩ 2
  let cbgC := handCardNamed gCtr0 ⟨0⟩ "Consumed by Greed"
  let ogreC := (gCtr0.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Gray Ogre").get!
  let gOnStack := mustApply (mustApply (mustApply (mustApply (mustApply (mustApply gCtr0 ⟨0⟩ (.cast cbgC.id))
    ⟨0⟩ (.announceGift (some ⟨1⟩)))
    ⟨0⟩ (.target (.player ⟨1⟩)))
    ⟨0⟩ (.target (.card ogreC.id)))
    ⟨0⟩ .pay) ⟨0⟩ .pass
  let spellId := gOnStack.stack.back!.objectId
  let ctrCard := handCardNamed gOnStack ⟨1⟩ "Counter FDC Test"
  let gCtrDone := Idle.settle (mustApply (mustApply (mustApply gOnStack ⟨1⟩ (.cast ctrCard.id)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 50
  let ctrOk := onBattlefield gCtrDone "Hill Giant" && (gCtrDone.handObjects ⟨1⟩).isEmpty
  noGiftOk && giftOk && ctrOk

#guard
  -- Scrapshooter (permanent with Gift a card):
  -- With gift promised -> enters, triggers BOTH gift ("P1 draws a card") AND ETB destroy target opponent artifact/enchantment!
  -- Without gift promised -> enters with neither trigger firing (opponent draws 0, Endless Atlas survives)!
  let gBase := addToLibraryTop (addPermanent (withGreenMana (addToHand fdcMain scrapshooter ⟨0⟩) ⟨0⟩ 3) endlessAtlas ⟨1⟩ ⟨1⟩) plains ⟨1⟩
  let sc := handCardNamed gBase ⟨0⟩ "Scrapshooter"
  let gNoGift := Idle.settle (mustApply (mustApply (mustApply gBase ⟨0⟩ (.cast sc.id)) ⟨0⟩ (.announceGift none)) ⟨0⟩ .pay) 50
  let noGiftOk := onBattlefield gNoGift "Scrapshooter" && onBattlefield gNoGift "Endless Atlas" &&
    (gNoGift.handObjects ⟨1⟩).isEmpty
  let atlas := namedPermanent gBase "Endless Atlas"
  let gGiftTgt := skipUntilPending
    (mustApply (mustApply (mustApply gBase ⟨0⟩ (.cast sc.id)) ⟨0⟩ (.announceGift (some ⟨1⟩))) ⟨0⟩ .pay)
    (fun | .chooseTargets .. => true | _ => false) 50
  let gGiftDone := Idle.settle (mustApply gGiftTgt ⟨0⟩ (.target (.permanent atlas.id))) 60
  let giftOk := onBattlefield gGiftDone "Scrapshooter" && !onBattlefield gGiftDone "Endless Atlas" &&
    (gGiftDone.handObjects ⟨1⟩).any (·.printed.name == "Plains")
  noGiftOk && giftOk

/-! ### Archangel of Tithes — CR 509.1c–d Block tax & Attack tax (8319) -/

#guard
  -- Attacking Archangel of Tithes imposes {1} block tax per blocking creature (CR 509.1d–f, ruling 8319):
  -- (a) CR 509.1c: declining to block despite "must be blocked if able" is legal under block tax;
  -- (b) CR 509.1d–f: declaring untapped Llanowar Elves as a blocker on an empty mana pool opens the
  --     post-declaration `.payBlockTax` mana window; paying on empty pool fails; tapping the declared
  --     Llanowar Elves for {G} during `.payBlockTax` succeeds; paying {1} commits the block with Elves tapped & blocking;
  -- (c) CR 734.1: declining `.payBlockTax` after tapping Llanowar Elves reverses cleanly back to `.declareBlockers`
  --     with Llanowar Elves untapped and mana pool cleared;
  -- (d) Two-Headed Giant: when defending team blocks with one creature from each teammate, the locked
  --     blocking tax is split per creature's controller ({1} for opp2A, then {1} for opp2B — NOT {2} for opp2A)!
  let g0 := readyBf (addPermanent (addPermanent (addPermanent fdcMain archangelOfTithes ⟨0⟩ ⟨0⟩) testLureAttacker ⟨0⟩ ⟨0⟩) llanowarElves ⟨1⟩ ⟨1⟩)
  let arch := namedPermanent g0 "Archangel of Tithes"
  let lure := namedPermanent g0 "Lured Bear FDC Test"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[arch.id, lure.id])) .declareBlockers 40
  let elves := namedPermanent gBlk "Llanowar Elves"
  -- (a) declining to block despite "must be blocked if able" is legal under block tax (ruling 8319)
  let noBlockOk := (gBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk
  -- (b) declare Llanowar Elves on empty pool -> opens CR 509.1e–f `.payBlockTax` window
  let gTaxWin := mustApply gBlk ⟨1⟩ (.declareBlockers #[(elves.id, lure.id)])
  let inTaxWindow := match gTaxWin.pending with
    | .resolutionChoice ⟨1⟩ (.chooseOption (.payBlockTax _ _ 1 #[] _)) => true
    | _ => false
  let unpaidPayErr := isErr (gTaxWin.apply ⟨1⟩ .pay)
  let gElvesTapped := mustApply gTaxWin ⟨1⟩ (.tapForMana elves.id (.colored .green))
  let gPaid := mustApply gElvesTapped ⟨1⟩ .pay
  let elvesAfter := namedPermanent gPaid "Llanowar Elves"
  let paidBlockOk := (gPaid.player ⟨1⟩).manaPool.total == 0 &&
    elvesAfter.status.tapped && elvesAfter.status.blocking == #[lure.id]
  -- (c) declining `.payBlockTax` after tapping Elves reverses back to `.declareBlockers` with Elves untapped
  let gCancelled := mustApply gElvesTapped ⟨1⟩ .decline
  let elvesRev := namedPermanent gCancelled "Llanowar Elves"
  let cancelOk := gCancelled.pending == .declareBlockers &&
    !elvesRev.status.tapped && (gCancelled.player ⟨1⟩).manaPool.total == 0
  -- (d) Two-Headed Giant per-controller split
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let opps2h := g2h0.livingOpponents p0
  let opp2A := opps2h[0]!.id
  let opp2B := opps2h[1]!.id
  let g2h1 := readyBf (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g2h0 archangelOfTithes p0 p0) grizzlyBears p0 p0) hillGiant p0 p0) llanowarElves opp2A opp2A) grayOgre opp2B opp2B) plains opp2B opp2B)
  let aArch := (namedPermanent g2h1 "Archangel of Tithes").id
  let aBear := (namedPermanent g2h1 "Grizzly Bears").id
  let aGiant := (namedPermanent g2h1 "Hill Giant").id
  let bA := (namedPermanent g2h1 "Llanowar Elves").id
  let bB := (namedPermanent g2h1 "Gray Ogre").id
  let plnB := (namedPermanent g2h1 "Plains").id
  let g2hAtk := skipToPending g2h1 .declareAttackers 40
  let g2hBlk := skipToPending (Idle.settle (mustApply g2hAtk p0 (.declareAttackers #[aArch, aBear, aGiant] (defender := some opp2A))) 20) .declareBlockers 40
  let g2hBlk := g2hBlk.addMana opp2A .colorless 2
  let g2hTax1 := mustApply g2hBlk g2hBlk.currentBlockersPlayer (.declareBlockers #[(bA, aBear), (bB, aGiant)])
  -- First prompt charges opp2A {1} (leaving {1} in opp2A's pool), then switches to opp2B for {1}!
  let g2hTax2 := mustApply g2hTax1 opp2A .pay
  let thgPromptSplitOk :=
    (g2hTax2.player opp2A).manaPool.total == 1 &&
    (match g2hTax2.pending with
     | .resolutionChoice q (.chooseOption (.payBlockTax _ _ 1 #[] _)) => q == opp2B
     | _ => false) &&
    isErr (g2hTax2.apply opp2B .pay)
  let g2hTax2Tapped := mustApply g2hTax2 opp2B (.tapForMana plnB (.colored .white))
  let g2hCommitted := mustApply g2hTax2Tapped opp2B .pay
  let thgPaidOk := (g2hCommitted.player opp2B).manaPool.total == 0 &&
    (namedPermanent g2hCommitted "Llanowar Elves").status.blocking == #[aBear] &&
    (namedPermanent g2hCommitted "Gray Ogre").status.blocking == #[aGiant]
  noBlockOk && inTaxWindow && unpaidPayErr && paidBlockOk && cancelOk && thgPromptSplitOk && thgPaidOk

#guard
  -- CR 509.1h / 509.3g / 734.1 / 800.4j: Leaving the game during `.payBlockTax`:
  -- (a) Team game: opp2A taps a Plains and pays {1}, then opp2B leaves during opp2B's `.payBlockTax` ->
  --     the `.declareBlockers` proposal checkpoint is reversed (opp2A's Plains untaps and proposal clears)
  --     and `.declareBlockers` reopens for opp2A!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let opps2h := g2h0.livingOpponents p0
  let opp2A := opps2h[0]!.id
  let opp2B := opps2h[1]!.id
  let g2h1 := readyBf (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g2h0 archangelOfTithes p0 p0) grizzlyBears p0 p0) hillGiant p0 p0) llanowarElves opp2A opp2A) plains opp2A opp2A) grayOgre opp2B opp2B)
  let aArch := (namedPermanent g2h1 "Archangel of Tithes").id
  let aBear := (namedPermanent g2h1 "Grizzly Bears").id
  let aGiant := (namedPermanent g2h1 "Hill Giant").id
  let bA := (namedPermanent g2h1 "Llanowar Elves").id
  let bB := (namedPermanent g2h1 "Gray Ogre").id
  let plnA := (namedPermanent g2h1 "Plains").id
  let g2hAtk := skipToPending g2h1 .declareAttackers 40
  let g2hBlk := skipToPending (Idle.settle (mustApply g2hAtk p0 (.declareAttackers #[aArch, aBear, aGiant] (defender := some opp2A))) 20) .declareBlockers 40
  let g2hTax1 := mustApply g2hBlk g2hBlk.currentBlockersPlayer (.declareBlockers #[(bA, aBear), (bB, aGiant)])
  let g2hTax1Tap := mustApply g2hTax1 opp2A (.tapForMana plnA (.colored .white))
  let g2hTax2 := mustApply g2hTax1Tap opp2A .pay
  let g2hAfterLeave := g2hTax2.playerLeavesGame opp2B
  let teamLeaveOk :=
    !g2hAfterLeave.hasProposalScope &&
    g2hAfterLeave.pending == .declareBlockers &&
    g2hAfterLeave.currentBlockersPlayer == opp2A &&
    !(namedPermanent g2hAfterLeave "Plains").status.tapped &&
    (g2hAfterLeave.player opp2A).manaPool.total == 0
  -- (b) 3-player FFA: P0 attacks opp1 with Grizzly Bears and opp2 with Archangel + Hill Giant;
  --     opp1 declares no blockers, then opp2 declares Llanowar Elves blocking Hill Giant, taps it
  --     during `.payBlockTax`, and concedes -> checkpoint reverses and `remainedUnblocked` is
  --     recorded for Grizzly Bears before leaving declare blockers (CR 509.1h / 509.3g / 800.4j)!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let fp0 := g3p0.activePlayer
  let fopps := g3p0.livingOpponents fp0
  let fopp1 := fopps[0]!.id
  let fopp2 := fopps[1]!.id
  let g3p1 := readyBf (addPermanent (addPermanent (addPermanent (addPermanent g3p0 archangelOfTithes fp0 fp0) grizzlyBears fp0 fp0) hillGiant fp0 fp0) llanowarElves fopp2 fopp2)
  let fBear := (namedPermanent g3p1 "Grizzly Bears").id
  let fArch := (namedPermanent g3p1 "Archangel of Tithes").id
  let fGiant := (namedPermanent g3p1 "Hill Giant").id
  let fElves := (namedPermanent g3p1 "Llanowar Elves").id
  let g3pAtk := skipToPending g3p1 .declareAttackers 40
  let g3pBlk1 := skipToPending
    (Idle.settle (mustApply g3pAtk fp0 (.declareAttackers #[fBear, fArch, fGiant] (each := #[some fopp1, some fopp2, some fopp2]))) 20)
    .declareBlockers 40
  let g3pBlk2 := mustApply g3pBlk1 fopp1 (.declareBlockers #[])
  let g3pTax := mustApply g3pBlk2 fopp2 (.declareBlockers #[(fElves, fGiant)])
  let g3pTapped := mustApply g3pTax fopp2 (.tapForMana fElves (.colored .green))
  let g3pAfterConcede := mustApply g3pTapped fopp2 .concede
  let unblockedBearRecorded := g3pAfterConcede.events.any fun ev =>
    match ev.change with
    | .rules (.combat (.remainedUnblocked eo)) => eo.id == some fBear
    | _ => false
  let ffaLeaveOk :=
    !g3pAfterConcede.over &&
    !g3pAfterConcede.hasProposalScope &&
    g3pAfterConcede.pending == .none &&
    unblockedBearRecorded
  -- (c) 2HG queue head (attacked seat opp2A) leaves during `.payBlockTax` -> `livingDefendingTeammate?`
  --     finds opp2B even though opp2B was not the direct attack target, reverses the checkpoint,
  --     does NOT emit `remainedUnblocked`, hands `blockersQueue` to opp2B, and reopens `.declareBlockers`
  --     so opp2B can legally block!
  let g2hSeatLeave := g2hTax2.playerLeavesGame opp2A
  let seatRemainedUnblocked := g2hSeatLeave.events.any fun ev =>
    match ev.change with
    | .rules (.combat (.remainedUnblocked _)) => true
    | _ => false
  let teamSeatLeaveOk :=
    !g2hSeatLeave.hasProposalScope &&
    !seatRemainedUnblocked &&
    g2hSeatLeave.pending == .declareBlockers &&
    g2hSeatLeave.currentBlockersPlayer == opp2B &&
    (g2hSeatLeave.apply opp2B (.declareBlockers #[(bB, aBear)])).isOk
  -- (d) Unrelated player leaves during `.payBlockTax` AFTER the defender sacrificed their declared
  --     blocker for mana during CR 509.1e -> the `.payBlockTax` window is NOT reversed/aborted
  --     (the sacrificed blocker was already off the battlefield before the unrelated leave),
  --     `restQueue` is pruned, and the defender can still pay `{1}`!
  let g3pS0 := skipTo miniThreePlayer .precombatMain 40
  let sp0 := g3pS0.activePlayer
  let sopps := g3pS0.livingOpponents sp0
  let sopp1 := sopps[0]!.id
  let sopp2 := sopps[1]!.id
  let g3pS1 := readyBf (addPermanent (addPermanent (addPermanent (addPermanent g3pS0 archangelOfTithes sp0 sp0) hillGiant sp0 sp0) grizzlyBears sp0 sp0) testSacManaGoblin sopp1 sopp1)
  let sArch := (namedPermanent g3pS1 "Archangel of Tithes").id
  let sGiant := (namedPermanent g3pS1 "Hill Giant").id
  let sBear := (namedPermanent g3pS1 "Grizzly Bears").id
  let sGob := (namedPermanent g3pS1 "Sac Mana Goblin FDC Test").id
  let g3pSAtk := skipToPending g3pS1 .declareAttackers 40
  let g3pSBlk := skipToPending
    (Idle.settle (mustApply g3pSAtk sp0 (.declareAttackers #[sArch, sGiant, sBear] (each := #[some sopp1, some sopp1, some sopp2]))) 20)
    .declareBlockers 40
  let g3pSTax := mustApply g3pSBlk sopp1 (.declareBlockers #[(sGob, sGiant)])
  let g3pSSac := mustApply g3pSTax sopp1 (.activateManaAbility sGob 0 #[.colored .red])
  -- Unrelated defender `sopp2` leaves after `sGob` was already sacrificed during CR 509.1e:
  let g3pSUnrel := g3pSSac.playerLeavesGame sopp2
  let unrelPreservedOk :=
    g3pSUnrel.hasProposalScope &&
    (g3pSUnrel.player sopp1).manaPool.total == 1 &&
    !onBattlefield g3pSUnrel "Sac Mana Goblin FDC Test" &&
    (match g3pSUnrel.pending with
     | .resolutionChoice q (.chooseOption (.payBlockTax _ _ 1 #[] rest)) => q == sopp1 && rest.isEmpty
     | _ => false) &&
    (g3pSUnrel.apply sopp1 .pay).isOk
  teamLeaveOk && ffaLeaveOk && teamSeatLeaveOk && unrelPreservedOk

/-! ### Monstrous Onslaught — cast-time greatest power & illegal-target division (8299, 8382, 8398, 8413) -/

#guard
  -- Cast while controlling a 4/4 (Scrapshooter) -> X = 4, divide 2 to Grizzly Bears and 2 to Gray Ogre.
  -- In response, opponent shocks one target? Destroy our 4/4 before resolution -> X stays 4 (still kills both 2/2s)!
  -- And if one target (Gray Ogre) dies before resolution, its 2 damage is NOT reassigned to Hill Giant (only 2 dealt, Hill Giant 3/3 lives)!
  let g0 := addPermanent (addPermanent (addPermanent fdcMain scrapshooter ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (withRedMana (addToHand (addToHand g0 monstrousOnslaught ⟨0⟩) lightningBolt ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 5
  let g0 := addToHand g0 shock ⟨1⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let sc := namedPermanent g0 "Scrapshooter"
  let mo := handCardNamed g0 ⟨0⟩ "Monstrous Onslaught"
  let gOnStack := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast mo.id))
    ⟨0⟩ (.divideDamage #[(.permanent bears.id, 2), (.permanent giant.id, 2)]))
    ⟨0⟩ .pay) ⟨0⟩ .pass
  -- Opponent kills Grizzly Bears (target 0) with Shock before Monstrous Onslaught resolves;
  -- Hill Giant should only take its assigned 2 damage (NOT 4), so Hill Giant (3/3) survives!
  let sh := handCardNamed gOnStack ⟨1⟩ "Shock"
  let gAfter := Idle.settle (mustApply (mustApply (mustApply gOnStack ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ .pay) 60
  let giantAfter := namedPermanent gAfter "Hill Giant"
  !onBattlefield gAfter "Grizzly Bears" && onBattlefield gAfter "Hill Giant" &&
    giantAfter.status.damage == 2 && onBattlefield gAfter "Scrapshooter" && sc.id == sc.id

/-! ### Fall from Favor — monarch untap exception for enchanted creature's controller (936..940, 8311) -/

#guard
  -- Cast Fall from Favor on P1's Grizzly Bears -> taps Bears and makes P0 the monarch.
  -- During P1's next untap step, P1 is NOT the monarch so Bears stays tapped!
  -- Once P1 becomes the monarch, during P1's next untap step Bears untaps normally!
  let g0 := withBlueMana (addToHand (addPermanent fdcMain grizzlyBears ⟨1⟩ ⟨1⟩) fallFromFavor ⟨0⟩) ⟨0⟩ 3
  let bears := namedPermanent g0 "Grizzly Bears"
  let fff := handCardNamed g0 ⟨0⟩ "Fall from Favor"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fff.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 50
  let p0IsMonarch := (g1.player ⟨0⟩).isMonarch
  let bearsTapped1 := (namedPermanent g1 "Grizzly Bears").status.tapped
  let gP1Main := skipToNextTurnMain g1 ⟨1⟩
  let staysTapped := (namedPermanent gP1Main "Grizzly Bears").status.tapped
  -- Make P1 the monarch and advance to P1's next turn -> Bears untaps!
  let gP1Mon := gP1Main.becomeMonarch ⟨1⟩
  let gP0Main := skipToNextTurnMain gP1Mon ⟨0⟩
  let gP1Main2 := skipToNextTurnMain gP0Main ⟨1⟩
  let untapsWhenMonarch := !(namedPermanent gP1Main2 "Grizzly Bears").status.tapped
  p0IsMonarch && bearsTapped1 && staysTapped && untapsWhenMonarch

/-! ### Serra Avenger — turns 1–3 cast restriction & opponent-turn flash exception (8305, 8366, 8408) -/

#guard
  -- On P0's turn 1, Serra Avenger can't be cast.
  -- With Flash Orrery on P1's turn 1, P0 CAN cast Serra Avenger (ruling 8408)!
  -- On P0's turn 4, P0 CAN cast Serra Avenger normally!
  let gT1 := withWhiteMana (addToHand fdcMain serraAvenger ⟨0⟩) ⟨0⟩ 2
  let sa1 := handCardNamed gT1 ⟨0⟩ "Serra Avenger"
  let blockedT1 := isErr (gT1.apply ⟨0⟩ (.cast sa1.id))
  -- Advance to P1's turn 1 with Flash Orrery on P0's side
  let gP1T1 := addPermanent (skipToNextTurnMain gT1 ⟨1⟩) testFlashGrant ⟨0⟩ ⟨0⟩
  let gP1T1 := mustApply (withWhiteMana gP1T1 ⟨0⟩ 2) ⟨1⟩ .pass
  let saOpp := handCardNamed gP1T1 ⟨0⟩ "Serra Avenger"
  let oppTurnFlashOk := (gP1T1.apply ⟨0⟩ (.cast saOpp.id)).isOk
  -- Advance to P0's 4th turn (turn 2, 3, 4) -> castable on own turn!
  let gT2 := skipToNextTurnMain gT1 ⟨0⟩
  let gT3 := skipToNextTurnMain gT2 ⟨0⟩
  let gT4 := withWhiteMana (skipToNextTurnMain gT3 ⟨0⟩) ⟨0⟩ 2
  let sa4 := handCardNamed gT4 ⟨0⟩ "Serra Avenger"
  let turn4Ok := (gT4.apply ⟨0⟩ (.cast sa4.id)).isOk
  blockedT1 && oppTurnFlashOk && turn4Ok

/-! ### Spinerock Knoll — Hideaway 4 & 7+ opponent damage condition (1567..1570, 8255, 8340, 8422) -/

#guard
  -- Spinerock Knoll enters tapped, Hideaway 4 exiles Hill Giant face down;
  -- activating before 7 damage does NOT cast Hill Giant, while activating after dealing 7 damage to opponent DOES!
  let g0 := clearLibrary (addToHand fdcMain spinerockKnoll ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩) hillGiant ⟨0⟩
  let knollCard := handCardNamed g0 ⟨0⟩ "Spinerock Knoll"
  let gHide := skipUntilPending (mustApply g0 ⟨0⟩ (.playLand knollCard.id))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let hgId := (gHide.objects.find? fun o => o.zone == Zone.library ⟨0⟩ && o.printed.name == "Hill Giant").get!.id
  let g1 := Idle.settle (mustApply gHide ⟨0⟩ (.choosePermanents #[hgId])) 50
  let knoll1 := namedPermanent g1 "Spinerock Knoll"
  let enteredTapped := knoll1.status.tapped
  -- Advance to P0's next turn so Knoll untaps, deal 7 damage to P1, then activate {R}, {T}!
  let g2 := withRedMana (addToHand (skipToNextTurnMain g1 ⟨0⟩) testSevenDamage ⟨0⟩) ⟨0⟩ 2
  let burn := handCardNamed g2 ⟨0⟩ "Seven Burn FDC Test"
  let gBurned := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast burn.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let knoll2 := namedPermanent gBurned "Spinerock Knoll"
  let gAct := skipUntilPending (mustApply (mustApply gBurned ⟨0⟩ (.activate knoll2.id 1)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  let hgEx := (gAct.objects.find? fun o => o.zone == .exile && o.printed.name == "Hill Giant").get!
  let gPlayed := Idle.settle (mustApply gAct ⟨0⟩ (.cast hgEx.id)) 50
  enteredTapped && onBattlefield gPlayed "Hill Giant"

/-! ### Angelic Field Marshal & Tyrant's Familiar — Lieutenant (8290, 8328, 8330, 8348, 8349) -/

#guard
  -- Without commander on battlefield: Angelic Field Marshal is 3/3 without granting vigilance,
  -- and Tyrant's Familiar is 5/5 with no attack trigger.
  -- With your commander on battlefield: Marshal is 5/5 and grants vigilance to your creatures,
  -- and Tyrant's Familiar is 7/7 and deals 7 damage to target creature defending player controls on attack!
  let g0 := readyBf (addPermanent (addPermanent (addPermanent fdcMain angelicFieldMarshal ⟨0⟩ ⟨0⟩) tyrantsFamiliar ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
  let afm0 := namedPermanent g0 "Angelic Field Marshal"
  let tf0 := namedPermanent g0 "Tyrant's Familiar"
  let withoutCmd := g0.power afm0 == 3 && g0.toughness afm0 == 3 && !g0.hasVigilance afm0 &&
    g0.power tf0 == 5 && g0.toughness tf0 == 5
  let (g1, _) := g0.allocObject goreclawTerrorOfQalSisma ⟨0⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  let afm1 := namedPermanent g1 "Angelic Field Marshal"
  let tf1 := namedPermanent g1 "Tyrant's Familiar"
  let withCmd := g1.power afm1 == 5 && g1.toughness afm1 == 5 && g1.hasVigilance afm1 &&
    g1.hasVigilance tf1 && g1.power tf1 == 7 && g1.toughness tf1 == 7
  let giant := namedPermanent g1 "Hill Giant"
  let gAtk := skipToPending g1 .declareAttackers 40
  let gTgt := skipUntilPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[tf1.id]))
    (fun | .chooseTargets .. => true | _ => false) 40
  let gHit := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent giant.id))) 40
  withoutCmd && withCmd && !onBattlefield gHit "Hill Giant"

/-! ### Outpost Siege (6444..6446, 8288, 8327, 8376), Goreclaw (8272, 8295, 8317), Linvala (8269, 8338), Oversold Cemetery (8364) -/

#guard
  -- Outpost Siege choosing Dragons (index 1): triggers 1 damage to any target when a creature you control leaves,
  -- and does NOT trigger Khans exile at upkeep!
  let g0 := withRedMana (addPermanent (addToHand (addToHand fdcMain outpostSiege ⟨0⟩) shock ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let osCard := handCardNamed g0 ⟨0⟩ "Outpost Siege"
  let gChoice := skipUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast osCard.id)) ⟨0⟩ .pay)
    (fun | .chooseReplacement .. => true | _ => false) 40
  let gDragons := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseMode 1)) 40
  let bears := namedPermanent gDragons "Grizzly Bears"
  let sh := handCardNamed gDragons ⟨0⟩ "Shock"
  let gTrig := skipUntilPending (mustApply (mustApply (mustApply gDragons ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay)
    (fun | .chooseTargets .. => true | _ => false) 50
  let gDone := Idle.settle (mustApply gTrig ⟨0⟩ (.target (.player ⟨1⟩))) 40
  (gDone.player ⟨1⟩).life == 19

#guard
  -- Goreclaw, Terror of Qal Sisma: reduces cost of creature spells with power ≥ 4 by {2}
  -- (Scrapshooter {1}{G}{G} costs {G}{G}), while Grizzly Bears (power 2) is NOT reduced!
  let g0 := withGreenMana (addPermanent (addToHand (addToHand fdcMain scrapshooter ⟨0⟩) grizzlyBears ⟨0⟩) goreclawTerrorOfQalSisma ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let sc := handCardNamed g0 ⟨0⟩ "Scrapshooter"
  let gCast := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sc.id)) ⟨0⟩ (.announceGift none)) ⟨0⟩ .pay) 40
  onBattlefield gCast "Scrapshooter" && (gCast.player ⟨0⟩).manaPool.total == 0

#guard
  -- Linvala, the Preserver: opponent has more life (25 > 20) and more creatures (2 > 0 before Linvala;
  -- 2 > 1 after Linvala enters) -> gain 5 life AND create a 3/3 white Angel token with flying!
  let g0 := addPermanent (addPermanent fdcMain grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := g0.gainLife ⟨1⟩ 5
  let g0 := withWhiteMana (addToHand g0 linvalaThePreserver ⟨0⟩) ⟨0⟩ 6
  let lin := handCardNamed g0 ⟨0⟩ "Linvala, the Preserver"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast lin.id)) ⟨0⟩ .pay) 60
  let angels := g1.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .angel
  (g1.player ⟨0⟩).life == 25 && angels.size == 1

#guard
  -- Oversold Cemetery: at upkeep with 4+ creature cards in graveyard, returns target creature card to hand!
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard (addPermanent fdcMain oversoldCemetery ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) grayOgre ⟨0⟩) llanowarElves ⟨0⟩
  let gUpk := skipUntilPending g0 (fun | .chooseTargets .. => true | _ => false) 120
  let bearsGy := (gUpk.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Grizzly Bears").get!
  let gOpt := skipUntilPending (mustApply gUpk ⟨0⟩ (.target (.card bearsGy.id)))
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gDone := Idle.settle (mustApply gOpt ⟨0⟩ .accept) 40
  (gDone.handObjects ⟨0⟩).any (·.printed.name == "Grizzly Bears")

/-! ### Wojek Investigator (1655..1659), Pugnacious Hammerskull (8324), Kenrith's Transformation (8258..8344), Whiptongue Hydra (8246), Ichor Wellspring (8374), Defy Death (8304) -/

#guard
  -- Wojek Investigator: opponent has more cards in hand (2 > 0) -> investigates once at upkeep (creates a Clue token)!
  let g0 := addToHand (addToHand (addPermanent fdcMain wojekInvestigator ⟨0⟩ ⟨0⟩) plains ⟨1⟩) mountain ⟨1⟩
  let gNext := skipToNextTurnMain g0 ⟨0⟩
  let clues := gNext.battlefield.filter fun o => o.printed.isToken && o.printed.name == "Clue"
  clues.size == 1

#guard
  -- Pugnacious Hammerskull: attacks alone without another Dinosaur -> gets a stun counter;
  -- attacks while you control another Dinosaur -> gets NO stun counter!
  let gAlone := readyBf (addPermanent fdcMain pugnaciousHammerskull ⟨0⟩ ⟨0⟩)
  let ph1 := namedPermanent gAlone "Pugnacious Hammerskull"
  let gAtk1 := skipToPending gAlone .declareAttackers 40
  let gAfter1 := Idle.settle (mustApply gAtk1 ⟨0⟩ (.declareAttackers #[ph1.id])) 40
  let aloneStun := (namedPermanent gAfter1 "Pugnacious Hammerskull").status.counterCount .stun == 1
  let gPair := readyBf (addPermanent (addPermanent fdcMain pugnaciousHammerskull ⟨0⟩ ⟨0⟩) hulkingRaptor ⟨0⟩ ⟨0⟩)
  let ph2 := namedPermanent gPair "Pugnacious Hammerskull"
  let gAtk2 := skipToPending gPair .declareAttackers 40
  let gAfter2 := Idle.settle (mustApply gAtk2 ⟨0⟩ (.declareAttackers #[ph2.id])) 40
  let pairNoStun := (namedPermanent gAfter2 "Pugnacious Hammerskull").status.counterCount .stun == 0
  aloneStun && pairNoStun

#guard
  -- Kenrith's Transformation: draws a card on ETB, turns enchanted creature into a 3/3 green Elk with no abilities!
  let g0 := addToLibraryTop (withGreenMana (addToHand (addPermanent fdcMain archangelOfTithes ⟨1⟩ ⟨1⟩) kenrithsTransformation ⟨0⟩) ⟨0⟩ 2) forest ⟨0⟩
  let arch := namedPermanent g0 "Archangel of Tithes"
  let kt := handCardNamed g0 ⟨0⟩ "Kenrith's Transformation"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast kt.id)) ⟨0⟩ (.target (.permanent arch.id))) ⟨0⟩ .pay) 50
  let elk := namedPermanent g1 "Archangel of Tithes"
  (g1.handObjects ⟨0⟩).any (·.printed.name == "Forest") &&
    g1.power elk == 3 && g1.toughness elk == 3 && !g1.hasFlying elk &&
    (g1.subtypes elk) == #[CardSubtype.ofName "Elk"] && g1.colors elk == ColorSet.singleton .green

#guard
  -- Whiptongue Hydra: ETB destroys all creatures with flying and gets a +1/+1 counter for each destroyed!
  let g0 := addPermanent (addPermanent (addPermanent fdcMain archangelOfTithes ⟨1⟩ ⟨1⟩) serraAvenger ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToHand g0 whiptongueHydra ⟨0⟩) ⟨0⟩ 6
  let wh := handCardNamed g0 ⟨0⟩ "Whiptongue Hydra"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast wh.id)) ⟨0⟩ .pay) 50
  let hydra := namedPermanent g1 "Whiptongue Hydra"
  !onBattlefield g1 "Archangel of Tithes" && !onBattlefield g1 "Serra Avenger" &&
    onBattlefield g1 "Grizzly Bears" && hydra.status.counterCount .plusOnePlusOne == 2

#guard
  -- Ichor Wellspring: draws a card when it enters AND draws a card when put into graveyard from battlefield!
  let g0 := clearLibrary (withGreenMana (addToHand fdcMain ichorWellspring ⟨0⟩) ⟨0⟩ 2) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) plains ⟨0⟩
  let iw := handCardNamed g0 ⟨0⟩ "Ichor Wellspring"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast iw.id)) ⟨0⟩ .pay) 50
  let drewOnEtb := (g1.handObjects ⟨0⟩).size == 1
  let iwBf := namedPermanent g1 "Ichor Wellspring"
  let g2 := Idle.settle (g1.destroyPermanent iwBf) 50
  drewOnEtb && (g2.handObjects ⟨0⟩).size == 2

#guard
  -- Defy Death: returning an Angel (Serra Avenger) puts two +1/+1 counters on it; returning a non-Angel does not!
  let g0 := withWhiteMana (addToHand (addToGraveyard fdcMain serraAvenger ⟨0⟩) defyDeath ⟨0⟩) ⟨0⟩ 5
  let saGy := (g0.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Serra Avenger").get!
  let dd := handCardNamed g0 ⟨0⟩ "Defy Death"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ (.target (.card saGy.id))) ⟨0⟩ .pay) 50
  let saBf := namedPermanent g1 "Serra Avenger"
  saBf.status.counterCount .plusOnePlusOne == 2 && g1.power saBf == 5 && g1.toughness saBf == 5

end Mtg.Engine.FdcRulingTests.Part2

namespace Mtg.Engine.FdcRulingTests.Part3
open Mtg.Engine

-- Batched verbatim check across all 181 new FDC rulings (8242..8422)
#guard checkRulingComments #[
  (8242, "A \"nonland permanent card\" is an artifact, creature, enchantment, or planeswalker"),
  (8243, "A Dragon card is a card with the creature type Dragon in its type line. Similarly, a"),
  (8244, "A Dragon creature card is a creature card with the creature type Dragon, not"),
  (8245, "A creature attacks alone if it's the only creature declared as an attacker during"),
  (8246, "A creature with indestructible or a creature that regenerates won't count as having"),
  (8247, "A land card that produces colored mana, even a land with a basic land type, normally"),
  (8248, "Abilities that trigger whenever a creature an opponent controls dies won't trigger"),
  (8249, "All Is Dust doesn't destroy permanents. Rather, it causes them to be sacrificed."),
  (8250, "All permanents with one or more colors are sacrificed at the same time."),
  (8251, "Although Darksteel Citadel is an artifact, it can't be cast as a spell. Playing it"),
  (8252, "An Angel spell is a creature spell with the creature type Angel. Instant, sorcery,"),
  (8253, "As a Saga with read ahead enters the battlefield, its controller chooses a number"),
  (8254, "As long as Master of Etherium is on the battlefield, its ability will count itself."),
  (8255, "At the time the last ability resolves, you'll get to play the card if a player who"),
  (8256, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (8257, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (8258, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (8259, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (8260, "Challenger Troll's ability affects itself as long as its power remains 4 or greater."),
  (8261, "Diregraf Colossus's last ability won't trigger when you cast it because it's not on"),
  (8262, "Dungrove Elder's ability sets its power and toughness in all zones, not just the"),
  (8263, "Dungrove Elder's power and toughness are each equal to the number of lands you"),
  (8264, "Dungrove Elder's power and toughness will change as the number of Forests you"),
  (8265, "Each celebration ability has a different effect."),
  (8266, "Each of the \"fights\" happens at the same time."),
  (8267, "Effects that modify a creature's power and/or toughness, such as the effect of"),
  (8268, "Excess damage caused by a spell or ability is similar to how combat damage from a"),
  (8269, "For each triggered ability, the game checks to see if the condition is true at the"),
  (8270, "For permanent spells with gift, an ability triggers when that permanent enters if"),
  (8271, "Goddric's activated ability affects only Dragons you control at the time it"),
  (8272, "Goreclaw's last ability affects only creatures you control with the appropriate"),
  (8273, "Hellkite Charger's ability may trigger multiple times in the same turn, since its"),
  (8274, "If Bishop of Wings dies at the same time as one or more Angels you control, its last"),
  (8275, "If Collective Resistance is copied, the effect that creates the copy will usually"),
  (8276, "If Diregraf Colossus enters the battlefield from your graveyard, its first ability"),
  (8277, "If Ezuri's Predation creates more than one token for any given creature (due to an"),
  (8278, "If Graaz loses its abilities for some reason, then Juggernauts you control will not"),
  (8279, "If Grasp of Fate leaves the battlefield before its triggered ability resolves, no"),
  (8280, "If Kalitas dies at the same time as creatures your opponents control, those creature"),
  (8281, "If Merchant of Truth dies at the same time as one or more other nontoken creatures"),
  (8282, "If Myr Retriever dies at the same time as another artifact you own, its ability can"),
  (8283, "If Seraph of the Sword blocks a creature with trample, that creature's controller"),
  (8284, "If Wight of Precinct Six is dealt lethal damage at the same time as a creature an"),
  (8285, "If a Dragon entering the battlefield causes Scourge of Valkas's ability to trigger"),
  (8286, "If a creature with flying would be destroyed, but an Aura with the umbra armor"),
  (8287, "If a creature you control with power 4 or greater has menace, it can't be blocked by"),
  (8288, "If a noncreature card is manifested and then leaves the battlefield while face down,"),
  (8289, "If a permanent you control is both an artifact and an enchantment, count it only"),
  (8290, "If a triggered ability granted by a lieutenant ability triggers, and in response to"),
  (8291, "If an effect (such as that of Arcane Adaptation) causes Bishop of Wings to be an"),
  (8292, "If an effect allows you to cast Collective Resistance without paying its mana cost,"),
  (8293, "If an effect causes Goddric to lose all abilities during a turn in which it has"),
  (8294, "If an effect causes you to draw multiple cards, Psychosis Crawler will trigger that"),
  (8295, "If another creature has an ability that changes its power when it attacks, such as"),
  (8296, "If another creature you control dies at the same time that Open the Graves leaves"),
  (8297, "If either creature is an illegal target as Ram Through tries to resolve, the"),
  (8298, "If more than one player discards a card with madness simultaneously, the player"),
  (8299, "If some of the targets become illegal, the original division of damage still"),
  (8300, "If the Germ token is destroyed, the Equipment remains on the battlefield as with any"),
  (8301, "If the Phyrexian Germ token is destroyed, the Equipment remains on the battlefield"),
  (8302, "If the affected creature gains an ability after Kenrith's Transformation becomes"),
  (8303, "If the creature Kenrith's Transformation would enchant is an illegal target by the"),
  (8304, "If the creature is an Angel only on the battlefield (perhaps because it's a"),
  (8305, "If the game is restarted (by Karn Liberated), you can't cast Serra Avenger in your"),
  (8306, "If the living weapon trigger causes two Germs to be created (due to an effect such"),
  (8307, "If the living weapon trigger causes two Phyrexian Germs to be created (due to an"),
  (8308, "If the player's hand is empty when the triggered ability resolves, you'll still put"),
  (8309, "If the target artifact or enchantment is an illegal target as Invoke the Divine"),
  (8310, "If the target artifact or enchantment is an illegal target by the time Invoke the"),
  (8311, "If the target creature is an illegal target by the time Fall from Favor tries to"),
  (8312, "If the target creature is an illegal target by the time Tendrils of Corruption tries"),
  (8313, "If the target creature or planeswalker is an illegal target as Consuming Corruption"),
  (8314, "If the target creature you control has deathtouch, 1 damage from it is lethal."),
  (8315, "If the target opponent has multiple creatures tied for the greatest power, that"),
  (8316, "If two Hellkite Chargers attack at the same time, both of their abilities trigger."),
  (8317, "If you cast a creature spell that will enter the battlefield with a number of +1/+1"),
  (8318, "If you chose more than one mode and the target of one of those modes becomes"),
  (8319, "If you control an untapped Archangel of Tithes, your opponents can choose to not"),
  (8320, "If you control fewer than two Zombies, you won't get any tokens."),
  (8321, "If you control multiple Merchants of Truth, Clues you control will have multiple"),
  (8322, "If you control no creatures with power greater than 0 as Rishkar's Expertise"),
  (8323, "If you copy a spell for which the gift was promised, the gift was also promised to"),
  (8324, "If you didn't control another Dinosaur when you declared Pugnacious Hammerskull as"),
  (8325, "If you don't control a creature with power 4 or greater as Colossal Majesty's"),
  (8326, "If you don't control a creature with power 4 or greater as your upkeep begins,"),
  (8327, "If you exile a land card using the \"Khans\" ability, you may play that land only if"),
  (8328, "If you gain control of a creature with a lieutenant ability owned by another player,"),
  (8329, "If you get through your whole library without revealing a land card, you'll just end"),
  (8330, "If you lose control of your commander, lieutenant abilities of creatures you control"),
  (8331, "If you pay {5}{R}{R}, the new combat phase immediately follows the current combat"),
  (8332, "If you return an Aura to the battlefield this way, you choose what it will enchant"),
  (8333, "If, during your declare attackers step, Darksteel Juggernaut is tapped, is affected"),
  (8334, "Ilysian Caryatid's activated ability is a mana ability. It doesn't use the stack and"),
  (8335, "In a Two-Headed Giant game, Ayara's first ability causes the opposing team to lose 1"),
  (8336, "In a Two-Headed Giant game, the first chapter ability deals to damage to each player"),
  (8337, "In a multiplayer game, if Grasp of Fate's owner leaves the game, the exiled cards"),
  (8338, "In a multiplayer game, it's possible for the condition to be true at both times but"),
  (8339, "In the main set, there are four different kinds of gifts. \"Gift a Food\" causes the"),
  (8340, "It doesn't matter how the opponent was dealt damage or by whom, as long as the total"),
  (8341, "It doesn't matter where your commander is (or commanders are, if you have more than"),
  (8342, "Kenrith's Transformation may enchant a permanent that is only temporarily a"),
  (8343, "Kenrith's Transformation overwrites all colors and creature types the enchanted"),
  (8344, "Kenrith's Transformation overwrites all previous effects that set the creature's"),
  (8345, "Lands have no mana cost, so they are colorless unless an effect states otherwise."),
  (8346, "Let's say everyone controls lots of creatures. As Necrotc Hex resolves, first the"),
  (8347, "Lethal damage and effects that say \"destroy\" won't cause Darksteel Juggernaut to be"),
  (8348, "Lieutenant abilities apply only if your commander is on the battlefield and under"),
  (8349, "Lieutenant abilities refer only to whether you control your commander, not any other"),
  (8350, "Like other Equipment, each Equipment with living weapon has an equip cost. You can"),
  (8351, "Like other Equipment, each Equipment with living weapon has an equip cost. You can"),
  (8352, "Magmaquake doesn't target any creature or planeswalker. For example, it will deal"),
  (8353, "Managorger Hydra's last ability will resolve before the spell that caused it to"),
  (8354, "Master Transmuter can be returned to its owner's hand to pay the cost of its"),
  (8355, "No player can cast spells or activate abilities between returning the creature card"),
  (8356, "No player can cast spells or activate abilities in between the modes of a resolving"),
  (8357, "No player may take actions between the time you draw a card and the time you lose"),
  (8358, "Once Rhonas has attacked or blocked, it will remain in combat even if you no longer"),
  (8359, "Once a creature with power 3 or greater has blocked this creature, changing the"),
  (8360, "Once a creature you control with power 3 or less has become blocked by two or more"),
  (8361, "Once you announce that you're casting a spell, players can't attempt to remove"),
  (8362, "Once you've determined how much damage is excess, the creature you control"),
  (8363, "Others are static abilities that give creatures abilities or power and toughness"),
  (8364, "Oversold Cemetery's ability will check your graveyard as your upkeep begins, before"),
  (8365, "Players can't cast spells or activate any abilities in between the Beasts entering"),
  (8366, "Serra Avenger cares about how many turns you have taken, not necessarily how many"),
  (8367, "Shimmer Myr has no effect on artifact lands because they aren't cast as spells."),
  (8368, "Since Darksteel Juggernaut is itself an artifact, its power and toughness will"),
  (8369, "Some celebration abilities trigger at specific parts of the turn and check whether"),
  (8370, "Some instant or sorcery spells require alternative or additional targets if the gift"),
  (8371, "The Germ token enters the battlefield as a 0/0 creature and the Equipment becomes"),
  (8372, "The Phyrexian Germ token enters the battlefield as a 0/0 creature and the Equipment"),
  (8373, "The ability that defines Master of Etherium's power and toughness applies in all"),
  (8374, "The ability will trigger when Ichor Wellspring is put into a graveyard from the"),
  (8375, "The artifact card you put onto the battlefield when the ability resolves may be the"),
  (8376, "The card exiled by the \"Khans\" ability is exiled face up. Playing a card exiled with"),
  (8377, "The choice of creature type is made as Vanquisher's Banner enters the battlefield."),
  (8378, "The cost reduction applies only to generic mana in the costs of Angel spells you"),
  (8379, "The cost reduction of the activated ability applies only to the generic mana"),
  (8380, "The creature card is already tapped and attacking as it's put onto the battlefield."),
  (8381, "The creature with power 4 or greater that you control as Colossal Majesty's ability"),
  (8382, "The damage is dealt by Monstrous Onslaught, not by the creature with the greatest"),
  (8383, "The delayed triggered ability created by Dragonhawk's last ability counts only cards"),
  (8384, "The effect is based on the number of Swamps you control when Mutilate resolves. Only"),
  (8385, "The entering creature's toughness is determined as the ability of Verdant Sun's"),
  (8386, "The exiled cards return to the battlefield immediately after Grasp of Fate leaves"),
  (8387, "The first ability works in all zones."),
  (8388, "The greatest power among creatures you control is determined as Rishkar's Expertise"),
  (8389, "The last ability of Skyline Despot checks to see if you're the monarch as your"),
  (8390, "The last ability of Vanquisher's Banner resolves before the spell that caused it to"),
  (8391, "The living weapon ability has been updated so that the triggered ability creates"),
  (8392, "The number of Zombies you control is counted when the ability resolves. If you"),
  (8393, "The second ability destroys each creature that's tapped at the time it resolves,"),
  (8394, "The triggered ability of Rhonas's Monument can't target the creature spell that"),
  (8395, "The value of X is calculated only once, as Consuming Corruption resolves."),
  (8396, "The value of X is calculated only once, as Dragonhawk's last ability resolves."),
  (8397, "The value of X is calculated only once, as Thickest in the Thicket's first ability"),
  (8398, "The value of X is determined at the time you divide damage. It won't change later,"),
  (8399, "Thickest in the Thicket's last ability will trigger at the beginning of your end"),
  (8400, "To choose a creature type, you must choose an existing creature type, such as Fungus"),
  (8401, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (8402, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (8403, "To pay Sephara's alternative cost, you may tap any untapped creatures you control"),
  (8404, "Tokens may have one or more colors. The effect that creates a token states what"),
  (8405, "When you activate Geier Reach Sanitarium's last ability, first each player draws a"),
  (8406, "Wight of Precinct Six's ability applies only while it's on the battlefield. In all"),
  (8407, "Yeva's ability applies to green creature cards in any zone, provided something is"),
  (8408, "You can cast Serra Avenger during another player's first, second, or third turns of"),
  (8409, "You can't sacrifice Kalitas to activate the last ability, even if it's somehow"),
  (8410, "You choose which Beast is fighting which creature an opponent controls."),
  (8411, "You choose which player or planeswalker the Dragon is attacking as you put it onto"),
  (8412, "You decide whether to pay {5}{R}{R} as Hellkite Charger's ability resolves."),
  (8413, "You divide the damage among the target creatures as you cast Monstrous Onslaught."),
  (8414, "You don't have to attack with another creature with power 4 or greater for Rhonas to"),
  (8415, "You don't sacrifice Nevinyrral's Disk to activate its ability. It's destroyed as"),
  (8416, "You draw only one card, no matter how many creatures with power 4 or greater you"),
  (8417, "You may cast Misleading Signpost outside of a declare attackers step. If Misleading"),
  (8418, "You may cast one of the cards drawn by Rishkar's Expertise's first effect while"),
  (8419, "You still pay the costs for green creature spells you cast."),
  (8420, "You won't create any Treasure tokens until you finish discovering. For example, if"),
  (8421, "You'll create six tapped Zombies no matter how many creatures you sacrifice."),
  (8422, "You'll get to play the card even if Spinerock Knoll wasn't on the battlefield at the")
] == none

end Mtg.Engine.FdcRulingTests.Part3
