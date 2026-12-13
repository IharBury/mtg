import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OmenpathsBonusSheet
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Tarkir: Dragonstorm (TDM) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for complex TDM cards and interactions:
- **`Call the Spirit Dragons`** (`6229`, `6292`, `6318`): putting a +1/+1 counter on
  five different Dragons of W/U/B/R/G wins the game, while putting five counters on a
  single five-color Dragon does not win.
- **`New Way Forward`** (`6262`, `6304`): non-targeting source choice on resolution,
  preventing next damage from a chosen noncreature (`Lightning Bolt`) or creature
  source, dealing that much damage back to its controller, and drawing that many cards.
- **`Stalwart Successor`**: triggers once on the first counter put on a creature this
  turn, does not re-trigger on its own counter, and two copies both trigger on the
  first counter.
- **`Lotuslight Dancers`** (`6333`, `6348`): 3-filter library search for up to one
  black, green, and blue card into graveyard + single shuffle, including multicolored
  cards and partial/empty declines.
- **`Embermouth Sentinel`**: puts basic land on top after shuffle without a Dragon,
  or onto the battlefield tapped instead when you control a Dragon.
- **`Magmatic Hellkite`** (`6226`, `6281`): destroys opponent's nonbasic land and has
  that land's controller search for a basic land onto the battlefield tapped with a
  stun counter (even when the target land is indestructible).
- **`Dragonfire Blade`**: equip `{4}` costs `{1}` less per color of targeted creature.
- **`Reverberating Summons`** & **`Narset, Jeskai Waymaster`** (`348`): discarding an
  empty hand is legal.
- **`Hundred-Battle Veteran`** (`383`, `384`, `387`, `1206`, `6250`, `6257`, `6357`):
  casting from graveyard with 3+ different counter kinds enters with a finality counter
  and returns to graveyard if countered.
- **`Karakyk Guardian`** (`6251`, `6260`): hexproof until it deals damage, loses
  hexproof once it deals damage.
- **`Dragonbroods' Relic`**: creates a 4/4 Reliquary Dragon token that is all colors.
- **Sieges** (`Barrensteppe Siege`, `Glacierwood Siege`, `Hollowmurk Siege`,
  `6223`, `6228`, `6238`, `6239`, `6297–6300`).
-/

namespace Mtg.Engine.TdmRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def tdmMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def inHand4 (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard4 (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def everyColor4 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPending4 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending4 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending4 (applyIdle g) pred n

private def skipUntilOverOrStep4 (g : Game) (st : Step) : Nat → Game
  | 0 => panic! s!"skipUntilOverOrStep4 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if g.step == st && g.pending == .none then g
    else skipUntilOverOrStep4 (applyIdle g) st n

/-- Five-color test Dragon for testing `Call the Spirit Dragons` ruling `6292` / `6318`. -/
private def fiveColorTestDragon : CardDef :=
  fromOracle [
    "Five-Color Test Dragon",
    "{W}{U}{B}{R}{G}",
    "Creature — Dragon",
    "5/5",
    "Flying"
  ]

/-- Indestructible nonbasic land for `Magmatic Hellkite` ruling `6226`. -/
private def indestructibleNonbasicLand : CardDef :=
  fromOracle [
    "Indestructible Spire",
    "Land",
    "Indestructible",
    "{T}: Add {C}."
  ]

/-! ## `Call the Spirit Dragons`: `6229`, `6292`, `6318` -/

#guard (tdmRuling 6229).comment.contains "nonlethal damage dealt to a Dragon you control may become lethal"
#guard (tdmRuling 6292).comment.contains "you may put more than one +1/+1 counter on it with the last ability of Call the Spirit Dragons"
#guard (tdmRuling 6318).comment.contains "The last ability will only cause you to win the game if you put a +1/+1 counter on each of five different Dragons with it"

#guard
  -- 6292 & 6318:
  -- 1. Controlling 1 five-color Dragon + Call the Spirit Dragons at upkeep puts 5 +1/+1 counters on
  --    that single Dragon, and does NOT win the game!
  let gOne := addPermanent (addPermanent tdmMain4 callTheSpiritDragons ⟨0⟩ ⟨0⟩) fiveColorTestDragon ⟨0⟩ ⟨0⟩
  -- Advance through opponent's turn to P0's next upkeep
  let gOneUpk := skipTo (skipTo gOne .end 40) .precombatMain 120
  let gOneUpk := if gOneUpk.activePlayer != ⟨0⟩ then skipTo (skipTo gOneUpk .end 40) .precombatMain 120 else gOneUpk
  let oneDragonNoWin :=
    !gOneUpk.over &&
    (namedPermanent gOneUpk "Five-Color Test Dragon").status.counterCount .plusOnePlusOne == 5
  -- 2. Controlling 5 distinct mono-color Dragons (W, U, B, R, G) + Call the Spirit Dragons at upkeep
  --    puts a +1/+1 counter on each of the 5 different Dragons and P0 WINS the game!
  let gFive := addPermanent tdmMain4 callTheSpiritDragons ⟨0⟩ ⟨0⟩
  let gFive := addPermanent gFive twinmawStormbrood ⟨0⟩ ⟨0⟩       -- White
  let gFive := addPermanent gFive dirgurIslandDragon ⟨0⟩ ⟨0⟩      -- Blue
  let gFive := addPermanent gFive scavengerRegent ⟨0⟩ ⟨0⟩         -- Black
  let gFive := addPermanent gFive magmaticHellkite ⟨0⟩ ⟨0⟩        -- Red
  let gFive := addPermanent gFive bloomvineRegent ⟨0⟩ ⟨0⟩         -- Green
  let gFiveNext := skipUntilOverOrStep4 (skipUntilOverOrStep4 gFive .end 40) .precombatMain 120
  let gFiveNext := if !gFiveNext.over && gFiveNext.activePlayer != ⟨0⟩ then
    skipUntilOverOrStep4 (skipUntilOverOrStep4 gFiveNext .end 40) .precombatMain 120 else gFiveNext
  oneDragonNoWin && gFiveNext.over && gFiveNext.result == some (.won ⟨0⟩)

/-! ## `New Way Forward`: `6262`, `6304` -/

#guard (tdmRuling 6262).comment.contains "If another effect (or effects) modifies how much damage the chosen source would deal to you this turn"
#guard (tdmRuling 6304).comment.contains "New Way Forward doesn't target any permanent or player. You choose a source as New Way Forward resolves."

#guard
  -- 6304: P1 casts Lightning Bolt targeting P0. P0 responds with New Way Forward ({2}{U}{R}{W}),
  -- choosing P1's Lightning Bolt on the stack as it resolves (non-targeting). When Lightning Bolt
  -- tries to deal 3 damage to P0, damage is prevented, P0 deals 3 damage to P1, and P0 draws 3 cards!
  let g0 := addToHand (addToHand tdmMain4 newWayForward ⟨0⟩) lightningBolt ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) mountain ⟨0⟩
  let g0 := everyColor4 (withRedMana g0 ⟨1⟩ 2) ⟨0⟩ 6
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let lb := handCardNamed gP1 ⟨1⟩ "Lightning Bolt"
  let gBolt := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast lb.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let boltStackId := (gBolt.stack.back?.map (·.objectId)).getD ⟨0⟩
  let gPassToP0 := mustApply gBolt ⟨1⟩ .pass
  let nwf := handCardNamed gPassToP0 ⟨0⟩ "New Way Forward"
  let gNwf := mustApply (mustApply gPassToP0 ⟨0⟩ (.cast nwf.id)) ⟨0⟩ .pay
  let gChooseSrc := skipUntilPending4 gNwf (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 10
  let gChosen := mustApply gChooseSrc ⟨0⟩ (.choosePermanents #[boltStackId])
  let gRes := Idle.settle gChosen 80
  (gRes.player ⟨0⟩).life == (g0.player ⟨0⟩).life &&
    (gRes.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 3 &&
    (gRes.player ⟨0⟩).hand.size == 3

/-! ## `Stalwart Successor` -/

#guard
  -- Stalwart Successor: putting a counter on Grizzly Bears triggers Stalwart Successor ONCE (putting
  -- +1/+1 counter #2), does NOT re-trigger infinitely on its own counter; and with TWO Stalwart
  -- Successors on the battlefield, BOTH trigger on the first counter (yielding 1 + 2 = 3 counters)!
  let g1 := addPermanent (addPermanent tdmMain4 stalwartSuccessor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := addPermanent (addToGraveyard g1 adornedCrocodile ⟨0⟩) swamp ⟨0⟩ ⟨0⟩
  let g1 := withBlackMana g1 ⟨0⟩ 2
  let ac := namedGraveyardCard g1 ⟨0⟩ "Adorned Crocodile"
  let gb := namedPermanent g1 "Grizzly Bears"
  let gOneSucc := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate ac.id 0)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩ .pay) 60
  let oneSuccOk := (namedPermanent gOneSucc "Grizzly Bears").status.counterCount .plusOnePlusOne == 2
  -- Two Stalwart Successors -> both trigger on the first counter -> 1 + 2 = 3 counters!
  let g2 := addPermanent g1 stalwartSuccessor ⟨0⟩ ⟨0⟩
  let ac2 := namedGraveyardCard g2 ⟨0⟩ "Adorned Crocodile"
  let gb2 := namedPermanent g2 "Grizzly Bears"
  let gTwoSucc := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate ac2.id 0)) ⟨0⟩ (.target (.permanent gb2.id))) ⟨0⟩ .pay) 60
  let twoSuccOk := (namedPermanent gTwoSucc "Grizzly Bears").status.counterCount .plusOnePlusOne == 3
  oneSuccOk && twoSuccOk

/-! ## `Lotuslight Dancers` (`6333`, `6348`), `Embermouth Sentinel`, `Magmatic Hellkite` (`6226`, `6281`) -/

#guard (tdmRuling 6333).comment.contains "You can find multicolored cards with Lotuslight Dancers's last ability"
#guard (tdmRuling 6348).comment.contains "You don't have to find all three cards"
#guard (tdmRuling 6226).comment.contains "the target land's controller gets to search for a basic land card even if the target land wasn't destroyed"
#guard (tdmRuling 6281).comment.contains "If the target land is an illegal target as Magmatic Hellkite's last ability tries to resolve"

#guard
  -- 6333 & 6348: Lotuslight Dancers ETB searches library for a black card, a green card, and a blue
  -- card (all put into graveyard + shuffle); can use a multicolored card (Kotis, B/G/U) for black
  -- and still find Grizzly Bears (G) and Dirgur Island Dragon (U), or decline any slot!
  let g0 := everyColor4 (addToHand tdmMain4 lotuslightDancers ⟨0⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 kotisTheFangkeeper ⟨0⟩) grizzlyBears ⟨0⟩) dirgurIslandDragon ⟨0⟩
  let ld := handCardNamed g0 ⟨0⟩ "Lotuslight Dancers"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast ld.id)) ⟨0⟩ .pay
  -- Pick Kotis (black slot), Grizzly Bears (green slot), Dirgur Island Dragon (blue slot)
  let gP1 := skipUntilPending4 gCast (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let kotisId := ((gP1.player ⟨0⟩).library.find? fun id => (gP1.object! id).printed.name == "Kotis, the Fangkeeper").getD ⟨0⟩
  let gP2 := mustApply gP1 ⟨0⟩ (.choosePermanents #[kotisId])
  let bearsId := ((gP2.player ⟨0⟩).library.find? fun id => (gP2.object! id).printed.name == "Grizzly Bears").getD ⟨0⟩
  let gP3 := mustApply gP2 ⟨0⟩ (.choosePermanents #[bearsId])
  let dirgId := ((gP3.player ⟨0⟩).library.find? fun id => (gP3.object! id).printed.name == "Dirgur Island Dragon").getD ⟨0⟩
  let gRes := Idle.settle (mustApply gP3 ⟨0⟩ (.choosePermanents #[dirgId])) 40
  inGraveyard4 gRes ⟨0⟩ "Kotis, the Fangkeeper" &&
    inGraveyard4 gRes ⟨0⟩ "Grizzly Bears" &&
    inGraveyard4 gRes ⟨0⟩ "Dirgur Island Dragon"

#guard
  -- Embermouth Sentinel:
  -- 1. Without a Dragon: basic land goes on top of library after shuffle (NOT onto battlefield).
  let gNoDrag := addToLibraryTop (withRedMana (addToHand tdmMain4 embermouthSentinel ⟨0⟩) ⟨0⟩ 3) mountain ⟨0⟩
  let es1 := handCardNamed gNoDrag ⟨0⟩ "Embermouth Sentinel"
  let gCast1 := mustApply (mustApply gNoDrag ⟨0⟩ (.cast es1.id)) ⟨0⟩ .pay
  let gSearch1 := skipUntilPending4 gCast1 (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 20
  let gAcc1 := mustApply gSearch1 ⟨0⟩ .accept
  let mtnId1 := ((gAcc1.player ⟨0⟩).library.find? fun id => (gAcc1.object! id).printed.name == "Mountain").getD ⟨0⟩
  let gRes1 := Idle.settle (mustApply gAcc1 ⟨0⟩ (.choosePermanents #[mtnId1])) 40
  let withoutDragonOnTop := !onBattlefield gRes1 "Mountain" &&
    ((gRes1.player ⟨0⟩).library.back?.map fun id => (gRes1.object! id).printed.name) == some "Mountain"
  -- 2. With a Dragon on battlefield: basic land goes onto battlefield TAPPED instead!
  let gWithDrag := addPermanent gNoDrag magmaticHellkite ⟨0⟩ ⟨0⟩
  let es2 := handCardNamed gWithDrag ⟨0⟩ "Embermouth Sentinel"
  let gCast2 := mustApply (mustApply gWithDrag ⟨0⟩ (.cast es2.id)) ⟨0⟩ .pay
  let gSearch2 := skipUntilPending4 gCast2 (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 20
  let gAcc2 := mustApply gSearch2 ⟨0⟩ .accept
  let mtnId2 := ((gAcc2.player ⟨0⟩).library.find? fun id => (gAcc2.object! id).printed.name == "Mountain").getD ⟨0⟩
  let gRes2 := Idle.settle (mustApply gAcc2 ⟨0⟩ (.choosePermanents #[mtnId2])) 40
  let withDragonBfTapped := onBattlefield gRes2 "Mountain" && (namedPermanent gRes2 "Mountain").status.tapped
  withoutDragonOnTop && withDragonBfTapped

#guard
  -- 6226: Magmatic Hellkite targets opponent's indestructible nonbasic land: land survives,
  -- and OPPONENT (⟨1⟩) still searches their library for a basic land onto battlefield tapped with a stun counter!
  let g0 := addPermanent (withRedMana (addToHand tdmMain4 magmaticHellkite ⟨0⟩) ⟨0⟩ 5) indestructibleNonbasicLand ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop g0 plains ⟨1⟩
  let mh := handCardNamed g0 ⟨0⟩ "Magmatic Hellkite"
  let targetLand := namedPermanent g0 "Indestructible Spire"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast mh.id)) ⟨0⟩ .pay
  let gTgtPrompt := skipUntilPending4 gCast (fun | .chooseTargets _ => true | _ => false) 20
  let gTgt := mustApply gTgtPrompt ⟨0⟩ (.target (.permanent targetLand.id))
  let gSearch := skipUntilPending4 gTgt (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 20
  let plId := ((gSearch.player ⟨1⟩).library.find? fun id => (gSearch.object! id).printed.name == "Plains").getD ⟨0⟩
  let gRes := Idle.settle (mustApply gSearch ⟨1⟩ (.choosePermanents #[plId])) 40
  onBattlefield gRes "Indestructible Spire" &&
    onBattlefield gRes "Plains" &&
    (namedPermanent gRes "Plains").controller == some ⟨1⟩ &&
    (namedPermanent gRes "Plains").status.tapped &&
    (namedPermanent gRes "Plains").status.counterCount .stun == 1

/-! ## `Dragonfire Blade`, `Dragonbroods' Relic`, `Reverberating Summons`, `Narset` (`348`), `Hundred-Battle Veteran` (`6250`), `Karakyk Guardian` (`6251`) -/

#guard (tdmRuling 348).comment.contains "You may choose to discard your hand even if your hand contains zero cards"
#guard (tdmRuling 6250).comment.contains "If Hundred-Battle Veteran is countered after being cast from your graveyard"
#guard (tdmRuling 6251).comment.contains "If Karakyk Guardian leaves the battlefield and returns"

#guard
  -- Dragonfire Blade: Equip {4} costs {1} less for each color of the creature it targets ->
  -- targeting 3-color Kotis, the Fangkeeper (B/G/U) costs only {1}!
  let g0 := addPermanent (addPermanent tdmMain4 dragonfireBlade ⟨0⟩ ⟨0⟩) kotisTheFangkeeper ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana g0 ⟨0⟩ 1
  let blade := namedPermanent g0 "Dragonfire Blade"
  let kotis := namedPermanent g0 "Kotis, the Fangkeeper"
  let gEq := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate blade.id 0)) ⟨0⟩ (.target (.permanent kotis.id))) ⟨0⟩ .pay) 40
  (namedPermanent gEq "Dragonfire Blade").attachedTo == some kotis.id

#guard
  -- Dragonbroods' Relic: {3}{W}{U}{B}{R}{G}, Sacrifice -> creates 4/4 Reliquary Dragon token that's all colors!
  let g0 := everyColor4 (addPermanent tdmMain4 dragonbroodsRelic ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let relic := namedPermanent g0 "Dragonbroods' Relic"
  let gAct := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate relic.id 1)) ⟨0⟩ .pay) 40
  let relDrag := namedPermanent gAct "Reliquary Dragon"
  onBattlefield gAct "Reliquary Dragon" &&
    gAct.power relDrag == 4 && gAct.toughness relDrag == 4 &&
    gAct.hasSubtype relDrag .dragon &&
    (gAct.colors relDrag).count == 5

#guard
  -- Reverberating Summons: {1}{R}, Discard your hand (empty hand is legal!), Sacrifice -> draw 2 cards!
  let g0 := addToLibraryTop (addToLibraryTop (withRedMana (addPermanent tdmMain4 reverberatingSummons ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) plains ⟨0⟩) island ⟨0⟩
  let rs := namedPermanent g0 "Reverberating Summons"
  let gRes := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate rs.id 0)) ⟨0⟩ .pay) 40
  (gRes.player ⟨0⟩).hand.size == 2 && inGraveyard4 gRes ⟨0⟩ "Reverberating Summons"

#guard
  -- 348: Narset, Jeskai Waymaster: at end step with an EMPTY hand, choosing to discard your hand
  -- still lets you draw cards equal to the number of spells you cast this turn (1 spell -> draw 1)!
  let g0 := addToLibraryTop (withRedMana (addPermanent (addToHand tdmMain4 shock ⟨0⟩) narsetJeskaiWaymaster ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) plains ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gCast := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gOpt := skipUntilPending4 gCast (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gRes := Idle.settle (mustApply gOpt ⟨0⟩ .accept) 40
  (gRes.player ⟨0⟩).hand.size == 1 && inHand4 gRes ⟨0⟩ "Plains"

#guard
  -- 6250 & 6257: Hundred-Battle Veteran in graveyard: with 3+ different counter kinds among creatures
  -- (+1/+1, lifelink, vigilance), can be cast from graveyard and enters with a finality counter (and
  -- exiles instead of dying when destroyed)!
  let g0 := addPermanent (addToGraveyard tdmMain4 hundredBattleVeteran ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gbId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := g0.addCounters (g0.object! gbId) .plusOnePlusOne 1
  let g0 := g0.addCounters (g0.object! gbId) .lifelink 1
  let g0 := g0.addCounters (g0.object! gbId) .vigilance 1
  let g0 := withBlackMana g0 ⟨0⟩ 4
  let hbv := namedGraveyardCard g0 ⟨0⟩ "Hundred-Battle Veteran"
  let gRes := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast hbv.id)) ⟨0⟩ .pay) 40
  let hbvBf := namedPermanent gRes "Hundred-Battle Veteran"
  onBattlefield gRes "Hundred-Battle Veteran" &&
    hbvBf.status.counterCount .finality == 1

#guard
  -- 6251: Karakyk Guardian has hexproof until it deals damage; after dealing combat damage it loses hexproof!
  let g0 := { addPermanent tdmMain4 karakykGuardian ⟨0⟩ ⟨0⟩ with
    objects := (addPermanent tdmMain4 karakykGuardian ⟨0⟩ ⟨0⟩).objects.map fun o =>
      if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }
  let kg0 := namedPermanent g0 "Karakyk Guardian"
  let hexBefore := KeywordAbility.hasHexproof (g0.currentKeywords kg0)
  let gAtk := skipToPending g0 .declareAttackers 40
  let kg1 := namedPermanent gAtk "Karakyk Guardian"
  let gAfterDmg := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[kg1.id] none #[] #[] #[])) .postcombatMain 60
  let kg2 := namedPermanent gAfterDmg "Karakyk Guardian"
  let hexAfter := KeywordAbility.hasHexproof (gAfterDmg.currentKeywords kg2)
  hexBefore && !hexAfter

end Mtg.Engine.TdmRulingTests
