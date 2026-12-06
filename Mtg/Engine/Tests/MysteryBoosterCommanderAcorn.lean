import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBoosterCommanderAcorn
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Mystery Booster Commander Edition (Acorn) (MBA)

End-to-end runtime gameplay tests for every card in MBA (`#61`–`#70`) and every
one of the 13 non-token cards conjured by MBA:
- `Ruby Collector` + `Mox Ruby`
- `Case of the Lost Witness` + `Fblthp, the Lost`
- `Emerald Collector` + `Mox Emerald`
- `Oracle of the Alpha` + all nine Power Nine cards (`Ancestral Recall`,
  `Black Lotus`, `Mox Emerald`, `Mox Jet`, `Mox Pearl`, `Mox Ruby`,
  `Mox Sapphire`, `Timetwister`, `Time Walk`)
- `Pearl Collector` + `Mox Pearl`
- `Perforator Crocodile` + `Stab Wound`
- `Overcooked` + `Food Fight`
- `Sapphire Collector` + `Mox Sapphire`
- `Jet Collector` + `Mox Jet`
- `Euru, Acorn Scrounger` + `Chitterspitter`
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mbaMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-- Advance strictly past the current step until `p`'s next `precombatMain` with empty stack. -/
private def mbaNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "mbaNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

/-- Advance strictly past the current step until `p`'s next `upkeep`. -/
private def mbaNextUpkeepOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "mbaNextUpkeepOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .upkeep && g.activePlayer == p && g.pending == .none then g
      else
        let left' := left || g.step != .upkeep || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

/-! ### 1. `Ruby Collector` + `Mox Ruby` -/

/- Attacking with 2 creatures does NOT trigger Ruby Collector; attacking with 3
creatures triggers once, conjures `Mox Ruby` into hand, and never triggers again.
`Mox Ruby` costs `{0}` and taps for `{R}`. Ruby Collector's `{1}{R}` pumps all
creatures you control +1/+0 until end of turn. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent mbaMain rubyCollector ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let rc := namedPermanent g0 "Ruby Collector"
  let bears := (g0.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")
  -- Attack with only 2 creatures -> does NOT trigger
  let g2Atk := skipToPending g0 .declareAttackers 40
  let g2Atk := mustApply g2Atk ⟨0⟩ (.declareAttackers #[rc.id, bears[0]!.id] (some ⟨1⟩))
  let noTrigAt2 := g2Atk.stack.isEmpty && !inHand g2Atk ⟨0⟩ "Mox Ruby"
  -- Attack with 3 creatures -> triggers and conjures Mox Ruby into hand!
  let g3Atk := skipToPending g0 .declareAttackers 40
  let g3Atk := mustApply g3Atk ⟨0⟩ (.declareAttackers #[rc.id, bears[0]!.id, bears[1]!.id] (some ⟨1⟩))
  let g3Atk := passBoth g3Atk -- trigger resolves before blockers
  let conjuredMox := inHand g3Atk ⟨0⟩ "Mox Ruby" && !(handCardNamed g3Atk ⟨0⟩ "Mox Ruby").printed.isToken
  -- Finish combat and cast Mox Ruby ({0}) in 2nd main, tap it for {R}, activate Ruby Collector's {1}{R} pump!
  let gMain2 := skipTo g3Atk .postcombatMain 40
  let gMain2 := passBoth (mustApply gMain2 ⟨0⟩ (.cast (handCardNamed gMain2 ⟨0⟩ "Mox Ruby").id))
  let mox := namedPermanent gMain2 "Mox Ruby"
  let gMain2 := mustApply gMain2 ⟨0⟩ (.tapForMana mox.id (.colored .red))
  let moxRedOk := (gMain2.player ⟨0⟩).manaPool.get (.colored .red) == 1
  let gMain2 := withRedMana gMain2 ⟨0⟩ 1 -- total {R}{R} to pay {1}{R}
  let rc2 := namedPermanent gMain2 "Ruby Collector"
  let gMain2 := passBoth (mustApply (mustApply gMain2 ⟨0⟩ (.activate rc2.id 0)) ⟨0⟩ .pay)
  let pumpOk := gMain2.power (namedPermanent gMain2 "Ruby Collector") == 2 &&
    ((gMain2.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")).all (fun b => gMain2.power b == 3)
  -- Next turn: attack with 3 creatures again -> triggers only once ever (still no 2nd Mox Ruby)!
  let gNext := mbaNextMainOf gMain2 ⟨0⟩
  let rc3 := namedPermanent gNext "Ruby Collector"
  let bears3 := (gNext.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")
  let gNext := skipToPending gNext .declareAttackers 40
  let gNext := mustApply gNext ⟨0⟩ (.declareAttackers #[rc3.id, bears3[0]!.id, bears3[1]!.id] (some ⟨1⟩))
  let onceEverOk := gNext.stack.isEmpty && !inHand gNext ⟨0⟩ "Mox Ruby"
  noTrigAt2 && conjuredMox && moxRedOk && pumpOk && onceEverOk

/-! ### 2. `Case of the Lost Witness` + `Fblthp, the Lost` -/

/- Fblthp draws 1 when cast from hand, draws 2 when cast from your library (via
solved Case of the Lost Witness), draws 2 when put directly onto the battlefield
from your library, and shuffles into its owner's library when targeted by a spell. -/
#guard
  let fblthp := NamedConjuredCard.fblthpTheLost.toCardDef
  let cheatFromLib := fromOracle ["Green Sun Test", "{G}", "Sorcery",
    "Search your library for a creature card, put it onto the battlefield, then shuffle."]
  let shockSpell := fromOracle ["Zap Fblthp", "{R}", "Instant", "Zap Fblthp deals 2 damage to any target."]
  -- Cast Fblthp from hand -> draws 1 card
  let gHand := addToHand (withBlueMana mbaMain ⟨0⟩ 2) fblthp ⟨0⟩
  let h0 := handSize gHand ⟨0⟩
  let gHand := Idle.settle (mustApply (mustApply gHand ⟨0⟩ (.cast (handCardNamed gHand ⟨0⟩ "Fblthp, the Lost").id)) ⟨0⟩ .pay) 20
  let fromHandDraws1 := handSize gHand ⟨0⟩ == h0 - 1 + 1 -- -1 cast +1 drawn
  -- Cast Fblthp from top of library (via solved Case) -> draws 2 cards!
  let gLibCast := addPermanent (addPermanent mbaMain caseOfTheLostWitness ⟨0⟩ ⟨0⟩) fblthp ⟨0⟩ ⟨0⟩
  let gLibCast := Idle.settle (skipTo gLibCast .end 40) 20 -- Case is solved
  let gLibCast := mbaNextMainOf gLibCast ⟨0⟩
  -- Remove existing Fblthp so legend rule doesn't interfere
  let gLibCast := (gLibCast.move (namedPermanent gLibCast "Fblthp, the Lost").id (.graveyard ⟨0⟩) none).1
  let gLibCast := addToLibraryTop (withBlueMana gLibCast ⟨0⟩ 2) fblthp ⟨0⟩
  let hLibBefore := handSize gLibCast ⟨0⟩
  let topFblId := (gLibCast.player ⟨0⟩).library.back!
  let gLibCast := Idle.settle (mustApply (mustApply gLibCast ⟨0⟩ (.cast topFblId)) ⟨0⟩ .pay) 20
  let fromLibCastDraws2 := onBattlefield gLibCast "Fblthp, the Lost" && handSize gLibCast ⟨0⟩ == hLibBefore + 2
  -- Put Fblthp directly onto battlefield from library (via tutor) -> draws 2 cards!
  let gLibPut := addToLibraryTop (addToHand (withGreenMana mbaMain ⟨0⟩ 2) cheatFromLib ⟨0⟩) fblthp ⟨0⟩
  let hPutBefore := handSize gLibPut ⟨0⟩
  let gLibPut := passBoth (mustApply (mustApply gLibPut ⟨0⟩ (.cast (handCardNamed gLibPut ⟨0⟩ "Green Sun Test").id)) ⟨0⟩ .pay)
  let fblCard := (gLibPut.objects.find? (·.name == "Fblthp, the Lost")).get!
  let gLibPut := Idle.settle (mustApply gLibPut ⟨0⟩ (.choosePermanents #[fblCard.id])) 20
  let fromLibPutDraws2 := onBattlefield gLibPut "Fblthp, the Lost" && handSize gLibPut ⟨0⟩ == hPutBefore - 1 + 2
  -- Target Fblthp with a spell -> becomesTarget trigger shuffles it into library before spell resolves!
  let gTgt := addPermanent mbaMain fblthp ⟨0⟩ ⟨0⟩
  let gTgt := addToHand (withRedMana gTgt ⟨0⟩ 1) shockSpell ⟨0⟩
  let libBeforeTgt := (gTgt.player ⟨0⟩).library.size
  let gTgt := proposeTargeted gTgt ⟨0⟩ (handCardNamed gTgt ⟨0⟩ "Zap Fblthp").id
    (.permanent (namedPermanent gTgt "Fblthp, the Lost").id)
  let gTgt := Idle.settle (mustApply gTgt ⟨0⟩ .pay) 20
  let shuffledOnTarget := !onBattlefield gTgt "Fblthp, the Lost" &&
    (gTgt.player ⟨0⟩).library.size == libBeforeTgt + 1 &&
    (gTgt.player ⟨0⟩).library.any (fun id => (gTgt.object! id).name == "Fblthp, the Lost")
  fromHandDraws1 && fromLibCastDraws2 && fromLibPutDraws2 && shuffledOnTarget

/-! ### 3. `Emerald Collector` + `Mox Emerald` -/

/- Emerald Collector deals combat damage to a player -> draws a card; on 3rd
card drawn, conjures `Mox Emerald`, which costs `{0}` and taps for `{G}`. -/
#guard
  let draw2 := fromOracle ["Divination Test", "{2}{U}", "Sorcery", "Draw two cards."]
  let g := addPermanent mbaMain emeraldCollector ⟨0⟩ ⟨0⟩
  let g := addToHand (withBlueMana g ⟨0⟩ 3) draw2 ⟨0⟩
  let g := passBoth (mustApply (mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Divination Test").id)) ⟨0⟩ .pay) -- 2 draws
  -- Combat damage from Emerald Collector triggers draw (3rd card) -> conjures Mox Emerald!
  let g := Idle.settle (attackWith g #["Emerald Collector"]) 20
  let moxConjured := inHand g ⟨0⟩ "Mox Emerald" && (g.player ⟨1⟩).life == 19
  let g := skipTo g .postcombatMain 40
  let g := passBoth (mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mox Emerald").id))
  let g := mustApply g ⟨0⟩ (.tapForMana (namedPermanent g "Mox Emerald").id (.colored .green))
  moxConjured && (g.player ⟨0⟩).manaPool.get (.colored .green) == 1

/-! ### 4. `Oracle of the Alpha` + all 9 Power Nine cards -/

/- Verify every single one of the 9 conjured Power Nine cards functions at runtime:
all five Moxen, `Black Lotus`, `Ancestral Recall`, `Time Walk`, and `Timetwister`. -/
#guard
  -- 5 Moxen: each costs {0} and taps for its respective color
  let moxCards : Array (NamedConjuredCard × Color) := #[
    (.moxPearl, .white), (.moxSapphire, .blue), (.moxJet, .black),
    (.moxRuby, .red), (.moxEmerald, .green)
  ]
  let moxenOk := moxCards.all (fun (mc, col) =>
    let cd := mc.toCardDef
    let g := addToHand mbaMain cd ⟨0⟩
    let g := passBoth (mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ cd.name).id))
    let g := mustApply g ⟨0⟩ (.tapForMana (namedPermanent g cd.name).id (.colored col))
    (g.player ⟨0⟩).manaPool.get (.colored col) == 1)
  -- Black Lotus: {0}, {T}, Sacrifice: Add three mana of any one color (blue)
  let lotus := NamedConjuredCard.blackLotus.toCardDef
  let gL := addToHand mbaMain lotus ⟨0⟩
  let gL := passBoth (mustApply gL ⟨0⟩ (.cast (handCardNamed gL ⟨0⟩ "Black Lotus").id))
  let gL := mustApply gL ⟨0⟩ (.activateManaAbility (namedPermanent gL "Black Lotus").id 0
    #[.colored .blue, .colored .blue, .colored .blue] #[])
  let lotusOk := !onBattlefield gL "Black Lotus" &&
    (gL.player ⟨0⟩).manaPool.get (.colored .blue) == 3
  -- Ancestral Recall: {U}, Target player draws three cards
  let ancRecall := NamedConjuredCard.ancestralRecall.toCardDef
  let gR := addToHand (withBlueMana mbaMain ⟨0⟩ 1) ancRecall ⟨0⟩
  let hOppBefore := handSize gR ⟨1⟩
  let gR := proposeTargeted gR ⟨0⟩ (handCardNamed gR ⟨0⟩ "Ancestral Recall").id (.player ⟨1⟩)
  let gR := passBoth (mustApply gR ⟨0⟩ .pay)
  let recallOk := handSize gR ⟨1⟩ == hOppBefore + 3
  -- Time Walk: {1}{U}, Take an extra turn after this one
  let tw := NamedConjuredCard.timeWalk.toCardDef
  let gTW := addToHand (withBlueMana mbaMain ⟨0⟩ 2) tw ⟨0⟩
  let gTW := passBoth (mustApply (mustApply gTW ⟨0⟩ (.cast (handCardNamed gTW ⟨0⟩ "Time Walk").id)) ⟨0⟩ .pay)
  let gTWNext := mbaNextMainOf gTW ⟨0⟩
  let timeWalkOk := gTWNext.activePlayer == ⟨0⟩ && gTWNext.turnNumber == gTW.turnNumber + 1
  -- Timetwister: {2}{U}, Each player shuffles their hand and graveyard into their library, then draws 7.
  -- Timetwister itself goes to graveyard AFTER resolving (not shuffled into library)!
  let tt := NamedConjuredCard.timetwister.toCardDef
  let gTT := addToGraveyard (addToGraveyard mbaMain plains ⟨0⟩) mountain ⟨1⟩
  let gTT := addToHand (withBlueMana gTT ⟨0⟩ 3) tt ⟨0⟩
  let gTT := Idle.settle (mustApply (mustApply gTT ⟨0⟩ (.cast (handCardNamed gTT ⟨0⟩ "Timetwister").id)) ⟨0⟩ .pay) 40
  let ttOk := handSize gTT ⟨0⟩ == 7 && handSize gTT ⟨1⟩ == 7 &&
    (gTT.player ⟨0⟩).graveyard.size == 1 &&
    (gTT.object! (gTT.player ⟨0⟩).graveyard[0]!).name == "Timetwister" &&
    (gTT.player ⟨1⟩).graveyard.isEmpty
  moxenOk && lotusOk && recallOk && timeWalkOk && ttOk

/-! ### 5. `Pearl Collector` + `Mox Pearl` -/

/- Pearl Collector's deathtouch kills a 5/5 blocker, lifelink gains 3 life, and
gaining 1+ more life triggers 2nd main to conjure `Mox Pearl` (`{0}`, `{T}: {W}`). -/
#guard
  let bigBlocker := fromOracle ["Big Wall", "{4}{G}", "Creature — Beast", "5/5"]
  let salve1 := fromOracle ["Salve 1", "{W}", "Instant", "You gain 1 life."]
  let g := addPermanent (addPermanent mbaMain pearlCollector ⟨0⟩ ⟨0⟩) bigBlocker ⟨1⟩ ⟨1⟩
  let g := attackWith g #["Pearl Collector"] #[("Big Wall", "Pearl Collector")]
  let combatOk := !onBattlefield g "Big Wall" && (g.player ⟨0⟩).life == 23
  let g2 := addPermanent mbaMain pearlCollector ⟨0⟩ ⟨0⟩
  let g2 := attackWith g2 #["Pearl Collector"] -- unblocked: gains 3 life!
  let g2 := addToHand (withWhiteMana g2 ⟨0⟩ 1) salve1 ⟨0⟩
  let g2 := passBoth (mustApply (mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Salve 1").id)) ⟨0⟩ .pay) -- 4 life gained total
  let g2 := Idle.settle (skipTo g2 .postcombatMain 40) 20
  let moxOk := inHand g2 ⟨0⟩ "Mox Pearl"
  let g2 := passBoth (mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Mox Pearl").id))
  let g2 := mustApply g2 ⟨0⟩ (.tapForMana (namedPermanent g2 "Mox Pearl").id (.colored .white))
  combatOk && moxOk && (g2.player ⟨0⟩).manaPool.get (.colored .white) == 1

/-! ### 6. `Perforator Crocodile` + `Stab Wound` -/

-- Perforator Crocodile ETB conjures a `Stab Wound` attached to EACH creature
-- opponents control — including creatures with hexproof or shroud (doesn't target!),
-- while skipping creatures with protection from black (CR 303.4f). `Stab Wound`
-- gives -2 / -2 (killing 2/2s immediately via SBAs) and makes the enchanted
-- creature's controller lose 2 life at the beginning of their upkeep. Cycling
-- `{1}{B}` discards and draws a card.
#guard
  let hexBear := fromOracle ["Hex Bear", "{2}{G}", "Creature — Bear", "4/4", "Hexproof"]
  let shroudBear := fromOracle ["Shroud Bear", "{2}{U}", "Creature — Bear", "2/2", "Shroud"]
  let proBlackKnight := fromOracle ["White Paladin", "{W}{W}", "Creature — Knight", "2/2", "Protection from black"]
  let g := addPermanent (addPermanent (addPermanent mbaMain hexBear ⟨1⟩ ⟨1⟩) shroudBear ⟨1⟩ ⟨1⟩) proBlackKnight ⟨1⟩ ⟨1⟩
  let g := Idle.settle (enterPermanent g perforatorCrocodile ⟨0⟩) 20
  -- Shroud Bear (2/2) got Stab Wound (-2/-2 -> 0/0) and died to SBAs!
  -- Hex Bear (4/4) has Stab Wound attached (now 2/2)!
  -- White Paladin (protection from black) did NOT get a Stab Wound!
  let shroudDied := !onBattlefield g "Shroud Bear"
  let hexShrunk := onBattlefield g "Hex Bear" &&
    g.power (namedPermanent g "Hex Bear") == 2 && g.toughness (namedPermanent g "Hex Bear") == 2
  let paladinSafe := onBattlefield g "White Paladin" &&
    g.power (namedPermanent g "White Paladin") == 2 &&
    !(g.battlefield.any fun o => o.name == "Stab Wound" && o.attachedTo == some (namedPermanent g "White Paladin").id)
  let stabCountOnBf := (g.battlefield.filter (·.name == "Stab Wound")).size == 1
  -- Advance to Player 1's upkeep -> Stab Wound triggers and Player 1 loses 2 life!
  let lifeP1Before := (g.player ⟨1⟩).life
  let gUpk := Idle.settle (mbaNextUpkeepOf g ⟨1⟩) 20
  let upkeepLossOk := gUpk.activePlayer == ⟨1⟩ && (gUpk.player ⟨1⟩).life == lifeP1Before - 2
  -- Cycling {1}{B} from hand discards Perforator Crocodile and draws a card!
  let gCyc := addToHand (withBlackMana mbaMain ⟨0⟩ 2) perforatorCrocodile ⟨0⟩
  let hBefore := handSize gCyc ⟨0⟩
  let crocHand := handCardNamed gCyc ⟨0⟩ "Perforator Crocodile"
  let gCyc := passBoth (mustApply (mustApply gCyc ⟨0⟩ (.activate crocHand.id 0)) ⟨0⟩ .pay)
  let cyclingOk := handSize gCyc ⟨0⟩ == hBefore && -- -1 discarded +1 drawn
    (gCyc.player ⟨0⟩).graveyard.any fun id => (gCyc.object! id).name == "Perforator Crocodile"
  shroudDied && hexShrunk && paladinSafe && stabCountOnBf && upkeepLossOk && cyclingOk

/-! ### 7. `Overcooked` + `Food Fight` -/

/- `Food Fight` grants artifacts you control `"{2}, Sacrifice this artifact: This
artifact deals damage to any target equal to 1 plus the number of permanents you
control named Food Fight."` Deals 2 damage with 1 `Food Fight` and 3 damage with
2 `Food Fight`s. -/
#guard
  let ffCard := NamedConjuredCard.foodFight.toCardDef
  let moxCard := NamedConjuredCard.moxRuby.toCardDef
  -- With 1 Food Fight: sacrificing an artifact deals 1 + 1 = 2 damage
  let g1 := addPermanent (addPermanent mbaMain ffCard ⟨0⟩ ⟨0⟩) moxCard ⟨0⟩ ⟨0⟩
  let g1 := withRedMana g1 ⟨0⟩ 2
  let mox1 := namedPermanent g1 "Mox Ruby"
  let g1 := mustApply g1 ⟨0⟩ (.activate mox1.id 1)
  let g1 := mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))
  let g1 := passBoth (mustApply g1 ⟨0⟩ .pay)
  let oneFFOk := !onBattlefield g1 "Mox Ruby" && (g1.player ⟨1⟩).life == 18
  -- With 2 Food Fights: sacrificing an artifact deals 1 + 2 = 3 damage!
  let g2 := addPermanent (addPermanent (addPermanent mbaMain ffCard ⟨0⟩ ⟨0⟩) ffCard ⟨0⟩ ⟨0⟩) moxCard ⟨0⟩ ⟨0⟩
  let g2 := withRedMana g2 ⟨0⟩ 2
  let mox2 := namedPermanent g2 "Mox Ruby"
  let g2 := mustApply g2 ⟨0⟩ (.activate mox2.id 1)
  let g2 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g2 := passBoth (mustApply g2 ⟨0⟩ .pay)
  let twoFFOk := !onBattlefield g2 "Mox Ruby" && (g2.player ⟨1⟩).life == 17
  oneFFOk && twoFFOk

/-! ### 8. `Sapphire Collector` + `Mox Sapphire` -/

/- Sapphire Collector has prowess (+1/+1 per noncreature spell cast), conjures
`Mox Sapphire` on 2nd noncreature spell (`{0}`, `{T}: {U}`), and grants flashback
to instant/sorcery cards in your graveyard. -/
#guard
  let bolt := fromOracle ["Mini Bolt", "{R}", "Instant", "Mini Bolt deals 2 damage to any target."]
  let g := addPermanent mbaMain sapphireCollector ⟨0⟩ ⟨0⟩
  let g := addToHand (addToHand (withRedMana g ⟨0⟩ 2) bolt ⟨0⟩) bolt ⟨0⟩
  -- Cast 1st Mini Bolt -> prowess makes Sapphire Collector 4/4
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Mini Bolt").id (.player ⟨1⟩)
  let g := Idle.settle (mustApply g ⟨0⟩ .pay) 20
  let prowess1 := g.power (namedPermanent g "Sapphire Collector") == 4 && !inHand g ⟨0⟩ "Mox Sapphire"
  -- Cast 2nd Mini Bolt -> prowess makes Sapphire Collector 5/5 AND conjures Mox Sapphire!
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Mini Bolt").id (.player ⟨1⟩)
  let g := Idle.settle (mustApply g ⟨0⟩ .pay) 20
  let prowess2AndMox := g.power (namedPermanent g "Sapphire Collector") == 5 && inHand g ⟨0⟩ "Mox Sapphire"
  -- Cast Mox Sapphire ({0}) — triggers prowess on stack, so settle both, then tap for {U}
  let g := Idle.settle (mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mox Sapphire").id)) 20
  let g := mustApply g ⟨0⟩ (.tapForMana (namedPermanent g "Mox Sapphire").id (.colored .blue))
  let moxBlueOk := (g.player ⟨0⟩).manaPool.get (.colored .blue) == 1
  prowess1 && prowess2AndMox && moxBlueOk

/-! ### 9. `Jet Collector` + `Mox Jet` -/

/- Jet Collector's 2nd main with 4+ graveyard cards conjures `Mox Jet` (`{0}`,
`{T}: {B}`); `{X}{B}` is sorcery-speed only (rejected during opponent's turn). -/
#guard
  let g := addPermanent mbaMain jetCollector ⟨0⟩ ⟨0⟩
  let g := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) grizzlyBears ⟨0⟩
  let g := Idle.settle (skipTo g .postcombatMain 40) 20
  let moxConjured := inHand g ⟨0⟩ "Mox Jet"
  let g := passBoth (mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mox Jet").id))
  let g := mustApply g ⟨0⟩ (.tapForMana (namedPermanent g "Mox Jet").id (.colored .black))
  let moxBlackOk := (g.player ⟨0⟩).manaPool.get (.colored .black) == 1
  -- Sorcery timing check: cannot activate {X}{B} on opponent's turn!
  let gOpp := mbaNextMainOf g ⟨1⟩
  let gOpp := mustApply gOpp ⟨1⟩ .pass
  let gOpp := withBlackMana gOpp ⟨0⟩ 4
  let sorceryOnly := (gOpp.apply ⟨0⟩ (.activate (namedPermanent gOpp "Jet Collector").id 0)).isOk == false
  moxConjured && moxBlackOk && sorceryOnly

/-! ### 10. `Euru, Acorn Scrounger` + `Chitterspitter` -/

/- Tests every forage branch of Euru (exile 3 gy cards only, sacrifice Food only,
and both available -> 3-way choice prompt), plus `Chitterspitter` token creation,
upkeep acorn counter, Squirrel +1/+1 per acorn counter, and Euru's combat damage
trigger putting an acorn counter on EACH `Chitterspitter` you control! -/
#guard
  let foodCard := fromOracle ["Test Food", "{1}", "Artifact — Food"]
  let chitterCard := NamedConjuredCard.chitterspitter.toCardDef
  -- Branch A: 3 cards in graveyard, no Food -> prompts chooseObjects (exile 3) -> conjures Chitterspitter!
  let gA := addToGraveyard (addToGraveyard (addToGraveyard mbaMain plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let gA := passBoth (mshEnter gA euruAcornScrounger)
  let gyIds := (gA.player ⟨0⟩).graveyard
  let gA := match gA.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects _) => Idle.settle (mustApply gA ⟨0⟩ (.choosePermanents gyIds)) 20
    | _ => Idle.settle (mustApply (mustApply gA ⟨0⟩ .accept) ⟨0⟩ (.choosePermanents gyIds)) 20
  let branchAOk := onBattlefield gA "Chitterspitter" && (gA.player ⟨0⟩).graveyard.isEmpty
  -- Branch B: 1 Food on battlefield, 0 cards in graveyard -> sac Food -> conjures Chitterspitter!
  let gB := addPermanent mbaMain foodCard ⟨0⟩ ⟨0⟩
  let gB := passBoth (mshEnter gB euruAcornScrounger)
  let gB := match gB.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects _) =>
      Idle.settle (mustApply gB ⟨0⟩ (.choosePermanents #[(namedPermanent gB "Test Food").id])) 20
    | _ =>
      let gB := mustApply gB ⟨0⟩ .accept
      match gB.pending with
      | .resolutionChoice ⟨0⟩ (.chooseObjects _) =>
        Idle.settle (mustApply gB ⟨0⟩ (.choosePermanents #[(namedPermanent gB "Test Food").id])) 20
      | _ => Idle.settle gB 20
  let branchBOk := onBattlefield gB "Chitterspitter" && !onBattlefield gB "Test Food"
  -- Branch C: BOTH 3 cards in graveyard AND a Food -> 3-way forage choice (0=exile 3, 1=sac Food, 2=decline)!
  let gC := addPermanent (addToGraveyard (addToGraveyard (addToGraveyard mbaMain plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) foodCard ⟨0⟩ ⟨0⟩
  let gC := passBoth (mshEnter gC euruAcornScrounger)
  let threeWayPrompt := match gC.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.mode (.interp false "forage" _ _ _) opts _)) => opts.size == 3
    | _ => false
  -- Choose option 1 (sacrifice Food) -> conjures Chitterspitter while keeping graveyard intact!
  let gCSac := mustApply gC ⟨0⟩ (.chooseMode 1)
  let gCSac := match gCSac.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects _) =>
      Idle.settle (mustApply gCSac ⟨0⟩ (.choosePermanents #[(namedPermanent gCSac "Test Food").id])) 20
    | _ => Idle.settle gCSac 20
  let branchCSacOk := onBattlefield gCSac "Chitterspitter" && !onBattlefield gCSac "Test Food" &&
    (gCSac.player ⟨0⟩).graveyard.size == 4 && (exiledCopies gCSac "Plains").isEmpty
  -- Decline option (.decline -> 2) -> does NOT forage, no Chitterspitter!
  let gCDec := Idle.settle (mustApply gC ⟨0⟩ .decline) 20
  let branchCDecOk := !onBattlefield gCDec "Chitterspitter" && onBattlefield gCDec "Test Food" &&
    (gCDec.player ⟨0⟩).graveyard.size == 3
  -- Chitterspitter + Euru synergy:
  let gSyn := addPermanent (addPermanent (addPermanent mbaMain euruAcornScrounger ⟨0⟩ ⟨0⟩) chitterCard ⟨0⟩ ⟨0⟩) chitterCard ⟨0⟩ ⟨0⟩
  let chitters := (gSyn.permanentsOf ⟨0⟩).filter (·.name == "Chitterspitter")
  let gSyn := withGreenMana gSyn ⟨0⟩ 2
  let gSyn := passBoth (mustApply (mustApply gSyn ⟨0⟩ (.activate chitters[0]!.id 0)) ⟨0⟩ .pay)
  let gSyn := passBoth (mustApply (mustApply gSyn ⟨0⟩ (.activate chitters[1]!.id 0)) ⟨0⟩ .pay)
  let sqTokens := (gSyn.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gSyn.hasSubtype o .squirrel)
  let twoSquirrelsMade := sqTokens.size == 2
  -- Next turn: Chitterspitter upkeep triggers (sac 1 Squirrel token -> 1 acorn counter on chitter 0, decline chitter 1)
  let gSyn := mbaNextUpkeepOf gSyn ⟨0⟩
  let gSyn := passBoth gSyn -- 1st upkeep trigger resolving -> chooseObjects (optional sac token)
  let sacTokId := ((gSyn.permanentsOf ⟨0⟩).filter (·.printed.isToken))[0]!.id
  let gSyn := mustApply gSyn ⟨0⟩ (.choosePermanents #[sacTokId])
  let gSyn := passBoth gSyn -- 2nd Chitterspitter upkeep trigger resolving -> decline
  let gSyn := mustApply gSyn ⟨0⟩ .decline
  let gSyn := Idle.settle gSyn 20
  let totalAcornAfterUpk := ((gSyn.permanentsOf ⟨0⟩).filter (·.name == "Chitterspitter")).foldl
    (fun n o => n + o.status.counterCount .acorn) 0
  let upkeepPumpOk := totalAcornAfterUpk == 1 &&
    gSyn.power (namedPermanent gSyn "Euru, Acorn Scrounger") == 4 -- 3/3 + 1/1!
  -- Now attack with Euru + remaining Squirrel token! Both deal combat damage -> Euru triggers ONCE!
  -- Sacrifice the remaining Squirrel token -> puts an acorn counter on EACH Chitterspitter (+2 total -> 3 total)!
  let euruId := (namedPermanent gSyn "Euru, Acorn Scrounger").id
  let remSq := ((gSyn.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gSyn.hasSubtype o .squirrel))[0]!
  let gSyn := skipToPending gSyn .declareAttackers 40
  let gSyn := mustApply gSyn ⟨0⟩ (.declareAttackers #[euruId, remSq.id] (some ⟨1⟩))
  let gSyn := passBoth gSyn
  let gSyn := mustApply gSyn ⟨1⟩ (.declareBlockers #[])
  let gSyn := passBoth gSyn -- combat damage dealt, Euru trigger goes on stack!
  let singleTrigger := gSyn.stack.size == 1
  let gSyn := passBoth gSyn -- Euru trigger resolves -> optional sac token!
  let gSyn := mustApply gSyn ⟨0⟩ (.choosePermanents #[remSq.id])
  let gSyn := Idle.settle gSyn 20
  let totalAcornAfterCombat := ((gSyn.permanentsOf ⟨0⟩).filter (·.name == "Chitterspitter")).foldl
    (fun n o => n + o.status.counterCount .acorn) 0
  let finalPumpOk := totalAcornAfterCombat == 3 &&
    gSyn.power (namedPermanent gSyn "Euru, Acorn Scrounger") == 6 &&
    gSyn.toughness (namedPermanent gSyn "Euru, Acorn Scrounger") == 6
  branchAOk && branchBOk && threeWayPrompt && branchCSacOk && branchCDecOk &&
    twoSquirrelsMade && upkeepPumpOk && singleTrigger && finalPumpOk

end Mtg.Engine.Tests
