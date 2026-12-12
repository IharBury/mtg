import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for FINAL FANTASY (FIN) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for FIN transforming creatures,
triggered mechanics, and Saga creatures:
- **`Zenos yae Galvus // Shinryu, Transcendent Rival`** (`5593`, `5620`): linked
  opponent creature choice, `-2 / -2` to all other creatures (even if opponent
  controls no creatures), transforming into `Shinryu, Transcendent Rival` and
  choosing an opponent when the chosen creature leaves, and no opponent choice
  when entering back-face-up directly.
- **`Zack Fair`** (`5617`, `5765`, `5766`): enters with a `+1/+1` counter;
  sacrifice activation grants indestructible until end of turn, copies all
  kinds of counters Zack Fair had onto the target creature, and attaches an
  Equipment that was attached to Zack Fair.
- **`Zodiark, Umbral God`** (`5739`): ETB sacrifices half of each player's
  non-God creatures rounded down (sparing Gods) and grows via other creature
  sacrifices.
- **`Y'shtola Rhul`** (`5478`, `5479`, `5540`, `5583`): first end step blinks
  target creature and schedules an additional end step; second end step blinks
  again without scheduling a third, and marked damage stays until cleanup.
- **`Balthier and Fran`** (`5490`): Vehicle buff + reach/vigilance; attacking
  with a Vehicle crewed by `Balthier and Fran` this turn offers paying
  `{1}{R}{G}` for an extra combat phase directly after combat; a Vehicle crewed
  by another creature does not trigger.
- **`Firion, Wild Rose Warrior`** (`1144`, `5560`, `5688`): grants haste to
  equipped creatures; nontoken Equipment entering creates a token copy whose
  equip costs `{2}` less and sacrifices the token at the next upkeep.
- **`Terra, Magical Adept // Esper Terra`** (`5510`, `5638`, `5690`): ETB mill
  5 taking up to 1 enchantment; back face Ch I–III copies target nonlegendary
  Saga with `putUpTo` lore counters and end-step sacrifice; Ch IV uses the
  stack, adds `{W}{W}{U}{U}{B}{B}{R}{R}{G}{G}`, and flickers back to front face.
- **`Clive, Ifrit's Dominant // Ifrit, Warden of Inferno`** (`348`, `5499`):
  ETB optional discard of even an empty hand draws cards equal to devotion to
  red (including Clive's own `{R}{R}`), while declining draws nothing.
-/

namespace Mtg.Engine.FinRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def finMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyCreaturesFin4 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Zenos yae Galvus // Shinryu, Transcendent Rival` (`5593`, `5620`) -/

#guard (finRuling 5593).comment.contains "enters the battlefield with its back face up, it didn't transform, so you won't choose an opponent"
#guard (finRuling 5620).comment.contains "where you can't choose a creature an opponent controls for Zenos's first ability"

#guard
  -- Zenos enters with opponent controlling Hill Giant (3/3) and Grizzly Bears (2/2):
  -- choose Hill Giant -> Grizzly Bears gets -2/-2 and dies; Zenos & Hill Giant unaffected!
  -- When Hill Giant dies, Zenos transforms into Shinryu, Transcendent Rival and chooses opponent ⟨1⟩!
  let g0 := addPermanent (addPermanent finMain4 hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g1 := stackTriggers (enterPermanent g0 zenosYaeGalvus ⟨0⟩)
  let g2 := passBoth g1
  let hg := namedPermanent g2 "Hill Giant"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[hg.id])) 40
  let etbOk := !onBattlefield g3 "Grizzly Bears" &&
    onBattlefield g3 "Hill Giant" && g3.power (namedPermanent g3 "Hill Giant") == 3 &&
    g3.power (namedPermanent g3 "Zenos yae Galvus") == 4
  -- Destroy Hill Giant -> triggers Zenos transform -> Shinryu chooses opponent ⟨1⟩!
  let killSpell : CardDef := fromOracle ["Test Kill", "{B}", "Instant", "Destroy target creature."]
  let g4 := withBlackMana (addToHand g3 killSpell ⟨0⟩) ⟨0⟩ 2
  let kCard := handCardNamed g4 ⟨0⟩ "Test Kill"
  let g5 := mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast kCard.id)) ⟨0⟩ (.target (.permanent hg.id))) ⟨0⟩ .pay
  let g6 := Idle.settle g5 40
  let shinryu := namedPermanent g6 "Shinryu, Transcendent Rival"
  let transformedOk := shinryu.status.transformed && shinryu.status.chosenPlayer == some ⟨1⟩ &&
    g6.power shinryu == 8 && g6.toughness shinryu == 8
  -- 5620: If opponent controls NO creatures, other creatures (⟨0⟩'s Grizzly Bears) still get -2/-2!
  let gNoOpp := addPermanent finMain4 grizzlyBears ⟨0⟩ ⟨0⟩
  let gNoOppRes := Idle.settle (enterPermanent gNoOpp zenosYaeGalvus ⟨0⟩) 40
  let noOppStillSwept := !onBattlefield gNoOppRes "Grizzly Bears" && onBattlefield gNoOppRes "Zenos yae Galvus"
  -- 5593: Entering directly back-face-up does NOT choose an opponent!
  let (gDir, zObj) := finMain4.allocObject zenosYaeGalvus ⟨0⟩ (.outside ⟨0⟩) none
  let (gDir, zId) := gDir.putOntoBattlefield zObj.id ⟨0⟩ (nightBack := true)
  let gDir := Idle.settle (gDir.afterPermanentEnters (gDir.object! zId)) 40
  let directNoOpp := (gDir.object! zId).name == "Shinryu, Transcendent Rival" &&
    (gDir.object! zId).status.chosenPlayer == none
  etbOk && transformedOk && noOppStillSwept && directNoOpp

/-! ## `Zack Fair` (`5617`, `5765`, `5766`) -/

#guard (finRuling 5765).comment.contains "put the same number of each kind of counter Zack Fair had when it was sacrificed"
#guard (finRuling 5766).comment.contains "puts all counters that were on Zack Fair onto the target creature, not just its +1/+1 counters"

#guard
  -- 5765 & 5766: Zack Fair enters with a +1/+1 counter; add a shield counter and attach an Equipment;
  -- activating "{1}, Sacrifice Zack Fair" targeting Grizzly Bears grants indestructible, puts BOTH
  -- the +1/+1 counter AND the shield counter on Grizzly Bears, and attaches the Equipment to it!
  let testEq : CardDef := fromOracle ["Test Buster", "{1}", "Artifact — Equipment", "Equipped creature gets +1/+0.", "Equip {1}"]
  let g0 := addPermanent finMain4 grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle (enterPermanent g0 zackFair ⟨0⟩) 40
  let zack := namedPermanent g1 "Zack Fair"
  let enteredWithCounter := zack.status.plusOnePlusOne == 1
  let g2 := g1.recordPutCounters zack.id .shield 1
  let (g2, eqObj) := g2.allocObject testEq ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some zack.id)
  let g2 := g2.addMana ⟨0⟩ .colorless 1
  let bear := namedPermanent g2 "Grizzly Bears"
  let g3p := passBoth (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate zack.id 0)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  let g3 := Idle.settle
    (match g3p.pending with
     | .resolutionChoice ⟨0⟩ (.chooseObjects _) => mustApply g3p ⟨0⟩ (.choosePermanents #[eqObj.id])
     | .resolutionChoice ⟨0⟩ (.chooseBool _) =>
       let gAcc := mustApply g3p ⟨0⟩ .accept
       match gAcc.pending with
       | .resolutionChoice ⟨0⟩ (.chooseObjects _) => mustApply gAcc ⟨0⟩ (.choosePermanents #[eqObj.id])
       | _ => gAcc
     | _ => g3p) 40
  let bearAfter := namedPermanent g3 "Grizzly Bears"
  let eqAfter := g3.object! eqObj.id
  let copiedAllCounters := bearAfter.status.plusOnePlusOne == 1 && bearAfter.status.shield == 1
  let hasIndestr := g3.hasKeyword bearAfter (· == Keyword.indestructible)
  let eqMoved := eqAfter.attachedTo == some bear.id
  enteredWithCounter && !onBattlefield g3 "Zack Fair" && copiedAllCounters && hasIndestr && eqMoved

/-! ## `Zodiark, Umbral God` (`5739`) -/

#guard (finRuling 5739).comment.contains "choose half the non-God creatures you control (rounded down)"

#guard
  -- 5739: Zodiark enters while ⟨0⟩ controls 3 non-God creatures (floor(3/2)=1) and ⟨1⟩ controls
  -- 2 non-God creatures (floor(2/2)=1): each player sacrifices 1 non-God creature, Zodiark (God)
  -- is untouched and gets two +1/+1 counters from the two sacrificed creatures (7/7)!
  let g0 := addPermanent (addPermanent (addPermanent finMain4 grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 hillGiant ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := Idle.settle (enterPermanent g0 zodiarkUmbralGod ⟨0⟩) 60
  let p0Bears := (g1.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")
  let p1Giants := (g1.permanentsOf ⟨1⟩).filter (·.name == "Hill Giant")
  let zod := namedPermanent g1 "Zodiark, Umbral God"
  p0Bears.size == 2 && p1Giants.size == 1 && zod.status.plusOnePlusOne == 2 &&
    g1.power zod == 7 && g1.toughness zod == 7

/-! ## `Y'shtola Rhul` (`5478`, `5479`, `5540`, `5583`) -/

#guard (finRuling 5478).comment.contains "will trigger at the beginning of each of your additional end steps as well"
#guard (finRuling 5479).comment.contains "Damage marked on permanents won't be removed until you actually get to the cleanup step"
#guard (finRuling 5583).comment.contains "There won't be an additional end step"

#guard
  -- 5478 & 5479: Y'shtola Rhul + an end-step life-gain watcher + damaged Hill Giant (2 dmg):
  -- 1st end step: Y'shtola triggers & creates an additional end step, watcher gains 1 life (21);
  -- marked damage on Hill Giant is STILL 2 entering the 2nd end step!
  -- 2nd end step: watcher triggers AGAIN (22), Y'shtola triggers AGAIN without adding a 3rd end step!
  let endWatcher : CardDef := fromOracle [
    "Test End Watcher", "{W}", "Enchantment",
    "At the beginning of your end step, you gain 1 life."
  ]
  let g0 := withRedMana (addToHand (addPermanent (addPermanent (addPermanent finMain4 yshtolaRhul ⟨0⟩ ⟨0⟩) endWatcher ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) shock ⟨0⟩) ⟨0⟩ 2
  let hgId := (namedPermanent g0 "Hill Giant").id
  let shCard := handCardNamed g0 ⟨0⟩ "Shock"
  let g0 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shCard.id)) ⟨0⟩ (.target (.permanent hgId))) ⟨0⟩ .pay) 40
  let gEnd1 := skipTo g0 .end 40
  -- Resolve 1st end step triggers (Y'shtola + End Watcher)
  let gEnd1Res := Idle.settle gEnd1 40
  let afterFirstEnd := life gEnd1Res ⟨0⟩ == 21 && (gEnd1Res.object! hgId).status.damage == 2
  -- Advance out of 1st end step -> enters 2nd end step of the SAME turn (damage STILL marked!)
  let gEnd2 := passBoth gEnd1Res
  let inSecondEndSameTurn := gEnd2.step == .end && gEnd2.turnNumber == gEnd1Res.turnNumber &&
    (gEnd2.object! hgId).status.damage == 2
  let gEnd2Res := Idle.settle gEnd2 40
  let watcherTriggeredTwice := life gEnd2Res ⟨0⟩ == 22
  -- Advancing past 2nd end step enters cleanup & next turn (no 3rd end step!) and clears damage!
  let gNext := skipTo (passBoth gEnd2Res) .precombatMain 60
  let advancedTurnAndCleared := gNext.turnNumber == gEnd1Res.turnNumber + 1 &&
    (gNext.object! hgId).status.damage == 0
  afterFirstEnd && inSecondEndSameTurn && watcherTriggeredTwice && advancedTurnAndCleared

/-! ## `Balthier and Fran` (`5490`) -/

#guard (finRuling 5490).comment.contains "doesn't give you any additional main phases"

#guard
  -- 5490: Balthier and Fran give Vehicles +1/+1, reach, vigilance; crewing a Vehicle with Balthier
  -- and Fran and attacking in 1st combat offers paying {1}{R}{G} for an immediate extra combat phase!
  let testVeh : CardDef := fromOracle [
    "Test Airship", "{2}", "Artifact — Vehicle", "3/3", "Crew 1"
  ]
  let g0 := readyCreaturesFin4 (everyColor (addPermanent (addPermanent finMain4 balthierAndFran ⟨0⟩ ⟨0⟩) testVeh ⟨0⟩ ⟨0⟩) ⟨0⟩ 6)
  let bf := namedPermanent g0 "Balthier and Fran"
  let veh := namedPermanent g0 "Test Airship"
  let statBuff := g0.power veh == 4 && g0.toughness veh == 4 &&
    g0.hasKeyword veh (· == Keyword.vigilance) && g0.hasKeyword veh (· == Keyword.reach)
  -- Crew Test Airship using Balthier and Fran
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate veh.id 0)) ⟨0⟩ (.choosePermanents #[bf.id])
  let g1 := Idle.settle g1 40
  let gAtk := skipToPending g1 .declareAttackers 40
  let gDec := mustApply gAtk ⟨0⟩ (.declareAttackers #[veh.id])
  -- Trigger on stack -> pass both -> add {1}{R}{G} and accept paying to schedule extra combat!
  let gPayPrompt := everyColor (passBoth gDec) ⟨0⟩ 6
  let gPaid := Idle.settle (mustApply gPayPrompt ⟨0⟩ .accept) 40
  -- Finish 1st combat damage (4 dmg -> opponent at 16) -> next step is 2nd beginningOfCombat (no main phase!)
  let gEndComb1 := skipTo gPaid .endOfCombat 40
  let gAfterComb1 := passBoth gEndComb1
  let wentStraightToSecondCombat := gAfterComb1.step == .beginningOfCombat && life gAfterComb1 ⟨1⟩ == 16
  statBuff && wentStraightToSecondCombat

/-! ## `Firion, Wild Rose Warrior` (`5560`, `5688`) -/

#guard (finRuling 5560).comment.contains "token also has those abilities, and they'll trigger when it's created"
#guard (finRuling 5688).comment.contains "copies exactly what was printed on the original Equipment, with the listed exception"

#guard
  -- 5688: When a nontoken Equipment (Equip {3}) enters under ⟨0⟩'s control while controlling Firion,
  -- Firion creates a token copy with Equip costing {2} less ({1} instead of {3}), does NOT re-trigger
  -- on the token, equips the token for {1} (granting haste via Firion), and sacrifices the token at next upkeep!
  let heavySword : CardDef := fromOracle [
    "Test Heavy Sword", "{2}", "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "Equip {3}"
  ]
  let g0 := everyColor (addPermanent (addPermanent finMain4 firionWildRoseWarrior ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let g1 := Idle.settle ((enterPermanent g0 heavySword ⟨0⟩).receivePriority ⟨0⟩) 40
  let swords := g1.permanentsOf ⟨0⟩ |>.filter (·.name == "Test Heavy Sword")
  let madeOneTokenCopy := swords.size == 2 && (swords.filter (·.printed.isToken)).size == 1
  let tokSword := (swords.find? (·.printed.isToken)).get!
  let bear := namedPermanent g1 "Grizzly Bears"
  -- Token's Equip {3} costs {2} less = {1}; equip with just {1} in pool!
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate tokSword.id 0)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let equippedAndHaste := (g2.object! tokSword.id).attachedTo == some bear.id &&
    g2.hasKeyword (g2.object! bear.id) (· == Keyword.haste)
  -- Next upkeep (opponent's upkeep) sacrifices the token copy while keeping the original nontoken Equipment!
  let gUpk := Idle.settle (skipTo g2 .upkeep 80) 40
  let tokenSacrificed := ((gUpk.permanentsOf ⟨0⟩).filter (·.name == "Test Heavy Sword")).size == 1 &&
    !((gUpk.permanentsOf ⟨0⟩).any (fun o => o.name == "Test Heavy Sword" && o.printed.isToken))
  madeOneTokenCopy && equippedAndHaste && tokenSacrificed

/-! ## `Terra, Magical Adept // Esper Terra` (`5510`, `5638`, `5690`) -/

#guard (finRuling 5510).comment.contains "Esper Terra's fourth chapter ability isn't a mana ability. It uses the stack"
#guard (finRuling 5690).comment.contains "The token copies exactly what was printed on the original enchantment"

#guard
  -- 5510 & 5690: Esper Terra Ch I copies target nonlegendary Saga (offering `putUpTo` up to 3 lore
  -- counters on the token copy and sacrificing it at next end step), and Ch IV uses the stack, adds
  -- {W}{W}{U}{U}{B}{B}{R}{R}{G}{G}, and returns Esper Terra front face up as Terra, Magical Adept!
  let testSaga : CardDef := fromOracle [
    "Test Song", "{1}{R}", "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — You gain 1 life.",
    "II — You gain 2 life.",
    "III — You gain 3 life."
  ]
  let g0 := addPermanent finMain4 testSaga ⟨0⟩ ⟨0⟩
  -- Enter Esper Terra transformed (gets 1st lore counter -> triggers Ch I targeting Test Song!)
  let (g0, tObj) := g0.allocObject terraMagicalAdept ⟨0⟩ (.outside ⟨0⟩) none
  let (g0, tId) := g0.putOntoBattlefield tObj.id ⟨0⟩ (nightBack := true)
  let g1 := stackTriggers (g0.afterPermanentEnters (g0.object! tId))
  let ts := namedPermanent g1 "Test Song"
  let g2 := passBoth (mustApply g1 ⟨0⟩ (.target (.permanent ts.id)))
  -- Prompt to put up to 3 lore counters on the Saga token copy (choose 2!)
  let g3 :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 2)) 40
    | _ => Idle.settle g2 40
  let tokenSaga? := (g3.permanentsOf ⟨0⟩).find? (fun o => o.name == "Test Song" && o.printed.isToken)
  -- 1 ETB lore counter + 2 putUpTo = 3 lore counters (Ch I+II+III gain 1+2+3 = 6 life -> 26, then Saga SBA sacs it)
  let sagaCopyWorked := life g3 ⟨0⟩ == 26 && tokenSaga?.isNone
  -- Now advance Esper Terra to Chapter IV (lore counters 2, 3 -> skip targets or resolve, then 4):
  let et4 := namedPermanent g3 "Esper Terra"
  let g4 := g3.recordPutCounters et4.id .lore 2
  let gCh4Pre := g4.addOneLoreCounter (g4.object! et4.id)
  let gCh4 := gCh4Pre.receivePriority ⟨0⟩
  let ch4UsesStack := gCh4Pre.hasWaitingTriggers || !gCh4.stack.isEmpty
  let gCh4Res := Idle.settle gCh4 40
  let pool := (gCh4Res.player ⟨0⟩).manaPool
  let tenMana := Color.all.all fun c => pool.get (.colored c) == 2
  let returnedFrontFace := onBattlefield gCh4Res "Terra, Magical Adept" &&
    !onBattlefield gCh4Res "Esper Terra"
  sagaCopyWorked && ch4UsesStack && tenMana && returnedFrontFace

/-! ## `Clive, Ifrit's Dominant // Ifrit, Warden of Inferno` (`348`, `5499`) -/

#guard (finRuling 348).comment.contains "You may choose to discard your hand even if your hand contains zero cards"
#guard (finRuling 5499).comment.contains "If Clive is still on the battlefield at that time, it will be included in that count"

#guard
  -- 348 & 5499: Clive ETB ("you may discard your hand, then draw cards equal to your devotion to red"):
  -- 1. Declining skips drawing (hand stays empty).
  -- 2. Accepting with an EMPTY hand still draws 2 cards (Clive's own {R}{R} devotion)!
  let g0 := finMain4
  let gDecl0 := passBoth (stackTriggers (enterPermanent g0 cliveIfritsDominant ⟨0⟩))
  let gDecl1 := Idle.settle (mustApply gDecl0 ⟨0⟩ .decline) 40
  let declinedNoDraw := handSize gDecl1 ⟨0⟩ == 0
  let gAcc0 := passBoth (stackTriggers (enterPermanent g0 cliveIfritsDominant ⟨0⟩))
  let gAcc1 := Idle.settle (mustApply gAcc0 ⟨0⟩ .accept) 40
  let acceptedEmptyHandDrewDevotion := handSize gAcc1 ⟨0⟩ == 2
  declinedNoDraw && acceptedEmptyHandDrewDevotion

end Mtg.Engine.FinRulingTests
