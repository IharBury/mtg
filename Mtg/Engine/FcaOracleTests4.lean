import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for FINAL FANTASY: Through the Ages (FCA) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for command-zone Eminence,
random-opponent / planeswalker damage, graveyard/death pings, combat/main-phase
triggers, non-mana triggered mana production, stadium win counters, stack bounce,
and noncreature cast locks:
- **`Inalla, Archmage Ritualist`** (`6096`, `6098`, `6115`, `6117`, `6140`,
  `6159`, `6163`, `6164`, `6176`): Eminence triggers from command zone and
  battlefield (and on simultaneous ETB with other Wizards); moving battlefield →
  command zone before resolution cancels the intervening-if (CR 400.7); LKI copy
  when the Wizard leaves first; legendary copy triggers before legend rule; copy
  takes copiable values only; `{1}` payable once; token has haste and exiles at
  end step; last ability taps summoning-sick Wizards including Inalla.
- **`Vial Smasher the Fierce`** (`6158`, `6171`, `6172`, `6173`): triggers on
  first spell each turn including opponent's turn; random opponent then choice
  of opponent or their planeswalker with no priority window; countered spell
  uses LKI mana value; Vial Smasher itself / sacrificed as cast cost does not
  trigger.
- **`Syr Konrad, the Grim`** (`6114`, `6126`): simultaneous death with other
  creatures triggers for each; mill/discard/exile-from-graveyard trigger;
  Two-Headed Giant deals 1 damage twice.
- **`Tymna the Weaver`** (`6103`, `6111`, `6187`): pay exact X life or none;
  departed damaged opponent still counted; triggers in extra postcombat main
  phases.
- **`Carpet of Flowers`** (`6149`, `6162`): uses stack (not a mana ability),
  computes X on resolution, allows postcombat trigger if declined or 0 Islands
  in precombat main, and blocks second trigger once mana was added.
- **`Strixhaven Stadium`** (`6078`, `6113`, `6129`, `6152`): `{T}: Add {C}` + 1
  point counter (and 3 `{C}` + 1 counter with Nyxbloom), multiple combat damage
  triggers, 10th counter from `{T}` alone does not cause loss, 10+ on combat
  damage trigger removes all point counters and makes that opponent lose.
- **`Venser, Shaper Savant` & `Dovin's Veto`** (`6081`, `6097`, `6099`, `6105`):
  Venser bounces uncounterable Dovin's Veto, exiles flashback spells, and
  eliminates spell copies; countering Dovin's Veto still resolves extra effects.
- **`Ranger-Captain of Eos`** (`6192`): blocks opponents' noncreature spells
  while still allowing creature spells; opponents may respond and stacked spells
  are unaffected.
-/

namespace Mtg.Engine.FcaRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def fcaMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFca4 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFca4 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Inalla, Archmage Ritualist` (`6096`, `6098`, `6115`, `6117`, `6140`, `6159`, `6163`, `6164`, `6176`) -/

#guard (fcaRuling 6096).comment.contains "enters the battlefield at the same time as other Wizards you control"
#guard (fcaRuling 6098).comment.contains "triggered abilities it has will trigger if appropriate before the \"legend rule\""
#guard (fcaRuling 6115).comment.contains "copied creature was copying something else, the token enters the battlefield as whatever that permanent was copying"
#guard (fcaRuling 6117).comment.contains "already left the battlefield by the time the ability resolves, you can still pay {1}"
#guard (fcaRuling 6140).comment.contains "commander is on the battlefield and its eminence ability triggers, but it's put into the command zone before that ability resolves"
#guard (fcaRuling 6159).comment.contains "doesn't copy whether that creature was tapped or untapped, whether it had any counters on it"
#guard (fcaRuling 6163).comment.contains "must be on the battlefield or in the command zone as the trigger event occurs and also as the triggered ability resolves"
#guard (fcaRuling 6164).comment.contains "tap any untapped Wizards you control, including ones you haven't controlled continuously"
#guard (fcaRuling 6176).comment.contains "pay {1} only once each time Inalla's first ability resolves"

#guard
  -- 6163 / 6117 / 6159 / 6176 / 6164:
  -- (a) With Inalla in the command zone, casting a Wizard (with a counter/ETB) triggers Eminence;
  --     even if the Wizard is killed before Eminence resolves (6117), paying {1} (at most once, 6176)
  --     creates a hasty token copy with printed values only (no counters, 6159) that exiles at end step.
  -- (b) On battlefield, Inalla's last ability taps 5 summoning-sick Wizards including Inalla itself (6164).
  let wizDef := fromOracle [
    "Counter Wizard",
    "{1}{U}",
    "Creature — Human Wizard",
    "2/2",
    "When this creature enters, you gain 2 life."
  ]
  let (g0, _) := fcaMain4.allocObject inallaArchmageRitualist ⟨0⟩ .command none (isCommander := true)
  let g0 := everyColor (addToHand (addToHand g0 wizDef ⟨0⟩) lightningBolt ⟨1⟩) ⟨0⟩ 6
  let g0 := withRedMana g0 ⟨1⟩ 2
  let wH := handCardNamed g0 ⟨0⟩ "Counter Wizard"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast wH.id)) ⟨0⟩ .pay)
  -- Put a +1/+1 counter on Counter Wizard and kill it with Lightning Bolt before Inalla's Eminence resolves (6117, 6159)!
  let wizBf := namedPermanent g1 "Counter Wizard"
  let g1 := g1.recordPutCounters wizBf.id .plusOnePlusOne 1
  let g1 := if g1.pending == .chooseTriggerToStack ⟨0⟩ then applyIdle g1 else g1
  -- Pass priority to opp to Bolt Counter Wizard while Eminence is on stack!
  let gP1 := mustApply g1 ⟨0⟩ .pass
  let boltH := handCardNamed gP1 ⟨1⟩ "Lightning Bolt"
  let gBolted := passBoth (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast boltH.id)) ⟨1⟩ (.target (.permanent wizBf.id))) ⟨1⟩ .pay)
  -- Counter Wizard died! Resolve pending triggers; accept paying {1} for Inalla's Eminence!
  let rec resolveInalla (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .resolutionChoice ⟨0⟩ (.chooseBool ..) => resolveInalla (mustApply g ⟨0⟩ .accept) n
      | .chooseTriggerToStack _ => resolveInalla (applyIdle g) n
      | .none =>
        if g.stack.isEmpty then g
        else resolveInalla (passBoth g) n
      | _ => resolveInalla (applyIdle g) n
  let gAfter := resolveInalla gBolted 20
  let tok? := gAfter.battlefield.find? fun o => o.name == "Counter Wizard" && o.printed.isToken
  let tokOk := tok?.any fun t =>
    gAfter.hasHaste t && t.status.counters.count .plusOnePlusOne == 0
  -- Exactly 1 token created (6176) and both original & token ETB gained 2+2 = 4 life (20 -> 24)!
  let oneTokAndLife := (gAfter.battlefield.filter (·.name == "Counter Wizard")).size == 1 && (gAfter.player ⟨0⟩).life == 24
  -- At end step, token is exiled!
  let gEnd := Idle.settle (skipTo gAfter .end 80) 40
  let tokExiled := !onBattlefield gEnd "Counter Wizard"
  -- (b) Tapping 5 summoning-sick Wizards including Inalla itself (6164):
  let gTap0 := addPermanent fcaMain4 inallaArchmageRitualist ⟨0⟩ ⟨0⟩
  let gTap0 := (List.range 4).foldl (fun acc _ => addPermanent acc wizDef ⟨0⟩ ⟨0⟩) gTap0
  let inallaBf := namedPermanent gTap0 "Inalla, Archmage Ritualist"
  let wizIds := (gTap0.permanentsOf ⟨0⟩).filter (fun o => gTap0.hasSubtype o .wizard) |>.map (·.id)
  let gTap1 := mustApply gTap0 ⟨0⟩ (.activate inallaBf.id 0)
  let gTap2 := mustApply gTap1 ⟨0⟩ (.target (.player ⟨1⟩))
  let gTap3 := Idle.settle (mustApply gTap2 ⟨0⟩ (.choosePermanents wizIds)) 40
  let oppLost7 := (gTap3.player ⟨1⟩).life == 13
  tokOk && oneTokAndLife && tokExiled && oppLost7

#guard
  -- 6140 / 6098 / 6096:
  -- (a) CR 400.7 (6140): Inalla on battlefield triggers Eminence, then Inalla moves to command zone
  --     before Eminence resolves -> intervening-if fails, NO prompt / NO token created!
  -- (b) Legend rule (6098): copying a legendary Wizard with ETB triggers its ETB before legend rule removes one!
  let legWiz := fromOracle [
    "Legend Wizard",
    "{1}{U}",
    "Legendary Creature — Human Wizard",
    "2/2",
    "When this creature enters, you gain 3 life."
  ]
  -- (a) Battlefield -> command zone fizzles Eminence (6140):
  let (g0, inallaBf) := fcaMain4.allocObject inallaArchmageRitualist ⟨0⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  let g0 := everyColor (addToHand g0 legWiz ⟨0⟩) ⟨0⟩ 6
  let lwH := handCardNamed g0 ⟨0⟩ "Legend Wizard"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast lwH.id)) ⟨0⟩ .pay)
  -- Move Inalla from battlefield to command zone BEFORE Eminence resolves!
  let (gMoved, _) := g1.move inallaBf.id .command none
  let gMovedRes := Idle.settle gMoved 40
  -- Original Legend Wizard triggered once (+3 life -> 23), Eminence did nothing (NOT 26 life, no token!).
  let fizzledOnZoneChange := (gMovedRes.player ⟨0⟩).life == 23 &&
    (gMovedRes.battlefield.filter (·.name == "Legend Wizard")).size == 1
  -- (b) With Inalla staying in command zone, copying Legend Wizard triggers its ETB (+3 more life -> 26)
  --     even though legend rule puts one copy into the graveyard (6098)!
  let (gL0, _) := fcaMain4.allocObject inallaArchmageRitualist ⟨0⟩ .command none (isCommander := true)
  let gL0 := everyColor (addToHand gL0 legWiz ⟨0⟩) ⟨0⟩ 6
  let lwH2 := handCardNamed gL0 ⟨0⟩ "Legend Wizard"
  let gL1 := passBoth (mustApply (mustApply gL0 ⟨0⟩ (.cast lwH2.id)) ⟨0⟩ .pay)
  let rec acceptInalla (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .resolutionChoice ⟨0⟩ (.chooseBool ..) => acceptInalla (mustApply g ⟨0⟩ .accept) n
      | .none => if g.stack.isEmpty then g else acceptInalla (passBoth g) n
      | _ => acceptInalla (applyIdle g) n
  let gLRes := acceptInalla gL1 30
  let legRuleAndEtb := (gLRes.player ⟨0⟩).life == 26 &&
    (gLRes.battlefield.filter (·.name == "Legend Wizard")).size == 1
  -- (c) Simultaneous ETB of Inalla + another Wizard triggers Inalla's Eminence (6096):
  let gSim0 := fcaMain4.withBatch none fun g =>
    let (g, _) := g.move (g.allocObject inallaArchmageRitualist ⟨0⟩ (.hand ⟨0⟩) none).2.id .battlefield (some ⟨0⟩)
    let (g, _) := g.move (g.allocObject legWiz ⟨0⟩ (.hand ⟨0⟩) none).2.id .battlefield (some ⟨0⟩)
    g
  let gSim1 := gSim0.receivePriority ⟨0⟩
  let simTriggered := gSim1.stack.size >= 2 || gSim1.pending == .chooseTriggerToStack ⟨0⟩
  fizzledOnZoneChange && legRuleAndEtb && simTriggered

/-! ## `Vial Smasher the Fierce` (`6158`, `6171`, `6172`, `6173`) -/

#guard (fcaRuling 6158).comment.contains "No player may take any actions between the damage recipient being chosen and the damage being dealt"
#guard (fcaRuling 6171).comment.contains "If that spell is Vial Smasher itself, Vial Smasher's ability can't trigger"
#guard (fcaRuling 6172).comment.contains "use that spell's mana value as it last existed on the stack"
#guard (fcaRuling 6173).comment.contains "triggers when you cast your first spell each turn, regardless of whose turn it is"

#guard
  -- 6158 / 6171 / 6172 / 6173:
  -- (a) Casting Vial Smasher itself does NOT trigger Vial Smasher (6171).
  -- (b) Casting a spell (MV 4) on opponent's turn triggers Vial Smasher (6173); even when countered,
  --     Vial Smasher uses LKI MV 4 (6172) and lets controller choose opponent vs their planeswalker (6158)!
  let testPw := fromOracle ["Opp Walker", "{2}{W}", "Legendary Planeswalker — Jace", "Loyalty: 5"]
  let inst4 := fromOracle ["Four Instant", "{3}{R}", "Instant", "Scry 1."]
  -- (a) Cast Vial Smasher itself -> opp stays at 20 life!
  let gSelf := everyColor (addToHand fcaMain4 vialSmasherTheFierce ⟨0⟩) ⟨0⟩ 6
  let vsH := handCardNamed gSelf ⟨0⟩ "Vial Smasher the Fierce"
  let gSelfDone := Idle.settle (passBoth (mustApply (mustApply gSelf ⟨0⟩ (.cast vsH.id)) ⟨0⟩ .pay)) 40
  let noSelfTrigger := onBattlefield gSelfDone "Vial Smasher the Fierce" && (gSelfDone.player ⟨1⟩).life == 20
  -- (b) On opponent's turn with Vial Smasher on battlefield and Opp Walker controlled by ⟨1⟩:
  --     ⟨0⟩ casts Four Instant (MV 4), ⟨1⟩ counters it with Counterspell -> Vial Smasher resolves,
  --     prompts for damage recipient (0 = opponent ⟨1⟩, 1 = Opp Walker), choosing 1 deals 4 loyalty damage to Opp Walker!
  let gOpp := skipTo (skipTo (enterPermanent (addPermanent fcaMain4 vialSmasherTheFierce ⟨0⟩ ⟨0⟩) testPw ⟨1⟩) .end 80) .precombatMain 80
  let gOpp := everyColor (addToHand (addToHand gOpp inst4 ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 6
  let gOpp := withBlueMana gOpp ⟨1⟩ 2
  let gOppPrio := mustApply gOpp ⟨1⟩ .pass
  let i4H := handCardNamed gOppPrio ⟨0⟩ "Four Instant"
  let gCast := mustApply (mustApply gOppPrio ⟨0⟩ (.cast i4H.id)) ⟨0⟩ .pay
  let gP1 := mustApply gCast ⟨0⟩ .pass
  let csH := handCardNamed gP1 ⟨1⟩ "Counterspell"
  let i4StackId := (gP1.stack.find? (fun e => (gP1.findObject? e.objectId).any (·.name == "Four Instant"))).get!.objectId
  let gCounter := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast csH.id)) ⟨1⟩ (.target (.card i4StackId))) ⟨1⟩ .pay
  -- Resolve Counterspell (counters Four Instant), then resolve Vial Smasher's trigger -> prompts damageRecipient!
  let gChoice := passBoth (passBoth gCounter)
  let isRecipientPrompt :=
    match gChoice.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.damageRecipient cands ..)) => cands.size == 2
    | _ => false
  -- Choose mode 1 (Opp Walker) -> deals 4 damage immediately (loyalty 5 -> 1) without priority!
  let gHitPw := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseMode 1)) 40
  let pwLoyalty1 := (namedPermanent gHitPw "Opp Walker").status.counters.count .loyalty == 1
  -- Choosing mode 0 instead deals 4 damage to opponent ⟨1⟩ (life 20 -> 16)!
  let gHitPlayer := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseMode 0)) 40
  let playerLife16 := (gHitPlayer.player ⟨1⟩).life == 16
  noSelfTrigger && isRecipientPrompt && pwLoyalty1 && playerLife16

/-! ## `Syr Konrad, the Grim` (`6114`, `6126`) -/

#guard (fcaRuling 6114).comment.contains "one or more creatures die at the same time as Syr Konrad, its first ability triggers for each of those creatures"
#guard (fcaRuling 6126).comment.contains "Two-Headed Giant game, Syr Konrad's first ability causes it to deal 1 damage twice"

#guard
  -- 6114 / 6126:
  -- (a) Wrath destroying Syr Konrad + 2 other creatures triggers Syr Konrad twice (opp loses 2 life, 6114).
  -- (b) Milling a creature card into graveyard triggers Syr Konrad (non-battlefield -> graveyard).
  -- (c) In Two-Headed Giant, a creature dying triggers Syr Konrad dealing 1 damage to each of 2 opponents = 2 total (6126)!
  let wrath := fromOracle ["Test Wrath", "{2}{W}{W}", "Sorcery", "Destroy all creatures."]
  let g0 := everyColor (addToHand (addPermanent (addPermanent (addPermanent fcaMain4 syrKonradTheGrim ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) wrath ⟨0⟩) ⟨0⟩ 6
  let wrH := handCardNamed g0 ⟨0⟩ "Test Wrath"
  let gWrath := Idle.settle (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast wrH.id)) ⟨0⟩ .pay)) 40
  let simDeaths2 := (gWrath.player ⟨1⟩).life == 18
  -- Mill via Syr Konrad's {1}{B} activated ability (mill a creature card -> triggers Syr Konrad for 1 damage!):
  let gMill0 := withBlackMana (addToLibraryTop (addToLibraryTop (addPermanent fcaMain4 syrKonradTheGrim ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) forest ⟨1⟩) ⟨0⟩ 4
  let skBf := namedPermanent gMill0 "Syr Konrad, the Grim"
  let gMill := Idle.settle (mustApply (mustApply gMill0 ⟨0⟩ (.activate skBf.id 0)) ⟨0⟩ .pay) 40
  let millTrigger1 := (gMill.player ⟨1⟩).life == 19
  -- Two-Headed Giant (6126): destroy Grizzly Bears -> opposing team loses 2 total life (30 -> 28)!
  let g2h := emptyHand (skipTo miniTwoHeadedGiant .precombatMain 40) ⟨0⟩
  let g2h := withRedMana (addToHand (addPermanent (addPermanent g2h syrKonradTheGrim ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2
  let sh2h := handCardNamed g2h ⟨0⟩ "Shock"
  let b2h := namedPermanent g2h "Grizzly Bears"
  let g2hDone := Idle.settle (mustApply (mustApply (mustApply g2h ⟨0⟩ (.cast sh2h.id)) ⟨0⟩ (.target (.permanent b2h.id))) ⟨0⟩ .pay) 40
  let oppTeam := g2hDone.livingPlayers.filter fun pl => pl.id != ⟨0⟩ && !g2hDone.areTeammates ⟨0⟩ pl.id
  let twoHgLost2 := oppTeam[0]?.map (fun pl => (g2hDone.player pl.id).life) == some 28
  simDeaths2 && millTrigger1 && twoHgLost2

/-! ## `Tymna the Weaver` (`6103`, `6111`, `6187`) -/

#guard (fcaRuling 6103).comment.contains "dealt combat damage and subsequently lost the game, Tymna's triggered ability counts that player"
#guard (fcaRuling 6111).comment.contains "triggers at the beginning of each of these postcombat main phases"
#guard (fcaRuling 6187).comment.contains "pay exactly X life or none"

#guard
  -- 6103 / 6187 / 6111:
  -- In a 3-player game, ⟨0⟩ deals combat damage to BOTH opponents ⟨1⟩ and ⟨2⟩, and ⟨1⟩ loses the game
  -- (concedes) before postcombat main. At beginning of postcombat main, Tymna counts BOTH opponents (X = 2):
  -- accepting pays exactly 2 life (not 1) and draws 2 cards (6103 / 6187); declining pays 0 and draws 0!
  let g3p := emptyHand (skipTo miniThreePlayer .precombatMain 40) ⟨0⟩
  let g3p := readyCreaturesFca4 (addPermanent (addPermanent (addPermanent g3p tymnaTheWeaver ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g3p := addToLibraryTop (addToLibraryTop g3p forest ⟨0⟩) mountain ⟨0⟩
  let gAtk := skipToPending g3p .declareAttackers 40
  let bId := (namedPermanent gAtk "Grizzly Bears").id
  let hId := (namedPermanent gAtk "Hill Giant").id
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[bId, hId] (each := #[some ⟨1⟩, some ⟨2⟩]))
  let gAfterDmg := skipTo gDecl .endOfCombat 80
  -- ⟨1⟩ leaves the game before postcombat main!
  let gLeft := mustApply gAfterDmg ⟨1⟩ .concede
  let gPost := skipTo gLeft .postcombatMain 40
  -- Resolve Tymna trigger -> offers paying 2 life to draw 2 cards!
  let gPrompt := passBoth gPost
  -- Accept -> pays 2 life (20 -> 18) and draws 2 cards!
  let gAcc := Idle.settle (mustApply gPrompt ⟨0⟩ .accept) 40
  let accPaid2Drew2 := (gAcc.player ⟨0⟩).life == 18 && (gAcc.handObjects ⟨0⟩).size == 2
  -- Decline -> pays 0 life (20) and draws 0 cards!
  let gDec := Idle.settle (mustApply gPrompt ⟨0⟩ .decline) 40
  let decPaid0Drew0 := (gDec.player ⟨0⟩).life == 20 && (gDec.handObjects ⟨0⟩).size == 0
  accPaid2Drew2 && decPaid0Drew0

/-! ## `Carpet of Flowers` (`6149`, `6162`) -/

#guard (fcaRuling 6149).comment.contains "ability is not a mana ability. It uses the stack and can be responded to"
#guard (fcaRuling 6162).comment.contains "value of X is calculated only once, as the ability resolves"

#guard
  -- 6149 / 6162:
  -- Carpet of Flowers triggers at beginning of precombat main using the stack (6149);
  -- if declined in precombat main (no mana added), it STILL triggers in postcombat main!
  -- Once mana IS added (2 blue for 2 Islands controlled by opp, 6162), it won't trigger again in postcombat main!
  let g0 := addPermanent (addPermanent (addPermanent fcaMain4 carpetOfFlowers ⟨0⟩ ⟨0⟩) island ⟨1⟩ ⟨1⟩) island ⟨1⟩ ⟨1⟩
  -- Advance to ⟨0⟩'s Turn 3 precombat main phase!
  let gOppTurn := skipTo (skipTo g0 .end 80) .precombatMain 80
  let gNextMain0 := skipTo (skipTo gOppTurn .end 80) .precombatMain 80
  let gNextMain :=
    match gNextMain0.pending with
    | .chooseTargets _ => mustApply gNextMain0 ⟨0⟩ (.target (.player ⟨1⟩))
    | _ => gNextMain0
  -- Trigger is on the stack (uses the stack, 6149)!
  let usesStack := gNextMain0.activePlayer == ⟨0⟩ && !gNextMain.stack.isEmpty
  -- Branch A: decline in precombat main -> still triggers in postcombat main!
  let gDeclPre := Idle.settle (mustApply (passBoth gNextMain) ⟨0⟩ .decline) 40
  let gPostAfterDecl := skipTo gDeclPre .postcombatMain 80
  let triggersAgainAfterDecl := !gPostAfterDecl.stack.isEmpty || gPostAfterDecl.pending == .chooseTargets ⟨0⟩
  -- Branch B: accept in precombat main (choosing blue -> adds {U}{U} for 2 Islands!) -> does NOT trigger in postcombat main!
  let gAcc0 := mustApply (passBoth gNextMain) ⟨0⟩ .accept
  let gAcc1 :=
    match gAcc0.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption _) => mustApply gAcc0 ⟨0⟩ (.chooseMode 1) -- Blue
    | _ => gAcc0
  let gAccPre := Idle.settle gAcc1 40
  let addedTwoBlue := (gAccPre.player ⟨0⟩).manaPool.blue == 2
  let gPostAfterAdd := skipTo gAccPre .postcombatMain 80
  let noSecondTriggerAfterAdd := gPostAfterAdd.stack.isEmpty && gPostAfterAdd.pending == .none
  usesStack && triggersAgainAfterDecl && addedTwoBlue && noSecondTriggerAfterAdd

/-! ## `Strixhaven Stadium` (`6078`, `6113`, `6129`, `6152`) -/

#guard (fcaRuling 6078).comment.contains "\"That player\" refers to the opponent who was dealt damage"
#guard (fcaRuling 6113).comment.contains "multiple creatures deal combat damage to you or an opponent at the same time"
#guard (fcaRuling 6129).comment.contains "because the counters are removed, it is difficult"
#guard (fcaRuling 6152).comment.contains "if you add the tenth point counter some other way, no one will lose the game"

#guard
  -- 6078 / 6113 / 6152:
  -- (a) Reaching 10 point counters via {T}: Add {C} (and Nyxbloom triples to {C}{C}{C} while adding only 1 counter!)
  --     does NOT cause anyone to lose the game (6152).
  -- (b) When a creature deals combat damage to opponent ⟨1⟩ with 9 counters on Stadium, Stadium reaches 10,
  --     removes all 10 counters, and THAT opponent ⟨1⟩ loses the game (6078)!
  let g0 := addPermanent (addPermanent fcaMain4 strixhavenStadium ⟨0⟩ ⟨0⟩) nyxbloomAncient ⟨0⟩ ⟨0⟩
  let st0 := namedPermanent g0 "Strixhaven Stadium"
  let g0 := g0.recordPutCounters st0.id .point 9
  -- Tap Stadium -> produces 3 {C} (Nyxbloom) + 10th point counter -> game is NOT over (6152)!
  let gTap := mustApply g0 ⟨0⟩ (.activateManaAbility st0.id 0 #[.colorless] #[])
  let tapAdds3And10thNoLoss :=
    (gTap.player ⟨0⟩).manaPool.colorless == 3 &&
    (namedPermanent gTap "Strixhaven Stadium").status.counters.count .point == 10 &&
    !gTap.over
  -- Now test combat damage with 9 point counters: Grizzly Bears deals combat damage to ⟨1⟩ -> 10th counter -> ⟨1⟩ loses!
  let gC0 := readyCreaturesFca4 (addPermanent (addPermanent fcaMain4 strixhavenStadium ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let stC := namedPermanent gC0 "Strixhaven Stadium"
  let gC0 := gC0.recordPutCounters stC.id .point 9
  let bear := namedPermanent gC0 "Grizzly Bears"
  let gAtk := mustApply (skipToPending gC0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bear.id])
  let rec runUntilOverOrPost (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      if g.over || g.step == .postcombatMain then g
      else runUntilOverOrPost (applyIdle g) n
  let gDone := runUntilOverOrPost gAtk 80
  let oppLost := gDone.over && gDone.stillInGame ⟨0⟩ && !gDone.stillInGame ⟨1⟩ &&
    (namedPermanent gDone "Strixhaven Stadium").status.counters.count .point == 0
  tapAdds3And10thNoLoss && oppLost

/-! ## `Venser, Shaper Savant` & `Dovin's Veto` (`6081`, `6097`, `6099`, `6105`) -/

#guard (fcaRuling 6081).comment.contains "Dovin's Veto won't be countered, but any additional effects of the countering spell or ability will still happen"
#guard (fcaRuling 6097).comment.contains "spell cast with flashback, that spell will be exiled instead"
#guard (fcaRuling 6099).comment.contains "copy of a spell is returned to its owner's hand, it's moved there, then it will cease to exist"
#guard (fcaRuling 6105).comment.contains "works even against a spell that can't be countered"

#guard
  -- 6081 / 6105:
  -- (a) Countering Dovin's Veto with a counterspell that also draws a card does NOT counter Dovin's Veto,
  --     but the extra draw effect still happens (6081).
  -- (b) Flashing in Venser, Shaper Savant in response to Dovin's Veto returns Dovin's Veto to hand (6105)!
  let counterAndDraw := fromOracle [
    "Counter Draw",
    "{1}{U}{U}",
    "Instant",
    "Counter target spell. Draw a card."
  ]
  -- (a) Dovin's Veto targeting Shock; ⟨0⟩ casts Counter Draw targeting Dovin's Veto -> draws a card,
  --     Dovin's Veto STILL resolves and counters Shock!
  let g0 := everyColor (addToLibraryTop (addToHand (addToHand (addToHand fcaMain4 shock ⟨0⟩) counterAndDraw ⟨0⟩) dovinsVeto ⟨1⟩) forest ⟨0⟩) ⟨0⟩ 6
  let g0 := everyColor g0 ⟨1⟩ 6
  let shH := handCardNamed g0 ⟨0⟩ "Shock"
  let gS1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shH.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let shStackId := (gS1.stack.back?).get!.objectId
  let gS2 := mustApply gS1 ⟨0⟩ .pass
  let dvH := handCardNamed gS2 ⟨1⟩ "Dovin's Veto"
  let gS3 := mustApply (mustApply (mustApply gS2 ⟨1⟩ (.cast dvH.id)) ⟨1⟩ (.target (.card shStackId))) ⟨1⟩ .pay
  let dvStackId := (gS3.stack.back?).get!.objectId
  let gS4 := mustApply gS3 ⟨1⟩ .pass
  let cdH := handCardNamed gS4 ⟨0⟩ "Counter Draw"
  let gS5 := Idle.settle (mustApply (mustApply (mustApply gS4 ⟨0⟩ (.cast cdH.id)) ⟨0⟩ (.target (.card dvStackId))) ⟨0⟩ .pay) 40
  let drewCardAndShockCountered := inHand gS5 ⟨0⟩ "Forest" && (gS5.player ⟨1⟩).life == 20
  -- (b) Venser bounces Dovin's Veto off the stack -> Shock resolves and deals 2 damage to ⟨1⟩ (6105)!
  let gV0 := everyColor (addToHand (addToHand (addToHand fcaMain4 shock ⟨0⟩) venserShaperSavant ⟨0⟩) dovinsVeto ⟨1⟩) ⟨0⟩ 6
  let gV0 := everyColor gV0 ⟨1⟩ 6
  let shV := handCardNamed gV0 ⟨0⟩ "Shock"
  let gV1 := mustApply (mustApply (mustApply gV0 ⟨0⟩ (.cast shV.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let shVId := (gV1.stack.back?).get!.objectId
  let gV2 := mustApply gV1 ⟨0⟩ .pass
  let dvV := handCardNamed gV2 ⟨1⟩ "Dovin's Veto"
  let gV3 := mustApply (mustApply (mustApply gV2 ⟨1⟩ (.cast dvV.id)) ⟨1⟩ (.target (.card shVId))) ⟨1⟩ .pay
  let dvVId := (gV3.stack.back?).get!.objectId
  let gV4 := mustApply gV3 ⟨1⟩ .pass
  let venH := handCardNamed gV4 ⟨0⟩ "Venser, Shaper Savant"
  let gV5 := passBoth (mustApply (mustApply gV4 ⟨0⟩ (.cast venH.id)) ⟨0⟩ .pay)
  let gV6 := Idle.settle (mustApply gV5 ⟨0⟩ (.target (.card dvVId))) 40
  let bouncedVetoShockResolved := inHand gV6 ⟨1⟩ "Dovin's Veto" && (gV6.player ⟨1⟩).life == 18
  drewCardAndShockCountered && bouncedVetoShockResolved

#guard
  -- 6097: Venser bouncing a spell cast with Flashback exiles it instead of returning it to hand!
  let fbSpell := fromOracle [
    "Flash Ping",
    "{R}",
    "Sorcery",
    "Flash Ping deals 2 damage to target player.",
    "Flashback {1}{R}"
  ]
  let g0 := everyColor (addToHand (addToGraveyard fcaMain4 fbSpell ⟨0⟩) venserShaperSavant ⟨1⟩) ⟨0⟩ 6
  let g0 := everyColor g0 ⟨1⟩ 6
  let fbG := namedGraveyardCard g0 ⟨0⟩ "Flash Ping"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fbG.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let fbStackId := (g1.stack.back?).get!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let venH := handCardNamed g2 ⟨1⟩ "Venser, Shaper Savant"
  let g3 := passBoth (mustApply (mustApply g2 ⟨1⟩ (.cast venH.id)) ⟨1⟩ .pay)
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ (.target (.card fbStackId))) 40
  inExile g4 "Flash Ping" && !inHand g4 ⟨0⟩ "Flash Ping" && (g4.player ⟨1⟩).life == 20

/-! ## `Ranger-Captain of Eos` (`6192`) -/

#guard (fcaRuling 6192).comment.contains "Your opponents may cast spells in response to the last ability of Ranger-Captain of Eos"

#guard
  -- 6192: Sacrificing Ranger-Captain of Eos lets opponents respond with an instant (Shock still resolves!),
  -- then after the ability resolves, opponents CANNOT cast noncreature spells (Lightning Bolt) this turn
  -- while they STILL CAN cast creature spells (if they have flash / on their turn)!
  let flashBear := fromOracle ["Flash Bear", "{1}{G}", "Creature — Bear", "2/2", "Flash"]
  let g0 := everyColor (addToHand (addToHand (addToHand (addPermanent fcaMain4 rangerCaptainOfEos ⟨0⟩ ⟨0⟩) shock ⟨1⟩) lightningBolt ⟨1⟩) flashBear ⟨1⟩) ⟨1⟩ 6
  let rc := namedPermanent g0 "Ranger-Captain of Eos"
  let gAct := mustApply g0 ⟨0⟩ (.activate rc.id 0)
  let gP1 := mustApply gAct ⟨0⟩ .pass
  -- Opponent responds with Shock before Ranger-Captain's ability resolves (6192)!
  let shH := handCardNamed gP1 ⟨1⟩ "Shock"
  let gResp := Idle.settle (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast shH.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let shockResolved := (gResp.player ⟨0⟩).life == 18
  -- Now Ranger-Captain's ability has resolved! Pass priority to ⟨1⟩:
  let gAfterP1 := mustApply gResp ⟨0⟩ .pass
  let boltH := handCardNamed gAfterP1 ⟨1⟩ "Lightning Bolt"
  let fbH := handCardNamed gAfterP1 ⟨1⟩ "Flash Bear"
  let noncreatureBlocked := isErrFca4 (gAfterP1.apply ⟨1⟩ (.cast boltH.id))
  let creatureAllowed := (gAfterP1.apply ⟨1⟩ (.cast fbH.id)).isOk
  shockResolved && noncreatureBlocked && creatureAllowed

end Mtg.Engine.FcaRulingTests
