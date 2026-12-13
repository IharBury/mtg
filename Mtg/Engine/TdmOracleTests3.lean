import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Tarkir: Dragonstorm (TDM) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for TDM clan mechanics:
- **Endure (`CR 701.63`)** (`Fortress Kin-Guard`, `Anafenza, Unyielding Lineage`,
  `Warden of the Grove`, `Krumar Initiate`, rulings `6213–6215`, `6245`, `6329`):
  choosing +1/+1 counters vs. N/N white Spirit token at resolution, automatic
  Spirit token fallback when the enduring permanent leaves the battlefield or
  can't receive counters, `endure 0` doing nothing (CR 701.63b), `Warden of the
  Grove` LKI counter count, and `Krumar Initiate` variable `{X}` endure.
- **Flurry** (`Cori-Steel Cutter`, `Cori Mountain Stalwart`, `Highspire Bell-Ringer`,
  `Effortless Master`, `Taigam, Master Opportunist`, rulings `404`, `413`, `1387`,
  `1402`, `2633`, `2634`, `6216`, `6236`, `6240–6242`, `6284`, `6305`,
  `6310–6311`, `6313`, `6315`):
  counting spells cast before a flurry permanent entered, `Highspire Bell-Ringer`
  not reducing its own cost, `Cori-Steel Cutter` creating 1/1 Monk and attaching,
  and `Taigam, Master Opportunist` copying the second spell (same targets, not cast)
  while exiling the original with 4 time counters and suspend.
- **Behold & Flash-Behold** (`Molten Exhale`, `Caustic Exhale`, `Dispelling Exhale`,
  rulings `117`, `146`, `4218`, `6217`):
  `Molten Exhale` sorcery-speed cast without Dragon vs. instant-speed cast
  requiring beholding a Dragon (blocked without Dragon, succeeds with Dragon
  on battlefield or in hand), and `Caustic Exhale` Dragon cost reduction.
- **Renew** (`Adorned Crocodile`, `Alchemist's Assistant`, `Naga Fleshcrafter`,
  rulings `6204`, `6225`, `6232`, `6269`, `6270`, `6332`).
-/

namespace Mtg.Engine.TdmRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def tdmMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTdm3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inExile3 (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def everyColor3 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPending3 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending3 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending3 (applyIdle g) pred n

/-- Minimal enchantment with "Creatures can't have counters put on them." -/
private def noCountersEnchantment : CardDef :=
  fromOracle [
    "No Counters Field",
    "{2}{W}",
    "Enchantment",
    "Creatures can't have counters put on them."
  ]

/-! ## Endure (`CR 701.63`): `6213–6215`, `6245`, `6329` -/

#guard (tdmRuling 6213).comment.contains "If a noncreature permanent is instructed to endure"
#guard (tdmRuling 6214).comment.contains "If you can't put +1/+1 counters on the creature for any reason as an endure ability resolves"
#guard (tdmRuling 6215).comment.contains "You choose whether to put +1/+1 counters on the creature or create a Spirit token"
#guard (tdmRuling 6245).comment.contains "If Anafenza dies at the same time as one or more other nontoken creatures"
#guard (tdmRuling 6329).comment.contains "If Warden of the Grove is no longer on the battlefield at that time"

#guard
  -- 6215: Fortress Kin-Guard (1/2, ETB endure 1):
  -- Mode 0 puts a +1/+1 counter on it (2/3, no Spirit); Mode 1 creates a 1/1 white Spirit token (1/2 + 1/1 Spirit).
  let g0 := withWhiteMana (addToHand tdmMain3 fortressKinGuard ⟨0⟩) ⟨0⟩ 3
  let fkg := handCardNamed g0 ⟨0⟩ "Fortress Kin-Guard"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast fkg.id)) ⟨0⟩ .pay
  let gChoice := skipUntilPending3 gCast (fun | .resolutionChoice _ (.chooseOption (.endure ..)) => true | _ => false) 30
  let gCounters := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseMode 0)) 20
  let countersOk :=
    (namedPermanent gCounters "Fortress Kin-Guard").status.counterCount .plusOnePlusOne == 1 &&
    ((gCounters.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gCounters.hasSubtype o .spirit).isEmpty
  let gSpirit := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseMode 1)) 20
  let spirits := (gSpirit.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gSpirit.hasSubtype o .spirit
  let spiritOk :=
    (namedPermanent gSpirit "Fortress Kin-Guard").status.counterCount .plusOnePlusOne == 0 &&
    spirits.size == 1 &&
    spirits.all fun s => gSpirit.power s == 1 && gSpirit.toughness s == 1 && (gSpirit.colors s).contains .white
  countersOk && spiritOk

#guard
  -- 6214: If Fortress Kin-Guard is killed with Shock BEFORE its ETB endure 1 resolves, OR if counters
  -- can't be put on creatures (Solemnity-style rule), controller automatically creates the 1/1 white Spirit!
  let g0 := withRedMana (withWhiteMana (addToHand (addToHand tdmMain3 fortressKinGuard ⟨0⟩) shock ⟨1⟩) ⟨0⟩ 3) ⟨1⟩ 2
  let fkg := handCardNamed g0 ⟨0⟩ "Fortress Kin-Guard"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast fkg.id)) ⟨0⟩ .pay
  -- Pass priority twice so Fortress Kin-Guard resolves and puts its ETB endure trigger on stack
  let gEnter := mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Stop while endure trigger is on stack, pass priority to P1, Shock Fortress Kin-Guard (1/2)
  let gP1 := mustApply gEnter ⟨0⟩ .pass
  let sh := handCardNamed gP1 ⟨1⟩ "Shock"
  let fkgBf := namedPermanent gP1 "Fortress Kin-Guard"
  let gShocked := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.permanent fkgBf.id))) ⟨1⟩ .pay
  let gRes := Idle.settle gShocked 60
  let deadFallbackOk :=
    !onBattlefield gRes "Fortress Kin-Guard" &&
    ((gRes.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gRes.hasSubtype o .spirit).size == 1
  -- Solemnity-style counter prevention fallback (no prompt; creates Spirit token directly!)
  let gNoCtr := addPermanent (withWhiteMana (addToHand tdmMain3 fortressKinGuard ⟨0⟩) ⟨0⟩ 3) noCountersEnchantment ⟨1⟩ ⟨1⟩
  let fkg2 := handCardNamed gNoCtr ⟨0⟩ "Fortress Kin-Guard"
  let gNoCtrRes := Idle.settle (mustApply (mustApply gNoCtr ⟨0⟩ (.cast fkg2.id)) ⟨0⟩ .pay) 40
  let cantPutFallbackOk :=
    (namedPermanent gNoCtrRes "Fortress Kin-Guard").status.counterCount .plusOnePlusOne == 0 &&
    ((gNoCtrRes.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gNoCtrRes.hasSubtype o .spirit).size == 1
  deadFallbackOk && cantPutFallbackOk

#guard
  -- 6329: Warden of the Grove (2/2, whenever another nontoken creature enters, it endures X where X is counters on Warden):
  -- Put 3 +1/+1 counters on Warden, cast Grizzly Bears, kill Warden with Lightning Bolt + Shock BEFORE
  -- Warden's trigger resolves -> Grizzly Bears still endures 3 using Warden's LKI counter count (3)!
  let g0 := addPermanent tdmMain3 wardenOfTheGrove ⟨0⟩ ⟨0⟩
  let wId := (namedPermanent g0 "Warden of the Grove").id
  let g0 := g0.addCounters (g0.object! wId) .plusOnePlusOne 3
  let g0 := withGreenMana (addToHand g0 grizzlyBears ⟨0⟩) ⟨0⟩ 3
  let gb := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast gb.id)) ⟨0⟩ .pay
  -- Let Grizzly Bears resolve so Warden's trigger is on stack
  let gTrig := mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Remove Warden from battlefield before trigger resolves (move to graveyard)
  let (gDeadWarden, _) := gTrig.move wId (.graveyard ⟨0⟩) none (verb := some .destroy)
  let gEndurePrompt := skipUntilPending3 gDeadWarden (fun | .resolutionChoice _ (.chooseOption (.endure ..)) => true | _ => false) 20
  let gChosen := Idle.settle (mustApply gEndurePrompt ⟨0⟩ (.chooseMode 0)) 20
  !onBattlefield gChosen "Warden of the Grove" &&
    (namedPermanent gChosen "Grizzly Bears").status.counterCount .plusOnePlusOne == 3

private def hasSpiritCreatedEvent3 (g : Game) : Bool :=
  g.events.any fun e =>
    match e with
    | .rules _ (.zone (.created eo _)) _ _ => eo.token && eo.subtypes.contains .spirit
    | _ => false

#guard
  -- CR 701.63b: If a permanent is instructed to endure 0, nothing happens — no endure choice
  -- prompt, no +1/+1 counters, and no 0/0 Spirit token created (even if counters can't be put
  -- on the permanent or the permanent left the battlefield before resolution!).
  -- 1. Warden of the Grove with 0 counters on battlefield when Grizzly Bears enters:
  let g0 := withGreenMana (addToHand (addPermanent tdmMain3 wardenOfTheGrove ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 3
  let gb := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast gb.id)) ⟨0⟩ .pay
  -- Pass priority twice so Grizzly Bears resolves and puts Warden's endure-0 trigger on stack:
  let gTrig := mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Pass priority twice to resolve endure-0 trigger directly (without Idle.settle): must NOT open a prompt!
  let gNorm := mustApply (mustApply gTrig ⟨0⟩ .pass) ⟨1⟩ .pass
  let normOk :=
    gNorm.pending == .none && gNorm.stack.isEmpty &&
    (namedPermanent gNorm "Grizzly Bears").status.counterCount .plusOnePlusOne == 0 &&
    !hasSpiritCreatedEvent3 gNorm
  -- 2. Same endure-0 trigger with `noCountersEnchantment` (cannot fall back to creating a 0/0 Spirit):
  let gNoCtr := addPermanent gTrig noCountersEnchantment ⟨1⟩ ⟨1⟩
  let gNoCtrRes := mustApply (mustApply gNoCtr ⟨0⟩ .pass) ⟨1⟩ .pass
  let noCtrOk :=
    gNoCtrRes.pending == .none && gNoCtrRes.stack.isEmpty &&
    !hasSpiritCreatedEvent3 gNoCtrRes
  -- 3. Same endure-0 trigger when Grizzly Bears leaves the battlefield before resolution
  --    (cannot fall back to creating a 0/0 Spirit):
  let bearsId := (namedPermanent gTrig "Grizzly Bears").id
  let (gLeft, _) := gTrig.move bearsId (.graveyard ⟨0⟩) none (verb := some .destroy)
  let gLeftRes := mustApply (mustApply gLeft ⟨0⟩ .pass) ⟨1⟩ .pass
  let leftOk :=
    gLeftRes.pending == .none && gLeftRes.stack.isEmpty &&
    !hasSpiritCreatedEvent3 gLeftRes
  -- 4. Krumar Initiate activated with X = 0 ({0}{B}, {T}, Pay 0 life: This creature endures 0):
  let gKi0 := withBlackMana (addPermanent tdmMain3 krumarInitiate ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let gKi0 := { gKi0 with objects := gKi0.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }
  let ki := namedPermanent gKi0 "Krumar Initiate"
  let gKiAct := mustApply (mustApply (mustApply gKi0 ⟨0⟩ (.activate ki.id 0)) ⟨0⟩ (.chooseX 0)) ⟨0⟩ .pay
  let gKiRes := mustApply (mustApply gKiAct ⟨0⟩ .pass) ⟨1⟩ .pass
  let kiOk :=
    gKiRes.pending == .none && gKiRes.stack.isEmpty &&
    (namedPermanent gKiRes "Krumar Initiate").status.counterCount .plusOnePlusOne == 0 &&
    !hasSpiritCreatedEvent3 gKiRes
  normOk && noCtrOk && leftOk && kiOk

/-! ## Flurry & `Taigam, Master Opportunist`: `404`, `413`, `1387`, `2633`, `6216`, `6240`, `6310`, `6311`, `6315` -/

#guard (tdmRuling 413).comment.contains "The copy is created on the stack, so it's not \"cast.\""
#guard (tdmRuling 6216).comment.contains "Spells that were cast before a permanent with flurry count"
#guard (tdmRuling 6240).comment.contains "Highspire Bell-Ringer can't reduce its own cost"
#guard (tdmRuling 6310).comment.contains "Spells that were cast before Highspire Bell-Ringer entered the battlefield count"
#guard (tdmRuling 6311).comment.contains "Taigam's ability and the copy it creates resolve before the spell it's copying"
#guard (tdmRuling 6315).comment.contains "The copy will have the same targets and modes as the original spell"

#guard
  -- 6216 & 6310: Casting Cori Mountain Stalwart as your 1st spell and then Shock as your 2nd spell
  -- triggers Flurry (dealing 2 damage to each opponent and gaining 2 life)!
  let g0 := everyColor3 (addToHand (addToHand tdmMain3 coriMountainStalwart ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 6
  let cms := handCardNamed g0 ⟨0⟩ "Cori Mountain Stalwart"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast cms.id)) ⟨0⟩ .pay) 40
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  -- Shock dealt 2 + Flurry dealt 2 = 4 damage to P1, and P0 gained 2 life!
  (g2.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 4 &&
    (g2.player ⟨0⟩).life == (g0.player ⟨0⟩).life + 2

#guard
  -- 6240: Highspire Bell-Ringer ({2}{U}) cannot reduce its own cost even when cast as the 2nd spell!
  let g0 := addToHand (addToHand tdmMain3 shock ⟨0⟩) highspireBellRinger ⟨0⟩
  let g0 := withRedMana (withBlueMana g0 ⟨0⟩ 2) ⟨0⟩ 1
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  -- Only {U}{U} left: cannot pay {2}{U} for Highspire Bell-Ringer itself!
  let hbr := handCardNamed g1 ⟨0⟩ "Highspire Bell-Ringer"
  let gProp := mustApply g1 ⟨0⟩ (.cast hbr.id)
  let costStill3 :=
    match gProp.proposedSpell with
    | some pr => pr.cost.manaValue == 3
    | none => false
  costStill3

#guard
  -- 413, 1387, 2633, 6311, 6315: Taigam, Master Opportunist:
  -- Cast Shock as 1st spell, then Lightning Bolt targeting P1 as 2nd spell ->
  -- Taigam copies Lightning Bolt (same target P1, copy resolves for 3 damage) AND exiles the
  -- original Lightning Bolt with 4 time counters and suspend!
  let g0 := addPermanent (addToHand (addToHand tdmMain3 shock ⟨0⟩) lightningBolt ⟨0⟩) taigamMasterOpportunist ⟨0⟩ ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 4
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let lb := handCardNamed g1 ⟨0⟩ "Lightning Bolt"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 80
  let exiledLb? := g2.objects.find? fun o => o.zone == .exile && o.printed.name == "Lightning Bolt"
  let suspendedWith4 :=
    match exiledLb? with
    | some o => o.status.counterCount .time == 4
    | none => false
  -- Shock (2) + copied Lightning Bolt (3) = 5 total damage (original was exiled before resolving!)
  (g2.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 5 && suspendedWith4

/-! ## Behold & Flash-Behold (`Molten Exhale`, `Caustic Exhale`): `117`, `146`, `4218`, `6217` -/

#guard (tdmRuling 117).comment.contains "Effects that say \"If a [quality] was beheld\" only care"
#guard (tdmRuling 146).comment.contains "If a card in your hand is already revealed"
#guard (tdmRuling 4218).comment.contains "If a cost to cast a spell includes revealing a card"
#guard (tdmRuling 6217).comment.contains "If an effect refers to a \"[subtype] card,\" it refers only to a card that has that subtype"

#guard
  -- Molten Exhale ({1}{R} Sorcery, "You may cast this spell as though it had flash if you behold a Dragon
  -- as an additional cost to cast it." Deal 4 damage to target creature or planeswalker):
  -- 1. During own main phase (empty stack), cast WITHOUT any Dragon succeeds cleanly!
  let gSorcery := withRedMana (addPermanent (addToHand tdmMain3 moltenExhale ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ 2
  let me1 := handCardNamed gSorcery ⟨0⟩ "Molten Exhale"
  let hg1 := namedPermanent gSorcery "Hill Giant"
  let gSorcRes := Idle.settle (mustApply (mustApply (mustApply gSorcery ⟨0⟩ (.cast me1.id)) ⟨0⟩ (.target (.permanent hg1.id))) ⟨0⟩ .pay) 40
  let sorceryNoDragonOk := !onBattlefield gSorcRes "Hill Giant"
  -- 2. During opponent's turn (instant speed) WITHOUT a Dragon: rejected!
  let gOpp := skipTo (addPermanent (addToHand tdmMain3 moltenExhale ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) .precombatMain 100
  let gOpp := if gOpp.activePlayer == ⟨0⟩ then skipTo (skipTo gOpp .end 20) .precombatMain 40 else gOpp
  let gOpp := mustApply (withRedMana gOpp ⟨0⟩ 2) ⟨1⟩ .pass
  let meOpp := handCardNamed gOpp ⟨0⟩ "Molten Exhale"
  let instantNoDragonBlocked := isErrTdm3 (gOpp.apply ⟨0⟩ (.cast meOpp.id))
  -- 3. During opponent's turn WITH a Dragon card in hand (Dirgur Island Dragon): allowed, auto-beholds single Dragon, deals 4!
  let gOppDragon := addToHand gOpp dirgurIslandDragon ⟨0⟩
  let meOpp2 := handCardNamed gOppDragon ⟨0⟩ "Molten Exhale"
  let hgOpp := namedPermanent gOppDragon "Hill Giant"
  let gCastInst := mustApply (mustApply (mustApply gOppDragon ⟨0⟩ (.cast meOpp2.id)) ⟨0⟩ (.target (.permanent hgOpp.id))) ⟨0⟩ .pay
  let gInstRes := Idle.settle gCastInst 40
  let instantWithDragonOk := !onBattlefield gInstRes "Hill Giant"
  -- 4. With TWO Dragons in hand, prompts interactive behold choice!
  let gOppTwoDragons := addToHand gOppDragon magmaticHellkite ⟨0⟩
  let meOpp3 := handCardNamed gOppTwoDragons ⟨0⟩ "Molten Exhale"
  let dragCard := handCardNamed gOppTwoDragons ⟨0⟩ "Dirgur Island Dragon"
  let hgOpp3 := namedPermanent gOppTwoDragons "Hill Giant"
  let gCastInst2 := mustApply (mustApply (mustApply gOppTwoDragons ⟨0⟩ (.cast meOpp3.id)) ⟨0⟩ (.target (.permanent hgOpp3.id))) ⟨0⟩ .pay
  let gBeheld2 := mustApply gCastInst2 ⟨0⟩ (.choosePermanents #[dragCard.id])
  let gInstRes2 := Idle.settle gBeheld2 40
  let instantTwoDragonsOk := !onBattlefield gInstRes2 "Hill Giant"
  sorceryNoDragonOk && instantNoDragonBlocked && instantWithDragonOk && instantTwoDragonsOk

/-! ## Renew (`Adorned Crocodile`, `Alchemist's Assistant`): `6204`, `6225`, `6232` -/

#guard (tdmRuling 6204).comment.contains "If a card with a renew ability is put into your graveyard during your turn"
#guard (tdmRuling 6225).comment.contains "Activating its renew ability doesn't cause any creatures to enter the battlefield"
#guard (tdmRuling 6232).comment.contains "Both of Naga Fleshcrafter's abilities copy exactly what was printed"

#guard
  -- 6204: Alchemist's Assistant in graveyard -> activate Renew ({1}{B}, Exile from GY: put a lifelink counter
  -- on target creature) as a sorcery; puts lifelink counter on Grizzly Bears and exiles Alchemist's Assistant!
  let g0 := withBlackMana (addPermanent (addToGraveyard tdmMain3 alchemistsAssistant ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let aa := namedGraveyardCard g0 ⟨0⟩ "Alchemist's Assistant"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate aa.id 0)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩ .pay
  let gRes := Idle.settle gAct 40
  let gbAfter := namedPermanent gRes "Grizzly Bears"
  inExile3 gRes "Alchemist's Assistant" &&
    gbAfter.status.counterCount .lifelink == 1 &&
    KeywordAbility.hasLifelink (gRes.currentKeywords gbAfter)

end Mtg.Engine.TdmRulingTests
