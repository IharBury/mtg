import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Aetherdrift Commander (DRC) gameplay and mechanic smoke tests

Exercises signature DRC cards and rules interactions not duplicated in
`DrcOracleTests`:
- `Hashaton, Scarab's Fist` discard-triggered `{2}{U}` tapped 4/4 black Zombie copy
- `Temmet, Naktamun's Will` attack loot and draw-triggered Zombie `+1/+1` pump
- `Damn` Overload `{2}{W}{W}` destroying all creatures without targeting
- `Forgotten Creation` upkeep discard-hand-and-draw-that-many
- `The Scarab God` upkeep Zombie drain/scry and dies return-to-hand at next end step
- `Crowded Crypt` corpse counters on creature death and decayed Zombie token army
- `Bespoke Battlewagon` energy generation, tap-creature, draw, and self-animation
- `Solar Transformer` enters tapped with 3 `{E}` and taps with `Pay {E}` for any color
- `Agent.choose` playing a DRC card cleanly
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def drcMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfDrc (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def inHandDrc (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def energyDrc (g : Game) (p : PlayerId) : Nat :=
  (g.player p).counterCount .energy

private def skipUntilPendingDrc (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingDrc fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingDrc (applyIdle g) pred n

#guard
  -- Hashaton, Scarab's Fist + Cryptbreaker: discarding Grizzly Bears to Cryptbreaker triggers
  -- Hashaton -> paying {2}{U} creates a TAPPED 4/4 black Zombie token copy of Grizzly Bears!
  let g0 := readyBfDrc (addPermanent (addPermanent drcMain hashatonScarabsFist ⟨0⟩ ⟨0⟩) cryptbreaker ⟨0⟩ ⟨0⟩)
  let g0 := (addToHand g0 grizzlyBears ⟨0⟩).addMana ⟨0⟩ (.colored .black) 4 |>.addMana ⟨0⟩ (.colored .blue) 2
  let cb := namedPermanent g0 "Cryptbreaker"
  let gbHand := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate cb.id 0)) ⟨0⟩ .pay) ⟨0⟩ (.discard gbHand.id)
  let gPay := skipUntilPendingDrc gAct (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gRes := Idle.settle (mustApply gPay ⟨0⟩ .accept) 40
  let copy := namedPermanent gRes "Grizzly Bears"
  copy.printed.isToken && copy.status.tapped &&
    gRes.power copy == 4 && gRes.toughness copy == 4 &&
    gRes.colors copy == ColorSet.singleton .black &&
    gRes.hasSubtype copy .zombie

#guard
  -- Temmet, Naktamun's Will: attacking triggers draw 1 then discard 1; drawing gives Zombies +1/+1 until EOT!
  let g0 := readyBfDrc (addPermanent (addToLibraryTop drcMain plains ⟨0⟩) temmetNaktamunsWill ⟨0⟩ ⟨0⟩)
  let gAtk := skipToPending g0 .declareAttackers 40
  let tm := namedPermanent gAtk "Temmet, Naktamun's Will"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[tm.id] none #[] #[] #[])
  -- Settle triggers before combat damage (draw 1 -> discard Plains -> +1/+1 trigger resolves -> 5/5!)
  let gAfter := Idle.settle gDecl 40
  let tmAfter := namedPermanent gAfter "Temmet, Naktamun's Will"
  gAfter.power tmAfter == 5 && gAfter.toughness tmAfter == 5

#guard
  -- Damn with Overload ({2}{W}{W}): destroys ALL creatures (both P0's and P1's) without targeting!
  let g0 := withWhiteMana (addToHand (addPermanent (addPermanent drcMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) damn ⟨0⟩) ⟨0⟩ 4
  let dm := handCardNamed g0 ⟨0⟩ "Damn"
  let gCast := mustApply g0 ⟨0⟩ (.cast dm.id)
  let gOver := mustApply gCast ⟨0⟩ (.announceAlternativeCast true)
  let gRes := Idle.settle (mustApply gOver ⟨0⟩ .pay) 40
  !onBattlefield gRes "Grizzly Bears" && !onBattlefield gRes "Hill Giant"

#guard
  -- Forgotten Creation: at beginning of upkeep, optional discard all cards in hand (2 cards) and draw 2!
  let g0 := addPermanent drcMain forgottenCreation ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 swamp ⟨0⟩) forest ⟨0⟩) mountain ⟨0⟩) plains ⟨0⟩) island ⟨0⟩
  let gOpt := skipUntilPendingDrc g0 (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 140
  let gRes := Idle.settle (mustApply gOpt ⟨0⟩ .accept) 40
  -- Discarded Plains & Island (2 in GY), drew Mountain & Forest (plus draw step Swamp -> 3 in hand at main)
  (gRes.player ⟨0⟩).graveyard.size == 2 && (gRes.player ⟨0⟩).hand.size >= 2

#guard
  -- The Scarab God:
  -- 1. At upkeep with 2 Zombies (Cryptbreaker + Wayward Servant), opponent loses 2 life (20 -> 18) and P0 scries 2!
  -- 2. When The Scarab God dies, returns to P0's hand at the beginning of the next end step!
  let g0 := addPermanent (addPermanent (addPermanent drcMain theScarabGod ⟨0⟩ ⟨0⟩) cryptbreaker ⟨0⟩ ⟨0⟩) waywardServant ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩
  let gScry := skipUntilPendingDrc g0 (fun | .scry _ _ _ => true | _ => false) 140
  let gAfterUpkeep := skipTo (keepScry gScry) .precombatMain 40
  let drained2 := (gAfterUpkeep.player ⟨1⟩).life == 18
  -- Destroy The Scarab God with Damn -> returns to P0's hand at next end step!
  let gKill := withBlackMana (addToHand gAfterUpkeep damn ⟨0⟩) ⟨0⟩ 2
  let dm := handCardNamed gKill ⟨0⟩ "Damn"
  let sg := namedPermanent gKill "The Scarab God"
  let gCast := mustApply gKill ⟨0⟩ (.cast dm.id)
  let gAlt := if let .chooseAlternativeCast _ _ := gCast.pending then mustApply gCast ⟨0⟩ (.announceAlternativeCast false) else gCast
  let gDead := Idle.settle (mustApply (mustApply gAlt ⟨0⟩ (.target (.permanent sg.id))) ⟨0⟩ .pay) 40
  let gEnd := skipTo (skipTo gDead .end 60) .precombatMain 60
  drained2 && !onBattlefield gEnd "The Scarab God" && inHandDrc gEnd ⟨0⟩ "The Scarab God"

#guard
  -- Crowded Crypt: creature dying puts a corpse counter on it; {4}{B}{B}, {T}, Sacrifice creates
  -- 2/2 black Zombie tokens with decayed equal to corpse counters (2 counters -> 2 decayed Zombies)!
  let g0 := addPermanent (addPermanent (addPermanent drcMain crowdedCrypt ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 damn ⟨0⟩) ⟨0⟩ 4
  let dm := handCardNamed g0 ⟨0⟩ "Damn"
  let gWipe := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dm.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let cc := namedPermanent gWipe "Crowded Crypt"
  let got2Corpse := cc.status.counterCount .corpse == 2
  let gMana := withBlackMana gWipe ⟨0⟩ 6
  let gPop := Idle.settle (mustApply (mustApply gMana ⟨0⟩ (.activate cc.id 1)) ⟨0⟩ .pay) 40
  let zombies := gPop.battlefield.filter fun o => o.printed.name == "Zombie" && o.printed.isToken
  got2Corpse && zombies.size == 2 &&
    zombies.all (fun z => KeywordAbility.hasDecayed (gPop.currentKeywords z))

#guard
  -- Bespoke Battlewagon: {T} adds 2 {E} even on the turn it enters (not a creature yet!),
  -- Pay {E}{E}{E}{E} animates it into a 5/6 artifact creature until end of turn!
  let g0 := addPermanent drcMain bespokeBattlewagon ⟨0⟩ ⟨0⟩
  let bw := namedPermanent g0 "Bespoke Battlewagon"
  let gTap := Idle.settle (mustApply g0 ⟨0⟩ (.activate bw.id 0)) 40
  let gTap2 := gTap.record (GameEvent.playerCounters gTap.turnNumber ⟨0⟩ .energy (.put 2) (cause := .oneShotEffect none none (some ⟨0⟩)))
  let gAnim := Idle.settle (mustApply gTap2 ⟨0⟩ (.activate bw.id 3)) 40
  let bwAnim := namedPermanent gAnim "Bespoke Battlewagon"
  energyDrc gTap ⟨0⟩ == 2 && energyDrc gAnim ⟨0⟩ == 0 &&
    gAnim.isCreature bwAnim && gAnim.power bwAnim == 5 && gAnim.toughness bwAnim == 6

#guard
  -- Solar Transformer: enters tapped with 3 {E}; once untapped, {T}, Pay {E} adds any color!
  let g0 := (addToHand drcMain solarTransformer ⟨0⟩).addMana ⟨0⟩ .colorless 2
  let stCard := handCardNamed g0 ⟨0⟩ "Solar Transformer"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast stCard.id)) ⟨0⟩ .pay) 40
  let st := namedPermanent gEtb "Solar Transformer"
  let enteredTappedWith3 := st.status.tapped && energyDrc gEtb ⟨0⟩ == 3
  let gUntapped := { gEtb with objects := gEtb.objects.map fun o => if o.id == st.id then { o with status := { o.status with tapped := false } } else o }
  let gPaid := mustApply gUntapped ⟨0⟩ (.activateManaAbility st.id 1 #[.colored .green])
  enteredTappedWith3 && energyDrc gPaid ⟨0⟩ == 2 && (gPaid.player ⟨0⟩).manaPool.green == 1

#guard
  -- Agent.choose cleanly plays a DRC creature (`Wizened Mentor`) from hand when mana is available.
  let g0 := withWhiteMana (addToHand drcMain wizenedMentor ⟨0⟩) ⟨0⟩ 2
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests
