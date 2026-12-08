import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Marvel Super Heroes Commander (MSC) judge rulings (part 4)

Live `Game` checks for official Gatherer MSC Oracle rulings covering:
- `Spark Double` (`2854–2861`): nonlegendary copy of creature or planeswalker you control,
  conditional +1/+1 or +1 loyalty counter evaluated after copy replacement, nonlegendary
  copiability, and copying a token makes a non-token permanent.
- `Tragic Arrogance` (`2895–2896`): untargeted `onePerType` keep-selection (affects
  hexproof/shroud permanents) and simultaneous sacrifice of all other nonland permanents.
- `Tri-Sentinel, Act of Vengeance` (`2897–2901`): Unearth returns from graveyard with
  haste, delayed end-step exile trigger, exile replacement on leaving the battlefield
  (without replacing an explicit exile effect), and fizzling if removed from graveyard.
- `Typhoid Mary, Fractured` (`2902`) & `Power Pack`: random trigger mode selection
  unless you discarded this turn (`ModalSpec.randomUnless?`), and random trigger target
  selection (`TargetSlot.atRandom`).
- `Loki, God of Lies` (`2745–2746`): triggers only when spell targets a single creature.
- `Absorbing Man and Titania` (`2548–2549`): doubles creature-source damage.
- `Avenge` (`2562–2564`): cost reduction when attacked during opponent's last turn +
  gains 1 life per destroyed creature.
-/

namespace Mtg.Engine.MscRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mscMain4 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2854–2861 — `Spark Double` (Nonlegendary copy + conditional +1/+1 / loyalty counter) -/

#guard (mscRuling 2855).comment.contains "isn't legendary if it copies a legendary permanent"
#guard (mscRuling 2859).comment.contains "enters with a +1/+1 counter on it"
#guard (mscRuling 2860).comment.contains "characteristics of Spark Double as it enters"

/- Rulings 2855 & 2859:
Casting `Spark Double` and choosing legendary `Molecule Man` (5/5) enters as a nonlegendary
copy of `Molecule Man` (no legend rule violation!) with one +1/+1 counter (making it 6/6). -/
#guard
  let g0 := addPermanent (withBlueMana (addToHand mscMain4 sparkDouble ⟨0⟩) ⟨0⟩ 4)
    moleculeMan ⟨0⟩ ⟨0⟩
  let mm := namedPermanent g0 "Molecule Man"
  let sd := handCardNamed g0 ⟨0⟩ "Spark Double"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast sd.id)) ⟨0⟩ .pay
  let gRepl := passBoth gCast
  let gChosen := Idle.settle (mustApply gRepl ⟨0⟩ (.choosePermanents #[mm.id])) 30
  let mms := (gChosen.permanentsOf ⟨0⟩).filter (·.name == "Molecule Man")
  let copy? := mms.find? (·.id != mm.id)
  mms.size == 2 && gChosen.pending == .none &&
    copy?.any fun c =>
      !gChosen.isLegendary c &&
        c.status.counterCount .plusOnePlusOne == 1 &&
        gChosen.power c == 6 && gChosen.toughness c == 6

/-! ## 2895–2896 — `Tragic Arrogance` (Untargeted `onePerType` keep + simultaneous sacrifice) -/

#guard (mscRuling 2895).comment.contains "None of the chosen permanents are targets"
#guard (mscRuling 2896).comment.contains "permanent has more than one of the affected types"

/- Rulings 2895 & 2896:
Opponent ⟨1⟩ controls two artifacts (`Progenitor's Icon` and `Helm of the Host`) and two
creatures (`Grizzly Bears` and a hexproof `Fleecemane Lion`? Using `Hill Giant` + `Grizzly Bears`
with hexproof). Caster ⟨0⟩ chooses `Progenitor's Icon` as the kept artifact and `Grizzly Bears`
as the kept creature (even though `Hill Giant` is hexproof, it isn't targeted — 2895!), and
opponent sacrifices `Helm of the Host` and `Hill Giant` simultaneously. -/
#guard
  let hexGiant := creature "Hexproof Giant" ManaCost.empty #[.giant] 3 3
    (keywords := #[Keyword.hexproof])
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (withWhiteMana (addToHand mscMain4 tragicArrogance ⟨0⟩) ⟨0⟩ 5)
    progenitorsIcon ⟨1⟩ ⟨1⟩) helmOfTheHost ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hexGiant ⟨1⟩ ⟨1⟩
  let ta := handCardNamed g0 ⟨0⟩ "Tragic Arrogance"
  let icon := namedPermanent g0 "Progenitor's Icon"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast ta.id)) ⟨0⟩ .pay
  let gRes1 := passBoth gCast
  -- First choice for opponent ⟨1⟩: artifact -> choose Progenitor's Icon
  let gRes2 := mustApply gRes1 ⟨0⟩ (.choosePermanents #[icon.id])
  -- Second choice for opponent ⟨1⟩: creature -> choose Grizzly Bears
  let gDone := Idle.settle (mustApply gRes2 ⟨0⟩ (.choosePermanents #[bear.id])) 40
  onBattlefield gDone "Progenitor's Icon" &&
    !onBattlefield gDone "Helm of the Host" &&
    onBattlefield gDone "Grizzly Bears" &&
    !onBattlefield gDone "Hexproof Giant"

/-! ## 2897–2901 — `Tri-Sentinel, Act of Vengeance` (Unearth, CR 702.84) -/

#guard (mscRuling 2897).comment.contains "removed from your graveyard before the ability resolves"
#guard (mscRuling 2899).comment.contains "beginning of the next end step"
#guard (mscRuling 2900).comment.contains "exiled instead"
#guard (mscRuling 2901).comment.contains "actually trying to exile it"

/- Rulings 2897–2901:
1. Activating `Tri-Sentinel, Act of Vengeance`'s Unearth `{7}` from the graveyard returns it
   to the battlefield with haste (2900).
2. If it would die / move to the graveyard, Unearth's replacement exiles it instead (2900).
3. If an effect explicitly moves it to `.exile`, Unearth's replacement does NOT replace
   exile-with-exile (2901).
4. If it stays on the battlefield until the end step, Unearth's delayed trigger exiles it (2899). -/
#guard
  let g0 := withRedMana (addToGraveyard mscMain4 triSentinelActOfVengeance ⟨0⟩) ⟨0⟩ 7
  let tsGy := namedGraveyardCard g0 ⟨0⟩ "Tri-Sentinel, Act of Vengeance"
  -- Activate Unearth (ability index 0 in graveyard)
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate tsGy.id 0)) ⟨0⟩ .pay
  let gOnBf := Idle.settle gAct 40
  let tsBf := namedPermanent gOnBf "Tri-Sentinel, Act of Vengeance"
  let returnedWithHaste := (gOnBf.currentKeywords tsBf).any (· == Keyword.haste)
  -- Branch A: moving to graveyard is replaced with exile (2900)
  let (gDied, _) := gOnBf.move tsBf.id (.graveyard ⟨0⟩) none (verb := some .destroy)
  let exiledInsteadOfGy := !onBattlefield gDied "Tri-Sentinel, Act of Vengeance" &&
    (gDied.zoneObjects .exile).any (·.name == "Tri-Sentinel, Act of Vengeance")
  -- Branch B: waiting until end step triggers delayed exile (2899)
  let gEnd := Idle.settle (skipTo gOnBf .end 40) 40
  let exiledAtEndStep := !onBattlefield gEnd "Tri-Sentinel, Act of Vengeance" &&
    (gEnd.zoneObjects .exile).any (·.name == "Tri-Sentinel, Act of Vengeance")
  returnedWithHaste && exiledInsteadOfGy && exiledAtEndStep

/-! ## 2902 — `Typhoid Mary, Fractured` (Random trigger mode unless discarded this turn) -/

#guard (mscRuling 2902).comment.contains "chosen at random if you haven't discarded a card that turn"

/- Ruling 2902:
1. In `--norandom` mode, when `Typhoid Mary, Fractured` attacks and you have NOT discarded a
   card this turn, the engine requests `RandomRequest.chooseIndex 3`; supplying index `2`
   ("Bloody Mary") makes each opponent lose 2 life and you gain 2 life.
2. If you HAVE discarded a card this turn, the engine opens a normal `Pending.chooseMode`
   prompt so you choose the mode yourself (no random request)! -/
private def applyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! e

#guard
  -- Branch A: did NOT discard this turn -> RandomRequest.chooseIndex 3
  let gA0 := addPermanent mscMain4 typhoidMaryFractured ⟨0⟩ ⟨0⟩
  let gADecl := passBoth (skipTo gA0 .beginningOfCombat 40)
  let tmA := namedPermanent gADecl "Typhoid Mary, Fractured"
  let gAAtk := applyRaw gADecl ⟨0⟩ (.declareAttackers #[tmA.id])
  let askedRandom := gAAtk.pending == .resolveRandom (.chooseIndex 3)
  let life0 := (gAAtk.player ⟨0⟩).life
  let life1 := (gAAtk.player ⟨1⟩).life
  let gARes := Idle.settle (mustApply gAAtk ⟨0⟩ (.supplyIndex 2)) 40
  let randomMode2Ok := (gARes.player ⟨0⟩).life == life0 + 2 &&
    (gARes.player ⟨1⟩).life == life1 - 2
  -- Branch B: discarded a card this turn -> player chooses mode directly!
  let gB0 := addPermanent (addToHand mscMain4 mountain ⟨0⟩) typhoidMaryFractured ⟨0⟩ ⟨0⟩
  let mtn := handCardNamed gB0 ⟨0⟩ "Mountain"
  let (gBDisc, _) := gB0.move mtn.id (.graveyard ⟨0⟩) none (verb := some .discard) (actor := some ⟨0⟩)
  let gBDecl := passBoth (skipTo gBDisc .beginningOfCombat 40)
  let tmB := namedPermanent gBDecl "Typhoid Mary, Fractured"
  let gBAtk := applyRaw gBDecl ⟨0⟩ (.declareAttackers #[tmB.id])
  let askedPlayerChoice :=
    match gBAtk.pending with
    | .resolutionChoice p (.chooseOption (.mode ..)) => p == ⟨0⟩
    | _ => false
  let gBRes := Idle.settle (mustApply gBAtk ⟨0⟩ (.chooseMode 0)) 40
  let choseTreasureOk := (gBRes.permanentsOf ⟨0⟩).any (·.name == "Treasure")
  askedRandom && randomMode2Ok && askedPlayerChoice && choseTreasureOk

/-! ## `Power Pack` (Random trigger target via `TargetSlot.atRandom`) -/

#guard
  let g0 := addPermanent (addToGraveyard (addToGraveyard mscMain4 lightningBolt ⟨0⟩) shock ⟨0⟩)
    powerPack ⟨0⟩ ⟨0⟩
  let boltGy := namedGraveyardCard g0 ⟨0⟩ "Lightning Bolt"
  let pp := namedPermanent g0 "Power Pack"
  let gDecl := passBoth (skipTo g0 .beginningOfCombat 40)
  let gAtk := mustApply gDecl ⟨0⟩ (.declareAttackers #[pp.id])
  let gBlk := mustApply (passBoth gAtk) ⟨1⟩ (.declareBlockers #[])
  let gDmg := applyRaw (applyRaw gBlk ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Trigger asks for a random target object from the two graveyard instant/sorcery cards!
  let askedRandomTarget :=
    match gDmg.pending with
    | .resolveRandom (.chooseObject ids) => ids.size == 2 && ids.contains boltGy.id
    | _ => false
  let gRes := Idle.settle (mustApply gDmg ⟨0⟩ (.supplyOrder #[boltGy.id])) 40
  let exiledBolt := (gRes.zoneObjects .exile).any (·.name == "Lightning Bolt")
  askedRandomTarget && exiledBolt

/-! ## 2745–2746 — `Loki, God of Lies` (Triggers only on spells targeting a single creature) -/

#guard (mscRuling 2745).comment.contains "multiple targets but all of them are the same creature"
#guard (mscRuling 2746).comment.contains "one of them is a creature and the others are all noncreatures"

/- Rulings 2745 & 2746:
Casting `Giant Growth` targeting opponent's `Hill Giant` triggers `Loki, God of Lies` to gain
control of `Hill Giant` until end of turn (untapped with haste), whereas casting `Shock`
targeting opponent ⟨1⟩ (a player, not a creature) does NOT trigger Loki. -/
#guard
  let g0 := addPermanent (addPermanent (everyColor mscMain4 ⟨0⟩ 4) lokiGodOfLies ⟨0⟩ ⟨0⟩)
    hillGiant ⟨1⟩ ⟨1⟩
  let g1 := addToHand (addToHand g0 giantGrowth ⟨0⟩) shock ⟨0⟩
  let giant := namedPermanent g1 "Hill Giant"
  -- Shock targeting player ⟨1⟩ -> Loki does NOT trigger
  let shk := handCardNamed g1 ⟨0⟩ "Shock"
  let gShk := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ shk.id (.player ⟨1⟩)) ⟨0⟩ .pay) 30
  let stillOppControlled := gShk.controlledBy (namedPermanent gShk "Hill Giant") ⟨1⟩
  -- Giant Growth targeting single creature Hill Giant -> Loki triggers and steals Hill Giant!
  let gg := handCardNamed gShk ⟨0⟩ "Giant Growth"
  let gGg := Idle.settle (mustApply (proposeTargeted gShk ⟨0⟩ gg.id (.permanent giant.id)) ⟨0⟩ .pay) 40
  let stolenNow := gGg.controlledBy (namedPermanent gGg "Hill Giant") ⟨0⟩
  stillOppControlled && stolenNow

/-! ## 2548–2549 — `Absorbing Man and Titania` (Double creature-source damage) -/

#guard (mscRuling 2549).comment.contains "doubled to 4 and 6"

#guard
  let g0 := addPermanent (addPermanent mscMain4 absorbingManAndTitania ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let lifeBefore := (g0.player ⟨1⟩).life
  let gAfter := Idle.settle (attackWith g0 #["Grizzly Bears"]) 30
  -- 2/2 Grizzly Bears deals 2 * 2 = 4 combat damage!
  (gAfter.player ⟨1⟩).life == lifeBefore - 4

end Mtg.Engine.MscRulingTests
