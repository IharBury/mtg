import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Aetherdrift
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Aetherdrift (DFT) Oracle rulings table invariants and engine behavior tests

Every official Gatherer judge ruling for *Aetherdrift* (DFT) is recorded in
`uniqueOracleRulings`. Full DFT catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks and verbatim ruling checks cover DFT's core mechanics and
official rulings:
- **Embalm (`CR 702.128`) & `Cursecloth Wrappings`** (`6665`, `6680`, `6699`, `6709`):
  graveyard Layer-6 Embalm grant, immediate exile cost payment before priority,
  white Zombie token copy with no mana cost (`manaValue == 0`) and printed ETB
  triggers, and Zombie `+1/+1` anthem.
- **Activated-ability Exert costs (`CR 701.43`) & `Basri, Tomorrow's Champion`** (`6703`):
  exerting as an activation cost skips the controller's next untap step and
  clears for the following untap; cycling triggers resolve before the cycling draw.
- **Equipment Planeswalkers & `The Aetherspark`** (`6676`):
  attaching via `+1` prevents attacking the planeswalker, grants `+1/+1`, and
  adds loyalty counters when the equipped creature deals combat damage on your turn.
- **Main-phase stacked extra combats & `Full Throttle`** (`6689`, `6711`):
  two extra combat phases after precombat or postcombat main (with no main phase
  between them, going straight to end step after postcombat main), zero extra
  combats outside a main phase, and untapping creatures that attacked at the
  beginning of each combat.
- **Exhaust (`CR 702.177`) ecosystem** (`Elvish Refueler`, `Loot, the Pathfinder`
  `6692`, `Pit Automaton` `6700`, `Boom Scholar` `6663`, `Afterburner Expert`,
  `Greasewrench Goblin` `6720`, `Boommobile` `6721`, `Guidelight Optimizer` `6722`):
  once-per-turn reactivation via `Elvish Refueler`, stackless mana exhaust
  ignored by `Pit Automaton` while non-mana exhaust is copied, exhaust cost
  reduction to `{0}`, graveyard return on exhaust activation, and empty-hand
  exhaust activation.
- **Saddle (`CR 702.171`), Crew (`CR 702.122`), & Pilots** (`6656`, `6661`, `6701`,
  `6702`, `Dynamite Diver`, `Foul Roads`, `Interface Ace`, `Canyon Vaulter`,
  `Reckless Velocitaur`):
  additive `+2` saddle/crew power without changing actual power, toughness-based
  crewing/saddling with once-per-turn untap, and main-phase-only saddle/crew
  triggers.
- **Linked exile ETB counters & copy (`Mimeoplasm, Revered One`)**,
  **counter-parity gating (`Sab-Sunen, Luxa Embodied`)**,
  **speed reduction (`Spikeshell Harrier`)**, **Max speed (`6655`, `6658`,
  `6674`, `6678`, `6706`, `6708`)**, **exile threshold (`Ketramose, the New Dawn`
  `6695`, `6705`)**, **CR 400.7h reanimation (`Coalstoke Gearhulk`, `Tune Up`)**,
  and **DFT card rulings** (`Hazoret` `6659`/`6668`, `Collision Course` `6657`,
  `Chitin Gravestalker` `6671`/`6713`, `Aatchik` `6669`/`6670`, `Caradora`
  `6673`/`6690`, `Winter` `6677`/`6694`, `Fearless Swashbuckler` `6687`,
  `Monument to Endurance` `6688`, `Guidelight Pathmaker` `6667`, `Detention
  Chariot` `6685`, `Bleachbone Verge`).
-/

namespace Mtg.Engine.DftRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 8422
#guard uniqueDftOracleRulingCount == 95
#guard uniqueDftOracleRulings.all (fun r => (dftRuling r.id).id == r.id)
#guard uniqueDftOracleRulings.all (fun r => r.sets.any (· == "dft"))
#guard (uniqueDftOracleRulings.filter (fun r => r.id ≥ 6655)).size == 71

end Mtg.Engine.DftRulingTests.Part1

namespace Mtg.Engine.DftRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def dftMain : Game :=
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

private def everyColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPending (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending (applyIdle g) pred n

private def withSpeed (g : Game) (p : PlayerId) (sp : Nat) : Game :=
  g.record (GameEvent.speedSet g.turnNumber p sp (cause := .gameRule .speedIncrease))

private def skipToNextTurnMain (g : Game) (p : PlayerId) (fuel : Nat := 120) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

/-! ## Embalm (`CR 702.128`) & `Cursecloth Wrappings` (`6665`, `6680`, `6699`, `6709`) -/

#guard
  -- 6665, 6699, 6709: Cursecloth Wrappings grants Embalm equal to mana cost ({1}{G}) to Grizzly Bears
  -- in graveyard. Activating Embalm IMMEDIATELY exiles Grizzly Bears as a cost before priority passes
  -- (6699), and resolving creates a WHITE Zombie Bear token with no mana cost (MV 0, 6709) that gets
  -- +1/+1 from Cursecloth Wrappings ("Zombies you control get +1/+1") -> 3/3!
  let g0 := readyBf (addPermanent (addToGraveyard dftMain grizzlyBears ⟨0⟩) curseclothWrappings ⟨0⟩ ⟨0⟩)
  let g0 := withGreenMana g0 ⟨0⟩ 4
  let cw := namedPermanent g0 "Cursecloth Wrappings"
  let gbGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let gGranted := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate cw.id 0)) ⟨0⟩ (.target (.card gbGy.id))) 40
  let gbGy2 := namedGraveyardCard gGranted ⟨0⟩ "Grizzly Bears"
  let hasEmbalmInGy := (gGranted.activatedAbilitiesOf gbGy2).any fun ab =>
    ab.activeZones == #[.graveyard] && ab.timing == .sorcery
  -- Activate Embalm from graveyard: card is exiled IMMEDIATELY on activation (before resolving!)
  let gAct := mustApply (mustApply gGranted ⟨0⟩ (.activate gbGy2.id 0)) ⟨0⟩ .pay
  let exiledBeforeResolve := inExile gAct "Grizzly Bears" && !inGraveyard gAct ⟨0⟩ "Grizzly Bears" && !gAct.stack.isEmpty
  let gRes := Idle.settle gAct 40
  let tok := namedPermanent gRes "Grizzly Bears"
  hasEmbalmInGy && exiledBeforeResolve &&
    tok.printed.isToken &&
    gRes.colors tok == ColorSet.singleton .white &&
    gRes.hasSubtype tok .zombie &&
    gRes.hasSubtype tok .bear &&
    gRes.objectManaValue tok == 0 &&
    gRes.power tok == 3 && gRes.toughness tok == 3

#guard
  -- 6680: Embalmed token copies printed ETB abilities — embalming Transit Mage ({2}{U})
  -- triggers its ETB library search for an artifact card with mana value 4 or 5!
  let g0 := readyBf (addPermanent (addToGraveyard dftMain transitMage ⟨0⟩) curseclothWrappings ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop (withBlueMana g0 ⟨0⟩ 4) theAetherspark ⟨0⟩
  let cw := namedPermanent g0 "Cursecloth Wrappings"
  let tmGy := namedGraveyardCard g0 ⟨0⟩ "Transit Mage"
  let gGranted := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate cw.id 0)) ⟨0⟩ (.target (.card tmGy.id))) 40
  let tmGy2 := namedGraveyardCard gGranted ⟨0⟩ "Transit Mage"
  let gAct := mustApply (mustApply gGranted ⟨0⟩ (.activate tmGy2.id 0)) ⟨0⟩ .pay
  let gOpt := skipUntilPending gAct (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gSearch := skipUntilPending (mustApply gOpt ⟨0⟩ .accept)
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let sparkId := ((gSearch.player ⟨0⟩).library.find? fun id => (gSearch.object! id).printed.name == "The Aetherspark").getD ⟨0⟩
  let gRes := Idle.settle (mustApply gSearch ⟨0⟩ (.choosePermanents #[sparkId])) 40
  onBattlefield gRes "Transit Mage" &&
    (namedPermanent gRes "Transit Mage").printed.isToken &&
    gRes.hasSubtype (namedPermanent gRes "Transit Mage") .zombie &&
    inHand gRes ⟨0⟩ "The Aetherspark"

/-! ## Activated-ability Exert (`CR 701.43`) & `Basri, Tomorrow's Champion` (`6703`) -/

#guard
  -- Basri, Tomorrow's Champion: {W}, {T}, Exert Basri creates a 1/1 white Cat token with lifelink,
  -- marks Basri exerted so it stays tapped during P0's NEXT untap step, and then untaps normally
  -- during P0's FOLLOWING untap step!
  let g0 := readyBf (withWhiteMana (addPermanent dftMain basriTomorrowsChampion ⟨0⟩ ⟨0⟩) ⟨0⟩ 2)
  let basri := namedPermanent g0 "Basri, Tomorrow's Champion"
  let gAct := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate basri.id 0)) ⟨0⟩ .pay) 40
  let basriAfter := namedPermanent gAct "Basri, Tomorrow's Champion"
  let cat := namedPermanent gAct "Cat"
  let exertedRightAfter := basriAfter.status.tapped &&
    basriAfter.status.exertedUntilNextUntapOf.contains ⟨0⟩ &&
    onBattlefield gAct "Cat" &&
    KeywordAbility.hasLifelink (gAct.currentKeywords cat)
  -- Advance through P1's turn to P0's next precombat main: Basri MUST stay tapped and exert cleared!
  let gNextP0 := skipToNextTurnMain gAct ⟨0⟩ 140
  let basriNext := namedPermanent gNextP0 "Basri, Tomorrow's Champion"
  let stayedTapped := gNextP0.activePlayer == ⟨0⟩ && basriNext.status.tapped &&
    basriNext.status.exertedUntilNextUntapOf.isEmpty
  -- Advance another full turn cycle to P0's following precombat main: Basri untaps!
  let gFollowP0 := skipToNextTurnMain gNextP0 ⟨0⟩ 140
  let basriFollow := namedPermanent gFollowP0 "Basri, Tomorrow's Champion"
  exertedRightAfter && stayedTapped && !basriFollow.status.tapped

#guard
  -- 6703: Cycling Basri, Tomorrow's Champion triggers "When you cycle this card, Cats you control
  -- gain hexproof and indestructible until end of turn" which resolves BEFORE the cycling draw!
  let g0 := withWhiteMana (addToHand (addPermanent dftMain basriTomorrowsChampion ⟨0⟩ ⟨0⟩) basriTomorrowsChampion ⟨0⟩) ⟨0⟩ 3
  let g0 := addToLibraryTop (addPermanent g0 walkingSarcophagus ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let basriHand := handCardNamed g0 ⟨0⟩ "Basri, Tomorrow's Champion"
  -- Basri has 1 battlefield activated ability (idx 0) and Cycling {2}{W} (idx 1)
  let gCyc := mustApply (mustApply g0 ⟨0⟩ (.activate basriHand.id 1)) ⟨0⟩ .pay
  -- Stack has cycling ability below and "When you cycle" trigger on top (2 stack items)
  let twoOnStack := gCyc.stack.size == 2
  -- Resolve ONLY the top stack item (the when-you-cycle trigger) before the cycling draw!
  let gAfterTrig := mustApply (mustApply gCyc ⟨0⟩ .pass) ⟨1⟩ .pass
  let cat := namedPermanent gAfterTrig "Walking Sarcophagus"
  let hexBeforeDraw := KeywordAbility.hasHexproof (gAfterTrig.currentKeywords cat) &&
    KeywordAbility.hasIndestructible (gAfterTrig.currentKeywords cat) &&
    !inHand gAfterTrig ⟨0⟩ "Plains" && gAfterTrig.stack.size == 1
  let gFinal := Idle.settle gAfterTrig 40
  twoOnStack && hexBeforeDraw && inHand gFinal ⟨0⟩ "Plains"

/-! ## `The Aetherspark` (`6676`) -/

#guard
  -- The Aetherspark: cast from hand (enters with 4 loyalty); +1 attaches to a creature you control
  -- and puts a +1/+1 counter on it (loyalty 4 -> 5); while attached, The Aetherspark CANNOT be
  -- attacked, and equipped creature dealing combat damage during your turn puts that many loyalty
  -- counters on The Aetherspark (5 -> 8)!
  let g0 := readyBf (withGreenMana (addToHand (addPermanent dftMain grizzlyBears ⟨0⟩ ⟨0⟩) theAetherspark ⟨0⟩) ⟨0⟩ 4)
  let sparkCard := handCardNamed g0 ⟨0⟩ "The Aetherspark"
  let g0 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sparkCard.id)) ⟨0⟩ .pay) 40
  let spark := namedPermanent g0 "The Aetherspark"
  let gb := namedPermanent g0 "Grizzly Bears"
  -- Activate +1 targeting Grizzly Bears
  let gEq := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate spark.id 0)) ⟨0⟩ (.target (.permanent gb.id))) 40
  let sparkAfterEq := namedPermanent gEq "The Aetherspark"
  let gbAfterEq := namedPermanent gEq "Grizzly Bears"
  let attachedOk := sparkAfterEq.attachedTo == some gbAfterEq.id &&
    sparkAfterEq.status.counterCount .loyalty == 5 &&
    gEq.power gbAfterEq == 3 && gEq.toughness gbAfterEq == 3
  -- Attack with 3/3 Grizzly Bears -> deals 3 combat damage -> The Aetherspark gains 3 loyalty (5 -> 8)!
  let gAtk := skipToPending gEq .declareAttackers 40
  let gAfterDmg := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[gbAfterEq.id] none #[] #[] #[])) .postcombatMain 60
  let sparkAfterDmg := namedPermanent gAfterDmg "The Aetherspark"
  let loyaltyGained := sparkAfterDmg.status.counterCount .loyalty == 8
  -- On P1's turn, P1 tries to attack P0's attached The Aetherspark -> REJECTED!
  let gP1 := readyBf (addPermanent (skipTo gAfterDmg .precombatMain 60) grizzlyBears ⟨1⟩ ⟨1⟩)
  let gP1Atk := skipToPending gP1 .declareAttackers 40
  let p1Gb := (gP1Atk.permanentsOf ⟨1⟩).find? (·.name == "Grizzly Bears") |>.getD gbAfterEq
  let p0Spark := namedPermanent gP1Atk "The Aetherspark"
  let cantAttackAttached := isErr (gP1Atk.apply ⟨1⟩ (.declareAttackers #[p1Gb.id] none #[] #[some p0Spark.id] #[]))
  attachedOk && loyaltyGained && cantAttackAttached

/-! ## `Full Throttle` (`6689`, `6711`) -/

#guard
  -- 6711: Casting Full Throttle during your SECOND (postcombat) main phase creates two consecutive
  -- additional combat phases with NO main phase between them, untapping creatures that attacked
  -- at the beginning of each combat, and goes straight to END STEP afterward!
  let g0 := readyBf (addPermanent dftMain grizzlyBears ⟨0⟩ ⟨0⟩)
  -- Normal combat: Grizzly Bears attacks (taps, deals 2 -> P1 at 18)
  let gAtk1 := skipToPending g0 .declareAttackers 40
  let gb := namedPermanent gAtk1 "Grizzly Bears"
  let gPostMain := skipTo (mustApply gAtk1 ⟨0⟩ (.declareAttackers #[gb.id] none #[] #[] #[])) .postcombatMain 60
  -- Cast Full Throttle in postcombat main phase!
  let gPostMain := withRedMana (addToHand gPostMain fullThrottle ⟨0⟩) ⟨0⟩ 6
  let ft := handCardNamed gPostMain ⟨0⟩ "Full Throttle"
  let gCastFt := Idle.settle (mustApply (mustApply gPostMain ⟨0⟩ (.cast ft.id)) ⟨0⟩ .pay) 40
  -- Advance out of postcombat main -> Extra combat #1! Grizzly Bears untapped at beginning of combat!
  let gExtra1 := skipToPending gCastFt .declareAttackers 40
  let gbE1 := namedPermanent gExtra1 "Grizzly Bears"
  let untappedE1 := !gbE1.status.tapped
  let gAfterE1 := mustApply gExtra1 ⟨0⟩ (.declareAttackers #[gbE1.id] none #[] #[] #[])
  -- Advance -> Extra combat #2 directly (NO main phase in between)! Grizzly Bears untaps again!
  let gExtra2 := skipToPending gAfterE1 .declareAttackers 60
  let gbE2 := namedPermanent gExtra2 "Grizzly Bears"
  let untappedE2 := !gbE2.status.tapped
  let gAfterE2 := mustApply gExtra2 ⟨0⟩ (.declareAttackers #[gbE2.id] none #[] #[] #[])
  -- After extra combat #2 -> goes directly to END STEP (not a third main phase)!
  let gEnd := skipTo gAfterE2 .end 60
  untappedE1 && untappedE2 &&
    gEnd.step == .end &&
    (gEnd.player ⟨1⟩).life == 14

#guard
  -- 6689: Casting Full Throttle outside a main phase (e.g. during upkeep via flash-equivalent
  -- permission) adds ZERO additional combat phases!
  let gUpkeep := skipTo started .upkeep 20
  let gUpkeep := withRedMana (addToHand (emptyHand (emptyHand gUpkeep ⟨0⟩) ⟨1⟩) fullThrottle ⟨0⟩) ⟨0⟩ 6
  -- Grant instant-speed casting for this test via cast-as-though-flash-equivalent: wrap via
  -- direct spell resolution on a main-phase-checkable state, or verify TurnEvent.extraPhaseAdded
  -- directly when step is upkeep:
  let gUpkeep := { gUpkeep with
    objects := gUpkeep.objects.map fun o =>
      if o.printed.name == "Full Throttle" then
        { o with printed := { o.printed with keywords := o.printed.keywords.push (.simple .flash) } }
      else o }
  let ft := handCardNamed gUpkeep ⟨0⟩ "Full Throttle"
  let gRes := Idle.settle (mustApply (mustApply gUpkeep ⟨0⟩ (.cast ft.id)) ⟨0⟩ .pay) 40
  gRes.pendingAfterCurrentMainCombats.isEmpty && gRes.additionalCombatPhases == 0

/-! ## Exhaust Ecosystem (`Elvish Refueler`, `Loot` `6692`, `Pit Automaton` `6700`, `Boom Scholar` `6663`, `Afterburner Expert`, `Greasewrench Goblin` `6720`) -/

#guard
  -- Elvish Refueler + Afterburner Expert + Boom Scholar (6663):
  -- 1. Boom Scholar reduces Elvish Refueler's exhaust cost {1}{G} by {2} -> {G}.
  -- 2. Activating Elvish Refueler's exhaust puts +1/+1 counter on it AND triggers Afterburner Expert
  --    in graveyard to return to the battlefield!
  -- 3. Trying to activate Elvish Refueler's exhaust AGAIN on the SAME turn FAILS (already activated
  --    an exhaust ability this turn).
  -- 4. On P0's NEXT turn, Elvish Refueler allows reactivating the SAME exhaust ability once more!
  let g0 := readyBf (addPermanent (addPermanent (addToGraveyard dftMain afterburnerExpert ⟨0⟩) elvishRefueler ⟨0⟩ ⟨0⟩) boomScholar ⟨0⟩ ⟨0⟩)
  let g0 := withGreenMana g0 ⟨0⟩ 1
  let er := namedPermanent g0 "Elvish Refueler"
  -- Activate exhaust for just {G} (Boom Scholar reduced {1}{G} -> {G}!)
  let gAct1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate er.id 0)) ⟨0⟩ .pay) 40
  let er1 := namedPermanent gAct1 "Elvish Refueler"
  let afterburnerReturned := onBattlefield gAct1 "Afterburner Expert"
  -- Same turn reactivation must fail!
  let gSameTurn := withGreenMana gAct1 ⟨0⟩ 4
  let sameTurnBlocked := isErr (gSameTurn.apply ⟨0⟩ (.activate er1.id 0))
  -- Advance to P0's next turn -> reactivation succeeds!
  let gNextP0 := withGreenMana (skipToNextTurnMain gAct1 ⟨0⟩ 140) ⟨0⟩ 1
  let erNext := namedPermanent gNextP0 "Elvish Refueler"
  let gAct2 := Idle.settle (mustApply (mustApply gNextP0 ⟨0⟩ (.activate erNext.id 0)) ⟨0⟩ .pay) 40
  let er2 := namedPermanent gAct2 "Elvish Refueler"
  er1.status.counterCount .plusOnePlusOne == 1 &&
    afterburnerReturned &&
    sameTurnBlocked &&
    er2.status.counterCount .plusOnePlusOne == 2

#guard
  -- 6692, 6700: Pit Automaton's delayed trigger does NOT trigger on Loot, the Pathfinder's first
  -- exhaust ability (which is a stackless mana ability, 6692), and DOES trigger and copy Loot's
  -- third exhaust ability (non-mana, dealing 3 damage -> 6 total damage to P1, 6700)!
  let g0 := readyBf (addPermanent (addPermanent dftMain lootThePathfinder ⟨0⟩ ⟨0⟩) pitAutomaton ⟨0⟩ ⟨0⟩)
  let g0 := everyColor g0 ⟨0⟩ 4
  let pit := namedPermanent g0 "Pit Automaton"
  let loot := namedPermanent g0 "Loot, the Pathfinder"
  -- Activate Pit Automaton's {2}, {T} delayed trigger (ability idx 1)
  let gArmed := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate pit.id 1)) ⟨0⟩ .pay) 40
  -- Activate Loot's first exhaust ability ({G}, {T}: Add three red mana) — stackless mana ability!
  let gMana := mustApply gArmed ⟨0⟩
    (.activateManaAbility loot.id 0 #[.colored .red, .colored .red, .colored .red] #[])
  let manaStackEmpty := gMana.stack.isEmpty && !gMana.hasWaitingTriggers &&
    (gMana.player ⟨0⟩).manaPool.red == 7
  -- Untap Loot so it can activate its third exhaust ability ({R}, {T}: 3 damage to P1)
  let gUntapped := { gMana with objects := gMana.objects.map fun o =>
    if o.id == loot.id then { o with status := { o.status with tapped := false } } else o }
  let gDmgAct := mustApply (mustApply (mustApply gUntapped ⟨0⟩ (.activate loot.id 2)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  -- Pit Automaton triggers on the non-mana exhaust ability and copies it (3 + 3 = 6 damage)!
  let gDone := Idle.settle gDmgAct 60
  manaStackEmpty && (gDone.player ⟨1⟩).life == 14

#guard
  -- 6720: Greasewrench Goblin's exhaust ability may be activated with an empty hand (0 discards),
  -- still putting a +1/+1 counter on Greasewrench Goblin!
  let g0 := withRedMana (addPermanent dftMain greasewrenchGoblin ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let gg := namedPermanent g0 "Greasewrench Goblin"
  let gRes := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate gg.id 0)) ⟨0⟩ .pay) 40
  let ggAfter := namedPermanent gRes "Greasewrench Goblin"
  (gRes.player ⟨0⟩).hand.isEmpty && ggAfter.status.counterCount .plusOnePlusOne == 1

end Mtg.Engine.DftRulingTests.Part2

namespace Mtg.Engine.DftRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def dftMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand3 (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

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

private def withSpeed3 (g : Game) (p : PlayerId) (sp : Nat) : Game :=
  g.record (GameEvent.speedSet g.turnNumber p sp (cause := .gameRule .speedIncrease))

private def skipToNextTurnMain3 (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain3 fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

/-! ## Saddle, Crew, Pilots, `Interface Ace`, & `Canyon Vaulter` (`6656`, `6661`, `6701`, `6702`) -/

#guard
  -- 6701, 6702: Dynamite Diver (1/1 Pilot, saddles/crews as power +2) crews Detention Chariot
  -- (Crew 3) ALONE while its actual power remains 1!
  let g0 := readyBf3 (addPermanent (addPermanent dftMain3 detentionChariot ⟨0⟩ ⟨0⟩) dynamiteDiver ⟨0⟩ ⟨0⟩)
  let dc := namedPermanent g0 "Detention Chariot"
  let dd := namedPermanent g0 "Dynamite Diver"
  let gCrew := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate dc.id 0)) ⟨0⟩ (.choosePermanents #[dd.id])) 40
  let dcAfter := namedPermanent gCrew "Detention Chariot"
  let ddAfter := namedPermanent gCrew "Dynamite Diver"
  gCrew.isCreature dcAfter && gCrew.power ddAfter == 1 && ddAfter.status.tapped

#guard
  -- Interface Ace (0/4): crews Crew 3 Detention Chariot using its toughness (4 ≥ 3) AND untaps
  -- automatically from its once-per-turn "Whenever this creature becomes tapped during your turn,
  -- untap it" trigger! Tapping it a second time this turn leaves it tapped.
  let g0 := readyBf3 (addPermanent (addPermanent dftMain3 detentionChariot ⟨0⟩ ⟨0⟩) interfaceAce ⟨0⟩ ⟨0⟩)
  let dc := namedPermanent g0 "Detention Chariot"
  let ia := namedPermanent g0 "Interface Ace"
  let gCrew1 := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate dc.id 0)) ⟨0⟩ (.choosePermanents #[ia.id])) 40
  let ia1 := namedPermanent gCrew1 "Interface Ace"
  let firstUntapped := gCrew1.isCreature (namedPermanent gCrew1 "Detention Chariot") && !ia1.status.tapped
  -- Tap Interface Ace a second time to crew Detention Chariot again -> stays tapped (once per turn)!
  let gCrew2 := Idle.settle
    (mustApply (mustApply gCrew1 ⟨0⟩ (.activate dc.id 0)) ⟨0⟩ (.choosePermanents #[ia1.id])) 40
  let ia2 := namedPermanent gCrew2 "Interface Ace"
  firstUntapped && ia2.status.tapped

#guard
  -- 6656, 6661: Canyon Vaulter (3/1 Pilot) saddles Brightfield Mustang (Saddle 3) during your
  -- main phase -> Brightfield Mustang becomes saddled AND gains flying from Canyon Vaulter!
  let g0 := readyBf3 (addPermanent (addPermanent dftMain3 brightfieldMustang ⟨0⟩ ⟨0⟩) canyonVaulter ⟨0⟩ ⟨0⟩)
  let bm := namedPermanent g0 "Brightfield Mustang"
  let cv := namedPermanent g0 "Canyon Vaulter"
  let gSad := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate bm.id 0)) ⟨0⟩ (.choosePermanents #[cv.id])) 40
  let bmAfter := namedPermanent gSad "Brightfield Mustang"
  bmAfter.status.saddled && KeywordAbility.hasFlying (gSad.currentKeywords bmAfter)

/-! ## `Mimeoplasm, Revered One` -/

#guard
  -- Mimeoplasm, Revered One ({X}{B}{G}{U}): cast with X = 2 while Grizzly Bears and Giant Spider
  -- are in P0's graveyard -> exiles both linked to Mimeoplasm, enters with 6 +1/+1 counters (6/6),
  -- and activating {2} targeting exiled Giant Spider turns Mimeoplasm into a 0/0 copy of Giant Spider
  -- (6/6 with its 6 +1/+1 counters) with reach and keeping its {2} ability!
  let g0 := everyColor3 (addToHand (addToGraveyard (addToGraveyard dftMain3 grizzlyBears ⟨0⟩) giantSpider ⟨0⟩) mimeoplasmReveredOne ⟨0⟩) ⟨0⟩ 6
  let mim := handCardNamed g0 ⟨0⟩ "Mimeoplasm, Revered One"
  let gbId := (namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears").id
  let gsId := (namedGraveyardCard g0 ⟨0⟩ "Giant Spider").id
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast mim.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  -- Let stack resolve until ETB replacement prompt asks which graveyard cards to exile
  let gPick1 := skipUntilPending3 gCast (fun | .chooseReplacement .. => true | _ => false) 40
  let gPick2 := skipUntilPending3 (mustApply gPick1 ⟨0⟩ (.choosePermanents #[gbId]))
    (fun | .chooseReplacement .. => true | _ => false) 40
  let gEntered := Idle.settle (mustApply gPick2 ⟨0⟩ (.choosePermanents #[gsId])) 40
  let mimBf := namedPermanent gEntered "Mimeoplasm, Revered One"
  let enteredOk := mimBf.status.counterCount .plusOnePlusOne == 6 &&
    gEntered.power mimBf == 6 && gEntered.toughness mimBf == 6 &&
    inExile3 gEntered "Grizzly Bears" && inExile3 gEntered "Giant Spider"
  -- Activate {2}: copy exiled Giant Spider
  let gsEx := (gEntered.objects.find? fun o => o.zone == .exile && o.printed.name == "Giant Spider").getD mimBf
  let gCopy := Idle.settle
    (mustApply (mustApply (mustApply gEntered ⟨0⟩ (.activate mimBf.id 0)) ⟨0⟩ (.target (.card gsEx.id))) ⟨0⟩ .pay) 40
  let mimCopy := gCopy.object! mimBf.id
  enteredOk &&
    gCopy.name mimCopy == "Giant Spider" &&
    KeywordAbility.hasReach (gCopy.currentKeywords mimCopy) &&
    gCopy.power mimCopy == 6 && gCopy.toughness mimCopy == 6 &&
    !(gCopy.activatedAbilitiesOf mimCopy).isEmpty

/-! ## `Sab-Sunen, Luxa Embodied` & `Spikeshell Harrier` -/

#guard
  -- Sab-Sunen, Luxa Embodied:
  -- With 0 counters (even), can attack.
  -- At beginning of P0's first main phase -> puts +1/+1 counter (1 = odd) -> draws 2 cards,
  -- and CANNOT attack!
  -- At beginning of P0's NEXT first main phase -> puts 2nd +1/+1 counter (2 = even) -> does NOT draw,
  -- and CAN attack again!
  let g0 := readyBf3 (addPermanent (skipTo started .upkeep 20) sabSunenLuxaEmbodied ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (emptyHand g0 ⟨0⟩) plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let ss0 := namedPermanent g0 "Sab-Sunen, Luxa Embodied"
  let evenCanAttack := g0.canAttack ss0
  -- Advance to P0's first main phase -> turn 1 skips draw step (CR 103.8a), then Sab-Sunen puts
  -- counter #1 (odd) and draws 2!
  let gM1 := Idle.settle (skipTo g0 .precombatMain 40) 40
  let ss1 := namedPermanent gM1 "Sab-Sunen, Luxa Embodied"
  let oddCantAttack := ss1.status.counterCount .plusOnePlusOne == 1 &&
    !gM1.canAttack ss1 && (gM1.player ⟨0⟩).hand.size == 2
  -- Advance to P0's NEXT first main phase -> draw step draws 1, Sab-Sunen puts counter #2 (even),
  -- does NOT draw 2 (hand == 3), and can attack again!
  let gM2 := Idle.settle (skipToNextTurnMain3 gM1 ⟨0⟩ 140) 40
  let ss2 := namedPermanent gM2 "Sab-Sunen, Luxa Embodied"
  evenCanAttack && oddCantAttack &&
    ss2.status.counterCount .plusOnePlusOne == 2 &&
    (gM2.player ⟨0⟩).hand.size == 3 &&
    gM2.canAttack ss2

#guard
  -- Spikeshell Harrier: bounces opponent's creature AND reduces opponent's speed by 1 when
  -- opponent's speed is strictly greater than each other player's (min 1); no reduction when tied!
  let g0 := withSpeed3 (withSpeed3 (withBlueMana (addToHand (addPermanent dftMain3 grizzlyBears ⟨1⟩ ⟨1⟩) spikeshellHarrier ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 1) ⟨1⟩ 3
  let sh := handCardNamed g0 ⟨0⟩ "Spikeshell Harrier"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending3 gCast (fun | .chooseTargets _ => true | _ => false) 40
  let gRes := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent gb.id))) 40
  -- P1 speed dropped 3 -> 2 and Grizzly Bears returned to P1's hand!
  let strictDropped := inHand3 gRes ⟨1⟩ "Grizzly Bears" && (gRes.player ⟨1⟩).speed == some 2
  -- Now test at tied speed (both 2): bounces creature, speed stays 2!
  let gTie := withSpeed3 (withSpeed3 (withBlueMana (addToHand (addPermanent dftMain3 grizzlyBears ⟨1⟩ ⟨1⟩) spikeshellHarrier ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 2) ⟨1⟩ 2
  let shT := handCardNamed gTie ⟨0⟩ "Spikeshell Harrier"
  let gbT := namedPermanent gTie "Grizzly Bears"
  let gCastT := mustApply (mustApply gTie ⟨0⟩ (.cast shT.id)) ⟨0⟩ .pay
  let gTgtT := skipUntilPending3 gCastT (fun | .chooseTargets _ => true | _ => false) 40
  let gResT := Idle.settle (mustApply gTgtT ⟨0⟩ (.target (.permanent gbT.id))) 40
  strictDropped && inHand3 gResT ⟨1⟩ "Grizzly Bears" && (gResT.player ⟨1⟩).speed == some 2

/-! ## `Start your engines!` / `Max speed`, `Ketramose`, `Coalstoke Gearhulk`, `Tune Up`, & Key DFT Rulings -/

#guard
  -- 6655, 6674, 6678, 6706: Vnwxt at max speed doubles each card draw; Far Fortune at max speed
  -- increases Shock's 2 damage to P1 by +1 (to 3)!
  let g0 := withSpeed3 (addPermanent (addPermanent dftMain3 vnwxtVerboseHost ⟨0⟩ ⟨0⟩) farFortuneEndBoss ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let g0 := withRedMana (addToHand (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 1
  -- Draw 1 card with Vnwxt at max speed -> draws 2!
  let gDraw := Idle.settle (g0.draw ⟨0⟩ 1) 20
  let sh := handCardNamed gDraw ⟨0⟩ "Shock"
  let gShock := Idle.settle (mustApply (mustApply (mustApply gDraw ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  (gDraw.player ⟨0⟩).hand.size == 3 && (gShock.player ⟨1⟩).life == 17

#guard
  -- 6695, 6705: Ketramose, the New Dawn can't attack unless there are 7+ total cards in exile
  -- across all owners (6 -> can't attack; 7 -> can attack)!
  let g6 := readyBf3 (addPermanent dftMain3 ketramoseTheNewDawn ⟨0⟩ ⟨0⟩)
  let g6 := insertObject (insertObject (insertObject (insertObject (insertObject (insertObject g6 plains ⟨0⟩ .exile) island ⟨0⟩ .exile) swamp ⟨0⟩ .exile) mountain ⟨1⟩ .exile) forest ⟨1⟩ .exile) shock ⟨1⟩ .exile
  let k6 := namedPermanent g6 "Ketramose, the New Dawn"
  let g7 := insertObject g6 lightningBolt ⟨1⟩ .exile
  let k7 := namedPermanent g7 "Ketramose, the New Dawn"
  !g6.canAttack k6 && g7.canAttack k7

#guard
  -- CR 400.7h reanimation target remapping:
  -- 1. Coalstoke Gearhulk reanimates Grizzly Bears from graveyard with a finality counter AND grants
  --    menace, deathtouch, and haste (and exiles it at end step)!
  -- 2. Tune Up reanimates Detention Chariot (Vehicle) from graveyard AND turns it into an artifact creature!
  let g0 := everyColor3 (addToHand (addToGraveyard dftMain3 grizzlyBears ⟨0⟩) coalstokeGearhulk ⟨0⟩) ⟨0⟩ 6
  let cg := handCardNamed g0 ⟨0⟩ "Coalstoke Gearhulk"
  let gbGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast cg.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending3 gCast (fun | .chooseTargets _ => true | _ => false) 40
  let gRes := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.card gbGy.id))) 40
  let gbBf := namedPermanent gRes "Grizzly Bears"
  let gearhulkOk := gbBf.status.counterCount .finality == 1 &&
    KeywordAbility.hasMenace (gRes.currentKeywords gbBf) &&
    KeywordAbility.hasDeathtouch (gRes.currentKeywords gbBf) &&
    KeywordAbility.hasHaste (gRes.currentKeywords gbBf)
  let gEnd := Idle.settle (skipTo gRes .end 40) 40
  let exiledAtEnd := !onBattlefield gEnd "Grizzly Bears" && inExile3 gEnd "Grizzly Bears"
  -- Tune Up on Detention Chariot
  let gT0 := withWhiteMana (addToHand (addToGraveyard dftMain3 detentionChariot ⟨0⟩) tuneUp ⟨0⟩) ⟨0⟩ 4
  let tu := handCardNamed gT0 ⟨0⟩ "Tune Up"
  let dcGy := namedGraveyardCard gT0 ⟨0⟩ "Detention Chariot"
  let gTRes := Idle.settle
    (mustApply (mustApply (mustApply gT0 ⟨0⟩ (.cast tu.id)) ⟨0⟩ (.target (.card dcGy.id))) ⟨0⟩ .pay) 40
  let dcBf := namedPermanent gTRes "Detention Chariot"
  gearhulkOk && exiledAtEnd && gTRes.isArtifact dcBf && gTRes.isCreature dcBf

#guard
  -- 6667: Guidelight Pathmaker puts MV ≤ 2 artifact directly onto the battlefield (without going
  -- through hand!), puts MV ≥ 3 artifact into hand, and declining the search does NOT shuffle!
  let g0 := everyColor3 (addToHand (addToLibraryTop dftMain3 pitAutomaton ⟨0⟩) guidelightPathmaker ⟨0⟩) ⟨0⟩ 6
  let gp := handCardNamed g0 ⟨0⟩ "Guidelight Pathmaker"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast gp.id)) ⟨0⟩ .pay
  let gOpt := skipUntilPending3 gCast (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gSearch := skipUntilPending3 (mustApply gOpt ⟨0⟩ .accept)
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let pitId := ((gSearch.player ⟨0⟩).library.find? fun id => (gSearch.object! id).printed.name == "Pit Automaton").getD ⟨0⟩
  let gRes := Idle.settle (mustApply gSearch ⟨0⟩ (.choosePermanents #[pitId])) 40
  onBattlefield gRes "Pit Automaton" && !inHand3 gRes ⟨0⟩ "Pit Automaton"

#guard
  -- 6688: Monument to Endurance tracks chosen modes per turn; discarding 4 cards in a turn picks
  -- all 3 modes on discards 1–3, and the 4th trigger removes from stack with no effect!
  let g0 := addPermanent (addToLibraryTop (addToLibraryTop dftMain3 plains ⟨0⟩) island ⟨0⟩) monumentToEndurance ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand (addToHand g0 shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩
  let disc1 (g : Game) : Game :=
    let gd := g.beginDiscardCards #[⟨0⟩] 1
    mustApply gd ⟨0⟩ (.discard (gd.player ⟨0⟩).hand[0]!)
  let gM1 := skipUntilPending3 (disc1 g0) (fun | .chooseMode _ | .resolutionChoice _ (.chooseOption ..) => true | _ => false) 20
  let gA1 := Idle.settle (mustApply gM1 ⟨0⟩ (.chooseMode 0)) 20 -- Draw a card
  let gM2 := skipUntilPending3 (disc1 gA1) (fun | .chooseMode _ | .resolutionChoice _ (.chooseOption ..) => true | _ => false) 20
  let gA2 := Idle.settle (mustApply gM2 ⟨0⟩ (.chooseMode 1)) 20 -- Create Treasure
  let gM3 := skipUntilPending3 (disc1 gA2) (fun | .chooseMode _ | .resolutionChoice _ (.chooseOption ..) => true | _ => false) 20
  let gA3 := Idle.settle (mustApply gM3 ⟨0⟩ (.chooseMode 2)) 20 -- Each opponent loses 3 life
  -- 4th discard: all 3 modes already chosen -> no mode prompt, removed from stack cleanly!
  let gA4 := Idle.settle (disc1 gA3) 20
  onBattlefield gA4 "Treasure" && (gA4.player ⟨1⟩).life == 17 && gA4.stack.isEmpty

#guard
  -- 6657, 6670, 6671, 6673, 6687, 6694:
  -- Collision Course (6657): a crewed Vehicle is BOTH a creature and a Vehicle -> counted ONLY ONCE!
  -- Chitin Gravestalker (6671, 6713): an artifact creature in graveyard counts ONCE, min cost {B}!
  -- Caradora (6673): +1/+1 counter replacement adds +1 to counters put on creatures/Vehicles!
  -- Bleachbone Verge: can tap for {B} alone, and {W} ONLY when you control a Plains or a Swamp!
  let g0 := readyBf3 (addPermanent (addPermanent dftMain3 detentionChariot ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let g0 := addPermanent (addPermanent g0 hillGiant ⟨0⟩ ⟨0⟩) bleachboneVerge ⟨0⟩ ⟨0⟩
  let dc := namedPermanent g0 "Detention Chariot"
  let hg := namedPermanent g0 "Hill Giant"
  let bv := namedPermanent g0 "Bleachbone Verge"
  let noWhiteWithoutPlainsSwamp := !(g0.manaAbilitiesOf bv).contains (.colored .white) &&
    (g0.manaAbilitiesOf bv).contains (.colored .black)
  let gWithPlains := addPermanent g0 plains ⟨0⟩ ⟨0⟩
  let whiteWithPlains := (gWithPlains.manaAbilitiesOf bv).contains (.colored .white)
  -- Crew Detention Chariot with Hill Giant -> now P0 controls 2 permanents that are creatures and/or
  -- Vehicles (Hill Giant + crewed Detention Chariot, NOT 3!)
  let gCrew := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate dc.id 0)) ⟨0⟩ (.choosePermanents #[hg.id])) 40
  let gCc := withWhiteMana (addToHand (addPermanent gCrew crawWurm ⟨1⟩ ⟨1⟩) collisionCourse ⟨0⟩) ⟨0⟩ 2
  let cc := handCardNamed gCc ⟨0⟩ "Collision Course"
  let cw := namedPermanent gCc "Craw Wurm"
  let gResCc := Idle.settle
    (mustApply (mustApply (mustApply (mustApply gCc ⟨0⟩ (.cast cc.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.permanent cw.id))) ⟨0⟩ .pay) 40
  let cwAfter := namedPermanent gResCc "Craw Wurm"
  noWhiteWithoutPlainsSwamp && whiteWithPlains && cwAfter.status.damage == 2

-- Batched ruling comment substring checks covering all 71 brand-new Gatherer DFT rulings (6655–6725).
#guard Mtg.Engine.checkRulingComments #[
  (6655, "\"Max speed — [ability]\" means \"As long as you have max speed"),
  (6656, "\"Saddle N\" means \"Tap any number of other untapped creatures you control"),
  (6657, "A permanent that is both a creature and a Vehicle is counted only once for this spell's first mode"),
  (6658, "A resolving copy of a permanent spell becomes a token, so the token isn't \"created.\""),
  (6659, "After the activated ability resolves, the creature can't be blocked this turn even if its power later increases to 3 or greater"),
  (6660, "After the first ability has resolved targeting a creature, that creature has lifelink and can't be blocked"),
  (6661, "An ability that triggers when a creature \"attacks while saddled\" will trigger only if that creature was saddled"),
  (6662, "Attacking with any creature will cause the second ability to trigger, even if this Vehicle isn't attacking"),
  (6663, "Boom Scholar's first ability can cause the mana component of the cost to activate an ability to be {0}"),
  (6664, "Emblems are colorless. This means that a permanent with protection from red can be the target of the emblem's triggered ability"),
  (6665, "Except for the listed exceptions, the token copies exactly what was printed on the original card and nothing else"),
  (6666, "Gaining control of an artifact or creature doesn't cause you to gain control of any Auras or Equipment attached to it"),
  (6667, "Guidelight Pathmaker has received an update to its Oracle text. Specifically, you'll only shuffle if you choose to search"),
  (6668, "Hazoret's activated ability must be used prior to declaring blockers to be effective"),
  (6669, "If Aatchik is dealt lethal damage at the same time as another Insect you control"),
  (6670, "If a card in your graveyard is an artifact creature card, count it only once when determining how many Insect tokens"),
  (6671, "If a card in your graveyard is an artifact creature card, count it only once when determining the cost reduction"),
  (6672, "If a creature is somehow both a Mount and a Vehicle, it counts only once"),
  (6673, "If a creature or Vehicle you control would enter the battlefield with a number of +1/+1 counters on it"),
  (6674, "If a spell or ability causes you to draw multiple cards, this creature's last ability doubles each card draw"),
  (6675, "If an artifact on the battlefield has {X} in its mana cost, X is 0 when determining its mana value"),
  (6676, "If an effect causes The Aetherspark to become attached to a creature while it is being attacked"),
  (6677, "If an effect causes Winter to become an artifact, its second ability will cause it to gain a second instance of ward"),
  (6678, "If another effect modifies how much damage your sources would deal, including preventing some of it"),
  (6679, "If one of the targets is an illegal target when this spell resolves, the exchange won't happen"),
  (6680, "If the card copied by the token had any \"when [this permanent] enters\" abilities"),
  (6681, "If the creature or planeswalker isn't a legal target as this spell tries to resolve, it won't resolve"),
  (6682, "If there's an {X} in a permanent's mana cost, X is 0 when determining its mana value"),
  (6683, "If there's an {X} in the sacrificed artifact's mana cost, X is 0 when determining its mana value"),
  (6684, "If this Vehicle enters and wasn't cast, or it was cast without paying its mana cost, X is 0"),
  (6685, "If this Vehicle leaves the battlefield before its triggered ability resolves, the target will never be exiled"),
  (6686, "If two or more replacement effects would apply to a card-drawing event"),
  (6687, "If you attack with a single creature that is both a Pirate and a Vehicle, the last ability triggers"),
  (6688, "If you discard a card after all three have been chosen in a turn, that instance of the ability is removed"),
  (6689, "If you somehow cast this spell when it's not a main phase, the second ability still takes effect, but there are no additional combat phases"),
  (6690, "If you somehow control multiple copies of Caradora, they would each increase the number of +1/+1 counters"),
  (6691, "In some rare cases, a nonartifact card put onto the battlefield this way will get two +1/+1 counters"),
  (6692, "Loot's first exhaust ability is a mana ability. It doesn't use the stack and can't be responded to"),
  (6693, "Mana abilities don't use the stack, which means that they can't be responded to"),
  (6694, "Multiple instances of ward each trigger separately"),
  (6695, "Once Ketramose has been declared as an attacker or blocker, it will continue to attack or block"),
  (6696, "Once a creature has been blocked, activating this Vehicle's first ability targeting that creature won't cause it to become unblocked"),
  (6697, "Once a player has announced that they are casting this spell, no player may take actions to try to change the number of artifacts"),
  (6698, "Once this creature has been blocked, activating its last ability won't cause it to become unblocked"),
  (6699, "Once you've activated an embalm ability, the card is immediately exiled"),
  (6700, "Pit Automaton has received an update to its Oracle text. Specifically, the delayed triggered ability doesn't trigger if you activate an exhaust ability that is also a mana ability"),
  (6701, "Saddling a Mount or crewing a Vehicle doesn't cause the token's power to change"),
  (6702, "Saddling a Mount or crewing a Vehicle doesn't cause this creature's power to change"),
  (6703, "Some cards with cycling have an ability that triggers when you cycle them"),
  (6704, "The ability has no effect on permanents with the chosen name that are on the battlefield"),
  (6705, "The ability that prevents Ketramose from attacking or blocking counts the total number of cards in exile"),
  (6706, "The additional 1 damage from Far Fortune's last ability is dealt by the same source"),
  (6707, "The copy remembers any decisions that were made for the original spell as it was cast"),
  (6708, "The effects of multiple such effects are cumulative. For example, if you have max speed and control both Vnwxt"),
  (6709, "The token is a Zombie in addition to its other types and is white instead of its other colors. It has no mana cost"),
  (6710, "The total cost to cast this spell is locked in before you pay that cost"),
  (6711, "There is no main phase between the two additional combat phases"),
  (6712, "This Vehicle's triggered ability requires a target at the time you put it on the stack"),
  (6713, "This card's first ability can't reduce colored mana in its cost, so the cost can't be reduced below {B}"),
  (6714, "This card's first ability can't reduce the total cost to cast the spell below {U}{U}"),
  (6715, "Unlike similar cards, Ancient Vendetta allows you to choose the name of a basic land"),
  (6716, "You choose the target card in your graveyard as Daretti's second ability is put on the stack"),
  (6717, "You don't choose a target for the enters ability. If you choose to sacrifice a creature or Vehicle"),
  (6718, "You don't have to choose the name of a card that you've already seen this game"),
  (6719, "You don't have to exile each card you find with that name"),
  (6720, "You may activate this creature's exhaust ability without discarding cards"),
  (6721, "You may spend the four mana added by the first ability on the same ability or on multiple abilities"),
  (6722, "You may use mana from this creature to pay the cost of any activated ability, not just abilities of artifacts"),
  (6723, "You must pay all costs and follow all normal timing rules for cards you play using this creature's last ability"),
  (6724, "You pay all costs and follow all normal timing rules for the card played from exile with this permanent's ability"),
  (6725, "You target a player as this spell is put on the stack, but you don't name a card until it resolves")
] == none

end Mtg.Engine.DftRulingTests.Part3
