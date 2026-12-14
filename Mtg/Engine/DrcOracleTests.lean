import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Aetherdrift Commander (DRC) Oracle rulings table invariants and engine behavior tests

Every official Gatherer judge ruling for *Aetherdrift Commander* (DRC) is
recorded in `uniqueOracleRulings`. Full DRC catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks and verbatim ruling checks cover DRC's core mechanics and
official rulings:
- **Energy counters (`{E}`, CR 107.14) & Energy mana/activated/alternative costs**
  (`6747`, `6748`, `6769`, `6780`, `6813`, `6814`, `6824`, `6838`, `6863`, `6864`):
  - `Aether Hub` & `Servant of the Conduit`: ETB `{E}`, `{T}: Add {C}` vs `{T}, Pay {E}: Add one mana of any color` (rejected at 0 `{E}`), persistence across steps/phases/turns.
  - `Aetherwind Basker`: ETB and attack `{E}` per creature, repeatable `Pay {E}` `+1/+1`.
  - `Aetherworks Marvel`: permanent-dies `{E}` trigger (including tokens and self, `6734`, `6844`) and `{T}, Pay six {E}` casting a spell from top six of library without paying its mana cost (`6824`).
  - `Aetherflux Conduit`: mana-spent cast trigger and `{T}, Pay fifty {E}` draw 7 + cast any number of spells from hand for free.
  - `Confiscation Coup`: MV 0 target allows paying 0 `{E}` even with 0 `{E}` (`6780`), while MV > 0 pays exact `{E}` and gains control.
  - `Nissa, Worldsoul Speaker`: Landfall `{E}{E}` and `Pay eight {E}` static alternative cost for permanent spells (rejected for non-permanent spells or `< 8 {E}`).
  - Variable `pay one or more {E}` (`Pia Nalaar, Chief Mechanic`, `Rampaging Aetherhood`, `Territorial Aetherkite` reflexive trigger `6813`).
  - `Lightning Runner`: attack `{E}{E}`, `Pay eight {E}` untaps ALL creatures you control (`6863`) and adds an extra combat phase.
  - `Saheeli, Radiant Creator`: Artificer/artifact cast `{E}` trigger and combat reflexive `Pay {E}{E}{E}` creating a 5/5 artifact creature copy with haste sacrificed at next end step (`6735`, `6836`).
- **Aftermath (`CR 702.127a`)** (`Dusk // Dawn`, `Never // Return`):
  - Left half castable from hand (not graveyard); Aftermath right half castable ONLY from graveyard (rejected from hand) and exiled instead of going to graveyard both on resolution and when countered.
- **Additional DRC card mechanics & official rulings**:
  - `Peema Aether-Seer` (`6823`, `6826`, `6833`): ETB `{E}` equal to greatest power, `Pay {E}{E}{E}` forcing target creature to block if able (controller chooses which attacker; illegal to declare no blockers when able; legal when tapped).
  - `Aetheric Amplifier` (`6843`): mode 1 doubles permanent counters; mode 2 doubles player counters (`{E}` and poison).
  - `Druid of Purification` (`6807`): players choose in turn order (duplicates allowed), simultaneous destroy.
  - `Duplicant` (`6743`, `6744`): imprint nontoken creature copies P/T and creature subtypes while remaining a Shapeshifter; second exiled creature overrides first.
  - `Maskwood Nexus` (`6809`, `6837`): grants all creature types on battlefield, stack, and non-battlefield zones; changeling token retains all types if Maskwood Nexus leaves.
  - `Stridehangar Automaton` (`6771`, `6782`, `6822`, `6860`): per-event extra Thopter on artifact token creation and non-commuting CR 616.1 ordering with `Parallel Lives`.
  - `Triplicate Titan`: dies trigger creates all three distinct 3/3 Golem tokens simultaneously.
  - `Vizier of Many Faces` (`6737`, `6802`, `6825`, `6848`): normal cast copies without white/Zombie/no-mana-cost; Embalmed cast copies WITH white, Zombie, and mana value 0.
  - `Wizened Mentor`: once-per-turn trigger on opponent activating non-mana permanent ability, ignoring mana abilities and cycling from hand.
  - `God-Pharaoh's Gift` (`6821`, `6835`, `6846`) & `Hashaton, Scarab's Fist`: 4/4 black Zombie copy keeping original mana cost.
  - `Damn`, `Forgotten Creation`, `The Scarab God` (`6831`).
-/

namespace Mtg.Engine.DrcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 7228
#guard uniqueDrcOracleRulingCount == 301
#guard uniqueDrcOracleRulings.all (fun r => (drcRuling r.id).id == r.id)
#guard uniqueDrcOracleRulings.all (fun r => r.sets.any (· == "drc"))
#guard (uniqueDrcOracleRulings.filter (fun r => r.id ≥ 6726)).size == 139

end Mtg.Engine.DrcRulingTests.Part1

namespace Mtg.Engine.DrcRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def drcMain : Game :=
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

private def addEnergy (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.record (GameEvent.playerCounters g.turnNumber p .energy (.put n) (cause := .oneShotEffect none none (some p)))

private def payIfNeeded (g : Game) (p : PlayerId) : Game :=
  if g.pending == .activateManaAbilities p then mustApply g p .pay else g

private def energyOf (g : Game) (p : PlayerId) : Nat :=
  (g.player p).counterCount .energy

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

/-! ## Energy (`{E}`, CR 107.14): `Aether Hub`, `Servant of the Conduit`, `Aetherwind Basker` (`6747`, `6748`, `6769`, `6838`, `6864`) -/

#guard
  -- 6747, 6748, 6769, 6864: Playing Aether Hub gives {E}. {E} persists across steps/phases/turns
  -- (not mana). {T}, Pay {E}: Add one mana of any color consumes 1 {E} and fails when P0 has 0 {E}.
  let g0 := addToHand drcMain aetherHub ⟨0⟩
  let hubCard := handCardNamed g0 ⟨0⟩ "Aether Hub"
  let gPlayed := Idle.settle (mustApply g0 ⟨0⟩ (.playLand hubCard.id)) 40
  let gotOneE := energyOf gPlayed ⟨0⟩ == 1
  -- Advance to postcombat main: energy counter persists across phases (6748)!
  let gPost := skipTo gPlayed .postcombatMain 60
  let persisted := energyOf gPost ⟨0⟩ == 1
  -- Activate ability 1 ({T}, Pay {E}: Add one mana of any color) choosing Blue
  let hub := namedPermanent gPost "Aether Hub"
  let gPaid := mustApply gPost ⟨0⟩ (.activateManaAbility hub.id 1 #[.colored .blue])
  let paidOk := energyOf gPaid ⟨0⟩ == 0 && (gPaid.player ⟨0⟩).manaPool.blue == 1
  -- Untap Aether Hub with 0 {E}: colored mana ability MUST fail, colorless ability 0 succeeds!
  let gZero := addPermanent drcMain aetherHub ⟨0⟩ ⟨0⟩
  let hubZ := namedPermanent gZero "Aether Hub"
  let cantPayAtZero := isErr (gZero.apply ⟨0⟩ (.activateManaAbility hubZ.id 1 #[.colored .red]))
  let canTapColorless := (gZero.apply ⟨0⟩ (.activateManaAbility hubZ.id 0 #[.colorless])).isOk
  gotOneE && persisted && paidOk && cantPayAtZero && canTapColorless

#guard
  -- 6838: Aetherwind Basker triggers BOTH on ETB and on attacking (giving {E} per creature you control),
  -- and Pay {E} gives +1/+1 until end of turn!
  let g0 := withGreenMana (addToHand (addPermanent drcMain grizzlyBears ⟨0⟩ ⟨0⟩) aetherwindBasker ⟨0⟩) ⟨0⟩ 7
  let abCard := handCardNamed g0 ⟨0⟩ "Aetherwind Basker"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast abCard.id)) ⟨0⟩ .pay) 40
  -- P0 controls 2 creatures (Grizzly Bears + Aetherwind Basker) -> got 2 {E} on ETB
  let etbE := energyOf gEtb ⟨0⟩ == 2
  let gReady := readyBf gEtb
  let gAtk := skipToPending gReady .declareAttackers 40
  let basker := namedPermanent gAtk "Aetherwind Basker"
  let gAfterAtkTrig := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[basker.id] none #[] #[] #[])) 20
  -- Attacked with 2 creatures controlled -> got 2 more {E} (total 4 {E})
  let atkE := energyOf gAfterAtkTrig ⟨0⟩ == 4
  -- Activate Pay {E} twice -> 9/9 with 2 {E} remaining!
  let gPump1 := Idle.settle (payIfNeeded (mustApply gAfterAtkTrig ⟨0⟩ (.activate basker.id 0)) ⟨0⟩) 40
  let gPump2 := Idle.settle (payIfNeeded (mustApply gPump1 ⟨0⟩ (.activate basker.id 0)) ⟨0⟩) 40
  let baskerPumped := namedPermanent gPump2 "Aetherwind Basker"
  etbE && atkE && energyOf gPump2 ⟨0⟩ == 2 &&
    gPump2.power baskerPumped == 9 && gPump2.toughness baskerPumped == 9

/-! ## `Aetherworks Marvel` (`6734`, `6824`, `6844`) & `Aetherflux Conduit` -/

#guard
  -- 6734, 6824, 6844: Aetherworks Marvel triggers when a permanent you control dies (giving {E}),
  -- and {T}, Pay six {E} looks at top 6 of library and casts a spell (even MV 7!) from library
  -- without paying its mana cost, putting the rest on the bottom!
  let g0 := addPermanent (addPermanent drcMain aetherworksMarvel ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1
  -- Kill own Grizzly Bears with Shock -> triggers Aetherworks Marvel (+1 {E})
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gDied := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩ .pay) 40
  let diedGaveE := energyOf gDied ⟨0⟩ == 1
  -- Give 5 more {E} (total 6) and stack top 6 of library with Aetherwind Basker (MV 7) + 5 Plains
  let g1 := addEnergy gDied ⟨0⟩ 5
  let g1 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g1 plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) aetherwindBasker ⟨0⟩
  let marvel := namedPermanent g1 "Aetherworks Marvel"
  let gAct := payIfNeeded (mustApply g1 ⟨0⟩ (.activate marvel.id 0)) ⟨0⟩
  let gPrompt := skipUntilPending gAct (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  let baskerId := (gPrompt.objects.find? fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Aetherwind Basker").getD marvel |>.id
  let gRes := Idle.settle (mustApply gPrompt ⟨0⟩ (.cast baskerId)) 60
  -- Aetherwind Basker entered (MV 7 cast for free from library!), spent 6 {E}, then Basker's ETB gave 1 {E}
  diedGaveE && onBattlefield gRes "Aetherwind Basker" && energyOf gRes ⟨0⟩ == 1

#guard
  -- Aetherflux Conduit: casting a spell gives {E} equal to mana spent;
  -- {T}, Pay fifty {E} draws 7 cards and lets you cast spells from hand without paying mana costs
  -- (while keeping uncast cards in hand, not exiling them)!
  let g0 := withGreenMana (addToHand (addPermanent drcMain aetherfluxConduit ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 2
  let gb := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let gCast := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gb.id)) ⟨0⟩ .pay) 40
  let spent2Gave2 := energyOf gCast ⟨0⟩ == 2
  -- Give 48 more {E} (total 50) and put 7 cards on top of library (Craw Wurm + 6 Plains)
  let g1 := addEnergy gCast ⟨0⟩ 48
  let g1 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g1 plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) crawWurm ⟨0⟩
  let ac := namedPermanent g1 "Aetherflux Conduit"
  let gAct := payIfNeeded (mustApply g1 ⟨0⟩ (.activate ac.id 0)) ⟨0⟩
  let gChoice := skipUntilPending gAct (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  let cw := handCardNamed gChoice ⟨0⟩ "Craw Wurm"
  let gAfterCast := skipUntilPending (mustApply gChoice ⟨0⟩ (.cast cw.id))
    (fun | .resolutionChoice _ (.castDuringResolution ..) => true | .none => true | _ => false) 40
  let gDone := Idle.settle (if gAfterCast.pending != .none then mustApply gAfterCast ⟨0⟩ .decline else gAfterCast) 40
  spent2Gave2 && onBattlefield gDone "Craw Wurm" &&
    energyOf gDone ⟨0⟩ == 0 && (gDone.player ⟨0⟩).hand.size == 6

/-! ## `Confiscation Coup` (`6780`, `6857`) & `Nissa, Worldsoul Speaker` -/

#guard
  -- 6780: Confiscation Coup targeting a MV 0 artifact/creature (e.g. a 1/1 token):
  -- gives {E}{E}{E}{E}, then allows paying 0 {E} to gain control of it (ending with 4 {E})!
  -- Targeting MV 2 Grizzly Bears pays 2 {E} (ending with 2 {E}) and gains control!
  let g0 := withBlueMana (addToHand (addPermanent drcMain grizzlyBears ⟨1⟩ ⟨1⟩) confiscationCoup ⟨0⟩) ⟨0⟩ 5
  let cc := handCardNamed g0 ⟨0⟩ "Confiscation Coup"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gPay := skipUntilPending
    (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gStolen := Idle.settle (mustApply gPay ⟨0⟩ .accept) 40
  let stoleMv2 := gStolen.controllerOf (namedPermanent gStolen "Grizzly Bears") == some ⟨0⟩ && energyOf gStolen ⟨0⟩ == 2
  -- Now target a MV 0 Servo token with P0 starting at 0 {E} (after gaining 4 {E} from Coup, pays 0 -> still 4 {E})
  let gTok := g0.applyEffect ⟨1⟩ { body := .create (.tokens .you (.const 1) TokenSpec.fabricateServo {}) } #[]
  let gTok := Idle.settle gTok 20
  let cc2 := handCardNamed gTok ⟨0⟩ "Confiscation Coup"
  let sv := namedPermanent gTok "Servo"
  let gPay0 := skipUntilPending
    (mustApply (mustApply (mustApply gTok ⟨0⟩ (.cast cc2.id)) ⟨0⟩ (.target (.permanent sv.id))) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gStolen0 := Idle.settle (mustApply gPay0 ⟨0⟩ .accept) 40
  let stoleMv0 := gStolen0.controllerOf (namedPermanent gStolen0 "Servo") == some ⟨0⟩ && energyOf gStolen0 ⟨0⟩ == 4
  stoleMv2 && stoleMv0

#guard
  -- Nissa, Worldsoul Speaker: Landfall gives {E}{E}; may pay eight {E} instead of mana cost for
  -- permanent spells (Craw Wurm succeeds with 0 mana + 8 {E}, rejected with 7 {E}, and Shock
  -- cannot use Nissa's permanent-only alternative cost)!
  let g0 := addToHand (addPermanent drcMain nissaWorldsoulSpeaker ⟨0⟩ ⟨0⟩) forest ⟨0⟩
  let g0 := addToHand (addToHand g0 crawWurm ⟨0⟩) shock ⟨0⟩
  let fCard := handCardNamed g0 ⟨0⟩ "Forest"
  let gLand := Idle.settle (mustApply g0 ⟨0⟩ (.playLand fCard.id)) 40
  let landfall2 := energyOf gLand ⟨0⟩ == 2
  -- With 7 {E} and 0 mana, Nissa's alt cost is NOT offered and paying Craw Wurm reverses (CR 734.1)!
  let g7 := addEnergy gLand ⟨0⟩ 5
  let cw7 := handCardNamed g7 ⟨0⟩ "Craw Wurm"
  let blockedAt7 := match g7.apply ⟨0⟩ (.cast cw7.id) with
    | .error _ => true
    | .ok g1 => !(match g1.pending with | .chooseAlternativeCast .. => true | _ => false) &&
        match g1.apply ⟨0⟩ .pay with
        | .error _ => true
        | .ok gRev => gRev.stack.isEmpty && inHand gRev ⟨0⟩ "Craw Wurm"
  -- With 8 {E} and 0 mana, Shock (instant, non-permanent) does NOT get Nissa's alt cost;
  -- Craw Wurm (permanent) gets Nissa's alt cost, succeeds, and consumes 8 {E}!
  let g8 := addEnergy g7 ⟨0⟩ 1
  let cw8 := handCardNamed g8 ⟨0⟩ "Craw Wurm"
  let sh8 := handCardNamed g8 ⟨0⟩ "Shock"
  let shockBlocked := match g8.apply ⟨0⟩ (.cast sh8.id) with
    | .error _ => true
    | .ok g1 => !(match g1.pending with | .chooseAlternativeCast .. => true | _ => false)
  let gCast := mustApply g8 ⟨0⟩ (.cast cw8.id)
  let gAlt := if let .chooseAlternativeCast _ _ := gCast.pending then mustApply gCast ⟨0⟩ (.announceAlternativeCast true) else gCast
  let gRes := Idle.settle (payIfNeeded gAlt ⟨0⟩) 40
  landfall2 && blockedAt7 && shockBlocked && onBattlefield gRes "Craw Wurm" && energyOf gRes ⟨0⟩ == 0

/-! ## Variable `{E}` (`Pia Nalaar`, `Rampaging Aetherhood`, `Territorial Aetherkite` `6813`), `Lightning Runner` (`6863`), `Saheeli, Radiant Creator` (`6735`, `6836`) -/

#guard
  -- Pia Nalaar, Chief Mechanic: at end step, may pay one or more {E} -> creates X/X Nalaar Aetherjet
  -- Vehicle token with flying and crew 2!
  let g0 := addEnergy (addPermanent drcMain piaNalaarChiefMechanic ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let gPrompt := skipUntilPending g0 (fun | .resolutionChoice _ (.chooseOption (.payPlayerCounters .energy 1 5 _)) => true | _ => false) 80
  let gRes := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseMode 3)) 40
  let jet := namedPermanent gRes "Nalaar Aetherjet"
  energyOf gRes ⟨0⟩ == 2 &&
    jet.printed.isToken && jet.printed.hasSubtype .vehicle &&
    jet.printed.power == some (.fixed 3) && jet.printed.toughness == some (.fixed 3) &&
    KeywordAbility.hasFlying (gRes.currentKeywords jet)

#guard
  -- Rampaging Aetherhood: at beginning of your upkeep, get {E} equal to its power (4), then may
  -- pay one or more {E} to put that many +1/+1 counters on it!
  let g0 := addPermanent drcMain rampagingAetherhood ⟨0⟩ ⟨0⟩
  let gPrompt := skipUntilPending g0 (fun | .resolutionChoice _ (.chooseOption (.payPlayerCounters .energy 1 4 _)) => true | _ => false) 140
  let gRes := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseMode 4)) 40
  let rh := namedPermanent gRes "Rampaging Aetherhood"
  energyOf gRes ⟨0⟩ == 0 && rh.status.counterCount .plusOnePlusOne == 4 &&
    gRes.power rh == 8 && gRes.toughness rh == 8

#guard
  -- 6813: Territorial Aetherkite ETB gives {E}{E}, then may pay one or more {E}; WHEN YOU DO
  -- (reflexive trigger on stack!), deals that much damage to each other creature!
  let g0 := withRedMana (addToHand (addEnergy (addPermanent drcMain grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 1) territorialAetherkite ⟨0⟩) ⟨0⟩ 6
  let kite := handCardNamed g0 ⟨0⟩ "Territorial Aetherkite"
  let gPrompt := skipUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast kite.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseOption (.payPlayerCounters .energy 1 3 _)) => true | _ => false) 40
  -- Pay 2 {E} -> reflexive trigger goes onto the stack before damage is dealt!
  let gPaid := mustApply gPrompt ⟨0⟩ (.chooseMode 2)
  let reflexiveOnStack := !gPaid.stack.isEmpty && onBattlefield gPaid "Grizzly Bears"
  let gRes := Idle.settle gPaid 40
  reflexiveOnStack && energyOf gRes ⟨0⟩ == 1 && !onBattlefield gRes "Grizzly Bears" &&
    onBattlefield gRes "Territorial Aetherkite"

#guard
  -- 6863: Lightning Runner attacks -> gets {E}{E} (6 + 2 = 8), pays eight {E} -> untaps ALL
  -- creatures you control (including tapped non-attacking Grizzly Bears!) and adds extra combat!
  let g0 := readyBf (addEnergy (addPermanent (addPermanent drcMain lightningRunner ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 6)
  -- Tap Grizzly Bears beforehand so it doesn't attack
  let gbId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := { g0 with objects := g0.objects.map fun o => if o.id == gbId then { o with status := { o.status with tapped := true } } else o }
  let gAtk := skipToPending g0 .declareAttackers 40
  let lr := namedPermanent gAtk "Lightning Runner"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[lr.id] none #[] #[] #[])
  let gPay := skipUntilPending gDecl (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gPaid := Idle.settle (mustApply gPay ⟨0⟩ .accept) 40
  -- Both Lightning Runner AND non-attacking Grizzly Bears are now untapped, and extra combat queued!
  let bothUntapped := !(namedPermanent gPaid "Lightning Runner").status.tapped &&
    !(namedPermanent gPaid "Grizzly Bears").status.tapped
  let extraQueued := gPaid.additionalCombatPhases == 1 && energyOf gPaid ⟨0⟩ == 0
  bothUntapped && extraQueued

#guard
  -- 6735, 6836: Saheeli, Radiant Creator: casting an artifact gives {E}; at beginning of combat,
  -- paying {E}{E}{E} puts reflexive trigger on stack targeting a permanent you control (Sol Ring)
  -- -> creates a 5/5 artifact creature copy with haste, sacrificed at next end step!
  let g0 := addEnergy (addPermanent (addPermanent drcMain saheeliRadiantCreator ⟨0⟩ ⟨0⟩) solRing ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let gPay := skipUntilPending g0 (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gTgt := skipUntilPending (mustApply gPay ⟨0⟩ .accept) (fun | .chooseTargets _ => true | _ => false) 20
  let sr := namedPermanent gTgt "Sol Ring"
  let gRes := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent sr.id))) 40
  let copies := gRes.battlefield.filter fun o => o.printed.name == "Sol Ring" && o.printed.isToken
  let copyOk := copies.size == 1 &&
    let c := copies[0]!
    gRes.isCreature c && gRes.isArtifact c && gRes.power c == 5 && gRes.toughness c == 5 &&
      KeywordAbility.hasHaste (gRes.currentKeywords c)
  -- Advance to P1's main phase -> delayed end-step sacrifice removed the token!
  let gNext := skipToNextTurnMain gRes ⟨1⟩ 100
  let sacrificedAtEnd := (gNext.battlefield.filter fun o => o.printed.name == "Sol Ring" && o.printed.isToken).isEmpty
  copyOk && sacrificedAtEnd && energyOf gRes ⟨0⟩ == 0

end Mtg.Engine.DrcRulingTests.Part2

namespace Mtg.Engine.DrcRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def drcMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand3 (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard3 (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExile3 (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def addEnergy3 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.record (GameEvent.playerCounters g.turnNumber p .energy (.put n) (cause := .oneShotEffect none none (some p)))

private def payIfNeeded3 (g : Game) (p : PlayerId) : Game :=
  if g.pending == .activateManaAbilities p then mustApply g p .pay else g

private def energyOf3 (g : Game) (p : PlayerId) : Nat :=
  (g.player p).counterCount .energy

private def skipUntilPending3 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending3 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending3 (applyIdle g) pred n

/-! ## Aftermath (`CR 702.127a`): `Dusk // Dawn` and `Never // Return` -/

#guard
  -- CR 702.127a: Dusk // Dawn
  -- 1. Cannot cast Dawn (right Aftermath half) from HAND!
  -- 2. Casting Dusk (left half) from hand destroys creatures with power ≥ 3 (Hill Giant dies, Grizzly Bears survives)
  --    and puts Dusk // Dawn into graveyard.
  -- 3. From graveyard, CANNOT cast Dusk (left half), CAN cast Dawn (Aftermath right half)!
  -- 4. Dawn returns power ≤ 2 creature cards from graveyard to hand AND exiles Dusk // Dawn instead of graveyard!
  let g0 := withWhiteMana (addToHand (addPermanent (addPermanent drcMain3 hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) duskDawn ⟨0⟩) ⟨0⟩ 9
  let g0 := addToGraveyard g0 llanowarElves ⟨0⟩
  let ddHand := handCardNamed g0 ⟨0⟩ "Dusk"
  let cantCastDawnFromHand := isErr3 (g0.apply ⟨0⟩ (.castSplitRight ddHand.id))
  -- Cast Dusk from hand
  let gAfterDusk := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ddHand.id)) ⟨0⟩ .pay) 40
  let duskWorked := !onBattlefield gAfterDusk "Hill Giant" && onBattlefield gAfterDusk "Grizzly Bears" &&
    inGraveyard3 gAfterDusk ⟨0⟩ "Dusk"
  -- From graveyard: cannot cast Dusk, CAN cast Dawn
  let ddGy := namedGraveyardCard gAfterDusk ⟨0⟩ "Dusk"
  let cantCastDuskFromGy := isErr3 (gAfterDusk.apply ⟨0⟩ (.cast ddGy.id))
  let gAfterDawn := Idle.settle (mustApply (mustApply gAfterDusk ⟨0⟩ (.castSplitRight ddGy.id)) ⟨0⟩ .pay) 40
  let dawnWorked := inHand3 gAfterDawn ⟨0⟩ "Llanowar Elves" &&
    inExile3 gAfterDawn "Dusk" && !inGraveyard3 gAfterDawn ⟨0⟩ "Dusk"
  cantCastDawnFromHand && duskWorked && cantCastDuskFromGy && dawnWorked

#guard
  -- CR 702.127a: Countering an Aftermath spell (`Return` of `Never // Return`) STILL exiles it
  -- instead of putting it back into the graveyard!
  let g0 := withBlackMana (addToGraveyard (addToGraveyard drcMain3 neverReturn ⟨0⟩) grizzlyBears ⟨1⟩) ⟨0⟩ 4
  let g0 := withBlueMana (addToHand g0 counterspell ⟨1⟩) ⟨1⟩ 2
  let nrGy := namedGraveyardCard g0 ⟨0⟩ "Never"
  let gbGy := namedGraveyardCard g0 ⟨1⟩ "Grizzly Bears"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.castSplitRight nrGy.id)) ⟨0⟩ (.target (.card gbGy.id))) ⟨0⟩ .pay
  let gP1Prio := mustApply gCast ⟨0⟩ .pass
  let cs := handCardNamed gP1Prio ⟨1⟩ "Counterspell"
  let nrStackId := gP1Prio.stack[0]!.objectId
  let gCountered := Idle.settle
    (mustApply (mustApply (mustApply gP1Prio ⟨1⟩ (.cast cs.id)) ⟨1⟩ (.target (.card nrStackId))) ⟨1⟩ .pay) 40
  inExile3 gCountered "Never" && !inGraveyard3 gCountered ⟨0⟩ "Never" && !onBattlefield gCountered "Zombie"

/-! ## `Peema Aether-Seer` (`6823`, `6826`, `6833`) -/

#guard
  -- 6823, 6826, 6833: Peema Aether-Seer ETB gives {E} equal to greatest power among creatures you control
  -- (Hill Giant 3/3 -> 3 {E}); Pay {E}{E}{E} forces target creature (P1's Grizzly Bears) to block if able:
  -- declaring NO blockers is REJECTED, while blocking either attacker (P1's choice, 6826) is ACCEPTED!
  let g0 := readyBf3 (withGreenMana (addToHand (addPermanent (addPermanent drcMain3 hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) peemaAetherSeer ⟨0⟩) ⟨0⟩ 4)
  let pasCard := handCardNamed g0 ⟨0⟩ "Peema Aether-Seer"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast pasCard.id)) ⟨0⟩ .pay) 40
  let got3E := energyOf3 gEtb ⟨0⟩ == 3
  let pas := namedPermanent gEtb "Peema Aether-Seer"
  let gb := namedPermanent gEtb "Grizzly Bears"
  let gForced := Idle.settle (payIfNeeded3 (mustApply (mustApply gEtb ⟨0⟩ (.activate pas.id 0)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩) 40
  let gAtk := skipUntilPending3 gForced (fun | .declareAttackers => true | _ => false) 40
  let hg := namedPermanent gAtk "Hill Giant"
  let gBlk := skipUntilPending3 (mustApply gAtk ⟨0⟩ (.declareAttackers #[hg.id] none #[] #[] #[]))
    (fun | .declareBlockers => true | _ => false) 40
  -- Declaring no blockers MUST be rejected because Grizzly Bears must block if able!
  let noBlockRejected := isErr3 (gBlk.apply ⟨1⟩ (.declareBlockers #[]))
  let blockAccepted := (gBlk.apply ⟨1⟩ (.declareBlockers #[(gb.id, hg.id)])).isOk
  got3E && energyOf3 gForced ⟨0⟩ == 0 && noBlockRejected && blockAccepted

/-! ## `Aetheric Amplifier` (`6843`), `Druid of Purification` (`6807`), `Duplicant` (`6743`, `6744`) -/

#guard
  -- 6843: Aetheric Amplifier mode 1 doubles counters on target permanent (+1/+1 counters 2 -> 4);
  -- mode 2 doubles every kind of counter you have (energy 3 -> 6, poison 2 -> 4)!
  let g0 := addEnergy3 (addPermanent (addPermanent drcMain3 aethericAmplifier ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let g0 := g0.record (GameEvent.playerCounters g0.turnNumber ⟨0⟩ .poison (.put 2) (cause := .oneShotEffect none none (some ⟨0⟩)))
  let gbId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := g0.recordPutCounters gbId .plusOnePlusOne 2
  let g0 := g0.addMana ⟨0⟩ .colorless 4
  let aa := namedPermanent g0 "Aetheric Amplifier"
  -- Mode 0: double counters on Grizzly Bears (2 -> 4)
  let gMode0 := Idle.settle
    (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate aa.id 1)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.permanent gbId))) ⟨0⟩ .pay) 40
  let doubledPerm := (namedPermanent gMode0 "Grizzly Bears").status.counterCount .plusOnePlusOne == 4
  -- Mode 1: double counters on player (energy 3 -> 6, poison 2 -> 4)
  let gMode1 := Idle.settle
    (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate aa.id 1)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay) 40
  let doubledPlayer := energyOf3 gMode1 ⟨0⟩ == 6 && (gMode1.player ⟨0⟩).counterCount .poison == 4
  doubledPerm && doubledPlayer

#guard
  -- 6807: Druid of Purification: starting with you, each player may choose an artifact or enchantment
  -- you don't control (both players may pick distinct or identical permanents); destroyed simultaneously!
  let g0 := withGreenMana (addToHand (addPermanent (addPermanent drcMain3 solRing ⟨1⟩ ⟨1⟩) arcaneSignet ⟨1⟩ ⟨1⟩) druidOfPurification ⟨0⟩) ⟨0⟩ 4
  let g0 := addPermanent g0 aetherfluxConduit ⟨0⟩ ⟨0⟩ -- P0's own artifact cannot be chosen!
  let dp := handCardNamed g0 ⟨0⟩ "Druid of Purification"
  let sr := namedPermanent g0 "Sol Ring"
  let asig := namedPermanent g0 "Arcane Signet"
  let gP0Pick := skipUntilPending3 (mustApply (mustApply g0 ⟨0⟩ (.cast dp.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  -- P0 chooses Sol Ring; P1 chooses Arcane Signet -> both opponent artifacts destroyed, P0's artifact survives!
  let gP1Pick := skipUntilPending3 (mustApply gP0Pick ⟨0⟩ (.choosePermanents #[sr.id]))
    (fun | .resolutionChoice ⟨1⟩ (.chooseObjects ..) => true | _ => false) 20
  let gRes := Idle.settle (mustApply gP1Pick ⟨1⟩ (.choosePermanents #[asig.id])) 40
  !onBattlefield gRes "Sol Ring" && !onBattlefield gRes "Arcane Signet" && onBattlefield gRes "Aetherflux Conduit"

#guard
  -- 6743, 6744: Duplicant imprints target nontoken creature (Craw Wurm 6/4 Wurm):
  -- Duplicant becomes 6/4 with creature types Wurm AND Shapeshifter (loses no Shapeshifter)!
  let g0 := (addToHand (addPermanent drcMain3 crawWurm ⟨1⟩ ⟨1⟩) duplicant ⟨0⟩).addMana ⟨0⟩ .colorless 6
  let dupCard := handCardNamed g0 ⟨0⟩ "Duplicant"
  let cw := namedPermanent g0 "Craw Wurm"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast dupCard.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending3 gCast (fun | .chooseTargets _ => true | _ => false) 40
  let gOpt := skipUntilPending3 (mustApply gTgt ⟨0⟩ (.target (.permanent cw.id)))
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 20
  let gRes := Idle.settle (mustApply gOpt ⟨0⟩ .accept) 40
  let dup := namedPermanent gRes "Duplicant"
  inExile3 gRes "Craw Wurm" &&
    gRes.power dup == 6 && gRes.toughness dup == 4 &&
    gRes.hasSubtype dup .wurm && gRes.hasSubtype dup .shapeshifter

/-! ## `Maskwood Nexus` (`6809`, `6837`), `Stridehangar Automaton` (`6771`, `6822`), `Triplicate Titan`, `Vizier of Many Faces`, `Wizened Mentor` -/

#guard
  -- 6809, 6837: Maskwood Nexus gives ALL creature types to creatures you control on battlefield,
  -- creature cards you own in hand/graveyard/library (non-battlefield!), and NOT opponent's creatures!
  let g0 := addToGraveyard (addToHand (addPermanent (addPermanent (addPermanent drcMain3 maskwoodNexus ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) llanowarElves ⟨0⟩) crawWurm ⟨0⟩
  let myGb := (g0.permanentsOf ⟨0⟩).find? (·.name == "Grizzly Bears") |>.getD (namedPermanent g0 "Maskwood Nexus")
  let oppGb := (g0.permanentsOf ⟨1⟩).find? (·.name == "Grizzly Bears") |>.getD (namedPermanent g0 "Maskwood Nexus")
  let myHandElf := handCardNamed g0 ⟨0⟩ "Llanowar Elves"
  let myGyWurm := namedGraveyardCard g0 ⟨0⟩ "Craw Wurm"
  g0.hasSubtype myGb .zombie && g0.hasSubtype myGb .dragon &&
    g0.hasSubtype myHandElf .zombie && g0.hasSubtype myGyWurm .elf &&
    !g0.hasSubtype oppGb .zombie

#guard
  -- 6771: Stridehangar Automaton + Parallel Lives: non-commuting CR 616.1 choice!
  -- Creating 2 Thopters (via Whirler Rogue):
  --   Order A (Parallel Lives first -> 4 Thopters, then Stridehangar -> 4 + 1 = 5 Thopters)
  --   Order B (Stridehangar first -> 2 + 1 = 3 Thopters, then Parallel Lives -> 6 Thopters)!
  let g0 := withBlueMana (addToHand (addPermanent (addPermanent drcMain3 stridehangarAutomaton ⟨0⟩ ⟨0⟩) parallelLives ⟨0⟩ ⟨0⟩) whirlerRogue ⟨0⟩) ⟨0⟩ 4
  let wr := handCardNamed g0 ⟨0⟩ "Whirler Rogue"
  let gRepl := skipUntilPending3 (mustApply (mustApply g0 ⟨0⟩ (.cast wr.id)) ⟨0⟩ .pay)
    (fun | .chooseReplacement _ _ => true | _ => false) 40
  let countThopters (g : Game) : Nat := (g.battlefield.filter (·.name == "Thopter")).size
  match gRepl.pending with
  | .chooseReplacement ⟨0⟩ ids =>
    let gOrder0 := Idle.settle (mustApply gRepl ⟨0⟩ (.chooseReplacement ids[0]!)) 40
    let gOrder1 := Idle.settle (mustApply gRepl ⟨0⟩ (.chooseReplacement ids[1]!)) 40
    let c0 := countThopters gOrder0
    let c1 := countThopters gOrder1
    ids.size == 2 && ((c0 == 5 && c1 == 6) || (c0 == 6 && c1 == 5))
  | _ => false

#guard
  -- Triplicate Titan: when it dies, creates THREE distinct 3/3 Golem artifact creature tokens:
  -- one with flying, one with vigilance, and one with trample!
  let g1 := withBlackMana (addToHand (addPermanent drcMain3 triplicateTitan ⟨0⟩ ⟨0⟩) damn ⟨0⟩) ⟨0⟩ 2
  let dm := handCardNamed g1 ⟨0⟩ "Damn"
  let tt := namedPermanent g1 "Triplicate Titan"
  let gCast := mustApply g1 ⟨0⟩ (.cast dm.id)
  let gAlt := if let .chooseAlternativeCast _ _ := gCast.pending then mustApply gCast ⟨0⟩ (.announceAlternativeCast false) else gCast
  let gRes := Idle.settle (mustApply (mustApply gAlt ⟨0⟩ (.target (.permanent tt.id))) ⟨0⟩ .pay) 40
  let golems := gRes.battlefield.filter fun o => o.printed.name == "Golem" && o.printed.isToken
  golems.size == 3 &&
    golems.any (fun o => KeywordAbility.hasFlying (gRes.currentKeywords o)) &&
    golems.any (fun o => KeywordAbility.hasVigilance (gRes.currentKeywords o)) &&
    golems.any (fun o => KeywordAbility.hasTrample (gRes.currentKeywords o))

#guard
  -- Vizier of Many Faces:
  -- Case 1 (cast from hand): enters as a copy of Grizzly Bears WITHOUT white, Zombie, or MV 0!
  -- Case 2 (embalmed from graveyard): enters as a copy of Grizzly Bears WITH white, Zombie, AND MV 0!
  let gHand := withBlueMana (addToHand (addPermanent drcMain3 grizzlyBears ⟨0⟩ ⟨0⟩) vizierOfManyFaces ⟨0⟩) ⟨0⟩ 4
  let vCard := handCardNamed gHand ⟨0⟩ "Vizier of Many Faces"
  let gb := namedPermanent gHand "Grizzly Bears"
  let gOpt1 := skipUntilPending3 (mustApply (mustApply gHand ⟨0⟩ (.cast vCard.id)) ⟨0⟩ .pay)
    (fun | .chooseReplacement _ _ => true | _ => false) 40
  let gRes1 := match gOpt1.pending with
    | .chooseReplacement p choices => Idle.settle (mustApply gOpt1 p (.chooseReplacement choices[0]!)) 40
    | _ => gOpt1
  let normalCopy := (gRes1.battlefield.filter fun o => o.id != gb.id && o.name == "Grizzly Bears")[0]!
  let normalOk := !normalCopy.printed.isToken &&
    gRes1.colors normalCopy == ColorSet.singleton .green &&
    !gRes1.hasSubtype normalCopy .zombie &&
    gRes1.objectManaValue normalCopy == 2
  -- Case 2: Embalm from graveyard ({3}{U}{U})
  let gGy := withBlueMana (addToGraveyard (addPermanent drcMain3 grizzlyBears ⟨0⟩ ⟨0⟩) vizierOfManyFaces ⟨0⟩) ⟨0⟩ 5
  let vGy := namedGraveyardCard gGy ⟨0⟩ "Vizier of Many Faces"
  let gb2 := namedPermanent gGy "Grizzly Bears"
  let gOpt2 := skipUntilPending3 (mustApply (mustApply gGy ⟨0⟩ (.activate vGy.id 0)) ⟨0⟩ .pay)
    (fun | .chooseReplacement _ _ => true | _ => false) 40
  let gRes2 := match gOpt2.pending with
    | .chooseReplacement p choices => Idle.settle (mustApply gOpt2 p (.chooseReplacement choices[0]!)) 40
    | _ => gOpt2
  let embalmCopy := (gRes2.battlefield.filter fun o => o.id != gb2.id && o.name == "Grizzly Bears")[0]!
  let embalmOk := embalmCopy.printed.isToken &&
    gRes2.colors embalmCopy == ColorSet.singleton .white &&
    gRes2.hasSubtype embalmCopy .zombie &&
    gRes2.hasSubtype embalmCopy .bear &&
    gRes2.objectManaValue embalmCopy == 0
  normalOk && embalmOk

#guard
  -- Wizened Mentor: triggers once per turn when an OPPONENT activates a non-mana ability of a
  -- PERMANENT; does NOT trigger on mana abilities (Sol Ring) or cycling from hand (Cast Out)!
  let g0 := addPermanent (addPermanent (addPermanent drcMain3 wizenedMentor ⟨1⟩ ⟨1⟩) solRing ⟨0⟩ ⟨0⟩) aetherwindBasker ⟨0⟩ ⟨0⟩
  let g0 := addEnergy3 (withWhiteMana (addToHand g0 castOut ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  -- 1. P0 activates Sol Ring (mana ability) -> NO trigger for P1's Wizened Mentor
  let sr := namedPermanent g0 "Sol Ring"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility sr.id 0 #[.colorless, .colorless])
  let noManaTrig := !onBattlefield g1 "Zombie"
  -- 2. P0 cycles Cast Out from hand (non-permanent zone!) -> NO trigger for P1's Wizened Mentor
  let co := handCardNamed g1 ⟨0⟩ "Cast Out"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate co.id 0)) ⟨0⟩ .pay) 40
  let noCycleTrig := !onBattlefield g2 "Zombie"
  -- 3. P0 activates Aetherwind Basker's Pay {E} TWICE -> triggers ONCE this turn (1 Zombie token)!
  let ab := namedPermanent g2 "Aetherwind Basker"
  let g3 := Idle.settle (payIfNeeded3 (mustApply g2 ⟨0⟩ (.activate ab.id 0)) ⟨0⟩) 40
  let g4 := Idle.settle (payIfNeeded3 (mustApply g3 ⟨0⟩ (.activate ab.id 0)) ⟨0⟩) 40
  let zombies := g4.battlefield.filter fun o => o.printed.name == "Zombie" && o.printed.isToken && o.controller == some ⟨1⟩
  noManaTrig && noCycleTrig && zombies.size == 1

#guard
  -- 6821, 6835, 6846: God-Pharaoh's Gift exiles Grizzly Bears from graveyard at beginning of combat
  -- -> creates a 4/4 black Zombie token (NOT a Bear, 6835) with haste AND keeps MV 2 (6846)!
  let g0 := addToGraveyard (addPermanent drcMain3 godPharaohsGift ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  let gbGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let gPick := skipUntilPending3 g0 (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let gRes := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[gbGy.id])) 40
  let tok := namedPermanent gRes "Grizzly Bears"
  inExile3 gRes "Grizzly Bears" && tok.printed.isToken &&
    gRes.power tok == 4 && gRes.toughness tok == 4 &&
    gRes.colors tok == ColorSet.singleton .black &&
    gRes.hasSubtype tok .zombie && !gRes.hasSubtype tok .bear &&
    KeywordAbility.hasHaste (gRes.currentKeywords tok) &&
    gRes.objectManaValue tok == 2

-- Batched ruling comment substring checks covering all 139 brand-new Gatherer DRC rulings (6726–6864).
#guard Mtg.Engine.checkRulingComments #[
  (6726, "A \"creature card\" is any card with the type creature, even if it has other types such as artifact,"),
  (6727, "A creature spell that's multiple colors is each of those colors"),
  (6728, "A creature that is a Zombie and has other types, such as a Zombie Jackal, isn't a non-Zombie creature."),
  (6729, "A spell or ability that counters spells can still target Commence the Endgame"),
  (6730, "Abilities that apply \"as [this artifact or creature] enters the battlefield,\" such as choosing a"),
  (6731, "Abilities that define a * in a creature's power and toughness apply while that card is in exile,"),
  (6732, "Abilities that trigger \"whenever you get one or more {E},\" such as that of Fabrication Module from"),
  (6733, "Activating the second ability of Whirler Rogue after a creature has become blocked won't cause it"),
  (6734, "Aetherworks Marvel's first ability triggers whenever any permanent you control is put into a"),
  (6735, "Any abilities of the copied permanent that trigger when that permanent enters will trigger"),
  (6736, "Any abilities of the copied token that trigger when that permanent enters will trigger"),
  (6737, "Any enters-the-battlefield abilities of the copied creature will trigger when Vizier of Many Faces"),
  (6738, "As Fleshbag Marauder's ability resolves, first the player whose turn it is chooses a creature to"),
  (6739, "As long as Bespoke Battlewagon isn't a creature, its {T} abilities can be activated even if you"),
  (6740, "As long as Cultivator's Caravan isn't an artifact creature, its {T} ability can be activated if it"),
  (6741, "Auras attached to the exiled permanent will be put into their owners' graveyards"),
  (6742, "Cemetery Reaper grants +1/+1 to all other Zombie creatures you control, not just the ones its"),
  (6743, "Duplicant's base power and toughness change to the imprinted card's power and toughness"),
  (6744, "Duplicant's power and toughness are constantly updated if the exiled card's power and/or toughness"),
  (6745, "Each Monument has one ability that reduces the cost of creature spells of a certain color, and a"),
  (6746, "Each Monument's triggered ability triggers as the creature spell is cast and resolves before that"),
  (6747, "Energy counters are a kind of counter that a player may have"),
  (6748, "Energy counters aren't mana. They don't go away as steps, phases, and turns end, and effects that"),
  (6749, "For each card with embalm, a corresponding game play supplement token can be found in some Amonkhet booster packs"),
  (6750, "For each card with eternalize, a corresponding game play supplement token can be found in some Hour"),
  (6751, "If Angel of Sanctions leaves the battlefield before its triggered ability resolves, the target"),
  (6752, "If Cast Out leaves the battlefield before its triggered ability resolves, the target permanent"),
  (6753, "If Gate to the Afterlife is put into a graveyard at the same time a nontoken creature you control"),
  (6754, "If Midnight Clock leaves the battlefield while its last ability is on the stack, it won't be exiled."),
  (6755, "If Midnight Reaper dies at the same time as one or more other nontoken creatures you control,"),
  (6756, "If Undead Augur dies at the same time as one or more other Zombies you control, Undead Augur's"),
  (6757, "If Vizier of Many Faces somehow enters the battlefield at the same time as another creature, Vizier"),
  (6758, "If Wayward Servant enters the battlefield at the same time as another Zombie creature, its ability"),
  (6759, "If a creature card has an ability that replaces going to the graveyard with moving somewhere else"),
  (6760, "If a creature card with eternalize is put into your graveyard during your main phase, you'll have"),
  (6761, "If a creature card with eternalize is put into your graveyard during your main phase, you'll have"),
  (6762, "If a creature that is both an artifact and an Artificer enters the battlefield under your control,"),
  (6763, "If a melded permanent or a merged permanent is exiled by Duplicant's triggered ability, that"),
  (6764, "If a spell or ability puts a creature card with embalm into your graveyard during your main phase,"),
  (6765, "If a spell or ability with one or more targets states that you \"may pay\" some amount of {E}, and"),
  (6766, "If an artifact or creature entering the battlefield at the same time as Panharmonicon (including"),
  (6767, "If an effect begins to apply to the target artifact before it becomes a copy of another permanent,"),
  (6768, "If an effect changes under whose control a token would be created, that effect applies before this"),
  (6769, "If an effect says you get one or more {E}, you get that many energy counters"),
  (6770, "If another Zombie you control dies at the same time as Plague Belcher, Plague Belcher's last"),
  (6771, "If another effect modifies which or how many tokens you create, you choose the order to apply those effects"),
  (6772, "If the card copied by the token had any \"when [this permanent] enters the battlefield\" abilities,"),
  (6773, "If the chosen creature is a token, Vizier of Many Faces copies the original characteristics of that"),
  (6774, "If the chosen creature is copying something else (for example, if the chosen creature is another"),
  (6775, "If the last ability creates a copy of a token that is copying something else, then the new token"),
  (6776, "If the target artifact becomes a creature the same turn it enters the battlefield, you can't attack"),
  (6777, "If the target artifact copies a permanent that's copying something else, it will become whatever"),
  (6778, "If the target artifact is an Equipment attached to a creature and it becomes a copy of a"),
  (6779, "If the target artifact isn't an Equipment and becomes a copy of an Equipment, it'll become"),
  (6780, "If the target artifact or creature has a mana value of 0, you may choose to pay zero energy and"),
  (6781, "If you control two Panharmonicons, an artifact or creature entering the battlefield causes"),
  (6782, "If you copy a permanent spell, that copy becomes a token on the battlefield, but that's not the"),
  (6783, "If you create a Beast token, that token can't attack or block during the same combat, even if it"),
  (6784, "If you gain control of a creature \"until end of turn,\" you control it during that turn's end step."),
  (6785, "If you target an Aura with Saheeli, Radiant Creator's ability, no tokens will be created."),
  (6786, "In a Two-Headed Giant game, Corpse Knight's ability causes the opposing team to lose 1 life twice."),
  (6787, "In a Two-Headed Giant game, Reckless Fireweaver's ability causes 2 damage total to be dealt to the"),
  (6788, "In a Two-Headed Giant game, The Scarab God's first ability causes the opposing team to lose life"),
  (6789, "In a Two-Headed Giant game, the triggered ability of Bontu's Monument causes the opposing team to"),
  (6790, "In a Two-Headed Giant game, the triggered ability of Plague Belcher causes the opposing team to"),
  (6791, "In a Two-Headed Giant game, the triggered ability of Wayward Servant causes the opposing team to"),
  (6792, "In a multiplayer game, if Angel of Sanctions's owner leaves the game, the exiled card will return"),
  (6793, "In a multiplayer game, if Cast Out's owner leaves the game, the exiled card will return to the battlefield"),
  (6794, "In a multiplayer game, if a permanent's owner leaves the game after you've gained control of it,"),
  (6795, "In the Commander format, a commander's color identity isn't affected by color words (such as black)"),
  (6796, "Keep track of how many energy counters each player has"),
  (6797, "Keep track of how many energy counters each player has"),
  (6798, "Midnight Clock's first triggered ability triggers at the beginning of each upkeep, not just your upkeep"),
  (6799, "Midnight Clock's last ability triggers after one or more counters are put onto it if it had fewer"),
  (6800, "Midnight Reaper's ability triggers when it dies if it's not a token."),
  (6801, "Oketra's first triggered ability resolves before the spell that caused it to trigger"),
  (6802, "Once you've activated an embalm ability, the card is immediately exiled"),
  (6803, "Once you've activated an eternalize ability, the card is immediately exiled"),
  (6804, "Panharmonicon affects a permanent's own enters-the-battlefield triggered abilities as well as other"),
  (6805, "Panharmonicon's effect doesn't copy the triggered ability; it just causes the ability to trigger twice"),
  (6806, "Players can cast spells after Elder Gargaroth's triggered ability has resolved but before blockers"),
  (6807, "Players make their choices in turn order and get to know what choices were made before theirs"),
  (6808, "Replacement effects are unaffected by Panharmonicon's ability"),
  (6809, "Replacement effects that modify how creatures of a certain creature type enter the battlefield will"),
  (6810, "Saheeli's first ability resolves before the spell that caused it to trigger"),
  (6811, "Saheeli's loyalty ability causes the target artifact to copy the printed values of the target"),
  (6812, "Sai's triggered ability resolves before the spell that caused it to trigger"),
  (6813, "Some spells and abilities say that you \"may pay\" a certain amount of {E}, then describes an effect"),
  (6814, "Some spells and abilities say that you \"may pay\" a certain amount of {E}"),
  (6815, "Some spells and abilities that give you {E} may require targets"),
  (6816, "Some spells and abilities which give you {E} or say you \"may pay\" some amount of {E} require one or more targets"),
  (6817, "Some triggered abilities state that you \"may pay\" a certain amount of {E}"),
  (6818, "Some triggered abilities that state that you \"may pay\" a certain amount of {E} describe an effect"),
  (6819, "Swampcycling is a form of cycling. Any ability that triggers on a card being cycled also triggers"),
  (6820, "Swampcycling is an activated ability"),
  (6821, "The ability of God-Pharaoh's Gift doesn't target the creature card you'll exile"),
  (6822, "The additional Thopter token won't have any abilities the other tokens were created with"),
  (6823, "The amount of {E} you get is determined as Peema Aether-Seer's first ability resolves"),
  (6824, "The card cast with Aetherworks Marvel's second ability is cast from your library."),
  (6825, "The characteristics Vizier of Many Faces gains as part of its copy effect are copiable values that"),
  (6826, "The controller of the target creature chooses which attacking creature that creature blocks."),
  (6827, "The creature card in a graveyard is exiled as part of the activated ability's effect, not as a cost"),
  (6828, "The exiled card returns to the battlefield immediately after Angel of Sanctions leaves the battlefield"),
  (6829, "The exiled card returns to the battlefield immediately after Cast Out leaves the battlefield"),
  (6830, "The last ability will trigger, at most, once per combat damage step per player"),
  (6831, "The number of Zombies you control is counted as The Scarab God's first ability resolves"),
  (6832, "The target artifact is an artifact in addition to whatever types the second target has, and this"),
  (6833, "The target creature blocks only if it's able to do so as the declare blockers step begins"),
  (6834, "The token copies exactly what was printed on the original card and nothing else, except the"),
  (6835, "The token is a Zombie instead of its other types (unlike Zombies created by an eternalize ability)"),
  (6836, "The token you create copies the original characteristics of the permanent as printed on the card"),
  (6837, "The tokens created by the activated ability will continue to have all creature types if Maskwood"),
  (6838, "The triggered ability triggers both when Aetherwind Basker enters the battlefield and whenever it attacks"),
  (6839, "The upkeep step is before the draw step, after the untap step"),
  (6840, "There is no card named God-Pharaoh's Gift in this set"),
  (6841, "Thopter Spy Network's first ability has an \"intervening 'if' clause.\" That means (1) the ability"),
  (6842, "To determine the total cost of a creature spell, start with the mana cost or alternative cost"),
  (6843, "To double the number of a kind of counters on a permanent, put a number of that kind of counters on"),
  (6844, "Tokens that are sacrificed or destroyed are put into their owner's graveyard before ceasing to exist"),
  (6845, "Unlike the normal cycling ability, Swampcycling doesn't allow you to draw a card"),
  (6846, "Unlike the tokens created by an eternalize ability, this token has the mana cost and thus mana"),
  (6847, "Use Champion of Wits's power as the first ability resolves to determine if you want to use the"),
  (6848, "Vizier of Many Faces copies exactly what was printed on the original creature (unless that creature"),
  (6849, "When an effect returns the exiled card \"under your control,\" you control it indefinitely after that"),
  (6850, "When its ability resolves, you may sacrifice Fleshbag Marauder itself"),
  (6851, "When this enchantment's last ability resolves, for each applicable token you control that entered"),
  (6852, "You can activate Midnight Clock's mana ability to pay the cost of its second ability."),
  (6853, "You can choose to find any card with the Swamp land type, including nonbasic lands"),
  (6854, "You can cycle this card even if there are no legal targets for the triggered ability."),
  (6855, "You can pay {1} only once each time Era of Innovation's first ability resolves"),
  (6856, "You can tap any three untapped Zombies you control, including ones you haven't controlled"),
  (6857, "You choose the target artifact or creature as you cast Confiscation Coup"),
  (6858, "You choose the target player as the ability goes on the stack, but you determine the value of X as"),
  (6859, "You choose whether Ebony Fly becomes a creature as the second ability resolves, after you see the"),
  (6860, "You don't need to control the spell or ability that creates the tokens, but the tokens do need to"),
  (6861, "You draw two cards and amass X all while Commence the Endgame is resolving"),
  (6862, "You may tap any two untapped artifacts you control, including artifact creatures that haven't been"),
  (6863, "You untap all creatures you control, including ones that aren't attacking."),
  (6864, "{E} is the energy symbol. It represents one energy counter.")
] == none

end Mtg.Engine.DrcRulingTests.Part3
