import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Monstrosity (CR 701.37)

End-to-end parser, `ToOracle` round-trip, and runtime gameplay tests covering
every subrule of CR 701.37 (`701.37a–c`) and official Gatherer rulings 2655–2657:
- CR 701.37a: `"Monstrosity N"` puts `N` `+1/+1` counters on the permanent and
  makes it monstrous if it isn't monstrous; idempotence when already monstrous
  (both sequentially and stacked twice in response); `N = 0` and counter
  prevention/reduction-to-zero still make the permanent monstrous and fire
  `"becomes monstrous"` triggers; counter amplification puts the modified
  counters while preserving the original `X`; pause-safe CR 616.1 interactive
  non-commuting counter replacement choices (`Hardened Scales` + `Doubling
  Season`); noncreature permanents can become monstrous
- CR 701.37b: `"monstrous"` is a non-copiable permanent designation — only live
  battlefield permanents can become monstrous (leaving or phasing out before
  resolution prevents becoming monstrous and triggering); persists across
  control changes, phasing out/in, Layer 6 `loseAllAbilities`, losing creature
  type, and DFC transformation; resets on leaving the battlefield (flicker/blink
  allows becoming monstrous again with a fresh `X`); not copied by Clone/copy
  effects; `"monstrous"` / `"non-monstrous"` predicates and `"Activate only if
  this creature is / isn't monstrous"` restrictions
- CR 701.37c: Linked `X` from `"monstrosity X"` across all other abilities of
  that permanent — `"When this creature becomes monstrous"` triggers (tokens,
  LKI after death, divided damage among any number of targets including `X = 0`
  and CR 603.3d no-legal-target removal, `"up to X target creatures"`,
  `"X target artifacts"`, `"toughness X or less"`, and stack trigger copying),
  other triggered abilities (attack trigger and look-back dies trigger), static
  abilities (`+X/+X` lord buff), non-`{X}` activated abilities (target legality
  and resolution), mana abilities (`Add X {G}`), shadowing by an activated
  ability's own `{X}` cost, negative scope isolation (other permanents, constant
  `Monstrosity N`, and spell-cast `{X}`), watcher triggers (self, controlled
  creature, batch `"one or more"`, and enchanted creature), and deterministic
  `Game.replayEvents` replay
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def monMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def everyColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  { g with players := g.players.map fun pl =>
      if pl.id == p then
        { pl with manaPool :=
            pl.manaPool
              |>.add (.colored .white) n
              |>.add (.colored .blue) n
              |>.add (.colored .black) n
              |>.add (.colored .red) n
              |>.add (.colored .green) n }
      else pl }

private def monNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def monRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Count `PermanentEvent.designation _ (.monstrous _) true` events recorded in `g.events`. -/
private def monstrousEventCount (g : Game) (oid? : Option ObjectId := none) : Nat :=
  g.events.foldl (fun acc e =>
    match e.change with
    | .rules (.permanent (.designation eo (.monstrous _) true)) =>
      if oid?.all (fun id => eo.id == some id) then acc + 1 else acc
    | _ => acc) 0

/-- Activate index-0 constant Monstrosity ability, pay, and settle. -/
private def activateConstMonstrosity (g : Game) (p : PlayerId) (oid : ObjectId)
    (idx : Nat := 0) : Game :=
  Idle.settle (mustApply (mustApply g p (.activate oid idx)) p .pay) 40

/-- Activate index-0 `{X}...: Monstrosity X.` ability with `x`, pay, and settle. -/
private def activateXMonstrosity (g : Game) (p : PlayerId) (oid : ObjectId) (x : Nat)
    (idx : Nat := 0) : Game :=
  Idle.settle (mustApply (mustApply (mustApply g p (.activate oid idx)) p (.chooseX x)) p .pay) 40

/-- Activate `{X}...: Monstrosity X.` with `x`, pay, and stop once Monstrosity resolves
(leaving any resulting triggers / target prompts ready to inspect). -/
private def resolveXMonstrosityToTrigger (g : Game) (p : PlayerId) (oid : ObjectId) (x : Nat)
    (idx : Nat := 0) : Game :=
  let g1 := mustApply (mustApply (mustApply g p (.activate oid idx)) p (.chooseX x)) p .pay
  mustApply (mustApply g1 p .pass) ⟨1 - p.idx⟩ .pass

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 701.37a–c) -/

private def monStormbreath : CardDef :=
  fromOracle [
    "Stormbreath Test", "{3}{R}{R}", "Creature — Dragon", "4/4",
    "Flying, haste",
    "{5}{R}{R}: Monstrosity 3. (If this creature isn't monstrous, put three +1/+1 counters on it and it becomes monstrous.)",
    "When Stormbreath Test becomes monstrous, it deals damage to each opponent equal to the number of cards in that player's hand."
  ]

private def monHydraBroodmaster : CardDef :=
  fromOracle [
    "Hydra Broodmaster Test", "{4}{G}{G}", "Creature — Hydra", "7/7",
    "{X}{X}{G}: Monstrosity X.",
    "When Hydra Broodmaster Test becomes monstrous, create X X/X green Hydra creature tokens."
  ]

private def monPolukranos : CardDef :=
  fromOracle [
    "Polukranos Test", "{2}{G}{G}", "Legendary Creature — Hydra", "5/5",
    "{X}{X}{G}: Monstrosity X.",
    "When Polukranos Test becomes monstrous, it deals X damage divided as you choose among any number of target creatures your opponents control."
  ]

private def monUpToXTapper : CardDef :=
  fromOracle [
    "Kraken Test", "{3}{U}", "Creature — Kraken", "4/4",
    "{X}{U}: Monstrosity X.",
    "When Kraken Test becomes monstrous, tap up to X target creatures."
  ]

private def monExactXArtifacts : CardDef :=
  fromOracle [
    "Shatter Giant Test", "{3}{R}", "Creature — Giant", "4/4",
    "{X}{R}: Monstrosity X.",
    "When Shatter Giant Test becomes monstrous, destroy X target artifacts."
  ]

private def monToughnessXFilter : CardDef :=
  fromOracle [
    "Gorgon X Test", "{3}{B}", "Creature — Gorgon", "3/3",
    "{X}{B}: Monstrosity X.",
    "When Gorgon X Test becomes monstrous, destroy target creature with toughness X or less."
  ]

private def monStaticLordX : CardDef :=
  fromOracle [
    "Titan Lord Test", "{2}{G}", "Creature — Giant", "2/2",
    "{X}{G}: Monstrosity X.",
    "As long as Titan Lord Test is monstrous, other creatures you control get +X/+X."
  ]

private def monAttackAndDiesX : CardDef :=
  fromOracle [
    "Colossus Echo Test", "{2}{G}", "Creature — Giant", "3/3",
    "Haste",
    "{X}{G}: Monstrosity X.",
    "Whenever Colossus Echo Test attacks, if it's monstrous, draw X cards.",
    "When Colossus Echo Test dies, if it's monstrous, each opponent loses X life."
  ]

private def monActivatedAndManaX : CardDef :=
  fromOracle [
    "Archon X Test", "{2}{G}", "Creature — Giant", "3/3",
    "{X}{G}: Monstrosity X.",
    "{1}: Draw X cards. Activate only if Archon X Test is monstrous.",
    "{1}: Destroy target creature with toughness X or less. Activate only if Archon X Test is monstrous.",
    "{X}{R}: Archon X Test deals X damage to target player.",
    "{T}: Add X {G}. Activate only if Archon X Test is monstrous."
  ]

private def monNotMonstrousGate : CardDef :=
  fromOracle [
    "Calm Beast Test", "{2}{G}", "Creature — Beast", "2/2",
    "{1}: Monstrosity 1.",
    "{1}: Draw a card. Activate only if Calm Beast Test isn't monstrous."
  ]

private def monZeroCard : CardDef :=
  fromOracle [
    "Zero Monster Test", "{1}{G}", "Creature — Beast", "2/2",
    "{1}: Monstrosity 0.",
    "When Zero Monster Test becomes monstrous, draw a card."
  ]

private def monNoncreatureArtifact : CardDef :=
  fromOracle [
    "Monstrous Idol Test", "{2}", "Artifact",
    "{1}: Monstrosity 2.",
    "When Monstrous Idol Test becomes monstrous, draw a card."
  ]

private def monConstWithUnrelatedX : CardDef :=
  fromOracle [
    "Const Monster Test", "{2}{G}", "Creature — Beast", "2/2",
    "{1}: Monstrosity 3.",
    "When Const Monster Test becomes monstrous, draw X cards."
  ]

private def monCastXAndMonX : CardDef :=
  fromOracle [
    "Dual X Hydra Test", "{X}{G}", "Creature — Hydra", "1/1",
    "{X}{G}: Monstrosity X.",
    "When Dual X Hydra Test becomes monstrous, draw X cards."
  ]

private def monDfcCard : CardDef :=
  fromOracle [
    "Shifting Monster Test", "{2}{G}", "Creature — Human", "2/2",
    "{1}: Monstrosity 2.",
    "{1}: Transform Shifting Monster Test.",
    "//",
    "Shifted Beast Test", "Creature — Beast", "4/4", "Color indicator: Green",
    "As long as Shifted Beast Test is monstrous, it has trample."
  ]

private def monTeamWatcher : CardDef :=
  fromOracle [
    "Theros Scholar Test", "{2}{U}", "Enchantment",
    "Whenever a creature you control becomes monstrous, draw a card."
  ]

private def monTeamWatcherUnrelatedX : CardDef :=
  fromOracle [
    "Foreign X Watcher Test", "{2}{U}", "Enchantment",
    "Whenever a creature you control becomes monstrous, draw X cards."
  ]

private def monBatchWatcher : CardDef :=
  fromOracle [
    "Batch Monument Test", "{2}{W}", "Enchantment",
    "Whenever one or more creatures you control become monstrous, you gain 2 life."
  ]

private def monAuraWatcher : CardDef :=
  fromOracle [
    "Monstrous Aura Test", "{1}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Whenever enchanted creature becomes monstrous, draw a card."
  ]

private def monAuraGrantX : CardDef :=
  fromOracle [
    "Bestow Monstrosity Test", "{1}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has \"{X}{G}: Monstrosity X.\" and \"When this creature becomes monstrous, draw X cards.\""
  ]

private def monKillMonstrousSpell : CardDef :=
  fromOracle [
    "Slay Monstrous Test", "{B}", "Instant",
    "Destroy target monstrous creature."
  ]

private def monKillNonMonstrousSpell : CardDef :=
  fromOracle [
    "Slay Non-Monstrous Test", "{B}", "Instant",
    "Destroy target non-monstrous creature."
  ]

private def monHardenedScales : CardDef :=
  fromOracle [
    "Scales Test", "{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

private def monDoublingSeason : CardDef :=
  fromOracle [
    "Doubler Test", "{4}{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on it instead."
  ]

private def monArtifactBear : CardDef :=
  fromOracle [
    "Artifact Dummy", "{1}", "Artifact",
    ""
  ]

private def monCreature22 : CardDef :=
  fromOracle [
    "Bear Dummy", "{1}{G}", "Creature — Bear", "2/2",
    ""
  ]

private def monCreature33 : CardDef :=
  fromOracle [
    "Giant Dummy", "{2}{G}", "Creature — Giant", "3/3",
    ""
  ]

#guard
  let cards := #[
    fleecemaneLion, monStormbreath, monHydraBroodmaster, monPolukranos,
    monUpToXTapper, monExactXArtifacts, monToughnessXFilter, monStaticLordX,
    monAttackAndDiesX, monActivatedAndManaX, monNotMonstrousGate, monZeroCard,
    monNoncreatureArtifact, monConstWithUnrelatedX, monCastXAndMonX, monDfcCard,
    monTeamWatcher, monTeamWatcherUnrelatedX, monBatchWatcher, monAuraWatcher,
    monAuraGrantX, monKillMonstrousSpell, monKillNonMonstrousSpell
  ]
  cards.all monRoundtripOk &&
    (monStormbreath.triggeredAbilities[0]?.map (·.pattern) ==
      some (.becomesDesignation (.sameAs .this) .monstrous)) &&
    (monTeamWatcher.triggeredAbilities[0]?.map (·.pattern) ==
      some (.becomesDesignation (.all #[.hasType .creature, .controlledBy .you]) .monstrous)) &&
    (monBatchWatcher.triggeredAbilities[0]?.map (·.grouping) == some .oncePerBatch) &&
    (monAuraWatcher.triggeredAbilities[0]?.map (·.pattern) ==
      some (.becomesDesignation (.sameAs .attachedHost) .monstrous))

/-! ### 2. CR 701.37a: Basic Monstrosity, Idempotence, N = 0, Prevention, Amplification & Pause Safety -/

#guard
  let g0 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 20) monStormbreath ⟨0⟩ ⟨0⟩)
    monTeamWatcher ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand g0 monCreature22 ⟨1⟩) monCreature22 ⟨1⟩) monCreature22 ⟨1⟩
  let did := (namedPermanent g0 "Stormbreath Test").id
  let hand0 := (g0.handObjects ⟨0⟩).size
  let oppLife0 := (g0.player ⟨1⟩).life
  -- (a) First activation: +3/+3 counters, becomes monstrous, monstrosityX = none,
  -- Stormbreath deals 3 (opp hand size), watcher draws 1
  let g1 := activateConstMonstrosity g0 ⟨0⟩ did
  let firstOk := (g1.object! did).status.monstrous &&
    (g1.object! did).status.monstrosityX == none &&
    (g1.object! did).status.plusOnePlusOne == 3 &&
    g1.power (g1.object! did) == 7 && g1.toughness (g1.object! did) == 7 &&
    (g1.player ⟨1⟩).life == oppLife0 - 3 &&
    (g1.handObjects ⟨0⟩).size == hand0 + 1 &&
    monstrousEventCount g1 (some did) == 1
  -- (b) Second activation after resolving (Ruling 2655): complete no-op
  let g2 := activateConstMonstrosity g1 ⟨0⟩ did
  let secondNoOp := (g2.object! did).status.monstrous &&
    (g2.object! did).status.plusOnePlusOne == 3 &&
    (g2.player ⟨1⟩).life == oppLife0 - 3 &&
    (g2.handObjects ⟨0⟩).size == hand0 + 1 &&
    monstrousEventCount g2 (some did) == 1
  -- (c) Stacked twice in response to itself: first resolves and triggers once, second is a no-op!
  let gStk1 := mustApply (mustApply g0 ⟨0⟩ (.activate did 0)) ⟨0⟩ .pay
  let gStk2 := mustApply (mustApply gStk1 ⟨0⟩ (.activate did 0)) ⟨0⟩ .pay
  let gStkDone := Idle.settle gStk2 40
  let stackedTwiceOnce := gStk2.stack.size == 2 &&
    (gStkDone.object! did).status.monstrous &&
    (gStkDone.object! did).status.plusOnePlusOne == 3 &&
    (gStkDone.player ⟨1⟩).life == oppLife0 - 3 &&
    (gStkDone.handObjects ⟨0⟩).size == hand0 + 1 &&
    monstrousEventCount gStkDone (some did) == 1
  -- (d) Constant Monstrosity 0: puts 0 counters, STILL becomes monstrous and triggers!
  let gZ0 := addPermanent (everyColor monMain ⟨0⟩ 6) monZeroCard ⟨0⟩ ⟨0⟩
  let zid := (namedPermanent gZ0 "Zero Monster Test").id
  let zHand0 := (gZ0.handObjects ⟨0⟩).size
  let gZ1 := activateConstMonstrosity gZ0 ⟨0⟩ zid
  let zeroStillMonstrous := (gZ1.object! zid).status.monstrous &&
    (gZ1.object! zid).status.plusOnePlusOne == 0 &&
    (gZ1.handObjects ⟨0⟩).size == zHand0 + 1 &&
    monstrousEventCount gZ1 (some zid) == 1
  -- (e) Counter prevention replacement (0 counters placed): STILL becomes monstrous and triggers
  -- (CR 701.37a: "put N +1/+1 counters on it and it becomes monstrous" — NOT "if you do")!
  let gPrev0 := g0.createEffect
    (.replacement {
      id := { kind := .multiplyCountersPut, object := some did, counterKind := some .plusOnePlusOne }
      affectedPlayer := ⟨0⟩
      kind := .modifyCountersPut (some did) (some .plusOnePlusOne) 0 0
    } .untilEndOfTurn)
  let gPrev1 := activateConstMonstrosity gPrev0 ⟨0⟩ did
  let preventedStillMonstrous := (gPrev1.object! did).status.monstrous &&
    (gPrev1.object! did).status.plusOnePlusOne == 0 &&
    (gPrev1.player ⟨1⟩).life == oppLife0 - 3 &&
    (gPrev1.handObjects ⟨0⟩).size == hand0 + 1 &&
    monstrousEventCount gPrev1 (some did) == 1
  -- (f) Noncreature permanent with Monstrosity (CR 701.37a–b): becomes monstrous and gets +1/+1 counters!
  let gNc0 := addPermanent (everyColor monMain ⟨0⟩ 6) monNoncreatureArtifact ⟨0⟩ ⟨0⟩
  let ncid := (namedPermanent gNc0 "Monstrous Idol Test").id
  let ncHand0 := (gNc0.handObjects ⟨0⟩).size
  let gNc1 := activateConstMonstrosity gNc0 ⟨0⟩ ncid
  let noncreatureOk := !gNc1.isCreature (gNc1.object! ncid) &&
    (gNc1.object! ncid).status.monstrous &&
    (gNc1.object! ncid).status.plusOnePlusOne == 2 &&
    (gNc1.handObjects ⟨0⟩).size == ncHand0 + 1 &&
    monstrousEventCount gNc1 (some ncid) == 1
  firstOk && secondNoOp && stackedTwiceOnce && zeroStillMonstrous &&
    preventedStillMonstrous && noncreatureOk

/-! ### 3. CR 701.37a + CR 616.1: Counter Doubling & Pause-Safe Interactive Replacement Choice -/

#guard
  -- Hydra Broodmaster with Hardened Scales + Branching Evolution-style counter doubler:
  -- Activating Monstrosity X with X = 2 pauses on CR 616.1 replacement choice BEFORE
  -- becoming monstrous; choosing (+1 then ×2 -> 6 counters) or (×2 then +1 -> 5 counters)
  -- puts the modified counters, marks monstrous ONCE, and preserves X = 2 (CR 701.37c)
  -- so Hydra Broodmaster creates 2 (not 5 or 6!) 2/2 tokens!
  let g0 := addPermanent (addPermanent (addPermanent (everyColor monMain ⟨0⟩ 12)
    monHydraBroodmaster ⟨0⟩ ⟨0⟩) monHardenedScales ⟨0⟩ ⟨0⟩) monDoublingSeason ⟨0⟩ ⟨0⟩
  let hid := (namedPermanent g0 "Hydra Broodmaster Test").id
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate hid 0)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gPaused := mustApply (mustApply gAct ⟨0⟩ .pass) ⟨1⟩ .pass
  let pausedBeforeMonstrous := !(gPaused.object! hid).status.monstrous &&
    (gPaused.object! hid).status.plusOnePlusOne == 0 &&
    monstrousEventCount gPaused (some hid) == 0
  let (pausedOk, order6Ok, order5Ok) :=
    match gPaused.pending with
    | .chooseReplacement p choices =>
      let scalesChoice? := choices.find? (·.kind == .extraPlusOneCounter)
      let doublerChoice? := choices.find? (·.kind == .multiplyCountersPut)
      match scalesChoice?, doublerChoice? with
      | some scId, some dbId =>
        let g6 := Idle.settle (mustApply gPaused p (.chooseReplacement scId)) 40
        let g5 := Idle.settle (mustApply gPaused p (.chooseReplacement dbId)) 40
        let hydras6 := (g6.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g6.hasSubtype o .hydra)
        let hydras5 := (g5.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g5.hasSubtype o .hydra)
        (true,
         (g6.object! hid).status.monstrous &&
           (g6.object! hid).status.monstrosityX == some 2 &&
           (g6.object! hid).status.plusOnePlusOne == 6 &&
           monstrousEventCount g6 (some hid) == 1 &&
           hydras6.size == 2 && hydras6.all (fun h => g6.power h == 2 && g6.toughness h == 2),
         (g5.object! hid).status.monstrous &&
           (g5.object! hid).status.monstrosityX == some 2 &&
           (g5.object! hid).status.plusOnePlusOne == 5 &&
           monstrousEventCount g5 (some hid) == 1 &&
           hydras5.size == 2 && hydras5.all (fun h => g5.power h == 2 && g5.toughness h == 2))
      | _, _ => (false, false, false)
    | _ => (false, false, false)
  pausedBeforeMonstrous && pausedOk && order6Ok && order5Ok

/-! ### 4. CR 701.37b: Permanent-Only Guard, Persistence, Reset on Leave & Non-Copiability -/

#guard
  let g0 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 15) monStormbreath ⟨0⟩ ⟨0⟩)
    monTeamWatcher ⟨0⟩ ⟨0⟩
  let did := (namedPermanent g0 "Stormbreath Test").id
  let hand0 := (g0.handObjects ⟨0⟩).size
  -- (a) Leaving the battlefield before Monstrosity resolves (Ruling 2657): does NOT become monstrous or trigger!
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate did 0)) ⟨0⟩ .pay
  let (gLeft, _) := gAct.move did (.graveyard ⟨0⟩) none
  let gLeftDone := Idle.settle gLeft 30
  let leftNoTrigger := (gLeftDone.handObjects ⟨0⟩).size == hand0 &&
    monstrousEventCount gLeftDone == 0
  -- (b) Phasing out before Monstrosity resolves (CR 702.26b / 701.37b): does NOT become monstrous or trigger!
  let gPhOutBefore := gAct.phaseOut (gAct.object! did)
  let gPhOutDone := Idle.settle gPhOutBefore 30
  let phasedOutNoTrigger := !(gPhOutDone.object! did).status.monstrous &&
    (gPhOutDone.object! did).status.plusOnePlusOne == 0 &&
    (gPhOutDone.handObjects ⟨0⟩).size == hand0 &&
    monstrousEventCount gPhOutDone == 0
  -- (c) Persistence after becoming monstrous via Fleecemane Lion + Static Lord X:
  let gF0 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 12) fleecemaneLion ⟨0⟩ ⟨0⟩)
    monStaticLordX ⟨0⟩ ⟨0⟩
  let fid := (namedPermanent gF0 "Fleecemane Lion").id
  let lid := (namedPermanent gF0 "Titan Lord Test").id
  let gF1 := activateConstMonstrosity gF0 ⟨0⟩ fid
  let gF1 := activateXMonstrosity gF1 ⟨0⟩ lid 3
  -- Control change: stays monstrous & keeps monstrosityX
  let gStolen := gF1.createEffect (.layered (.objects #[fid, lid]) (.control ⟨1⟩) .indefinite)
  let controlPersists := (gStolen.object! fid).status.monstrous &&
    (gStolen.object! lid).status.monstrous &&
    (gStolen.object! lid).status.monstrosityX == some 3 &&
    gStolen.hasKeyword (gStolen.object! fid) (· == Keyword.hexproof)
  -- Phasing out & back in: stays monstrous & keeps monstrosityX
  let gPhOut := gF1.phaseOut (gF1.object! lid)
  let gPhIn := monNextMainOf gPhOut ⟨0⟩
  let phasingPersists := (gPhOut.object! lid).status.monstrous &&
    (gPhOut.object! lid).status.monstrosityX == some 3 &&
    !(gPhIn.object! lid).status.phasedOut &&
    (gPhIn.object! lid).status.monstrous &&
    (gPhIn.object! lid).status.monstrosityX == some 3 &&
    gPhIn.power (gPhIn.object! fid) == 7
  -- Layer 6 loseAllAbilities (Ruling 2656): designation & monstrosityX survive ability loss!
  let gLoseAll := gF1.createEffect (.layered (.objects #[fid, lid]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllPersists := (gLoseAll.object! fid).status.monstrous &&
    !gLoseAll.hasKeyword (gLoseAll.object! fid) (· == Keyword.hexproof) &&
    (gLoseAll.object! lid).status.monstrous &&
    (gLoseAll.object! lid).status.monstrosityX == some 3
  let gLoseAllEnd := monNextMainOf gLoseAll ⟨0⟩
  let loseAllResumes := (gLoseAllEnd.object! fid).status.monstrous &&
    gLoseAllEnd.hasKeyword (gLoseAllEnd.object! fid) (· == Keyword.hexproof) &&
    (gLoseAllEnd.object! lid).status.monstrosityX == some 3
  -- Stopping being a creature (Ruling 2656): stays monstrous!
  let gNotCreature := gF1.createEffect
    (.layered (.objects #[fid]) (.types .set #[.enchantment] #[] #[]) .untilEndOfTurn)
  let noncreaturePersists := !gNotCreature.isCreature (gNotCreature.object! fid) &&
    (gNotCreature.object! fid).status.monstrous &&
    gNotCreature.hasKeyword (gNotCreature.object! fid) (· == Keyword.hexproof)
  -- DFC transformation: stays monstrous on back face!
  let gDfc0 := addPermanent (everyColor monMain ⟨0⟩ 6) monDfcCard ⟨0⟩ ⟨0⟩
  let dfcId := (namedPermanent gDfc0 "Shifting Monster Test").id
  let gDfc1 := activateConstMonstrosity gDfc0 ⟨0⟩ dfcId 0
  let gDfc2 := activateConstMonstrosity gDfc1 ⟨0⟩ dfcId 1
  let dfcPersists := (gDfc2.object! dfcId).status.transformed &&
    (gDfc2.object! dfcId).status.monstrous &&
    gDfc2.hasKeyword (gDfc2.object! dfcId) (· == Keyword.trample)
  -- Leaving the battlefield (flicker/blink): resets monstrous AND monstrosityX so it can become monstrous again!
  let (gEx, exId) := gF1.move lid .exile none
  let (gRet, retId) := gEx.putOntoBattlefield exId ⟨0⟩
  let gRetAgain := activateXMonstrosity (everyColor gRet ⟨0⟩ 10) ⟨0⟩ retId 4
  let blinkResets := !(gRet.object! retId).status.monstrous &&
    (gRet.object! retId).status.monstrosityX == none &&
    (gRetAgain.object! retId).status.monstrous &&
    (gRetAgain.object! retId).status.monstrosityX == some 4 &&
    (gRetAgain.object! retId).status.plusOnePlusOne == 4
  -- Non-copiability (CR 701.37b): copying a monstrous permanent does NOT copy monstrous or monstrosityX!
  let gCp0 := addPermanent gF1 monCreature22 ⟨0⟩ ⟨0⟩
  let cpId := (namedPermanent gCp0 "Bear Dummy").id
  let gCp1 := gCp0.createEffect (.copy cpId monStaticLordX)
  let gCpTok := Idle.settle (gF1.createKindTokens ⟨0⟩ (.copyOf (.inZones .battlefield (.named (.literal "Titan Lord Test"))) #[]) 1) 10
  let tokCopies := (gCpTok.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gCpTok.name o == "Titan Lord Test")
  let copyNotMonstrous := !(gCp1.object! cpId).status.monstrous &&
    (gCp1.object! cpId).status.monstrosityX == none &&
    tokCopies.size == 1 &&
    tokCopies.all (fun t => !t.status.monstrous && t.status.monstrosityX == none)
  -- Already-monstrous permanent becoming a copy of a non-monstrous permanent STAYS monstrous (CR 701.37b)!
  let gMonBecomesCopy := gF1.createEffect (.copy lid monCreature22)
  let monSurvivesBecomingCopy := (gMonBecomesCopy.object! lid).status.monstrous &&
    (gMonBecomesCopy.object! lid).status.monstrosityX == some 3
  leftNoTrigger && phasedOutNoTrigger && controlPersists && phasingPersists &&
    loseAllPersists && loseAllResumes && noncreaturePersists && dfcPersists &&
    blinkResets && copyNotMonstrous && monSurvivesBecomingCopy

/-! ### 5. CR 701.37b: `"monstrous"` / `"non-monstrous"` Targeting & Activation Restrictions -/

#guard
  let g0 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 10) monNotMonstrousGate ⟨0⟩ ⟨0⟩)
    monCreature22 ⟨1⟩ ⟨1⟩
  let cid := (namedPermanent g0 "Calm Beast Test").id
  let oid := (namedPermanent g0 "Bear Dummy").id
  let g0 := addToHand (addToHand g0 monKillMonstrousSpell ⟨0⟩) monKillNonMonstrousSpell ⟨0⟩
  let slayMonId := (handCardNamed g0 ⟨0⟩ "Slay Monstrous Test").id
  let slayNonMonId := (handCardNamed g0 ⟨0⟩ "Slay Non-Monstrous Test").id
  -- Before becoming monstrous: "Activate only if isn't monstrous" works; Slay Monstrous has no legal target
  let beforeGateOk := g0.canActivate ⟨0⟩ (g0.object! cid) ((g0.activatedAbilitiesOf (g0.object! cid))[1]!) &&
    (g0.legalTargets ⟨0⟩ (g0.object! slayMonId).printed.spellEffect.get! (some slayMonId)).isEmpty &&
    (g0.legalTargets ⟨0⟩ (g0.object! slayNonMonId).printed.spellEffect.get! (some slayNonMonId)).contains (.permanent cid)
  -- After becoming monstrous: "Activate only if isn't monstrous" is blocked; Slay Monstrous can target ONLY cid;
  -- Slay Non-Monstrous can target ONLY oid!
  let g1 := activateConstMonstrosity g0 ⟨0⟩ cid 0
  let slayMonTgts := g1.legalTargets ⟨0⟩ (g1.object! slayMonId).printed.spellEffect.get! (some slayMonId)
  let slayNonMonTgts := g1.legalTargets ⟨0⟩ (g1.object! slayNonMonId).printed.spellEffect.get! (some slayNonMonId)
  let afterGateOk := !g1.canActivate ⟨0⟩ (g1.object! cid) ((g1.activatedAbilitiesOf (g1.object! cid))[1]!) &&
    slayMonTgts == #[.permanent cid] &&
    slayNonMonTgts == #[.permanent oid]
  beforeGateOk && afterGateOk

/-! ### 6. CR 701.37c: Linked `X` in `Monstrosity X` Triggers, LKI, X = 0, & Trigger Copying -/

#guard
  let g0 := addPermanent (everyColor monMain ⟨0⟩ 15) monHydraBroodmaster ⟨0⟩ ⟨0⟩
  let hid := (namedPermanent g0 "Hydra Broodmaster Test").id
  -- (a) X = 3 pays {6}{G}, puts 3 +1/+1 counters, creates three 3/3 Hydra tokens!
  let mana0 := (g0.player ⟨0⟩).manaPool.total
  let gX3 := activateXMonstrosity g0 ⟨0⟩ hid 3
  let hydras3 := (gX3.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gX3.hasSubtype o .hydra)
  let hydra3Ok := (gX3.object! hid).status.monstrous &&
    (gX3.object! hid).status.monstrosityX == some 3 &&
    (gX3.object! hid).status.plusOnePlusOne == 3 &&
    (gX3.player ⟨0⟩).manaPool.total == mana0 - 7 &&
    hydras3.size == 3 &&
    hydras3.all (fun h => gX3.power h == 3 && gX3.toughness h == 3)
  -- (b) X = 0 pays {G}, puts 0 counters, STILL becomes monstrous, triggers and creates 0 tokens!
  let gX0 := activateXMonstrosity g0 ⟨0⟩ hid 0
  let hydras0 := (gX0.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gX0.hasSubtype o .hydra)
  let hydra0Ok := (gX0.object! hid).status.monstrous &&
    (gX0.object! hid).status.monstrosityX == some 0 &&
    (gX0.object! hid).status.plusOnePlusOne == 0 &&
    monstrousEventCount gX0 (some hid) == 1 &&
    hydras0.isEmpty
  -- (c) LKI (CR 608.2h / 701.37c): Hydra Broodmaster dies while its becomes-monstrous trigger is on stack ->
  -- trigger STILL creates three 3/3 Hydras!
  let gOnStack := resolveXMonstrosityToTrigger g0 ⟨0⟩ hid 3
  let (gDied, _) := gOnStack.move hid (.graveyard ⟨0⟩) none
  let gLkiDone := Idle.settle gDied 30
  let hydrasLki := (gLkiDone.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gLkiDone.hasSubtype o .hydra)
  let lkiOk := gOnStack.stack.size == 1 &&
    hydrasLki.size == 3 &&
    hydrasLki.all (fun h => gLkiDone.power h == 3 && gLkiDone.toughness h == 3)
  -- (d) Copying the becomes-monstrous trigger on the stack preserves X = 3 -> creates 6 Hydras total!
  let trigObjId := (gOnStack.stack.back?.map (·.objectId)).getD ⟨0⟩
  let (gCopied, _) := gOnStack.copyStackSpellWithId (gOnStack.object! trigObjId) ⟨0⟩
  let gCopyDone := Idle.settle gCopied 40
  let hydrasCopy := (gCopyDone.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gCopyDone.hasSubtype o .hydra)
  let copyTrigOk := hydrasCopy.size == 6 &&
    hydrasCopy.all (fun h => gCopyDone.power h == 3 && gCopyDone.toughness h == 3)
  -- Second Monstrosity X activation with a DIFFERENT X = 5 does NOT overwrite monstrosityX = some 3 (CR 701.37a,c)!
  let gX3Again := activateXMonstrosity (everyColor gX3 ⟨0⟩ 15) ⟨0⟩ hid 5
  let hydras3Again := (gX3Again.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gX3Again.hasSubtype o .hydra)
  let secondDiffXNoOp := (gX3Again.object! hid).status.monstrous &&
    (gX3Again.object! hid).status.monstrosityX == some 3 &&
    (gX3Again.object! hid).status.plusOnePlusOne == 3 &&
    hydras3Again.size == 3 &&
    monstrousEventCount gX3Again (some hid) == 1
  hydra3Ok && hydra0Ok && lkiOk && copyTrigOk && secondDiffXNoOp

/-! ### 7. CR 701.37c: Linked `X` in Divided Damage, Counted Targets & Target Predicates -/

#guard
  -- (a) Polukranos with X = 3 splits 2 + 1 damage across two opponent creatures!
  let gP0 := addPermanent (addPermanent (addPermanent (everyColor monMain ⟨0⟩ 12)
    monPolukranos ⟨0⟩ ⟨0⟩) monCreature22 ⟨1⟩ ⟨1⟩) monCreature33 ⟨1⟩ ⟨1⟩
  let pid := (namedPermanent gP0 "Polukranos Test").id
  let bearId := (namedPermanent gP0 "Bear Dummy").id
  let giantId := (namedPermanent gP0 "Giant Dummy").id
  let gPTrig := resolveXMonstrosityToTrigger gP0 ⟨0⟩ pid 3
  let polPrompted := gPTrig.pending == .chooseTargets ⟨0⟩ && gPTrig.announcingDividedDamage
  let gPDiv := Idle.settle
    (mustApply gPTrig ⟨0⟩ (.divideDamage #[(.permanent bearId, 2), (.permanent giantId, 1)])) 30
  let polDivOk := (gP0.findObject? bearId).isSome &&
    (gPDiv.findObject? bearId).isNone && -- 2 damage killed the 2/2
    (gPDiv.object! giantId).status.damage == 1
  -- (b) Polukranos with X = 3 and NO opponent creatures: trigger removed from stack (CR 603.3d / 601.2d)!
  let gPEmpty := addPermanent (everyColor monMain ⟨0⟩ 12) monPolukranos ⟨0⟩ ⟨0⟩
  let pidE := (namedPermanent gPEmpty "Polukranos Test").id
  let gPNoTgt := resolveXMonstrosityToTrigger gPEmpty ⟨0⟩ pidE 3
  let polNoTgtRemoved := (gPNoTgt.object! pidE).status.monstrous &&
    gPNoTgt.stack.isEmpty && gPNoTgt.pending == .none
  -- (c) Polukranos with X = 0 and NO opponent creatures: trigger goes on stack with 0 targets and resolves!
  let gPX0 := resolveXMonstrosityToTrigger gPEmpty ⟨0⟩ pidE 0
  let gPX0Done := Idle.settle gPX0 20
  let polZeroGoesOnStack := (gPX0.object! pidE).status.monstrous &&
    (gPX0.object! pidE).status.monstrosityX == some 0 &&
    gPX0.stack.size == 1 && gPX0.pending == .none && gPX0Done.stack.isEmpty
  -- (d) "up to X target creatures": X = 2 prompts & taps chosen targets; X = 0 skips target prompt cleanly!
  let gK0 := addPermanent (addPermanent (addPermanent (everyColor monMain ⟨0⟩ 10)
    monUpToXTapper ⟨0⟩ ⟨0⟩) monCreature22 ⟨1⟩ ⟨1⟩) monCreature33 ⟨1⟩ ⟨1⟩
  let kid := (namedPermanent gK0 "Kraken Test").id
  let kBear := (namedPermanent gK0 "Bear Dummy").id
  let kGiant := (namedPermanent gK0 "Giant Dummy").id
  let gK2Trig := resolveXMonstrosityToTrigger gK0 ⟨0⟩ kid 2
  let gK2Done := Idle.settle (mustApply gK2Trig ⟨0⟩ (.targets #[.permanent kBear, .permanent kGiant])) 20
  let upToX2Ok := gK2Trig.pending == .chooseTargets ⟨0⟩ &&
    (gK2Done.object! kBear).status.tapped && (gK2Done.object! kGiant).status.tapped
  let gK0Trig := resolveXMonstrosityToTrigger gK0 ⟨0⟩ kid 0
  let upToX0Ok := gK0Trig.stack.size == 1 && gK0Trig.pending == .none
  -- (e) "destroy X target artifacts": X = 2 with only 1 artifact -> removed (CR 603.3d); with 2 artifacts -> destroys both!
  let gA1 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 10)
    monExactXArtifacts ⟨0⟩ ⟨0⟩) monArtifactBear ⟨1⟩ ⟨1⟩
  let aid1 := (namedPermanent gA1 "Shatter Giant Test").id
  let gA1Res := resolveXMonstrosityToTrigger gA1 ⟨0⟩ aid1 2
  let exactXShortRemoved := (gA1Res.object! aid1).status.monstrous && gA1Res.stack.isEmpty
  let gA2 := addPermanent gA1 monArtifactBear ⟨1⟩ ⟨1⟩
  let arts := (gA2.permanentsOf ⟨1⟩).filter (fun o => gA2.name o == "Artifact Dummy")
  let gA2Trig := resolveXMonstrosityToTrigger gA2 ⟨0⟩ aid1 2
  let gA2Done := Idle.settle (mustApply gA2Trig ⟨0⟩ (.targets (arts.map (fun a => .permanent a.id)))) 20
  let exactX2Ok := gA2Trig.pending == .chooseTargets ⟨0⟩ &&
    ((gA2Done.permanentsOf ⟨1⟩).filter (fun o => gA2Done.name o == "Artifact Dummy")).isEmpty
  -- (f) "destroy target creature with toughness X or less": X = 2 allows 2/2, rejects 3/3!
  let gT0 := addPermanent (addPermanent (addPermanent (everyColor monMain ⟨0⟩ 10)
    monToughnessXFilter ⟨0⟩ ⟨0⟩) monCreature22 ⟨1⟩ ⟨1⟩) monCreature33 ⟨1⟩ ⟨1⟩
  let tid := (namedPermanent gT0 "Gorgon X Test").id
  let tBear := (namedPermanent gT0 "Bear Dummy").id
  let tGiant := (namedPermanent gT0 "Giant Dummy").id
  let gTTrig := resolveXMonstrosityToTrigger gT0 ⟨0⟩ tid 2
  let badGiantRejected := !(gTTrig.apply ⟨0⟩ (.target (.permanent tGiant))).isOk
  let gTDone := Idle.settle (mustApply gTTrig ⟨0⟩ (.target (.permanent tBear))) 20
  let predXOk := badGiantRejected && (gTDone.findObject? tBear).isNone && (gTDone.findObject? tGiant).isSome
  polPrompted && polDivOk && polNoTgtRemoved && polZeroGoesOnStack &&
    upToX2Ok && upToX0Ok && exactXShortRemoved && exactX2Ok && predXOk

/-! ### 8. CR 701.37c: Linked `X` in Static, Other Triggered, Activated & Mana Abilities + Scope Isolation -/

#guard
  -- (a) Static ability referencing X: other creatures get +0/+0 before monstrous, +3/+3 after Monstrosity X = 3!
  let gS0 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 10) monStaticLordX ⟨0⟩ ⟨0⟩)
    monCreature22 ⟨0⟩ ⟨0⟩
  let sid := (namedPermanent gS0 "Titan Lord Test").id
  let sBear := (namedPermanent gS0 "Bear Dummy").id
  let staticBefore := gS0.power (gS0.object! sBear) == 2 && gS0.toughness (gS0.object! sBear) == 2
  let gS1 := activateXMonstrosity gS0 ⟨0⟩ sid 3
  let staticAfter := gS1.power (gS1.object! sBear) == 5 && gS1.toughness (gS1.object! sBear) == 5
  -- (b) Other triggered abilities on the same permanent (attack trigger + look-back dies trigger)!
  let gAD0 := addPermanent (everyColor monMain ⟨0⟩ 10) monAttackAndDiesX ⟨0⟩ ⟨0⟩
  let adId := (namedPermanent gAD0 "Colossus Echo Test").id
  let gAD1 := activateXMonstrosity gAD0 ⟨0⟩ adId 2
  let adHand0 := (gAD1.handObjects ⟨0⟩).size
  let adOppLife0 := (gAD1.player ⟨1⟩).life
  let gAtk := passBoth (skipTo gAD1 .beginningOfCombat 80)
  let gAtk := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[adId])) 30
  let attackTrigXOk := (gAtk.handObjects ⟨0⟩).size == adHand0 + 2
  -- Non-monstrous Colossus Echo Test dying does NOT trigger its intervening-if dies trigger!
  let (gNotMonDies, _) := gAD0.move adId (.graveyard ⟨0⟩) none
  let gNotMonDiesDone := Idle.settle gNotMonDies 30
  let notMonDiesNoTrig := (gNotMonDiesDone.player ⟨1⟩).life == adOppLife0
  let (gDies, _) := gAD1.move adId (.graveyard ⟨0⟩) none
  let gDiesDone := Idle.settle gDies 30
  let diesTrigXOk := notMonDiesNoTrig && (gDiesDone.player ⟨1⟩).life == adOppLife0 - 2
  -- (c) Non-{X} activated abilities, target check at fixed X, mana ability, and shadowing by own {X} cost!
  let gAct0 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 12)
    monActivatedAndManaX ⟨0⟩ ⟨0⟩) monCreature33 ⟨1⟩ ⟨1⟩
  let archId := (namedPermanent gAct0 "Archon X Test").id
  let gAct1 := activateXMonstrosity gAct0 ⟨0⟩ archId 2
  let actHand0 := (gAct1.handObjects ⟨0⟩).size
  -- Index 1: "{1}: Draw X cards. Activate only if monstrous." -> draws 2!
  let gDrawX := Idle.settle (mustApply (mustApply gAct1 ⟨0⟩ (.activate archId 1)) ⟨0⟩ .pay) 20
  let nonXActOk := (gDrawX.handObjects ⟨0⟩).size == actHand0 + 2
  -- Index 2: "{1}: Destroy target creature with toughness X or less." -> X is fixed at 2, so 3/3 is NOT a legal target!
  let fixedXTargetBlocked := !gAct1.canActivate ⟨0⟩ (gAct1.object! archId)
    ((gAct1.activatedAbilitiesOf (gAct1.object! archId))[2]!)
  -- Index 3: "{X}{R}: Deal X damage to target player." -> own {X} = 4 shadows monstrosityX = 2,
  -- AND own {X} = 0 ALSO shadows monstrosityX = 2 (deals 0, NOT 2)!
  let oppLifeAct0 := (gAct1.player ⟨1⟩).life
  let gOwnX := Idle.settle
    (mustApply (mustApply (mustApply (mustApply gAct1 ⟨0⟩ (.activate archId 3)) ⟨0⟩ (.chooseX 4))
      ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let gOwnX0 := Idle.settle
    (mustApply (mustApply (mustApply (mustApply gAct1 ⟨0⟩ (.activate archId 3)) ⟨0⟩ (.chooseX 0))
      ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let ownXShadowsOk := (gOwnX.player ⟨1⟩).life == oppLifeAct0 - 4 &&
    (gOwnX0.player ⟨1⟩).life == oppLifeAct0
  -- Mana ability "{T}: Add X {G}. Activate only if monstrous." -> adds 2 {G}!
  let gMana0 := { gAct1 with players := gAct1.players.map fun pl =>
    if pl.id == ⟨0⟩ then { pl with manaPool := ManaPool.empty } else pl }
  let gMana1 := mustApply gMana0 ⟨0⟩ (.activateManaAbility archId 0 #[.colored .green, .colored .green])
  let manaXOk := (gMana1.player ⟨0⟩).manaPool.green == 2
  -- (d) Negative scope checks (CR 701.37c):
  --   1. Different permanent watching "becomes monstrous" does NOT inherit X (draws 0, not 3)!
  let gOther0 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 12)
    monStaticLordX ⟨0⟩ ⟨0⟩) monTeamWatcherUnrelatedX ⟨0⟩ ⟨0⟩
  let otherHand0 := (gOther0.handObjects ⟨0⟩).size
  let gOther1 := activateXMonstrosity gOther0 ⟨0⟩ (namedPermanent gOther0 "Titan Lord Test").id 3
  let foreignXZero := (gOther1.handObjects ⟨0⟩).size == otherHand0
  --   2. Constant "Monstrosity 3" does NOT set monstrosityX (unrelated X = 0, not 3)!
  let gConst0 := addPermanent (everyColor monMain ⟨0⟩ 10) monConstWithUnrelatedX ⟨0⟩ ⟨0⟩
  let constHand0 := (gConst0.handObjects ⟨0⟩).size
  let gConst1 := activateConstMonstrosity gConst0 ⟨0⟩ (namedPermanent gConst0 "Const Monster Test").id
  let constXZero := (gConst1.object! (namedPermanent gConst1 "Const Monster Test").id).status.monstrosityX == none &&
    (gConst1.handObjects ⟨0⟩).size == constHand0
  --   3. Creature cast with spell {X} = 5 that becomes monstrous with Monstrosity X = 2 uses 2 (NOT 5)!
  let gCastX0 := addToHand (everyColor monMain ⟨0⟩ 15) monCastXAndMonX ⟨0⟩
  let castCardId := (handCardNamed gCastX0 ⟨0⟩ "Dual X Hydra Test").id
  let gCastX1 := Idle.settle (mustApply (mustApply (mustApply gCastX0 ⟨0⟩ (.cast castCardId))
    ⟨0⟩ (.chooseX 5)) ⟨0⟩ .pay) 30
  let dualId := (namedPermanent gCastX1 "Dual X Hydra Test").id
  let dualHand0 := (gCastX1.handObjects ⟨0⟩).size
  let gCastX2 := activateXMonstrosity gCastX1 ⟨0⟩ dualId 2
  let monXOverridesCastX := (gCastX2.object! dualId).status.monstrosityX == some 2 &&
    (gCastX2.handObjects ⟨0⟩).size == dualHand0 + 2
  staticBefore && staticAfter && attackTrigXOk && diesTrigXOk && nonXActOk &&
    fixedXTargetBlocked && ownXShadowsOk && manaXOk && foreignXZero &&
    constXZero && monXOverridesCastX

/-! ### 9. Watchers (Batch & Aura Host) and Replay Determinism -/

#guard
  -- (a) Aura watching "Whenever enchanted creature becomes monstrous, draw a card."
  let gA0 := addPermanent (everyColor monMain ⟨0⟩ 10) monNotMonstrousGate ⟨0⟩ ⟨0⟩
  let hostId := (namedPermanent gA0 "Calm Beast Test").id
  let gA0 := addToHand gA0 monAuraWatcher ⟨0⟩
  let auraCardId := (handCardNamed gA0 ⟨0⟩ "Monstrous Aura Test").id
  let gA1 := Idle.settle (mustApply (mustApply (mustApply gA0 ⟨0⟩ (.cast auraCardId))
    ⟨0⟩ (.target (.permanent hostId))) ⟨0⟩ .pay) 30
  let auraHand0 := (gA1.handObjects ⟨0⟩).size
  let gA2 := activateConstMonstrosity gA1 ⟨0⟩ hostId 0
  let auraWatcherOk := (gA2.handObjects ⟨0⟩).size == auraHand0 + 1
  -- (b) Batch watcher "Whenever one or more creatures you control become monstrous":
  -- two creatures becoming monstrous in one batch trigger once (+2 life, not +4)!
  let gB0 := addPermanent (addPermanent (addPermanent monMain monCreature22 ⟨0⟩ ⟨0⟩)
    monCreature33 ⟨0⟩ ⟨0⟩) monBatchWatcher ⟨0⟩ ⟨0⟩
  let life0 := (gB0.player ⟨0⟩).life
  let gB1 := Idle.settle
    (gB0.applyAbilityEffect ⟨0⟩
      { body := .permanent (.monstrosity (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])) (.const 1)) }
      #[] none) 30
  let batchWatcherOk := (gB1.player ⟨0⟩).life == life0 + 2 &&
    monstrousEventCount gB1 == 2
  -- (c) Quoted/granted Monstrosity X + granted becomes-monstrous trigger via Aura:
  -- Bear Dummy gets both abilities from an Aura, becomes monstrous with X = 2 (draws 2),
  -- and retains both `monstrous` and `monstrosityX = some 2` even after the Aura leaves!
  let gG0 := addPermanent (everyColor monMain ⟨0⟩ 10) monCreature22 ⟨0⟩ ⟨0⟩
  let gBearId := (namedPermanent gG0 "Bear Dummy").id
  let gG0 := addToHand gG0 monAuraGrantX ⟨0⟩
  let grantAuraCardId := (handCardNamed gG0 ⟨0⟩ "Bestow Monstrosity Test").id
  let gG1 := Idle.settle (mustApply (mustApply (mustApply gG0 ⟨0⟩ (.cast grantAuraCardId))
    ⟨0⟩ (.target (.permanent gBearId))) ⟨0⟩ .pay) 30
  let grantAuraId := (namedPermanent gG1 "Bestow Monstrosity Test").id
  let gHand0 := (gG1.handObjects ⟨0⟩).size
  let gG2 := activateXMonstrosity gG1 ⟨0⟩ gBearId 2 0
  let (gG3, _) := gG2.move grantAuraId (.graveyard ⟨0⟩) none
  let grantedOk := (gG2.object! gBearId).status.monstrous &&
    (gG2.object! gBearId).status.monstrosityX == some 2 &&
    (gG2.object! gBearId).status.plusOnePlusOne == 2 &&
    (gG2.handObjects ⟨0⟩).size == gHand0 + 2 &&
    (gG3.object! gBearId).status.monstrous &&
    (gG3.object! gBearId).status.monstrosityX == some 2
  -- (d) Replay determinism: `Game.replayEvents` reconstructs both `monstrous` and `monstrosityX`!
  let gR0 := addPermanent (everyColor monMain ⟨0⟩ 10) monStaticLordX ⟨0⟩ ⟨0⟩
  let rid := (namedPermanent gR0 "Titan Lord Test").id
  let gR1 := activateXMonstrosity gR0 ⟨0⟩ rid 3
  let replayed := gR0.replayEvents (gR1.events.extract gR0.events.size gR1.events.size)
  let replayOk := (replayed.object! rid).status.monstrous == true &&
    (replayed.object! rid).status.monstrosityX == some 3 &&
    (replayed.object! rid).status.plusOnePlusOne == 3
  auraWatcherOk && batchWatcherOk && grantedOk && replayOk

end Mtg.Engine.Tests
