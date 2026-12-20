import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Permanent Counter Limits (CR 122.4 / CR 704.5r)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 122.4** and **CR 704.5r** (*"If a permanent with an ability that
says it can't have more than N counters of a certain kind on it has more than N
counters of that kind on it, all but N of those counters are removed from it
[as a state-based action]."*), together with *Rasputin Dreamweaver*'s official
Gatherer rulings and interactions across:

1. **Parser, AST (`StaticGameRule.maxCounters`), Layer-3 `HasTextChange`,
   Negative Parse Guards, & Canonical `ToOracle` Round-Trips**:
   - *Rasputin Dreamweaver* (both Gatherer shortened `"Rasputin"` self-reference
     and `"This creature"` wording), singular `"one shield counter"`, zero
     `"0 charge counters"`, digit `"3 +1/+1 counters"`, multi-word counter kind
     `"two first strike counters"`, Aura-scoped `"Enchanted creature"`, global
     plural `"Creatures you control"`, conditional `"As long as you control an
     artifact, ..."`, and quoted ability grants
   - Structural `BEq CardDef` round-trip (`parseOracleCard c.renderFullOracle == .ok c`)
   - Layer-3 `HasTextChange` functoriality (self-scoped immunity vs. matching-scope
     creature-type change with counter kind and numeric limit invariant)
   - Negative parse guards rejecting unknown/unspecified counter kinds
2. **Core CR 122.4 / CR 101.2 Counter-Putting Enforcement (*Rasputin Dreamweaver*
   Gatherer Ruling 1)**:
   - ETB 7 dream counters, removing a dream counter for `{C}`, capping at 7,
     complete no-op at 7/7 (zero `counters` events, zero counter-put triggers),
     partial cap from 5/7 + 4 -> 7, and distinct counter-kind independence
   - CR 614.12 / 616.1 ETB and battlefield *Doubling Season* capping (enters with
     7 instead of 14; 5/7 + 1 doubled to 2 -> 7; 6/7 + 1 doubled to 2 -> capped to 1 -> 7)
   - Proliferate (CR 701.34) capping dream counters at 7 while still proliferating
     unrelated `+1/+1` counters on the same permanent
   - Time Travel (CR 701.56a) rejecting adding a time counter at limit while still
     allowing removal and subsequent re-addition
   - Counter-putting activation costs (CR 118.3 / 606.4): `"Put a -1 / -1 counter
     on this creature:"`, planeswalker `+1` loyalty blocked at/above cap while `-1`
     remains legal, and `[+X]` loyalty rejecting `X > headroom` at `announceX` while
     keeping `X = 0` legal and bounding `Agent.chooseX` by remaining loyalty headroom
   - Endure N (CR 701.63a), Blight N spell-cost and effect paths (CR 701.68a–b), and
     Fabricate N (CR 702.123a) under both full-cap (`headroom = 0`) and partial-headroom
     (`0 < headroom < N`) counter limits
   - CR 122.5 counter moving (`.moveAll`, `.moveOne`, `.moveAnyOne`): partial move
     respecting headroom and zero-removal no-op when destination is at cap
3. **Core CR 122.4 / CR 704.5r Counter-Limit SBA (*Rasputin Dreamweaver* Gatherer
   Ruling 2)**:
   - Layer 1a copy becoming *Rasputin Dreamweaver* while holding 10 dream counters
     -> CR 704.5r removes 3 (`EventCause.stateBased .counterLimit`, `byPlayer = none`)
   - Layer 6 static ability grant on a permanent holding 10 dream counters -> CR 704.5r
     removes 3
   - *Dress Down* / `loseAllAbilities` (CR 613.1f) allowing accumulation to 10 dream
     counters while active, followed by CR 704.5r stripping 3 when *Dress Down* leaves
   - Face-down permanent (CR 708.2a / 116.2b) accumulating 10 dream counters while face
     down, then CR 704.5r stripping 3 upon turning face up
   - Phased-out permanent (CR 702.26b) untouched while phased out, then CR 704.5r
     stripping excess upon phasing back in
   - Stacked limits taking `min` (CR 101.2), simultaneous multi-kind removal, counter-removal
     trigger firing on CR 704.5r, `limit = 0` cascading to CR 704.5f 0-toughness death,
     CR 704.5q + CR 704.5r `+1/+1` / `-1 / -1` interaction without under-shooting, CR 101.2
     `cantRemoveCounterFrom` guard without infinite SBA loop, conditional `"As long as ..."`
     activation, command-zone emblem (CR 114.4) vs. inactive commander (CR 113.6), non-battlefield
     exile exclusion, 3-player FFA, Two-Headed Giant (CR 810.5), `Agent.choose`, and
     `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.CounterLimit

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def clMain : Game :=
  emptyHand (emptyHand miniAfterDraw ⟨0⟩) ⟨1⟩

private def clEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def clRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def clPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:40] do
    if cur.over || cur.pending != .none || cur.stack.isEmpty then break
    match cur.actor with
    | none => break
    | some p =>
      match cur.apply p .pass with
      | .ok g' => cur := g'
      | .error _ => break
  return cur

private def clAddPerm (g : Game) (c : CardDef) (owner ctrl : PlayerId) : Game × ObjectId :=
  let (g1, obj) := g.allocObject c owner .battlefield (some ctrl) { summoningSick := false }
  (g1, obj.id)

private def clCastAndResolve (g : Game) (p : PlayerId) (name : String) : Game :=
  let cid := (handCardNamed g p name).id
  clPassAll (mustApply (mustApply g p (.cast cid)) p .pay)

private def clCastTargetedAndResolve (g : Game) (p : PlayerId) (name : String)
    (ts : Array Target) : Game :=
  let cid := (handCardNamed g p name).id
  let g1 := mustApply g p (.cast cid)
  let g2 := ts.foldl (fun acc t => mustApply acc p (.target t)) g1
  clPassAll (mustApply g2 p .pay)

/-! ### Official & Synthetic Card Fixtures -/

private def clRasputin : CardDef :=
  fromOracle [
    "Rasputin Dreamweaver",
    "{4}{W}{U}",
    "Legendary Creature — Human Wizard",
    "4/1",
    "Rasputin enters with seven dream counters on it.",
    "Remove a dream counter from Rasputin: Add {C}.",
    "Remove a dream counter from Rasputin: Prevent the next 1 damage that would be dealt to Rasputin this turn.",
    "Rasputin can't have more than seven dream counters on it."
  ]

private def clRasputinModern : CardDef :=
  fromOracle [
    "Dreamweaver Adept",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/2",
    "This creature enters with seven dream counters on it.",
    "This creature can't have more than seven dream counters on it."
  ]

private def clOneShield : CardDef :=
  fromOracle [
    "Shield Cap Sentinel",
    "{1}{W}",
    "Creature — Soldier",
    "2/2",
    "This creature can't have more than one shield counter on it."
  ]

private def clZeroCharge : CardDef :=
  fromOracle [
    "Zero Charge Relic",
    "{1}",
    "Artifact",
    "This artifact can't have more than 0 charge counters on it."
  ]

private def clMultiWordLimit : CardDef :=
  fromOracle [
    "First Strike Capper",
    "{1}{W}",
    "Creature — Knight",
    "2/2",
    "This creature can't have more than two first strike counters on it."
  ]

private def clAuraCap : CardDef :=
  fromOracle [
    "Dream Restraint",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't have more than three dream counters on it."
  ]

private def clGlobalCap : CardDef :=
  fromOracle [
    "Goblin Counter Cap",
    "{1}{R}",
    "Enchantment",
    "Goblins you control can't have more than three +1/+1 counters on them."
  ]

private def clConditionalCap : CardDef :=
  fromOracle [
    "Artificer's Regulator",
    "{2}",
    "Artifact Creature — Construct",
    "2/2",
    "As long as you control an artifact, this creature can't have more than four charge counters on it."
  ]

private def clTimeCap : CardDef :=
  fromOracle [
    "Temporal Anchor",
    "{2}",
    "Artifact",
    "This artifact enters with two time counters on it.",
    "This artifact can't have more than two time counters on it."
  ]

private def clMinusCostCap : CardDef :=
  fromOracle [
    "Capped Druid",
    "{1}{G}",
    "Creature — Elf Druid",
    "2/2",
    "This creature can't have more than one -1/-1 counter on it.",
    "Put a -1/-1 counter on this creature: Draw a card."
  ]

private def clCappedPlaneswalker : CardDef :=
  fromOracle [
    "Capped Walker",
    "{2}{W}",
    "Legendary Planeswalker — Jace",
    "3",
    "This planeswalker can't have more than three loyalty counters on it.",
    "+1: You gain 1 life.",
    "-1: Draw a card."
  ]

private def clCappedPlusXWalker : CardDef := {
  name := "Capped PlusX Walker"
  manaCost := ManaCost.ofGeneric 3
  types := #[.planeswalker]
  supertypes := #[.legendary]
  loyalty := some 3
  staticAbilities := #[.ruleModifying none (.game (.maxCounters .self .loyalty 3))]
  activatedAbilities := #[
    { cost := CostSpec.ofItems #[.loyalty .plusX], effect := Effect.gainLife 1 },
    { cost := CostSpec.ofItems #[.mana { symbols := #[.x] }, .loyalty .plusX], effect := Effect.gainLife 1 }
  ]
}

private def clPutDreamSpell : CardDef :=
  fromOracle [
    "Dream Surge",
    "{U}",
    "Sorcery",
    "Put a dream counter on target creature."
  ]

private def clPutFourDreamSpell : CardDef :=
  fromOracle [
    "Deep Dreaming",
    "{1}{U}",
    "Sorcery",
    "Put four dream counters on target creature."
  ]

private def clDoublingSeason : CardDef :=
  fromOracle [
    "Counter Doubler",
    "{4}{G}",
    "Enchantment",
    "If an effect would put one or more counters on a permanent you control, it puts twice that many of those counters on that permanent instead."
  ]

private def clCounterPutWatcher : CardDef :=
  fromOracle [
    "Counter Put Watcher",
    "{1}{W}",
    "Creature — Human",
    "1/1",
    "Whenever one or more counters are put on a permanent you control, you gain 1 life."
  ]

private def clLastDreamTrigger : CardDef :=
  fromOracle [
    "Last Dream Vessel",
    "{2}",
    "Creature — Shapeshifter",
    "2/2",
    "When the last dream counter is removed from this creature, you gain 1 life."
  ]

private def clCloneCard : CardDef :=
  fromOracle [
    "Dream Vessel",
    "{2}",
    "Creature — Shapeshifter",
    "2/2"
  ]

private def clUncappedBody : CardDef :=
  fromOracle [
    "Sturdy Construct",
    "{3}",
    "Artifact Creature — Construct",
    "3/3"
  ]

private def clMultiKindCap : CardDef :=
  fromOracle [
    "Dual Cap Construct",
    "{3}",
    "Artifact Creature — Construct",
    "2/2",
    "This creature can't have more than three dream counters on it.",
    "This creature can't have more than two charge counters on it."
  ]

private def clZeroToughnessHost : CardDef :=
  fromOracle [
    "Fragile Construct",
    "{0}",
    "Artifact Creature — Construct",
    "0/0"
  ]

private def clCantRemoveDreams : CardDef :=
  fromOracle [
    "Dream Preserver",
    "{2}{U}",
    "Enchantment",
    "Counters can't be removed from permanents you control."
  ]

private def clGlobalTimeCap : CardDef :=
  fromOracle [
    "Chronos Seal",
    "{2}{U}",
    "Enchantment",
    "Permanents can't have more than two time counters on them."
  ]

private def clMoveAllDreamSpell : CardDef :=
  fromOracle [
    "Dream Transfer",
    "{1}{U}",
    "Sorcery",
    "Move all dream counters from target creature onto another target creature."
  ]

private def clMoveOneDreamSpell : CardDef :=
  fromOracle [
    "Single Dream Transfer",
    "{U}",
    "Sorcery",
    "Move a dream counter from target creature onto another target creature."
  ]

private def clProliferateSpell : CardDef :=
  fromOracle [
    "Dream Proliferate",
    "{U}",
    "Sorcery",
    "Proliferate."
  ]

private def clTimeTravelSpell : CardDef :=
  fromOracle [
    "Chronos Shift",
    "{U}",
    "Sorcery",
    "Time travel."
  ]

private def clSimpleArtifact : CardDef :=
  fromOracle [
    "Test Relic",
    "{0}",
    "Artifact"
  ]

private def clLoseAllAbilities : CardDef :=
  fromOracle [
    "Ability Suppressor",
    "{1}{U}",
    "Enchantment",
    "Creatures lose all abilities."
  ]

/-! ### 1. Parser, AST, `HasTextChange`, Negative Parse Guards, & Canonical `ToOracle` Round-Trips -/

#guard clRoundtripOk clRasputin
#guard clRoundtripOk clRasputinModern
#guard clRoundtripOk clOneShield
#guard clRoundtripOk clZeroCharge
#guard clRoundtripOk clMultiWordLimit
#guard clRoundtripOk clAuraCap
#guard clRoundtripOk clGlobalCap
#guard clRoundtripOk clConditionalCap
#guard clRoundtripOk clTimeCap
#guard clRoundtripOk clMinusCostCap
#guard clRoundtripOk clCappedPlaneswalker
#guard clRoundtripOk clMultiKindCap
#guard clRoundtripOk clGlobalTimeCap

-- Exact AST verification on Rasputin Dreamweaver & variants
#guard clRasputin.staticAbilities.contains (.ruleModifying none (.game (.maxCounters .self .dream 7)))
#guard clOneShield.staticAbilities.contains (.ruleModifying none (.game (.maxCounters .self .shield 1)))
#guard clZeroCharge.staticAbilities.contains (.ruleModifying none (.game (.maxCounters .self .charge 0)))
#guard clMultiWordLimit.staticAbilities.contains (.ruleModifying none (.game (.maxCounters .self .firstStrike 2)))
#guard clMultiKindCap.staticAbilities.contains (.ruleModifying none (.game (.maxCounters .self .dream 3)))
#guard clMultiKindCap.staticAbilities.contains (.ruleModifying none (.game (.maxCounters .self .charge 2)))

-- Layer-3 `HasTextChange` functoriality (CR 612.2 / 613.1c)
#guard
  let tc : TextChange := .replaceCreatureType .goblin .elf
  let selfRule : StaticGameRule := .maxCounters .self .dream 7
  let goblinScope : ObjectFilter := { zones := .battlefield, pred := .all #[.hasSubtype (.literal .goblin), .controlledBy .you] }
  let elfScope : ObjectFilter := { zones := .battlefield, pred := .all #[.hasSubtype (.literal .elf), .controlledBy .you] }
  let matchRule : StaticGameRule := .maxCounters (.matching goblinScope) .plusOnePlusOne 3
  HasTextChange.applyTextChanges #[tc] selfRule == selfRule &&
    HasTextChange.applyTextChanges #[tc] matchRule == .maxCounters (.matching elfScope) .plusOnePlusOne 3

-- Negative parse guards: unknown counter kind or missing counter kind must not parse as `maxCounters`
#guard
  let badUnknown := parseOracleCard (String.intercalate "\n" [
    "Bad Cap A", "{1}", "Artifact",
    "This artifact can't have more than seven bogus counters on it."
  ])
  let badNoKind := parseOracleCard (String.intercalate "\n" [
    "Bad Cap B", "{1}", "Artifact",
    "This artifact can't have more than seven counters on it."
  ])
  !badUnknown.isOk && !badNoKind.isOk

/-! ### 2. Core CR 122.4 / CR 101.2 Counter-Putting Enforcement (*Rasputin Dreamweaver* Ruling 1) -/

-- 2a. Rasputin enters with 7 dream counters; removing 1 -> 6 + {C}; putting 1 at 7/7 is a no-op
-- with zero counter-put trigger; putting 4 at 5/7 caps to 2 put (total 7); +1/+1 counters unaffected.
#guard
  let g0 := clEveryColor (addToHand clMain clRasputin ⟨0⟩) ⟨0⟩ 10
  let g1 := clCastAndResolve g0 ⟨0⟩ "Rasputin Dreamweaver"
  let rasp := namedPermanent g1 "Rasputin Dreamweaver"
  let (g1, _) := clAddPerm g1 clCounterPutWatcher ⟨0⟩ ⟨0⟩
  let lifeBefore := (g1.player ⟨0⟩).life
  let evBefore := g1.events.size
  -- Putting 1 dream counter at 7/7 is a complete no-op (no event, no trigger, stays 7)
  let g2 := g1.recordPutCounters rasp.id .dream 1 (byPlayer := some ⟨0⟩)
  let rasp2 := namedPermanent g2 "Rasputin Dreamweaver"
  let noEventAtCap := g2.events.size == evBefore && (g2.player ⟨0⟩).life == lifeBefore
  -- Putting a +1/+1 counter at 7/7 dream counters succeeds (distinct counter kind)
  let g3 := g2.recordPutCounters rasp2.id .plusOnePlusOne 2 (byPlayer := some ⟨0⟩)
  let rasp3 := namedPermanent g3 "Rasputin Dreamweaver"
  -- Activate "Remove a dream counter from Rasputin: Prevent the next 1 damage..." twice -> 5 dream counters
  let g4 := clPassAll (mustApply g3 ⟨0⟩ (.activate rasp3.id 1))
  let g5 := clPassAll (mustApply g4 ⟨0⟩ (.activate rasp3.id 1))
  let rasp5 := namedPermanent g5 "Rasputin Dreamweaver"
  -- Put 4 dream counters when at 5/7 -> capped to 2 put -> total 7
  let g6 := g5.recordPutCounters rasp5.id .dream 4 (byPlayer := some ⟨0⟩)
  let rasp6 := namedPermanent g6 "Rasputin Dreamweaver"
  rasp.status.counterCount .dream == 7 &&
    rasp2.status.counterCount .dream == 7 &&
    noEventAtCap &&
    rasp3.status.counterCount .plusOnePlusOne == 2 &&
    rasp5.status.counterCount .dream == 5 &&
    rasp6.status.counterCount .dream == 7

-- 2b. CR 614.12 / 616.1 *Doubling Season* on ETB and on battlefield:
-- Rasputin enters with 7 (not 14, and zero CR 704.5r removals!), 5/7 + 1 doubled -> 7, 6/7 + 1 doubled -> 7.
#guard
  let (g0, _) := clAddPerm clMain clDoublingSeason ⟨0⟩ ⟨0⟩
  let g0 := clEveryColor (addToHand g0 clRasputin ⟨0⟩) ⟨0⟩ 10
  let g1 := clCastAndResolve g0 ⟨0⟩ "Rasputin Dreamweaver"
  let rasp1 := namedPermanent g1 "Rasputin Dreamweaver"
  let hadCounterLimitSba := g1.events.any fun
    | .rules _ _ (.stateBased .counterLimit) _ => true
    | _ => false
  -- Drop to 5 dream counters, cast Dream Surge (+1 dream counter, doubled to 2 -> 7)
  let g2 := g1.recordRemoveCounters rasp1.id .dream 2
  let g2 := addToHand g2 clPutDreamSpell ⟨0⟩
  let g3 := clCastTargetedAndResolve g2 ⟨0⟩ "Dream Surge" #[.permanent rasp1.id]
  let rasp3 := namedPermanent g3 "Rasputin Dreamweaver"
  -- Drop to 6 dream counters, cast Dream Surge (+1 doubled to 2, capped to 1 -> 7)
  let g4 := g3.recordRemoveCounters rasp3.id .dream 1
  let g4 := addToHand g4 clPutDreamSpell ⟨0⟩
  let g5 := clCastTargetedAndResolve g4 ⟨0⟩ "Dream Surge" #[.permanent rasp3.id]
  let rasp5 := namedPermanent g5 "Rasputin Dreamweaver"
  rasp1.status.counterCount .dream == 7 &&
    !hadCounterLimitSba &&
    rasp3.status.counterCount .dream == 7 &&
    rasp5.status.counterCount .dream == 7

-- 2c. CR 701.34 Proliferate: at 7/7 dream + 1 +1/+1, proliferating leaves dream at 7 and raises +1/+1 to 2.
#guard
  let (g0, rid) := clAddPerm clMain clRasputin ⟨0⟩ ⟨0⟩
  let g0 := g0.recordPutCounters rid .dream 7
  let g0 := g0.recordPutCounters rid .plusOnePlusOne 1
  let g0 := clEveryColor (addToHand g0 clProliferateSpell ⟨0⟩) ⟨0⟩ 5
  let g1 := clCastAndResolve g0 ⟨0⟩ "Dream Proliferate"
  let g2 := clPassAll (mustApply g1 ⟨0⟩ (.targets #[.permanent rid]))
  let rasp := g2.object! rid
  rasp.status.counterCount .dream == 7 && rasp.status.counterCount .plusOnePlusOne == 2

-- 2d. CR 701.56a Time Travel: at 2/2 time counters, adding is rejected (`canTimeTravelAdd = false`)
-- while removing succeeds (`canTimeTravelRemove = true`), after which adding 1 succeeds.
#guard
  let (g0, tid) := clAddPerm clMain clTimeCap ⟨0⟩ ⟨0⟩
  let g0 := g0.recordPutCounters tid .time 2
  let tObj := g0.object! tid
  let cantAddAtCap := !g0.canTimeTravelAdd ⟨0⟩ tObj && g0.canTimeTravelRemove ⟨0⟩ tObj
  let g1 := clEveryColor (addToHand g0 clTimeTravelSpell ⟨0⟩) ⟨0⟩ 5
  let g2 := clCastAndResolve g1 ⟨0⟩ "Chronos Shift"
  let addRejected := match g2.apply ⟨0⟩ (.timeTravel #[tid] #[]) with | .error _ => true | .ok _ => false
  let g3 := clPassAll (mustApply g2 ⟨0⟩ (.timeTravel #[] #[tid]))
  let tObj3 := g3.object! tid
  let canAddBelowCap := g3.canTimeTravelAdd ⟨0⟩ tObj3
  cantAddAtCap && addRejected && tObj3.status.counterCount .time == 1 && canAddBelowCap

-- 2e. CR 118.3 / 606.4 counter-putting activation costs & loyalty `+1` blocked at cap
#guard
  let (g0, cid) := clAddPerm clMain clMinusCostCap ⟨0⟩ ⟨0⟩
  let g0 := clEveryColor g0 ⟨0⟩ 5
  -- At 0/1 -1/-1 counters: activation succeeds and puts 1 -1/-1 counter
  let g1 := clPassAll (mustApply g0 ⟨0⟩ (.activate cid 0))
  let afterFirst := (g1.object! cid).status.counterCount .minusOneMinusOne == 1
  -- At 1/1 -1/-1 counters: activation rejected (CR 118.3 / 122.4)
  let blockedAtCap := match g1.apply ⟨0⟩ (.activate cid 0) with | .error _ => true | .ok _ => false
  -- Planeswalker at 3/3 loyalty: `+1` blocked, `-1` legal
  let (g2, pwid) := clAddPerm clMain clCappedPlaneswalker ⟨0⟩ ⟨0⟩
  let g2 := g2.recordPutCounters pwid .loyalty 3
  let plusBlocked := match g2.apply ⟨0⟩ (.activate pwid 0) with | .error _ => true | .ok _ => false
  let g3 := clPassAll (mustApply g2 ⟨0⟩ (.activate pwid 1))
  let minusOk := (g3.object! pwid).status.counterCount .loyalty == 2
  afterFirst && blockedAtCap && plusBlocked && minusOk

-- 2f. CR 122.5 counter moving (`.moveAll` partial headroom & `.moveOne` blocked at cap)
#guard
  let (g0, srcId) := clAddPerm clMain clCloneCard ⟨0⟩ ⟨0⟩
  let (g0, raspId) := clAddPerm g0 clRasputin ⟨0⟩ ⟨0⟩
  let g0 := g0.recordPutCounters srcId .dream 4
  let g0 := g0.recordPutCounters raspId .dream 5
  let g0 := clEveryColor (addToHand g0 clMoveAllDreamSpell ⟨0⟩) ⟨0⟩ 5
  -- Move all dream counters from src (4) onto Rasputin (5/7) -> moves only 2 (src=2, rasp=7)
  let g1 := clCastTargetedAndResolve g0 ⟨0⟩ "Dream Transfer" #[.permanent srcId, .permanent raspId]
  let src1 := g1.object! srcId
  let rasp1 := g1.object! raspId
  -- Now Rasputin is at 7/7: moving 1 dream counter from src onto Rasputin does nothing (CR 122.5)
  let g2 := addToHand g1 clMoveOneDreamSpell ⟨0⟩
  let g3 := clCastTargetedAndResolve g2 ⟨0⟩ "Single Dream Transfer" #[.permanent srcId, .permanent raspId]
  let src3 := g3.object! srcId
  let rasp3 := g3.object! raspId
  src1.status.counterCount .dream == 2 &&
    rasp1.status.counterCount .dream == 7 &&
    src3.status.counterCount .dream == 2 &&
    rasp3.status.counterCount .dream == 7

-- 2g. CR 701.63a Endure, CR 701.68b Blight cost, & CR 702.123a Fabricate under CR 122.4 counter limits
-- (including partial headroom `0 < headroom < N` and stale-choice answer fallback)
#guard
  -- Blight cost candidates respect exact `amount` headroom (CR 118.3 / 122.4)
  let (gB, cid) := clAddPerm clMain clMinusCostCap ⟨0⟩ ⟨0⟩
  let canBlight1At0 := (gB.blightCandidates ⟨0⟩ none 1).contains cid
  let cantBlight2At0 := !(gB.blightCandidates ⟨0⟩ none 2).contains cid
  let gB1 := gB.recordPutCounters cid .minusOneMinusOne 1
  let cantBlight1At1 := !(gB1.blightCandidates ⟨0⟩ none 1).contains cid
  -- Fabricate 2 optional counter cost blocked when limit = 1 (CR 118.12 / 122.4)
  let (gF, fid) := clAddPerm clMain clCloneCard ⟨0⟩ ⟨0⟩
  let gF := gF.createEffect
    (.layered (.objects #[fid]) (.abilities { staticAbilities := #[.ruleModifying none (.game (.maxCounters .self .plusOnePlusOne 1))] } .none) .indefinite)
  let put1Cost := CostSpec.ofItem (.putCounters (.const 1) .plusOnePlusOne .self)
  let put2Cost := CostSpec.ofItem (.putCounters (.const 2) .plusOnePlusOne .self)
  let canFab1 := gF.canPayResolutionNonManaCost ⟨0⟩ put1Cost (some fid) {} 1
  let cantFab2 := !gF.canPayResolutionNonManaCost ⟨0⟩ put2Cost (some fid) {} 1
  -- Endure 2 with partial headroom (limit 1, 0 counters -> headroom 1 < 2):
  -- skips counter prompt, puts 0 counters, and creates a 2/2 Spirit token (CR 701.63a / 122.4)
  let (gEPart, _, _) := gF.execPermanent { controller := ⟨0⟩, sourceId := some fid }
    (.endure .this (.const 2))
  let endurePartAutoSpirit :=
    gEPart.pending == .none &&
      (gEPart.object! fid).status.counterCount .plusOnePlusOne == 0 &&
      gEPart.battlefield.any (fun o =>
        o.printed.isToken && o.name == "Spirit" && gEPart.power o == 2 && gEPart.toughness o == 2)
  -- Positive control: Endure 1 with exact headroom (limit 1, 0 counters -> headroom 1 >= 1)
  -- offers the `.endure` choice and puts 1 +1/+1 counter when mode 0 is chosen
  let (gEExact, _, _) := gF.execPermanent { controller := ⟨0⟩, sourceId := some fid }
    (.endure .this (.const 1))
  let endureExactPrompted :=
    match gEExact.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.endure id ⟨0⟩ 1 _)) => id == fid
    | _ => false
  let gEExactDone := mustApply gEExact ⟨0⟩ (.chooseMode 0)
  let endureExactCounterOk :=
    gEExactDone.pending == .none &&
      (gEExactDone.object! fid).status.counterCount .plusOnePlusOne == 1 &&
      !gEExactDone.battlefield.any (fun o => o.printed.isToken && o.name == "Spirit")
  -- Answer-time fallback (`Option.lean`): answering mode 0 on an `.endure` 2 prompt when
  -- headroom is 1 (< 2) falls back to creating the 2/2 Spirit token instead of putting 1 counter
  let gEStale := gF.beginResolutionChoice ⟨0⟩
    (.chooseOption (.endure fid ⟨0⟩ 2 (.oneShotEffect none (some fid) (some ⟨0⟩)))) "endure"
  let gEStaleDone := mustApply gEStale ⟨0⟩ (.chooseMode 0)
  let endureStaleFallback :=
    gEStaleDone.pending == .none &&
      (gEStaleDone.object! fid).status.counterCount .plusOnePlusOne == 0 &&
      gEStaleDone.battlefield.any (fun o =>
        o.printed.isToken && o.name == "Spirit" && gEStaleDone.power o == 2 && gEStaleDone.toughness o == 2)
  -- Endure 2 on creature already at +1/+1 cap (headroom = 0) skips prompt and creates 2/2 Spirit token
  let gE0 := gF.recordPutCounters fid .plusOnePlusOne 1
  let (gE1, _, _) := gE0.execPermanent { controller := ⟨0⟩, sourceId := some fid }
    (.endure .this (.const 2))
  let endureAtCapAutoSpirit :=
    gE1.pending == .none &&
      (gE1.object! fid).status.counterCount .plusOnePlusOne == 1 &&
      gE1.battlefield.any (fun o =>
        o.printed.isToken && o.name == "Spirit" && gE1.power o == 2 && gE1.toughness o == 2)
  canBlight1At0 && cantBlight2At0 && cantBlight1At1 && canFab1 && cantFab2 &&
    endurePartAutoSpirit && endureExactPrompted && endureExactCounterOk &&
    endureStaleFallback && endureAtCapAutoSpirit

-- 2h. CR 701.68a–b Blight N effect path (`stepBlightPlayers` & `.chooseBlightTarget`) under partial headroom (`0 < headroom < N`)
#guard
  let (g0, cid) := clAddPerm clMain clMinusCostCap ⟨0⟩ ⟨0⟩
  let blightCause : EventCause := .oneShotEffect none (some cid) (some ⟨0⟩)
  -- Single creature with limit 1 and 0 counters (headroom = 1):
  -- Blight 2 cannot choose it -> no prompt, 0 counters, outcome unsuccessful
  let (gB2Only, ov2Only, _) := g0.stepBlightPlayers #[⟨0⟩] 2 blightCause
  let blight2OnlyBlocked :=
    gB2Only.pending == .none &&
      ov2Only.any (fun o => !o.succeeded && o.objects.isEmpty) &&
      (gB2Only.object! cid).status.counterCount .minusOneMinusOne == 0
  -- Positive control: Blight 1 on the same creature (headroom = 1 >= 1) succeeds
  let (gB1Only, ov1Only, _) := g0.stepBlightPlayers #[⟨0⟩] 1 blightCause
  let blight1OnlyOk :=
    gB1Only.pending == .none &&
      ov1Only.any (fun o => o.succeeded && o.objects == #[cid]) &&
      (gB1Only.object! cid).status.counterCount .minusOneMinusOne == 1
  -- Capped creature (headroom 1) + 1 uncapped creature -> Blight 2 auto-blights only the uncapped creature
  let (g1, u1) := clAddPerm g0 clUncappedBody ⟨0⟩ ⟨0⟩
  let (gB2Auto, ov2Auto, _) := g1.stepBlightPlayers #[⟨0⟩] 2 blightCause
  let blight2AutoUncapped :=
    gB2Auto.pending == .none &&
      ov2Auto.any (fun o => o.succeeded && o.objects == #[u1]) &&
      (gB2Auto.object! cid).status.counterCount .minusOneMinusOne == 0 &&
      (gB2Auto.object! u1).status.counterCount .minusOneMinusOne == 2
  -- Capped creature (headroom 1) + 2 uncapped creatures -> `.chooseBlightTarget` excludes capped creature
  let (g2, u2) := clAddPerm g1 clUncappedBody ⟨0⟩ ⟨0⟩
  let (gB2Prompt, _, _) := g2.stepBlightPlayers #[⟨0⟩] 2 blightCause
  let blight2PromptExcludesCap :=
    match gB2Prompt.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      spec.candidates.contains u1 && spec.candidates.contains u2 && !spec.candidates.contains cid &&
        match spec.action with | .chooseBlightTarget ⟨0⟩ 2 .. => true | _ => false
    | _ => false
  let gB2Picked := mustApply gB2Prompt ⟨0⟩ (.choosePermanents #[u1])
  let blight2PickOk :=
    gB2Picked.pending == .none &&
      (gB2Picked.object! u1).status.counterCount .minusOneMinusOne == 2 &&
      (gB2Picked.object! u2).status.counterCount .minusOneMinusOne == 0 &&
      (gB2Picked.object! cid).status.counterCount .minusOneMinusOne == 0
  -- Answer-time `.chooseBlightTarget` validation (`BoolAndObjects.lean`):
  -- picking a creature with headroom 1 (< 2) is rejected even if it was listed in `candidates`
  let gB2Stale := g1.beginResolutionChoice ⟨0⟩
    (.chooseObjects {
      candidates := #[cid, u1]
      prompt := "choose a creature you control to blight 2"
      policy := .range 1 1 false
      defaultPick := .first 1
      action := .chooseBlightTarget ⟨0⟩ 2 blightCause #[] #[]
    }) "blight 2"
  let staleCapRejected :=
    match gB2Stale.apply ⟨0⟩ (.choosePermanents #[cid]) with
    | .error _ => true
    | .ok _ => false
  let gB2StaleOk := mustApply gB2Stale ⟨0⟩ (.choosePermanents #[u1])
  let staleUncappedOk :=
    gB2StaleOk.pending == .none &&
      (gB2StaleOk.object! u1).status.counterCount .minusOneMinusOne == 2 &&
      (gB2StaleOk.object! cid).status.counterCount .minusOneMinusOne == 0
  blight2OnlyBlocked && blight1OnlyOk && blight2AutoUncapped &&
    blight2PromptExcludesCap && blight2PickOk && staleCapRejected && staleUncappedOk

-- 2i. CR 118.3 / 606.4 / 122.4 `[+X]` loyalty activation at and below cap (`announceX` + `Agent.choose`)
#guard
  let (g0, pwId) := clAddPerm clMain clCappedPlusXWalker ⟨0⟩ ⟨0⟩
  let life0 := (g0.player ⟨0⟩).life
  -- At cap (3/3 loyalty, headroom = 0):
  -- `+X` opens `.chooseX`; `X = 1` is rejected immediately in `announceX`; `Agent.choose` picks `X = 0`
  let gAtCap := g0.recordPutCounters pwId .loyalty 3
  let gAtCapAsk := mustApply gAtCap ⟨0⟩ (.activate pwId 0)
  let atCapPendingX := gAtCapAsk.pending == .chooseX ⟨0⟩
  let atCapX1Rejected := match gAtCapAsk.apply ⟨0⟩ (.chooseX 1) with | .error _ => true | .ok _ => false
  let atCapAgentZero := match Agent.choose gAtCapAsk ⟨0⟩ with | some (.chooseX 0) => true | _ => false
  let gAtCapDone := clPassAll (mustApply gAtCapAsk ⟨0⟩ (.chooseX 0))
  let atCapZeroOk :=
    gAtCapDone.pending == .none &&
      (gAtCapDone.object! pwId).status.loyaltyCounters == 3 &&
      (gAtCapDone.player ⟨0⟩).life == life0 + 1 &&
      gAtCapDone.loyaltyActivatedThisTurn pwId
  -- Below cap (2/3 loyalty, headroom = 1):
  -- `X = 2` is rejected immediately in `announceX`; `Agent.choose` picks `X = 1`; both `X = 0` and `X = 1` succeed
  let gBelow := g0.recordPutCounters pwId .loyalty 2
  let gBelowAsk := mustApply gBelow ⟨0⟩ (.activate pwId 0)
  let belowX2Rejected := match gBelowAsk.apply ⟨0⟩ (.chooseX 2) with | .error _ => true | .ok _ => false
  let belowAgentOne := match Agent.choose gBelowAsk ⟨0⟩ with | some (.chooseX 1) => true | _ => false
  let gBelowX0 := clPassAll (mustApply gBelowAsk ⟨0⟩ (.chooseX 0))
  let belowX0Ok := (gBelowX0.object! pwId).status.loyaltyCounters == 2 && (gBelowX0.player ⟨0⟩).life == life0 + 1
  let gBelowX1 := clPassAll (mustApply gBelowAsk ⟨0⟩ (.chooseX 1))
  let belowX1Ok := (gBelowX1.object! pwId).status.loyaltyCounters == 3 && (gBelowX1.player ⟨0⟩).life == life0 + 1
  -- Combined `{X}, [+X]` at 2/3 loyalty with 5 mana available: `Agent.choose` bounds X by headroom 1 (not mana 5)
  let gManaBelow := withMana gBelow ⟨0⟩ .white 5
  let gManaAsk := mustApply gManaBelow ⟨0⟩ (.activate pwId 1)
  let manaX2Rejected := match gManaAsk.apply ⟨0⟩ (.chooseX 2) with | .error _ => true | .ok _ => false
  let manaAgentOne := match Agent.choose gManaAsk ⟨0⟩ with | some (.chooseX 1) => true | _ => false
  let gManaDone := clPassAll (mustApply (mustApply gManaAsk ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay)
  let manaX1Ok := (gManaDone.object! pwId).status.loyaltyCounters == 3 && (gManaDone.player ⟨0⟩).life == life0 + 1
  atCapPendingX && atCapX1Rejected && atCapAgentZero && atCapZeroOk &&
    belowX2Rejected && belowAgentOne && belowX0Ok && belowX1Ok &&
    manaX2Rejected && manaAgentOne && manaX1Ok

/-! ### 3. Core CR 122.4 / CR 704.5r Counter-Limit SBA (*Rasputin Dreamweaver* Ruling 2) -/

-- 3a. Layer 1a copy becoming Rasputin while holding 10 dream counters -> CR 704.5r strips 3 to 7
-- with `EventCause.stateBased .counterLimit` and `byPlayer = none`; and `limit = 0` strips all dream
-- counters and fires `"When the last dream counter is removed from this creature, you gain 1 life."`.
private def cl3aState : Game × ObjectId × Game × ObjectId × Int :=
  let (g0, vid) := clAddPerm clMain clCloneCard ⟨0⟩ ⟨0⟩
  let g0 := g0.recordPutCounters vid .dream 10
  let g0 := g0.recordPutCounters vid .charge 2
  let g1 := g0.createEffect (.layered (.objects #[vid]) (.copy clRasputin) .indefinite)
  let g2 := clPassAll g1.checkSBA
  let (gT0, tid) := clAddPerm clMain clLastDreamTrigger ⟨0⟩ ⟨0⟩
  let gT0 := gT0.recordPutCounters tid .dream 3
  let life0 := (gT0.player ⟨0⟩).life
  let gT1 := gT0.createEffect
    (.layered (.objects #[tid]) (.abilities { staticAbilities := #[.ruleModifying none (.game (.maxCounters .self .dream 0))] } .none) .indefinite)
  let gT2 := clPassAll (gT1.receivePriority ⟨0⟩)
  (g2, vid, gT2, tid, life0)

#guard (cl3aState.1.object! cl3aState.2.1).status.counterCount .dream == 7
#guard (cl3aState.1.object! cl3aState.2.1).status.counterCount .charge == 2
#guard cl3aState.1.events.any fun e =>
  match e with
  | .rules _ (.permanent (.counters (.object eo) .dream (.removed 3) none)) (.stateBased .counterLimit) _ =>
    eo.id == some cl3aState.2.1
  | _ => false
#guard (cl3aState.2.2.1.object! cl3aState.2.2.2.1).status.counterCount .dream == 0
#guard (cl3aState.2.2.1.player ⟨0⟩).life == cl3aState.2.2.2.2 + 1

-- 3b. Layer 6 static ability grant on a permanent holding 10 dream counters -> CR 704.5r strips 3 to 7
#guard
  let (g0, vid) := clAddPerm clMain clCloneCard ⟨0⟩ ⟨0⟩
  let g0 := g0.recordPutCounters vid .dream 10
  let g1 := g0.createEffect
    (.layered (.objects #[vid]) (.abilities { staticAbilities := #[.ruleModifying none (.game (.maxCounters .self .dream 7))] } .none) .indefinite)
  let g2 := g1.checkSBA
  (g2.object! vid).status.counterCount .dream == 7

-- 3c. *Dress Down* / `loseAllAbilities` (CR 613.1f): accumulate 10 dream counters while abilities
-- are removed; when `loseAllAbilities` leaves, CR 704.5r immediately removes 3 down to 7.
#guard
  let (g0, rid) := clAddPerm clMain clRasputin ⟨0⟩ ⟨0⟩
  let (g0, ddId) := clAddPerm g0 clLoseAllAbilities ⟨0⟩ ⟨0⟩
  let g0 := g0.recordPutCounters rid .dream 10
  let g1 := g0.checkSBA
  let tenWhileSuppressed := (g1.object! rid).status.counterCount .dream == 10
  let g2 := (g1.destroyPermanent (g1.object! ddId)).checkSBA
  let sevenAfterRestore := (g2.object! rid).status.counterCount .dream == 7
  tenWhileSuppressed && sevenAfterRestore

-- 3d. Face-down permanent (CR 708.2a): accumulates 10 dream counters while face down, then turning
-- face up immediately triggers CR 704.5r stripping 3 down to 7.
#guard
  let (g0, rid) := clAddPerm clMain clRasputin ⟨0⟩ ⟨0⟩
  let g0 := setFaceDown g0 rid true
  let g0 := g0.recordPutCounters rid .dream 10
  let g1 := g0.checkSBA
  let tenWhileFaceDown := (g1.object! rid).status.counterCount .dream == 10
  let g2 := (setFaceDown g1 rid false).checkSBA
  let sevenAfterFaceUp := (g2.object! rid).status.counterCount .dream == 7
  tenWhileFaceDown && sevenAfterFaceUp

-- 3e. Phased-out permanent (CR 702.26b): untouched while phased out, trimmed to 7 on phasing in.
#guard
  let (g0, vid) := clAddPerm clMain clCloneCard ⟨0⟩ ⟨0⟩
  let g0 := g0.recordPutCounters vid .dream 10
  let g0 := g0.phaseOut (g0.object! vid)
  let g1 := g0.createEffect (.layered (.objects #[vid]) (.copy clRasputin) .indefinite)
  let g2 := g1.checkSBA
  let tenWhilePhasedOut := (g2.object! vid).status.counterCount .dream == 10
  let g3 := (g2.phaseInControlled ⟨0⟩).checkSBA
  let sevenAfterPhaseIn := (g3.object! vid).status.counterCount .dream == 7
  tenWhilePhasedOut && sevenAfterPhaseIn

-- 3f. Stacked limits take `min` (CR 101.2): Rasputin (max 7) + Dream Restraint Aura (max 3) -> 3;
-- after Aura leaves, putting counters can climb back up to 7.
#guard
  let (g0, rid) := clAddPerm clMain clRasputin ⟨0⟩ ⟨0⟩
  let g0 := g0.recordPutCounters rid .dream 7
  let (g0, auraId) := clAddPerm g0 clAuraCap ⟨0⟩ ⟨0⟩
  let g1 := (g0.attachSourceTo (g0.object! auraId) (g0.object! rid)).checkSBA
  let cappedToThree := (g1.object! rid).status.counterCount .dream == 3
  let g2 := (g1.destroyPermanent (g1.object! auraId)).checkSBA
  let g3 := g2.recordPutCounters rid .dream 10
  let restoredToSeven := (g3.object! rid).status.counterCount .dream == 7
  cappedToThree && restoredToSeven

-- 3g. Multi-kind simultaneous CR 704.5r removal (3 dream max & 2 charge max on 6 dream & 5 charge)
#guard
  let (g0, mid) := clAddPerm clMain clMultiKindCap ⟨0⟩ ⟨0⟩
  let (g0, ddId) := clAddPerm g0 clLoseAllAbilities ⟨0⟩ ⟨0⟩
  let g0 := g0.recordPutCounters mid .dream 6
  let g0 := g0.recordPutCounters mid .charge 5
  let g1 := (g0.destroyPermanent (g0.object! ddId)).checkSBA
  let m1 := g1.object! mid
  m1.status.counterCount .dream == 3 && m1.status.counterCount .charge == 2

-- 3h. `limit = 0` cascading to CR 704.5f 0-toughness SBA death on Pass 2
#guard
  let (g0, zid) := clAddPerm clMain clZeroToughnessHost ⟨0⟩ ⟨0⟩
  let g0 := g0.recordPutCounters zid .plusOnePlusOne 3
  let g0 := g0.checkSBA
  let aliveBefore := (g0.object! zid).isOnBattlefield
  let g1 := g0.createEffect
    (.layered (.objects #[zid]) (.abilities { staticAbilities := #[.ruleModifying none (.game (.maxCounters .self .plusOnePlusOne 0))] } .none) .indefinite)
  let g2 := g1.checkSBA
  let deadAfter := !(g2.findObject? zid).any (·.isOnBattlefield)
  aliveBefore && deadAfter

-- 3i. CR 704.5q + CR 704.5r interaction: 6 `+1/+1` + 2 `-1/-1` + max 3 `+1/+1` -> 3 `+1/+1`, 0 `-1/-1`
#guard
  let (g0, vid) := clAddPerm clMain clCloneCard ⟨0⟩ ⟨0⟩
  let g0 := g0.recordPutCounters vid .plusOnePlusOne 6
  let g0 := g0.recordPutCounters vid .minusOneMinusOne 2
  let g1 := g0.createEffect
    (.layered (.objects #[vid]) (.abilities { staticAbilities := #[.ruleModifying none (.game (.maxCounters .self .plusOnePlusOne 3))] } .none) .indefinite)
  let g2 := g1.checkSBA
  let v2 := g2.object! vid
  v2.status.counterCount .plusOnePlusOne == 3 && v2.status.counterCount .minusOneMinusOne == 0

-- 3j. CR 101.2 `cantRemoveCounterFrom` guard: prevents CR 704.5r removal with zero infinite loop;
-- removing the lock lets CR 704.5r immediately trim 10 -> 7.
#guard
  let (g0, vid) := clAddPerm clMain clCloneCard ⟨0⟩ ⟨0⟩
  let (g0, lockId) := clAddPerm g0 clCantRemoveDreams ⟨0⟩ ⟨0⟩
  let g0 := g0.recordPutCounters vid .dream 10
  let g1 := g0.createEffect (.layered (.objects #[vid]) (.copy clRasputin) .indefinite)
  let g2 := g1.checkSBA
  let stayedTenUnderLock := (g2.object! vid).status.counterCount .dream == 10
  let g3 := (g2.destroyPermanent (g2.object! lockId)).checkSBA
  let trimmedAfterUnlock := (g3.object! vid).status.counterCount .dream == 7
  stayedTenUnderLock && trimmedAfterUnlock

-- 3k. Conditional `"As long as you control an artifact, ..."` limit activates when artifact enters
#guard
  let (g0, cid) := clAddPerm clMain clConditionalCap ⟨0⟩ ⟨0⟩
  let (g0, ddId) := clAddPerm g0 clLoseAllAbilities ⟨0⟩ ⟨0⟩
  let g0 := g0.recordPutCounters cid .charge 6
  let g1 := (g0.destroyPermanent (g0.object! ddId)).checkSBA
  -- Artificer's Regulator is ITSELF an artifact creature, so its condition holds immediately -> 4!
  (g1.object! cid).status.counterCount .charge == 4

-- 3l. Command-zone emblem (CR 114.4) enforces counter limit; inactive commander card in `.command` (CR 113.6) does NOT.
#guard
  let allCreatures : ObjectFilter := { zones := .battlefield, pred := .hasType .creature }
  let embCard : CardDef :=
    { name := "Counter Limit Emblem"
      staticAbilities := #[.ruleModifying none (.game (.maxCounters (.matching allCreatures) .dream 2))] }
  let (g0, vid) := clAddPerm clMain clCloneCard ⟨0⟩ ⟨0⟩
  let g0 := g0.recordPutCounters vid .dream 5
  -- Inactive commander card in `.command` with global limit does NOT apply
  let cmdCard : CardDef :=
    { name := "Inactive Commander"
      types := #[.creature]
      supertypes := #[.legendary]
      power := some (.fixed 2)
      toughness := some (.fixed 2)
      staticAbilities := #[.ruleModifying none (.game (.maxCounters (.matching allCreatures) .dream 2))] }
  let (gCmd, _) := g0.allocObject cmdCard ⟨0⟩ .command (some ⟨0⟩) (isCommander := true)
  let gCmd := gCmd.checkSBA
  let unchangedByCommander := (gCmd.object! vid).status.counterCount .dream == 5
  -- Emblem in `.command` DOES apply (CR 114.4)
  let (gEmb, _) := gCmd.allocObject embCard ⟨0⟩ .command (some ⟨0⟩)
  let gEmb := gEmb.checkSBA
  let trimmedByEmblem := (gEmb.object! vid).status.counterCount .dream == 2
  unchangedByCommander && trimmedByEmblem

-- 3m. Non-battlefield exclusion: card in `.exile` with 5 time counters unaffected by global permanent limit
#guard
  let (g0, _) := clAddPerm clMain clGlobalTimeCap ⟨0⟩ ⟨0⟩
  let (g1, exObj) := g0.allocObject clCloneCard ⟨0⟩ .exile (some ⟨0⟩) { counters := #[(.time, 5)] }
  let g2 := g1.checkSBA
  (g2.object! exObj.id).status.counterCount .time == 5

-- 3n. 3-Player FFA, Two-Headed Giant (CR 810.5), `Agent.choose`, & `Game.replayEvents` Determinism
#guard
  let (g3p, v2) := clAddPerm miniThreePlayer clCloneCard ⟨2⟩ ⟨2⟩
  let g3p := g3p.recordPutCounters v2 .dream 9
  let g3p := (g3p.createEffect (.layered (.objects #[v2]) (.copy clRasputin) .indefinite)).checkSBA
  let ffaOk := (g3p.object! v2).status.counterCount .dream == 7
  -- 2HG per-player isolation
  let (g2hg, r0) := clAddPerm miniTwoHeadedGiant clRasputin ⟨0⟩ ⟨0⟩
  let (g2hg, r1) := clAddPerm g2hg clCloneCard ⟨1⟩ ⟨1⟩
  let g2hg := g2hg.recordPutCounters r0 .dream 7
  let g2hg := g2hg.recordPutCounters r1 .dream 9
  let g2hg := g2hg.checkSBA
  let thgOk := (g2hg.object! r0).status.counterCount .dream == 7 &&
    (g2hg.object! r1).status.counterCount .dream == 9
  -- Agent.choose & replayEvents determinism
  let gBase := clEveryColor (addToHand clMain clRasputin ⟨0⟩) ⟨0⟩ 10
  let gEnd := clCastAndResolve gBase ⟨0⟩ "Rasputin Dreamweaver"
  let rasp := namedPermanent gEnd "Rasputin Dreamweaver"
  let gEnd := gEnd.recordPutCounters rasp.id .dream 3
  let gReplayed := Game.replayEvents gEnd.events
  let replayOk :=
    (namedPermanent gReplayed "Rasputin Dreamweaver").status.counterCount .dream == 7 &&
    gReplayed.objects.size == gEnd.objects.size
  let agentOk := (Agent.choose gEnd ⟨0⟩).isSome
  ffaOk && thgOk && replayOk && agentOk

end Mtg.Engine.Tests.CounterLimit
