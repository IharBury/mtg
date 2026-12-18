import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Time Travel (CR 701.56)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 701.56** (sole subrule **CR 701.56a**):

1. **Parser, AST (`PlayerOp.timeTravel`), `HasTextChange`, CR 605.1a, Negative Parse
   Guards, & Canonical `ToOracle` Round-Trips**:
   - Official Gatherer paper Time Travel cards (with and without reminder text):
     *Wibbly-wobbly, Timey-wimey*, *All of History, All at Once*, *Rotating Fireplace*,
     *Time Beetle*, and *The Tenth Doctor*'s Timey-Wimey activated ability, plus
     *The Parting of the Ways* Chapter II wording (`"Time travel, then time travel."`)
   - Synthetic grammatical forms: `"Time travel."`, `"Time travel twice."`,
     `"Time travel three times."`, `"Time travel 0 times."`, `"Time travel X times."`,
     `"Time travel X times, where X is the number of blue permanents you control."`,
     optional `"You may time travel. If you do, draw a card."`, subject-verb
     `"Each player time travels."`, `"Each opponent time travels twice."`,
     `"Target player time travels 3 times."`, chained `"Target player draws a card,
     then time travels."`, and triggers `"Whenever you time travel, draw a card."` /
     `"Whenever an opponent time travels, you gain 2 life."`
   - CR 605.1a activated mana ability with Time Travel (`{T}: Add {U}. Time travel.`)
     retaining `movesToOrFromLibrary = false`
   - CR 612.2 / 613.1c `HasTextChange` functoriality on `PlayerOp.timeTravel`
     (including color-word replacement inside dynamic `where X is ...`)
   - Negative parse guard for malformed `"Time travel foo."`
2. **Core CR 701.56a Gameplay — Eligibility, Simultaneous Add/Remove, & Validation**:
   - Permanent you control with time counters (add, remove, or neither)
   - Suspended card you own in exile — both printed Suspend and Layer-6 granted Suspend
     (add, remove, or neither)
   - Simultaneous mixed choice in a single batch (add on Permanent A, remove on Suspended
     Card B, leave Permanent C untouched)
   - Eligibility exclusions: permanent with 0 time counters (including a Saga with lore
     counters, or a creature with `+1/+1` counters only), exiled card with Suspend and 0
     time counters (official *The Wedding of River Song* MV 0 ruling), exiled card with
     time counters that does NOT have Suspend (CR 702.62b), face-down exiled card
     (CR 406.3a / 702.62b), Suspend card in hand/graveyard, opponent's permanent with time
     counters, opponent's suspended card in exile, your owned permanent controlled by an
     opponent (Layer 2), and phased-out permanent you control (CR 702.26b); while an
     opponent-owned permanent YOU control via Layer 2 IS eligible
   - Validation rejections: wrong player, duplicate ID in `addIds`/`removeIds`, overlap
     (same ID in both `addIds` and `removeIds`), non-existent object, ineligible object,
     and calling `.timeTravel` outside `Pending.chooseTimeTravel`
   - Auto-completion with 0 eligible objects (emits `PlayerEvent.timeTraveled`, fires
     `"Whenever you time travel"` triggers, proceeds to `"Draw a card."`) vs. `times = 0`
     complete no-op (no prompt, no event, no trigger)
3. **Suspend, Vanishing, Impending, Multi-Round, Replacements, Prohibitions, & Paper Cards**:
   - Removing the last time counter from a suspended card in exile triggers CR 702.62a
     free-cast (`DelayedTriggerKind.suspendCast`)
   - Adding a time counter to a Vanishing permanent keeps it alive; removing its last
     time counter queues CR 702.63a sacrifice trigger
   - Removing the last time counter from an Impending noncreature permanent immediately
     restores it to a creature (`syncImpendingNotACreature`, CR 702.176)
   - Multi-round Time Travel (`Time travel three times.` / `"Time travel, then time travel."`):
     official *The Tenth Doctor* ruling — triggers do NOT go on the stack mid-resolution,
     and a card dropping to 0 time counters on round 2 is no longer eligible on round 3
   - *All of History, All at Once* (Storm): storm copy and original resolve sequentially
   - *Wibbly-wobbly, Timey-wimey*, *Rotating Fireplace* (enters tapped with 1 time counter,
     taps for `{C}` per time counter, sorcery `{4}, {T}: Time travel`), *Time Beetle*
     (combat damage trigger), optional `"You may time travel. If you do, draw a card."`
   - Counter replacements & prohibitions:
     - *Doubling Season* doubles time counters put on a battlefield permanent (`+2`) while
       leaving a suspended card in exile at `+1` (exiled card is not a permanent, CR 110.1)
     - *Doubling Season* + *Innkeeper's Talent* CR 616.1e interactive replacement ordering
       inside a time travel batch (pauses on `Pending.chooseReplacement`, resumes remaining
       `addIds`, `removeIds`, `GameEvent.timeTraveled`, remaining rounds, and `"Draw a card."`)
     - *Solemnity* (`cantHaveCountersPutOn`, CR 101.2 / 608.2d): rejects adding to a
       battlefield permanent, allows removing from it, and STILL allows adding to a
       suspended card in exile!
     - `cantRemoveCounterFrom` (*Fear of Sleep Paralysis*, CR 101.2 / 608.2d): rejects
       removing from the locked permanent, allows adding to it; when both add and remove
       are blocked, auto-completes without stalling
   - `"Whenever you time travel, draw a card."` fires once per time travel (3 times for
     `Time travel three times`, 0 times for `Time travel 0 times`) and ignores Proliferate
4. **Multiplayer (3-Player FFA, APNAP, 2HG, CR 800.4a Departure), CR 724.5 Control,
   `Agent.choose`, & `Game.replayEvents` Determinism**:
   - 3-player FFA APNAP `"Each player time travels."` (CR 101.4)
   - CR 800.4a actor departure during `Pending.chooseTimeTravel` inside `"Each player time travels."`
   - CR 800.4a non-actor departure removing the last controlled opponent permanent with time
     counters during `Pending.chooseTimeTravel`
   - Two-Headed Giant (CR 810.5): teammate's permanents and suspended cards are excluded
   - CR 724.5 player control (*Mindslaver*): controller decides and controlled player is rejected
   - `Agent.choose` handling `Pending.chooseTimeTravel` (removes from suspended/impending,
     adds to Vanishing/*Rotating Fireplace*, obeys *Solemnity* and `cantRemoveCounterFrom`)
   - `Game.replayEvents` exact state equality across full single-round, multi-round, and
     CR 616.1e replacement-paused Time Travel sequences
-/

namespace Mtg.Engine.Tests.TimeTravel

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def ttMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def ttEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def ttRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def ttAddPerm (g : Game) (card : CardDef) (owner : PlayerId)
    (controller : PlayerId := owner) (timeCounters : Nat := 0)
    (summoningSick : Bool := false) (tapped : Bool := false) : Game × ObjectId :=
  let ctrs : CounterBag := if timeCounters > 0 then #[(CounterKind.time, timeCounters)] else #[]
  let (g1, obj) := g.allocObject card owner .battlefield (some controller)
    (status := { summoningSick, tapped, counters := ctrs })
  (g1, obj.id)

private def ttAddExileCard (g : Game) (card : CardDef) (owner : PlayerId)
    (timeCounters : Nat := 0) (faceDown : Bool := false)
    (grantSuspend : Bool := false) : Game × ObjectId :=
  let ctrs : CounterBag := if timeCounters > 0 then #[(CounterKind.time, timeCounters)] else #[]
  let (g1, obj) := g.allocObject card owner .exile none
    (status := { faceDown, counters := ctrs })
  let g2 :=
    if grantSuspend then
      g1.createEffect
        (.layered (.objects #[obj.id])
          (.abilities { keywords := #[.suspend 0 {}] } .none)
          (.whileInZone obj.id .exile))
    else g1
  (g2, obj.id)

private def ttPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:10] do
    if cur.pending != .none || cur.stack.isEmpty || cur.over then break
    match cur.actor with
    | some p => cur := mustApply cur p .pass
    | none => break
  return cur

/-! ### Official Gatherer Time Travel Cards & Synthetic Fixtures -/

/-- Official Gatherer *Wibbly-wobbly, Timey-wimey* (WHO). -/
private def ttWibbly : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Wibbly-wobbly, Timey-wimey",
    "{1}{U}",
    "Sorcery",
    "Time travel.",
    "Draw a card."
  ])

/-- Official Gatherer *Wibbly-wobbly, Timey-wimey* with reminder text. -/
private def ttWibblyReminder : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Wibbly-wobbly, Timey-wimey",
    "{1}{U}",
    "Sorcery",
    "Time travel. (For each suspended card you own and each permanent you control with a time counter on it, you may add or remove a time counter.)",
    "Draw a card."
  ])

/-- Official Gatherer *All of History, All at Once* (WHO). -/
private def ttAllOfHistory : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "All of History, All at Once",
    "{2}{U}{U}",
    "Sorcery",
    "Time travel. (For each suspended card you own and each permanent you control with a time counter on it, you may add or remove a time counter.)",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn.)"
  ])

/-- Official Gatherer *Rotating Fireplace* (WHO). -/
private def ttRotatingFireplace : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Rotating Fireplace",
    "{3}",
    "Artifact",
    "This artifact enters tapped with a time counter on it.",
    "{T}: Add an amount of {C} equal to the number of time counters on this artifact.",
    "{4}, {T}: Time travel. Activate only as a sorcery. (For each suspended card you own and each permanent you control with a time counter on it, you may add or remove a time counter.)"
  ])

/-- Official Gatherer *Time Beetle* (WHO). -/
private def ttTimeBeetle : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Time Beetle",
    "{1}{U}",
    "Creature — Alien Insect",
    "1/1",
    "Skulk (This creature can't be blocked by creatures with greater power.)",
    "Parallel Universe — Whenever this creature deals combat damage to a player, time travel. (For each suspended card you own and each permanent you control with a time counter on it, you may add or remove a time counter.)"
  ])

/-- Activated ability from *The Tenth Doctor* (`Timey-Wimey — {7}: Time travel three times. Activate only as a sorcery.`). -/
private def ttTimeyWimeyCreature : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Timey-Wimey Doctor Test",
    "{3}{U}{R}",
    "Legendary Creature — Time Lord Doctor",
    "3/5",
    "Timey-Wimey — {7}: Time travel three times. Activate only as a sorcery. (For each suspended card you own and each permanent you control with a time counter on it, you may add or remove a time counter. Then do it two more times.)"
  ])

private def ttTwiceThen : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Parting Ch2 Test",
    "{2}{R}",
    "Sorcery",
    "Time travel, then time travel."
  ])

private def ttTwice : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Time Travel Twice Test",
    "{1}{U}",
    "Instant",
    "Time travel twice."
  ])

private def ttZero : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Time Travel Zero Test",
    "{U}",
    "Instant",
    "Time travel 0 times."
  ])

private def ttVarX : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Time Travel X Test",
    "{X}{U}",
    "Instant",
    "Time travel X times."
  ])

private def ttDynamicBlue : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Time Travel Dynamic Test",
    "{2}{U}",
    "Sorcery",
    "Time travel X times, where X is the number of blue permanents you control."
  ])

private def ttMayIfYouDo : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Time Travel May Test",
    "{1}{U}",
    "Instant",
    "You may time travel. If you do, draw a card."
  ])

private def ttEachPlayer : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Time Travel Each Player Test",
    "{2}{U}",
    "Sorcery",
    "Each player time travels."
  ])

private def ttEachOppTwice : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Time Travel Each Opp Test",
    "{2}{U}",
    "Sorcery",
    "Each opponent time travels twice."
  ])

private def ttTargetPlayerThree : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Time Travel Target Test",
    "{2}{U}",
    "Instant",
    "Target player time travels 3 times."
  ])

private def ttChainedDraw : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Time Travel Chain Test",
    "{2}{U}",
    "Instant",
    "Target player draws a card, then time travels."
  ])

private def ttManaRock : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Time Travel Mana Rock Test",
    "{2}",
    "Artifact",
    "{T}: Add {U}. Time travel."
  ])

private def ttWatcherYou : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Time Travel Watcher Test",
    "{2}{U}",
    "Enchantment",
    "Whenever you time travel, draw a card."
  ])

private def ttWatcherOpp : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Time Travel Opp Watcher Test",
    "{1}{W}",
    "Enchantment",
    "Whenever an opponent time travels, you gain 2 life."
  ])

private def ttSuspendCreature : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Suspended Knight Test",
    "{3}{W}",
    "Creature — Human Knight",
    "3/3",
    "Suspend 2—{W}"
  ])

private def ttSuspendZeroMv : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Zero MV Suspend Test",
    "{0}",
    "Artifact",
    "Suspend 2—{1}"
  ])

private def ttVanishingCreature : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Vanishing Scout Test",
    "{1}{W}",
    "Creature — Human Scout",
    "2/2",
    "Vanishing 2"
  ])

private def ttPlainCreature : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Plain Bear Time Test",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ])

private def ttImpendingOverlord : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Impending Overlord Test",
    "{3}{W}{W}",
    "Enchantment Creature — Avatar Horror",
    "5/5",
    "Impending 2—{1}{W}"
  ])

private def ttDoublingSeason : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Doubling Season Time Test",
    "{4}{G}",
    "Enchantment",
    "If an effect would put one or more counters on a permanent you control, it puts twice that many of those counters on that permanent instead."
  ])

private def ttPlusOneCounterRepl : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Extra Counter Talent Test",
    "{2}{G}",
    "Enchantment",
    "If one or more counters would be put on a permanent you control, that many plus one of each of those kinds of counters are put on it instead."
  ])

private def ttSolemnity : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Solemnity Time Test",
    "{2}{W}",
    "Enchantment",
    "Permanents can't have counters put on them."
  ])

private def ttCantRemoveCounters : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Time Lock Test",
    "{2}{U}",
    "Enchantment",
    "Counters can't be removed from permanents you control."
  ])

private def ttSaga : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Lore Saga Time Test",
    "{1}{W}",
    "Enchantment — Saga",
    "I — You gain 1 life.",
    "II — Draw a card."
  ])

private def ttProliferateSpell : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Proliferate Only Test",
    "{1}{U}",
    "Instant",
    "Proliferate."
  ])

/-! ### 1. Parser, AST, `HasTextChange`, CR 605.1a, Negative Guard, & `ToOracle` Round-Trips -/

#guard
  let officialOk :=
    ttRoundtripOk ttWibbly &&
    ttRoundtripOk ttWibblyReminder &&
    ttWibbly == ttWibblyReminder &&
    ttRoundtripOk ttAllOfHistory &&
    ttRoundtripOk ttRotatingFireplace &&
    ttRoundtripOk ttTimeBeetle &&
    ttRoundtripOk ttTimeyWimeyCreature
  let syntheticOk :=
    ttRoundtripOk ttTwiceThen &&
    ttRoundtripOk ttTwice &&
    ttRoundtripOk ttZero &&
    ttRoundtripOk ttVarX &&
    ttRoundtripOk ttDynamicBlue &&
    ttRoundtripOk ttMayIfYouDo &&
    ttRoundtripOk ttEachPlayer &&
    ttRoundtripOk ttEachOppTwice &&
    ttRoundtripOk ttTargetPlayerThree &&
    ttRoundtripOk ttChainedDraw &&
    ttRoundtripOk ttManaRock &&
    ttRoundtripOk ttWatcherYou &&
    ttRoundtripOk ttWatcherOpp
  -- Exact AST checks
  let astOk :=
    (ttWibbly.spellEffect.any fun e =>
      e.body == .seq #[.player (.timeTravel .you (.const 1)), .player (.drawCards .you (.const 1) false)]) &&
    (ttTimeyWimeyCreature.activatedAbilities[0]?.any fun ab =>
      ab.effect.body == .player (.timeTravel .you (.const 3))) &&
    (ttTwice.spellEffect.any fun e => e.body == .player (.timeTravel .you (.const 2))) &&
    (ttVarX.spellEffect.any fun e => e.body == .player (.timeTravel .you .chosenX)) &&
    (ttEachPlayer.spellEffect.any fun e => e.body == .player (.timeTravel .eachPlayer (.const 1))) &&
    (ttEachOppTwice.spellEffect.any fun e => e.body == .player (.timeTravel .opponents (.const 2))) &&
    (ttWatcherYou.triggeredAbilities[0]?.any fun tr =>
      tr.pattern == .playerAction .you .timeTravel)
  -- CR 605.1a: time travel does not move cards to or from a library
  let manaAbilityOk :=
    ttManaRock.activatedAbilities[0]?.any (fun ab => !ab.effect.body.movesToOrFromLibrary)
  -- CR 612.2 / 613.1c: `HasTextChange` rewrites color words inside dynamic `PlayerOp.timeTravel`
  let textChangeOk :=
    ttDynamicBlue.spellEffect.any fun eff =>
      let changed := HasTextChange.applyTextChanges #[TextChange.replaceColorWord .blue .red] eff
      let changedCard := { ttDynamicBlue with
        spellAbility := ttDynamicBlue.spellAbility.map fun (sa : SpellAbility) => { sa with effect := changed } }
      changedCard.renderFullOracle.contains "red permanents" &&
      !changedCard.renderFullOracle.contains "blue permanents"
  -- Negative parse guard for malformed clause
  let negParseOk :=
    match parseOracleCard (String.intercalate "\n" [
      "Bad Time Travel",
      "{U}",
      "Instant",
      "Time travel foo."
    ]) with
    | .ok c => c.modellingError?.isSome
    | .error _ => true
  officialOk && syntheticOk && astOk && manaAbilityOk && textChangeOk && negParseOk

/-! ### 2. Core CR 701.56a Gameplay — Eligibility, Simultaneous Batch, Validation, & Auto-Complete -/

#guard
  let g0 := ttEveryColor ttMain ⟨0⟩ 10
  -- P0 controls:
  --  * permA: permanent with 2 time counters (eligible)
  --  * permC: permanent with 3 time counters (eligible, left untouched)
  --  * permZero: permanent with 0 time counters (ineligible)
  --  * permPlusOne: permanent with +1/+1 counters only (ineligible)
  --  * sagaPerm: Saga with 1 lore counter, 0 time counters (ineligible per official ruling)
  --  * phasedPerm: phased-out permanent with 2 time counters (ineligible, CR 702.26b)
  --  * stolenPerm: owned by P1, controlled by P0 via Layer 2, with 2 time counters (ELIGIBLE!)
  --  * givenAwayPerm: owned by P0, controlled by P1, with 2 time counters (INELIGIBLE!)
  -- P1 controls:
  --  * oppPerm: permanent with 2 time counters (ineligible for P0)
  -- Exile:
  --  * suspOwned: P0's suspended card with 2 time counters (ELIGIBLE!)
  --  * suspGranted: P0's exiled non-suspend card GRANTED suspend in Layer 6, 2 time counters (ELIGIBLE!)
  --  * exileNoSuspend: P0's exiled card with 2 time counters, NO suspend (INELIGIBLE, CR 702.62b!)
  --  * suspZero: P0's exiled card with suspend and 0 time counters (INELIGIBLE, MV-0 ruling!)
  --  * suspFaceDown: P0's face-down exiled card with suspend and 2 time counters (INELIGIBLE, CR 406.3a / 702.62b!)
  --  * suspOpp: P1's suspended card with 2 time counters (INELIGIBLE for P0!)
  let (g0, permA) := ttAddPerm g0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let (g0, permC) := ttAddPerm g0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 3)
  let (g0, permZero) := ttAddPerm g0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 0)
  let (g0, permPlusOneObj) := g0.allocObject ttPlainCreature ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { counters := #[(CounterKind.plusOnePlusOne, 2)] })
  let permPlusOne := permPlusOneObj.id
  let (g0, sagaObj) := g0.allocObject ttSaga ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { counters := #[(CounterKind.lore, 1)] })
  let sagaPerm := sagaObj.id
  let (g0, phasedObj) := g0.allocObject ttPlainCreature ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { phasedOut := true, counters := #[(CounterKind.time, 2)] })
  let phasedPerm := phasedObj.id
  let (g0, stolenPerm) := ttAddPerm g0 ttPlainCreature ⟨1⟩ ⟨1⟩ (timeCounters := 2)
  let g0 := g0.createEffect (.control stolenPerm ⟨0⟩)
  let (g0, givenAwayPerm) := ttAddPerm g0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let g0 := g0.createEffect (.control givenAwayPerm ⟨1⟩)
  let (g0, oppPerm) := ttAddPerm g0 ttPlainCreature ⟨1⟩ ⟨1⟩ (timeCounters := 2)
  let (g0, suspOwned) := ttAddExileCard g0 ttSuspendCreature ⟨0⟩ (timeCounters := 2)
  let (g0, suspGranted) := ttAddExileCard g0 ttPlainCreature ⟨0⟩ (timeCounters := 2) (grantSuspend := true)
  let (g0, exileNoSuspend) := ttAddExileCard g0 ttPlainCreature ⟨0⟩ (timeCounters := 2)
  let (g0, suspZero) := ttAddExileCard g0 ttSuspendZeroMv ⟨0⟩ (timeCounters := 0)
  let (g0, suspFaceDown) := ttAddExileCard g0 ttSuspendCreature ⟨0⟩ (timeCounters := 2) (faceDown := true)
  let (g0, suspOpp) := ttAddExileCard g0 ttSuspendCreature ⟨1⟩ (timeCounters := 2)
  let (g0, handSuspObj) := g0.allocObject ttSuspendCreature ⟨0⟩ (.hand ⟨0⟩) none
  let handSusp := handSuspObj.id
  -- Check eligibility predicates directly
  let elig := g0.timeTravelEligibleIds ⟨0⟩
  let eligOk :=
    elig.contains permA && elig.contains permC && elig.contains stolenPerm &&
    elig.contains suspOwned && elig.contains suspGranted &&
    !elig.contains permZero && !elig.contains permPlusOne && !elig.contains sagaPerm &&
    !elig.contains phasedPerm && !elig.contains givenAwayPerm && !elig.contains oppPerm &&
    !elig.contains exileNoSuspend && !elig.contains suspZero && !elig.contains suspFaceDown &&
    !elig.contains suspOpp && !elig.contains handSusp
  -- Cast Wibbly-wobbly, Timey-wimey (Time travel. Draw a card.)
  let g1 := addToHand g0 ttWibbly ⟨0⟩
  let handBefore := (g1.player ⟨0⟩).hand.size - 1
  let gPrompt := ttPassAll (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Wibbly-wobbly, Timey-wimey").id)) ⟨0⟩ .pay)
  -- Validation rejections
  let rejectWrongPlayer := !(gPrompt.apply ⟨1⟩ (.timeTravel #[] #[])).isOk
  let rejectDupAdd := !(gPrompt.apply ⟨0⟩ (.timeTravel #[permA, permA] #[])).isOk
  let rejectDupRem := !(gPrompt.apply ⟨0⟩ (.timeTravel #[] #[suspOwned, suspOwned])).isOk
  let rejectOverlap := !(gPrompt.apply ⟨0⟩ (.timeTravel #[permA] #[permA])).isOk
  let rejectMissing := !(gPrompt.apply ⟨0⟩ (.timeTravel #[⟨99999⟩] #[])).isOk
  let rejectInelig :=
    !(gPrompt.apply ⟨0⟩ (.timeTravel #[permZero] #[])).isOk &&
    !(gPrompt.apply ⟨0⟩ (.timeTravel #[sagaPerm] #[])).isOk &&
    !(gPrompt.apply ⟨0⟩ (.timeTravel #[phasedPerm] #[])).isOk &&
    !(gPrompt.apply ⟨0⟩ (.timeTravel #[givenAwayPerm] #[])).isOk &&
    !(gPrompt.apply ⟨0⟩ (.timeTravel #[oppPerm] #[])).isOk &&
    !(gPrompt.apply ⟨0⟩ (.timeTravel #[exileNoSuspend] #[])).isOk &&
    !(gPrompt.apply ⟨0⟩ (.timeTravel #[suspZero] #[])).isOk &&
    !(gPrompt.apply ⟨0⟩ (.timeTravel #[suspFaceDown] #[])).isOk &&
    !(gPrompt.apply ⟨0⟩ (.timeTravel #[suspOpp] #[])).isOk &&
    !(gPrompt.apply ⟨0⟩ (.timeTravel #[handSusp] #[])).isOk
  let rejectWrongPending := !(g0.apply ⟨0⟩ (.timeTravel #[] #[])).isOk
  -- Simultaneous mixed choice: add on permA & suspGranted, remove on suspOwned & stolenPerm, leave permC alone
  let evBefore := gPrompt.events.size
  let gDone := mustApply gPrompt ⟨0⟩ (.timeTravel #[permA, suspGranted] #[suspOwned, stolenPerm])
  let newEvs := gDone.events.extract evBefore gDone.events.size
  -- All time counter changes + timeTraveled share one single simultaneous batchId!
  let ttBatchIds := newEvs.filterMap fun e =>
    match e.change with
    | .rules (.permanent (.counters _ .time _ _)) | .rules (.player (.timeTraveled ..)) => e.batch
    | _ => none
  let singleBatchOk := !ttBatchIds.isEmpty && ttBatchIds.all (· == ttBatchIds[0]!)
  let mixedCountersOk :=
    gDone.pending == .none &&
    (gDone.object! permA).status.time == 3 &&
    (gDone.object! suspGranted).status.time == 3 &&
    (gDone.object! suspOwned).status.time == 1 &&
    (gDone.object! stolenPerm).status.time == 1 &&
    (gDone.object! permC).status.time == 3 &&
    -- And "Draw a card." executed after time travel!
    (gDone.player ⟨0⟩).hand.size == handBefore + 1 &&
    GameEvent.timeTraveledThisTurn gDone.events gDone.turnNumber ⟨0⟩
  -- Choosing nothing (#[], #[]) is valid and leaves all counters unchanged while still drawing
  let gNone := mustApply gPrompt ⟨0⟩ (.timeTravel #[] #[])
  let chooseNothingOk :=
    gNone.pending == .none &&
    (gNone.object! permA).status.time == 2 &&
    (gNone.object! suspOwned).status.time == 2 &&
    (gNone.player ⟨0⟩).hand.size == handBefore + 1 &&
    GameEvent.timeTraveledThisTurn gNone.events gNone.turnNumber ⟨0⟩
  -- Auto-complete with 0 eligible objects (still emits timeTraveled, fires watcher, and draws!)
  let (gEmpty0, _) := ttAddPerm (ttEveryColor ttMain ⟨0⟩ 6) ttWatcherYou ⟨0⟩
  let gEmpty1 := addToHand gEmpty0 ttWibbly ⟨0⟩
  let gEmptyDone := ttPassAll (mustApply (mustApply gEmpty1 ⟨0⟩ (.cast (handCardNamed gEmpty1 ⟨0⟩ "Wibbly-wobbly, Timey-wimey").id)) ⟨0⟩ .pay)
  let autoCompleteOk :=
    gEmptyDone.pending == .none &&
    gEmptyDone.stack.isEmpty &&
    -- Drew 1 from Wibbly-wobbly + 1 from "Whenever you time travel, draw a card."
    (gEmptyDone.player ⟨0⟩).hand.size == 2 &&
    GameEvent.timeTraveledThisTurn gEmptyDone.events gEmptyDone.turnNumber ⟨0⟩
  -- `Time travel 0 times` is a complete no-op: no prompt, no event, no watcher draw!
  let (gZ0, _) := ttAddPerm (ttEveryColor ttMain ⟨0⟩ 6) ttWatcherYou ⟨0⟩
  let (gZ0, _) := ttAddPerm gZ0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let gZ1 := addToHand gZ0 ttZero ⟨0⟩
  let gZDone := ttPassAll (mustApply (mustApply gZ1 ⟨0⟩ (.cast (handCardNamed gZ1 ⟨0⟩ "Time Travel Zero Test").id)) ⟨0⟩ .pay)
  let zeroNoopOk :=
    gZDone.pending == .none &&
    (gZDone.player ⟨0⟩).hand.size == 0 &&
    !GameEvent.timeTraveledThisTurn gZDone.events gZDone.turnNumber ⟨0⟩
  eligOk && rejectWrongPlayer && rejectDupAdd && rejectDupRem && rejectOverlap &&
  rejectMissing && rejectInelig && rejectWrongPending && singleBatchOk &&
  mixedCountersOk && chooseNothingOk && autoCompleteOk && zeroNoopOk

/-! ### 3. Suspend, Vanishing, Impending, Multi-Round, Replacements, Prohibitions, & Paper Cards -/

#guard
  -- (a) Removing the last time counter from a suspended card triggers CR 702.62a free cast!
  let gS0 := ttEveryColor ttMain ⟨0⟩ 10
  let (gS0, susp1) := ttAddExileCard gS0 ttSuspendCreature ⟨0⟩ (timeCounters := 1)
  let gS1 := addToHand gS0 ttWibbly ⟨0⟩
  let gSPrompt := ttPassAll (mustApply (mustApply gS1 ⟨0⟩ (.cast (handCardNamed gS1 ⟨0⟩ "Wibbly-wobbly, Timey-wimey").id)) ⟨0⟩ .pay)
  let gSAfterTT := mustApply gSPrompt ⟨0⟩ (.timeTravel #[] #[susp1])
  -- Suspend cast trigger is now on the stack; pass priority to resolve it, then cast Suspended Knight!
  let gSCastPrompt := ttPassAll gSAfterTT
  let gSCast := mustApply gSCastPrompt ⟨0⟩ .accept
  let gSCastDone := ttPassAll gSCast
  gSAfterTT.stack.size == 1 &&
  (gSCastDone.permanentsOf ⟨0⟩).any (fun o => o.printed.name == "Suspended Knight Test")

#guard
  -- (b) Vanishing: removing last time counter triggers sacrifice; adding keeps it alive!
  let gV0 := ttEveryColor ttMain ⟨0⟩ 10
  let (gV0, vanId) := ttAddPerm gV0 ttVanishingCreature ⟨0⟩ ⟨0⟩ (timeCounters := 1)
  let gV1 := addToHand gV0 ttWibbly ⟨0⟩
  let gVPrompt := ttPassAll (mustApply (mustApply gV1 ⟨0⟩ (.cast (handCardNamed gV1 ⟨0⟩ "Wibbly-wobbly, Timey-wimey").id)) ⟨0⟩ .pay)
  let gVAdd := ttPassAll (mustApply gVPrompt ⟨0⟩ (.timeTravel #[vanId] #[]))
  let gVRem := ttPassAll (mustApply gVPrompt ⟨0⟩ (.timeTravel #[] #[vanId]))
  (gVAdd.findObject? vanId).any (fun o => o.isOnBattlefield && o.status.time == 2) &&
  (gVRem.findObject? vanId).isNone &&
  (gVRem.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Vanishing Scout Test"))

#guard
  -- (c) Impending: removing last time counter immediately turns permanent back into a creature!
  let gI0 := ttEveryColor ttMain ⟨0⟩ 10
  let (gI0, impId) := ttAddPerm gI0 ttImpendingOverlord ⟨0⟩ ⟨0⟩ (timeCounters := 1)
  let gI0 := gI0.createEffect (.notACreature impId)
  let notCreatureBefore := !gI0.isCreature (gI0.object! impId)
  let gI1 := addToHand gI0 ttWibbly ⟨0⟩
  let gIPrompt := ttPassAll (mustApply (mustApply gI1 ⟨0⟩ (.cast (handCardNamed gI1 ⟨0⟩ "Wibbly-wobbly, Timey-wimey").id)) ⟨0⟩ .pay)
  let gIDone := ttPassAll (mustApply gIPrompt ⟨0⟩ (.timeTravel #[] #[impId]))
  notCreatureBefore &&
  (gIDone.object! impId).status.time == 0 &&
  gIDone.isCreature (gIDone.object! impId)

#guard
  -- (d) Multi-round Time Travel (`Time travel three times.` — official Tenth Doctor ruling):
  --     susp2 starts at 2 time counters, permT starts at 2 time counters.
  --     Round 1: remove susp2 (2 -> 1), add permT (2 -> 3)
  --     Round 2: remove susp2 (1 -> 0), add permT (3 -> 4) -> suspend trigger does NOT go on stack yet!
  --     Round 3: susp2 has 0 time counters so choosing susp2 is REJECTED; add permT (4 -> 5)!
  --     After Round 3 completes, suspend cast trigger goes onto the stack AND watcher fired 3 times!
  let gM0 := ttEveryColor ttMain ⟨0⟩ 12
  let (gM0, docId) := ttAddPerm gM0 ttTimeyWimeyCreature ⟨0⟩ ⟨0⟩
  let (gM0, _) := ttAddPerm gM0 ttWatcherYou ⟨0⟩ ⟨0⟩
  let (gM0, permT) := ttAddPerm gM0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let (gM0, susp2) := ttAddExileCard gM0 ttSuspendCreature ⟨0⟩ (timeCounters := 2)
  let gMAct := ttPassAll (mustApply (mustApply gM0 ⟨0⟩ (.activate docId 0)) ⟨0⟩ .pay)
  let gMR1 := mustApply gMAct ⟨0⟩ (.timeTravel #[permT] #[susp2])
  let gMR2 := mustApply gMR1 ⟨0⟩ (.timeTravel #[permT] #[susp2])
  let r3RejectsZeroSusp := !(gMR2.apply ⟨0⟩ (.timeTravel #[susp2] #[])).isOk
  let gMR3 := mustApply gMR2 ⟨0⟩ (.timeTravel #[permT] #[])
  gMAct.pending == .chooseTimeTravel ⟨0⟩ 3 &&
  gMR1.pending == .chooseTimeTravel ⟨0⟩ 2 &&
  gMR2.pending == .chooseTimeTravel ⟨0⟩ 1 &&
  -- Official Tenth Doctor ruling: no suspend trigger on stack until all 3 rounds finish!
  gMR2.stack.size == 1 &&
  r3RejectsZeroSusp &&
  (gMR3.object! permT).status.time == 5 &&
  (gMR3.object! susp2).status.time == 0 &&
  -- 3 watcher triggers + 1 suspend cast trigger queued (so pending chooseTriggerToStack for P0)
  (gMR3.waitingTriggersOf ⟨0⟩).size == 4

#guard
  -- (e) Auto-completing remaining rounds when the last eligible object drops to 0 counters mid-multi-round
  let gMA0 := ttEveryColor ttMain ⟨0⟩ 12
  let (gMA0, docAId) := ttAddPerm gMA0 ttTimeyWimeyCreature ⟨0⟩ ⟨0⟩
  let (gMA0, susp1A) := ttAddExileCard gMA0 ttSuspendCreature ⟨0⟩ (timeCounters := 1)
  let gMAAct := ttPassAll (mustApply (mustApply gMA0 ⟨0⟩ (.activate docAId 0)) ⟨0⟩ .pay)
  let gMADone := mustApply gMAAct ⟨0⟩ (.timeTravel #[] #[susp1A])
  let ttEventCountMA := (gMADone.events.filter fun e =>
    match e.change with | .rules (.player (.timeTraveled ⟨0⟩ _ _)) => true | _ => false).size
  gMADone.pending == .none &&
  ttEventCountMA == 3 &&
  gMADone.stack.size == 1

#guard
  -- (f) *Rotating Fireplace* + *Time Beetle* + *All of History, All at Once* (Storm) + Optional If-You-Do
  let gRf0 := ttEveryColor ttMain ⟨0⟩ 10
  let gRf1 := addToHand gRf0 ttRotatingFireplace ⟨0⟩
  let gRfPlay := ttPassAll (mustApply (mustApply gRf1 ⟨0⟩ (.cast (handCardNamed gRf1 ⟨0⟩ "Rotating Fireplace").id)) ⟨0⟩ .pay)
  let rfObj := (gRfPlay.permanentsOf ⟨0⟩).find? (·.printed.name == "Rotating Fireplace") |>.get!
  -- Untap Rotating Fireplace, activate {4}, {T}: Time travel and add a time counter to itself (1 -> 2)
  let gRfUntap := gRfPlay.untapPermanent rfObj
  let gRfPrompt := ttPassAll (mustApply (mustApply gRfUntap ⟨0⟩ (.activate rfObj.id 1)) ⟨0⟩ .pay)
  let gRfDone := mustApply gRfPrompt ⟨0⟩ (.timeTravel #[rfObj.id] #[])
  -- Untap again and tap for mana -> produces {C}{C} (2 colorless mana!)
  let gRfUntap2 := gRfDone.untapPermanent (gRfDone.object! rfObj.id)
  let poolBefore := (gRfUntap2.player ⟨0⟩).manaPool.total
  let gRfMana := mustApply gRfUntap2 ⟨0⟩ (.activateManaAbility rfObj.id 0 #[.colorless, .colorless])
  let rotatingFireplaceOk :=
    rfObj.status.tapped && rfObj.status.time == 1 &&
    (gRfDone.object! rfObj.id).status.time == 2 &&
    (gRfMana.player ⟨0⟩).manaPool.total == poolBefore + 2
  -- Storm (*All of History, All at Once*) after 1 prior spell -> 2 time travels!
  let gSt0 := ttEveryColor ttMain ⟨0⟩ 10
  let (gSt0, stPerm) := ttAddPerm gSt0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let gSt1 := addToHand (addToHand gSt0 ttZero ⟨0⟩) ttAllOfHistory ⟨0⟩
  let gStAfter1 := ttPassAll (mustApply (mustApply gSt1 ⟨0⟩ (.cast (handCardNamed gSt1 ⟨0⟩ "Time Travel Zero Test").id)) ⟨0⟩ .pay)
  let gStCast2 := mustApply (mustApply gStAfter1 ⟨0⟩ (.cast (handCardNamed gStAfter1 ⟨0⟩ "All of History, All at Once").id)) ⟨0⟩ .pay
  let gStP1 := ttPassAll gStCast2
  let gStP2 := ttPassAll (mustApply gStP1 ⟨0⟩ (.timeTravel #[stPerm] #[]))
  let gStDone := ttPassAll (mustApply gStP2 ⟨0⟩ (.timeTravel #[stPerm] #[]))
  let stormOk :=
    gStP1.pending == .chooseTimeTravel ⟨0⟩ 1 &&
    gStP2.pending == .chooseTimeTravel ⟨0⟩ 1 &&
    gStDone.pending == .none &&
    (gStDone.object! stPerm).status.time == 4
  -- Optional `"You may time travel. If you do, draw a card."` + Proliferate separation
  let gOpt0 := ttEveryColor ttMain ⟨0⟩ 10
  let (gOpt0, optPerm) := ttAddPerm gOpt0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let (gOpt0, _) := ttAddPerm gOpt0 ttWatcherYou ⟨0⟩ ⟨0⟩
  let gOpt1 := addToHand gOpt0 ttMayIfYouDo ⟨0⟩
  let gOptPrompt := ttPassAll (mustApply (mustApply gOpt1 ⟨0⟩ (.cast (handCardNamed gOpt1 ⟨0⟩ "Time Travel May Test").id)) ⟨0⟩ .pay)
  let gOptDecl := ttPassAll (mustApply gOptPrompt ⟨0⟩ .decline)
  let gOptAcc := ttPassAll (mustApply (mustApply gOptPrompt ⟨0⟩ .accept) ⟨0⟩ (.timeTravel #[optPerm] #[]))
  -- Proliferate does NOT trigger "Whenever you time travel"
  let gProl1 := addToHand gOpt0 ttProliferateSpell ⟨0⟩
  let gProlPrompt := ttPassAll (mustApply (mustApply gProl1 ⟨0⟩ (.cast (handCardNamed gProl1 ⟨0⟩ "Proliferate Only Test").id)) ⟨0⟩ .pay)
  let gProlDone := ttPassAll (mustApply gProlPrompt ⟨0⟩ (.targets #[.permanent optPerm]))
  let optAndSepOk :=
    (gOptDecl.player ⟨0⟩).hand.size == 0 &&
    !GameEvent.timeTraveledThisTurn gOptDecl.events gOptDecl.turnNumber ⟨0⟩ &&
    -- 1 from "If you do, draw a card." + 1 from "Whenever you time travel, draw a card."
    (gOptAcc.player ⟨0⟩).hand.size == 2 &&
    (gOptAcc.object! optPerm).status.time == 3 &&
    (gProlDone.object! optPerm).status.time == 3 &&
    (gProlDone.player ⟨0⟩).hand.size == 0 &&
    !GameEvent.timeTraveledThisTurn gProlDone.events gProlDone.turnNumber ⟨0⟩
  -- *The Parting of the Ways* Ch. II pattern (`"Time travel, then time travel."`):
  -- two sequential Time Travel instructions in one spell, each emitting its own prompt & event
  let gThen0 := ttEveryColor ttMain ⟨0⟩ 10
  let (gThen0, thenPerm) := ttAddPerm gThen0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let gThen1 := addToHand gThen0 ttTwiceThen ⟨0⟩
  let gThenP1 := ttPassAll (mustApply (mustApply gThen1 ⟨0⟩ (.cast (handCardNamed gThen1 ⟨0⟩ "Parting Ch2 Test").id)) ⟨0⟩ .pay)
  let gThenP2 := mustApply gThenP1 ⟨0⟩ (.timeTravel #[thenPerm] #[])
  let gThenDone := mustApply gThenP2 ⟨0⟩ (.timeTravel #[thenPerm] #[])
  let twiceThenOk :=
    gThenP1.pending == .chooseTimeTravel ⟨0⟩ 1 &&
    gThenP2.pending == .chooseTimeTravel ⟨0⟩ 1 &&
    gThenDone.pending == Pending.none &&
    (gThenDone.object! thenPerm).status.time == 4
  -- *Time Beetle* combat damage trigger (`Parallel Universe — Whenever this creature deals combat damage to a player, time travel.`)
  let gBeetlePre := ttMain
  let apB := gBeetlePre.activePlayer
  let oppB := gBeetlePre.opponent apB
  let (gBeetlePre, beetleId) := ttAddPerm gBeetlePre ttTimeBeetle apB apB (timeCounters := 1) (summoningSick := false)
  let gBeetle0 := skipToPending gBeetlePre .declareAttackers 40
  let gBeetle1 := mustApply gBeetle0 apB (.declareAttackers #[beetleId])
  let gBeetleBlk := skipToPending gBeetle1 .declareBlockers 20
  let gBeetle2 := skipToPending (mustApply gBeetleBlk oppB (.declareBlockers #[])) (.chooseTimeTravel apB 1) 20
  let gBeetleDone := ttPassAll (mustApply gBeetle2 apB (.timeTravel #[beetleId] #[]))
  let timeBeetleOk :=
    gBeetle2.pending == .chooseTimeTravel apB 1 &&
    gBeetleDone.pending == Pending.none &&
    (gBeetleDone.object! beetleId).status.time == 2
  rotatingFireplaceOk && stormOk && optAndSepOk && twiceThenOk && timeBeetleOk

#guard
  -- (g) Counter replacements & prohibitions:
  --     (i) Doubling Season: +2 on battlefield permanent, +1 on suspended card in exile!
  let gDs0 := ttEveryColor ttMain ⟨0⟩ 10
  let (gDs0, _) := ttAddPerm gDs0 ttDoublingSeason ⟨0⟩ ⟨0⟩
  let (gDs0, dsPerm) := ttAddPerm gDs0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let (gDs0, dsSusp) := ttAddExileCard gDs0 ttSuspendCreature ⟨0⟩ (timeCounters := 2)
  let gDs1 := addToHand gDs0 ttWibbly ⟨0⟩
  let gDsPrompt := ttPassAll (mustApply (mustApply gDs1 ⟨0⟩ (.cast (handCardNamed gDs1 ⟨0⟩ "Wibbly-wobbly, Timey-wimey").id)) ⟨0⟩ .pay)
  let gDsDone := mustApply gDsPrompt ⟨0⟩ (.timeTravel #[dsPerm, dsSusp] #[])
  let doublingSeasonOk :=
    gDsDone.pending == .none &&
    (gDsDone.object! dsPerm).status.time == 4 &&
    (gDsDone.object! dsSusp).status.time == 3
  --     (ii) Doubling Season + Extra Counter Talent: interactive CR 616.1e pause mid-batch!
  let (gRepl0, _) := ttAddPerm gDs0 ttPlusOneCounterRepl ⟨0⟩ ⟨0⟩
  let (gRepl0, dsPerm2) := ttAddPerm gRepl0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let gRepl1 := addToHand gRepl0 ttWibbly ⟨0⟩
  let gReplPrompt := ttPassAll (mustApply (mustApply gRepl1 ⟨0⟩ (.cast (handCardNamed gRepl1 ⟨0⟩ "Wibbly-wobbly, Timey-wimey").id)) ⟨0⟩ .pay)
  let gReplChoice := mustApply gReplPrompt ⟨0⟩ (.timeTravel #[dsPerm] #[dsPerm2])
  let (replOrderAOk, replOrderBOk, gReplFinal) :=
    match gReplChoice.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      if choices.size == 2 then
        -- Find multiply vs extra replacement IDs
        let multId? := choices.find? (fun (r : ReplacementId) => r.kind == ReplacementEffectKind.multiplyCountersPut)
        let extraId? := choices.find? (fun (r : ReplacementId) => r.kind == ReplacementEffectKind.extraCounterOnPermanents)
        match multId?, extraId? with
        | some mId, some eId =>
          -- Choose multiply first (1*2 + 1 = 3 counters added -> 2+3 = 5)
          let gA := mustApply gReplChoice ⟨0⟩ (.chooseReplacement mId)
          -- Choose extra first ((1+1)*2 = 4 counters added -> 2+4 = 6)
          let gB := mustApply gReplChoice ⟨0⟩ (.chooseReplacement eId)
          (gA.pending == Pending.none && (gA.object! dsPerm).status.time == 5 &&
             (gA.object! dsPerm2).status.time == 1 && (gA.player ⟨0⟩).hand.size == 1,
           gB.pending == Pending.none && (gB.object! dsPerm).status.time == 6 &&
             (gB.object! dsPerm2).status.time == 1 && (gB.player ⟨0⟩).hand.size == 1,
           gB)
        | _, _ => (false, false, gReplChoice)
      else (false, false, gReplChoice)
    | _ => (false, false, gReplChoice)
  --     (ii-b) Multi-round (`remaining = 2`) with CR 616.1e non-commuting replacement pause on
  --            Round 1 AND two `addIds` + one `removeId`, exercising the full trampoline chain:
  --            `putCountersDeferredLog` -> `chooseReplacement` -> `.finishTimeTravelLoop`
  --            -> `.closeBatch` -> `.continueTimeTravel` (Round 2)!
  let gMrRepl0 := ttEveryColor ttMain ⟨0⟩ 10
  let (gMrRepl0, _) := ttAddPerm gMrRepl0 ttDoublingSeason ⟨0⟩ ⟨0⟩
  let (gMrRepl0, _) := ttAddPerm gMrRepl0 ttPlusOneCounterRepl ⟨0⟩ ⟨0⟩
  let (gMrRepl0, mrA) := ttAddPerm gMrRepl0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let (gMrRepl0, mrB) := ttAddPerm gMrRepl0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let (gMrRepl0, mrC) := ttAddPerm gMrRepl0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 3)
  let gMrRepl1 := addToHand gMrRepl0 ttTwice ⟨0⟩
  let gMrPrompt1 := ttPassAll (mustApply (mustApply gMrRepl1 ⟨0⟩ (.cast (handCardNamed gMrRepl1 ⟨0⟩ "Time Travel Twice Test").id)) ⟨0⟩ .pay)
  -- Round 1: add to both mrA and mrB, remove from mrC -> pauses on replacement for mrA first
  let gMrChoiceA := mustApply gMrPrompt1 ⟨0⟩ (.timeTravel #[mrA, mrB] #[mrC])
  let multiRoundReplOk :=
    match gMrChoiceA.pending with
    | .chooseReplacement p opts =>
      if p == ⟨0⟩ && opts.size == 2 then
        let gMrChoiceB := mustApply gMrChoiceA ⟨0⟩ (.chooseReplacement opts[0]!)
        -- After mrA's replacement finishes, `.finishTimeTravelLoop` resumes and pauses for mrB!
        match gMrChoiceB.pending with
        | .chooseReplacement p2 opts2 =>
          if p2 == ⟨0⟩ && opts2.size == 2 then
            let gMrPrompt2 := mustApply gMrChoiceB ⟨0⟩ (.chooseReplacement opts2[0]!)
            -- After mrB finishes, mrC loses 1 counter (3->2), batch closes, and Round 2 opens!
            if gMrPrompt2.pending == .chooseTimeTravel ⟨0⟩ 1 &&
               (gMrPrompt2.object! mrC).status.time == 2 then
              -- Round 2: remove 1 from mrC (2->1) and finish cleanly
              let gMrDone := mustApply gMrPrompt2 ⟨0⟩ (.timeTravel #[] #[mrC])
              gMrDone.pending == Pending.none &&
              ((gMrDone.object! mrA).status.time == 5 || (gMrDone.object! mrA).status.time == 6) &&
              ((gMrDone.object! mrB).status.time == 5 || (gMrDone.object! mrB).status.time == 6) &&
              (gMrDone.object! mrC).status.time == 1 &&
              gMrRepl1.replayEvents (gMrDone.events.extract gMrRepl1.events.size gMrDone.events.size) == gMrDone
            else false
          else false
        | _ => false
      else false
    | _ => false
  --     (iii) Solemnity (CR 101.2 / 608.2d): blocks add on battlefield permanent, allows remove,
  --           AND allows add on suspended card in exile!
  let gSol0 := ttEveryColor ttMain ⟨0⟩ 10
  let (gSol0, _) := ttAddPerm gSol0 ttSolemnity ⟨1⟩ ⟨1⟩
  let (gSol0, solPerm) := ttAddPerm gSol0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let (gSol0, solSusp) := ttAddExileCard gSol0 ttSuspendCreature ⟨0⟩ (timeCounters := 2)
  let gSol1 := addToHand gSol0 ttWibbly ⟨0⟩
  let gSolPrompt := ttPassAll (mustApply (mustApply gSol1 ⟨0⟩ (.cast (handCardNamed gSol1 ⟨0⟩ "Wibbly-wobbly, Timey-wimey").id)) ⟨0⟩ .pay)
  let solRejectsPermAdd := !(gSolPrompt.apply ⟨0⟩ (.timeTravel #[solPerm] #[])).isOk
  let gSolDone := mustApply gSolPrompt ⟨0⟩ (.timeTravel #[solSusp] #[solPerm])
  let solemnityOk :=
    solRejectsPermAdd &&
    gSolDone.pending == Pending.none &&
    (gSolDone.object! solPerm).status.time == 1 &&
    (gSolDone.object! solSusp).status.time == 3
  --     (iv) cantRemoveCounterFrom (CR 101.2 / 608.2d): blocks remove, allows add;
  --          both Solemnity + cantRemoveCounterFrom on sole permanent -> auto-completes without stalling!
  let gCr0 := ttEveryColor ttMain ⟨0⟩ 10
  let (gCr0, _) := ttAddPerm gCr0 ttCantRemoveCounters ⟨0⟩ ⟨0⟩
  let (gCr0, crPerm) := ttAddPerm gCr0 ttPlainCreature ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let gCr1 := addToHand gCr0 ttWibbly ⟨0⟩
  let gCrPrompt := ttPassAll (mustApply (mustApply gCr1 ⟨0⟩ (.cast (handCardNamed gCr1 ⟨0⟩ "Wibbly-wobbly, Timey-wimey").id)) ⟨0⟩ .pay)
  let crRejectsRem := !(gCrPrompt.apply ⟨0⟩ (.timeTravel #[] #[crPerm])).isOk
  let gCrDone := mustApply gCrPrompt ⟨0⟩ (.timeTravel #[crPerm] #[])
  let (gBoth0, _) := ttAddPerm gCr0 ttSolemnity ⟨1⟩ ⟨1⟩
  let gBoth1 := addToHand gBoth0 ttWibbly ⟨0⟩
  let gBothDone := ttPassAll (mustApply (mustApply gBoth1 ⟨0⟩ (.cast (handCardNamed gBoth1 ⟨0⟩ "Wibbly-wobbly, Timey-wimey").id)) ⟨0⟩ .pay)
  let cantRemoveOk :=
    crRejectsRem &&
    (gCrDone.object! crPerm).status.time == 3 &&
    gBothDone.pending == Pending.none &&
    (gBothDone.object! crPerm).status.time == 2 &&
    (gBothDone.player ⟨0⟩).hand.size == 1
  -- Replay determinism check on the CR 616.1e replacement-paused Time Travel sequence!
  let replReplayOk :=
    gRepl1.replayEvents (gReplFinal.events.extract gRepl1.events.size gReplFinal.events.size) == gReplFinal
  doublingSeasonOk && replOrderAOk && replOrderBOk && multiRoundReplOk &&
  solemnityOk && cantRemoveOk && replReplayOk

/-! ### 4. Multiplayer (3-Player FFA, APNAP, 2HG, CR 800.4a), CR 724.5 Control, Agent, & Replay -/

#guard
  -- (a) 3-player FFA APNAP `"Each player time travels."` (CR 101.4)
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let g3p0 := ttEveryColor g3p0 ap3 10
  let opp1 := (g3p0.livingOpponents ap3)[0]!.id
  let opp2 := (g3p0.livingOpponents ap3)[1]!.id
  let (g3p0, pAp) := ttAddPerm g3p0 ttPlainCreature ap3 ap3 (timeCounters := 2)
  let (g3p0, pO1) := ttAddPerm g3p0 ttPlainCreature opp1 opp1 (timeCounters := 2)
  let (g3p0, pO2) := ttAddPerm g3p0 ttPlainCreature opp2 opp2 (timeCounters := 2)
  let (g3p0, _) := ttAddPerm g3p0 ttWatcherOpp ap3 ap3
  let lifeBefore := (g3p0.player ap3).life
  let g3p1 := addToHand g3p0 ttEachPlayer ap3
  let g3Step1 := ttPassAll (mustApply (mustApply g3p1 ap3 (.cast (handCardNamed g3p1 ap3 "Time Travel Each Player Test").id)) ap3 .pay)
  let g3Step2 := mustApply g3Step1 ap3 (.timeTravel #[pAp] #[])
  let g3Step3 := mustApply g3Step2 opp1 (.timeTravel #[] #[pO1])
  let g3AfterO2 := mustApply g3Step3 opp2 (.timeTravel #[pO2] #[])
  -- Both opponents' time travels queued `ttWatcherOpp` for `ap3` (CR 603.3b)
  let g3Stacked :=
    if g3AfterO2.pending == .chooseTriggerToStack ap3 then
      mustApply g3AfterO2 ap3 (.stackTriggers #[0, 1])
    else g3AfterO2
  let g3Done := ttPassAll g3Stacked
  let apnapOk :=
    g3Step1.pending == .chooseTimeTravel ap3 1 &&
    g3Step2.pending == .chooseTimeTravel opp1 1 &&
    g3Step3.pending == .chooseTimeTravel opp2 1 &&
    g3AfterO2.pending == .chooseTriggerToStack ap3 &&
    g3Done.pending == .none &&
    (g3Done.object! pAp).status.time == 3 &&
    (g3Done.object! pO1).status.time == 1 &&
    (g3Done.object! pO2).status.time == 3 &&
    -- Watcher triggered for both opponents (+4 life)
    (g3Done.player ap3).life == lifeBefore + 4 &&
    GameEvent.timeTraveledThisTurn g3Done.events g3Done.turnNumber ap3 &&
    GameEvent.timeTraveledThisTurn g3Done.events g3Done.turnNumber opp1 &&
    GameEvent.timeTraveledThisTurn g3Done.events g3Done.turnNumber opp2
  -- (b) CR 800.4a actor departure during `Pending.chooseTimeTravel` inside `"Each player time travels."`
  --     When opp1 concedes mid-prompt, opp2 STILL gets to time travel!
  let gLeaveActor := mustApply g3Step2 opp1 .concede
  let leaveActorOk :=
    gLeaveActor.pending == .chooseTimeTravel opp2 1 &&
    (let gAfterO2 := ttPassAll (mustApply gLeaveActor opp2 (.timeTravel #[pO2] #[]))
     gAfterO2.pending == .none && (gAfterO2.object! pO2).status.time == 3)
  -- (c) CR 800.4a non-actor departure removing the last controlled opponent permanent with time counters
  let g3Stolen0 := skipTo miniThreePlayer .precombatMain 40
  let apS := g3Stolen0.activePlayer
  let g3Stolen0 := ttEveryColor g3Stolen0 apS 10
  let oppS1 := (g3Stolen0.livingOpponents apS)[0]!.id
  let (g3Stolen0, stolenId) := ttAddPerm g3Stolen0 ttPlainCreature oppS1 oppS1 (timeCounters := 2)
  let g3Stolen0 := g3Stolen0.createEffect (.control stolenId apS)
  let g3Stolen1 := addToHand g3Stolen0 ttWibbly apS
  let g3StolenPrompt := ttPassAll (mustApply (mustApply g3Stolen1 apS (.cast (handCardNamed g3Stolen1 apS "Wibbly-wobbly, Timey-wimey").id)) apS .pay)
  let g3StolenAfterLeave := mustApply g3StolenPrompt oppS1 .concede
  let leaveNonActorOk :=
    g3StolenPrompt.pending == .chooseTimeTravel apS 1 &&
    g3StolenAfterLeave.pending == .none && !g3StolenAfterLeave.over &&
    -- Auto-completed time travel and drew the card from Wibbly-wobbly!
    (g3StolenAfterLeave.player apS).hand.size == (g3StolenPrompt.player apS).hand.size + 1
  -- (d) Two-Headed Giant (CR 810.5): teammate's permanents & suspended cards are NOT eligible!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := ((g2h0.teamMembers p0).filter (· != p0))[0]!
  let (g2h0, ownPerm2h) := ttAddPerm g2h0 ttPlainCreature p0 p0 (timeCounters := 2)
  let (g2h0, matePerm2h) := ttAddPerm g2h0 ttPlainCreature mate mate (timeCounters := 2)
  let (g2h0, mateSusp2h) := ttAddExileCard g2h0 ttSuspendCreature mate (timeCounters := 2)
  let g2hElig := g2h0.timeTravelEligibleIds p0
  let twoHgOk :=
    g2hElig.contains ownPerm2h &&
    !g2hElig.contains matePerm2h &&
    !g2hElig.contains mateSusp2h
  -- (e) CR 724.5 player control (*Mindslaver*): P0 controls P1 during P1's time travel
  let gCtrl0 := ttEveryColor ttMain ⟨0⟩ 6
  let (gCtrl0, p1Perm) := ttAddPerm gCtrl0 ttPlainCreature ⟨1⟩ ⟨1⟩ (timeCounters := 2)
  let gCtrl1 := gCtrl0.createEffect (.playerControl ⟨0⟩ ⟨1⟩)
  let gCtrlP := gCtrl1.continueTimeTravel ⟨1⟩ 1 none
  let ctrlOk :=
    gCtrlP.pending == .chooseTimeTravel ⟨1⟩ 1 &&
    gCtrlP.actor == some ⟨0⟩ &&
    !(gCtrlP.apply ⟨1⟩ (.timeTravel #[p1Perm] #[])).isOk &&
    (let gCtrlDone := mustApply gCtrlP ⟨0⟩ (.timeTravel #[p1Perm] #[])
     gCtrlDone.pending == .none && (gCtrlDone.object! p1Perm).status.time == 3)
  -- (f) `Agent.choose` handling `Pending.chooseTimeTravel` (including Solemnity!)
  let gAg0 := ttEveryColor ttMain ⟨0⟩ 6
  let (gAg0, agVan) := ttAddPerm gAg0 ttVanishingCreature ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let (gAg0, agImp) := ttAddPerm gAg0 ttImpendingOverlord ⟨0⟩ ⟨0⟩ (timeCounters := 2)
  let gAg0 := gAg0.createEffect (.notACreature agImp)
  let (gAg0, agSusp) := ttAddExileCard gAg0 ttSuspendCreature ⟨0⟩ (timeCounters := 2)
  let gAgP := gAg0.continueTimeTravel ⟨0⟩ 1 none
  let agentNormalOk :=
    match Agent.choose gAgP ⟨0⟩ with
    | some act =>
      let gAgDone := mustApply gAgP ⟨0⟩ act
      gAgDone.pending == .none &&
      (gAgDone.object! agVan).status.time == 3 &&
      (gAgDone.object! agImp).status.time == 1 &&
      (gAgDone.object! agSusp).status.time == 1
    | none => false
  -- Under Solemnity, Agent.choose still produces a strictly legal action (skips adding to Vanishing)!
  let (gAgSol0, _) := ttAddPerm gAg0 ttSolemnity ⟨1⟩ ⟨1⟩
  let gAgSolP := gAgSol0.continueTimeTravel ⟨0⟩ 1 none
  let agentSolemnityOk :=
    match Agent.choose gAgSolP ⟨0⟩ with
    | some act =>
      match gAgSolP.apply ⟨0⟩ act with
      | .ok gDone =>
        gDone.pending == .none &&
        (gDone.object! agVan).status.time == 2 &&
        (gDone.object! agImp).status.time == 1 &&
        (gDone.object! agSusp).status.time == 1
      | .error _ => false
    | none => false
  -- (g) `Game.replayEvents` determinism across full 3-player FFA APNAP Time Travel sequence
  let replay3pOk :=
    g3p1.replayEvents (g3Done.events.extract g3p1.events.size g3Done.events.size) == g3Done
  apnapOk && leaveActorOk && leaveNonActorOk && twoHgOk && ctrlOk &&
  agentNormalOk && agentSolemnityOk && replay3pOk

end Mtg.Engine.Tests.TimeTravel
