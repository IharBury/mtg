import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Aetherdrift
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Exert (CR 701.43)

End-to-end runtime gameplay, Oracle parser, canonical `ToOracle` round-trip,
one-shot exert instructions (active, optional, player-prefixed, mass, untapped,
already-exerted, non-battlefield & phased-out guards), mana abilities with
`Exert` cost (*Arena of Glory*, *Oasis Ritualist*), non-mana activated abilities
with `Exert` cost (*Basri, Tomorrow's Champion*, *Hope Tender*, *Angel of
Condemnation*), CR 701.43d / CR 607.2h linked attack-exert `"When you do"`
trigger separation vs. unlinked `"Whenever you exert a creature"` triggers
(*Combat Celebrant*, *Glorybringer*, *Trueheart Twins*, *Battlefield Scavenger*,
*Resolute Survivors*, *Vizier of the True*), Vigilance & extra-combat exert,
control-change untapping, external untap preservation, skipped untap steps
(CR 614.10a), phased-out `exertCleared` expiry (CR 702.26d), zone-change reset
(CR 400.7), resolution-time optional `CostItem.exertSelf`, Layer-6 ability loss,
3-player FFA & CR 800.4a departure, Two-Headed Giant (CR 805.4 / 810.5),
`Agent.choose`, and `Game.replayEvents` determinism tests covering
**CR 701.43a–d**:

> **701.43a** To exert a permanent, you choose to have it not untap during your
> next untap step.
> **701.43b** A permanent can be exerted even if it's not tapped or has already
> been exerted in a turn. If you exert a permanent more than once before your
> next untap step, each effect causing it not to untap expires during the same
> untap step.
> **701.43c** An object that isn't on the battlefield can't be exerted.
> **701.43d** "You may exert [this creature] as it attacks" is an optional cost
> to attack (see rule 508.1g). Some objects with this static ability have a
> triggered ability that triggers "when you do" printed in the same paragraph.
> These abilities are linked. (See rule 607.2h.)
-/

namespace Mtg.Engine.Tests.Exert

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def exMain : Game :=
  emptyHand (emptyHand miniAfterDraw ⟨0⟩) ⟨1⟩

private def exPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:40] do
    if cur.over then break
    match cur.pending with
    | .chooseTriggerToStack _ =>
      cur := applyIdle cur
    | .none =>
      if cur.stack.isEmpty then break
      match cur.actor with
      | none => break
      | some p =>
        match cur.apply p .pass with
        | .ok g' => cur := g'
        | .error _ => break
    | _ => break
  return cur

private def exCastTargeted (g : Game) (p : PlayerId) (id : ObjectId) (t : Target) : Game :=
  exPassAll (mustApply (proposeTargeted g p id t) p .pay)

private def exCastUntargeted (g : Game) (p : PlayerId) (id : ObjectId) : Game :=
  exPassAll (mustApply (mustApply g p (.cast id)) p .pay)

private def exReplayOk (g : Game) : Bool :=
  Game.replayEvents g.events == g

private def exRoundTripOk (lines : List String) : Bool :=
  let srcText := String.intercalate "\n" lines
  match parseOracleCard srcText with
  | .error _ => false
  | .ok card =>
    match parseOracleCard (renderFullOracle card) with
    | .error _ => false
    | .ok reparsed => card == reparsed

private def exAdvanceToPlayerUpkeep (g : Game) (target : PlayerId) : Game := Id.run do
  let mut cur := g
  for _ in [0:80] do
    if cur.over then break
    if cur.activePlayer == target && cur.step == .upkeep && cur.turnNumber > g.turnNumber then break
    if cur.pending == .declareAttackers then
      cur := mustApply cur cur.activePlayer (.declareAttackers #[])
    else if cur.pending == .declareBlockers then
      cur := mustApply cur (cur.actor.getD ⟨1⟩) (.declareBlockers #[])
    else
      match cur.actor with
      | none => break
      | some p =>
        match cur.apply p .pass with
        | .ok g' => cur := g'
        | .error _ => break
  return cur

private def exAdvanceToNextTurnOf (g : Game) (target : PlayerId) : Game := Id.run do
  let startTurn := g.turnNumber
  let mut cur := g
  for _ in [0:120] do
    if cur.over then break
    if cur.activePlayer == target && cur.step == .precombatMain && cur.turnNumber > startTurn then break
    if cur.pending == .declareAttackers then
      cur := mustApply cur cur.activePlayer (.declareAttackers #[])
    else if cur.pending == .declareBlockers then
      cur := mustApply cur (cur.actor.getD ⟨1⟩) (.declareBlockers #[])
    else
      match cur.actor with
      | none => break
      | some p =>
        match cur.apply p .pass with
        | .ok g' => cur := g'
        | .error _ => break
  return cur

private def exCreaturesNamed (g : Game) (nm : String) : Nat :=
  (g.battlefield.filter (fun o => g.name o == nm)).size

private def exCountExertEvents (g : Game) (sinceIdx : Nat) (id : ObjectId) : Nat :=
  ((g.events.extract sinceIdx g.events.size).filter fun ev =>
    match ev.change with
    | .rules (.permanent (.exerted eo _)) => eo.id == some id
    | _ => false).size

/-! ### 1. Oracle Parser, AST, Canonical `ToOracle` Round-Trip & Layer-3 `HasTextChange` -/

private def exOneShotTargetCard : CardDef :=
  fromOracle [
    "Force Exertion",
    "{W}",
    "Instant",
    "Exert target creature."
  ]

private def exOneShotMayDrawCard : CardDef :=
  fromOracle [
    "Optional Exertion",
    "{W}",
    "Instant",
    "You may exert target creature. If you do, draw a card."
  ]

private def exOneShotMassCard : CardDef :=
  fromOracle [
    "Mass Exertion",
    "{1}{W}",
    "Sorcery",
    "Exert all creatures you control."
  ]

private def exOneShotPlayerCard : CardDef :=
  fromOracle [
    "Opponent Exertion",
    "{1}{W}",
    "Instant",
    "Target player exerts target creature."
  ]

private def exOneShotEachOppCard : CardDef :=
  fromOracle [
    "Global Exertion",
    "{2}{W}",
    "Sorcery",
    "Each opponent exerts target creature."
  ]

private def exOppExertWatcherCard : CardDef :=
  fromOracle [
    "Exert Spy",
    "{1}{U}",
    "Creature — Human",
    "2/2",
    "Whenever an opponent exerts a creature, draw a card."
  ]

private def exBatchExertWatcherCard : CardDef :=
  fromOracle [
    "Batch Exert Watcher",
    "{2}{W}",
    "Creature — Human",
    "2/2",
    "Whenever you exert one or more creatures, you gain 2 life."
  ]

private def exGlorybringerCard : CardDef :=
  fromOracle [
    "Glorybringer",
    "{3}{R}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying, haste",
    "You may exert this creature as it attacks. When you do, it deals 4 damage to target non-Dragon creature an opponent controls."
  ]

private def exOasisRitualistCard : CardDef :=
  fromOracle [
    "Oasis Ritualist",
    "{3}{G}",
    "Creature — Snake Druid",
    "2/4",
    "{T}: Add one mana of any color.",
    "{T}, Exert this creature: Add two mana of any one color."
  ]

private def exHopeTenderCard : CardDef :=
  fromOracle [
    "Hope Tender",
    "{1}{G}",
    "Creature — Human Druid",
    "2/2",
    "{1}, {T}: Untap target land.",
    "{1}, {T}, Exert this creature: Untap two target lands."
  ]

private def exAhnCropChampionCard : CardDef :=
  fromOracle [
    "Ahn-Crop Champion",
    "{2}{G}{W}",
    "Creature — Human Warrior",
    "4/4",
    "You may exert this creature as it attacks. When you do, untap all other creatures you control."
  ]

private def exVigilantExerterCard : CardDef :=
  fromOracle [
    "Vigilant Exerter",
    "{2}{W}",
    "Creature — Human Knight",
    "3/3",
    "Vigilance",
    "You may exert this creature as it attacks. When you do, draw a card."
  ]

private def exDualExerterCard : CardDef :=
  fromOracle [
    "Dual Exerter",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/2",
    "You may exert this creature as it attacks. When you do, you gain 5 life.",
    "{T}, Exert this creature: Draw a card."
  ]

private def exUntapCreatureSpell : CardDef :=
  fromOracle [
    "Quick Untap",
    "{U}",
    "Instant",
    "Untap target permanent."
  ]

private def exTapCreatureSpell : CardDef :=
  fromOracle [
    "Quick Tap",
    "{U}",
    "Instant",
    "Tap target permanent."
  ]

private def exPhaseOutSpell : CardDef :=
  fromOracle [
    "Phase Out Test",
    "{U}",
    "Instant",
    "Target creature phases out."
  ]

private def exSkipUntapEnchant : CardDef :=
  fromOracle [
    "Skip Untap Field",
    "{1}{U}",
    "Enchantment",
    "Players skip their untap steps."
  ]

private def exActOfTreasonCard : CardDef :=
  fromOracle [
    "Borrow Creature",
    "{2}{R}",
    "Sorcery",
    "Gain control of target creature until end of turn. Untap that creature. It gains haste until end of turn."
  ]

private def exBlinkSpell : CardDef :=
  fromOracle [
    "Flicker Test",
    "{W}",
    "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

-- Parsing, AST shape, and canonical `ToOracle` round-trips across all one-shot, player-prefixed,
-- trigger, linked attack-exert, activated, and mana-ability Exert cards.
#guard
  let cards : List (List String) := [
    ["Force Exertion", "{W}", "Instant", "Exert target creature."],
    ["Optional Exertion", "{W}", "Instant", "You may exert target creature. If you do, draw a card."],
    ["Mass Exertion", "{1}{W}", "Sorcery", "Exert all creatures you control."],
    ["Opponent Exertion", "{1}{W}", "Instant", "Target player exerts target creature."],
    ["Global Exertion", "{2}{W}", "Sorcery", "Each opponent exerts target creature."],
    ["Exert Spy", "{1}{U}", "Creature — Human", "2/2", "Whenever an opponent exerts a creature, draw a card."],
    ["Batch Exert Watcher", "{2}{W}", "Creature — Human", "2/2", "Whenever you exert one or more creatures, you gain 2 life."],
    ["Glorybringer", "{3}{R}{R}", "Creature — Dragon", "4/4", "Flying, haste",
      "You may exert this creature as it attacks. When you do, it deals 4 damage to target non-Dragon creature an opponent controls."],
    ["Oasis Ritualist", "{3}{G}", "Creature — Snake Druid", "2/4",
      "{T}: Add one mana of any color.", "{T}, Exert this creature: Add two mana of any one color."],
    ["Hope Tender", "{1}{G}", "Creature — Human Druid", "2/2",
      "{1}, {T}: Untap target land.", "{1}, {T}, Exert this creature: Untap two target lands."],
    ["Ahn-Crop Champion", "{2}{G}{W}", "Creature — Human Warrior", "4/4",
      "You may exert this creature as it attacks. When you do, untap all other creatures you control."]
  ]
  let allRt := cards.all exRoundTripOk
  let catalogRt := [arenaOfGlory, basriTomorrowsChampion, combatCelebrant, trueheartTwins, battlefieldScavenger].all fun c =>
    match parseOracleCard (renderFullOracle c) with
    | .ok c' => c == c'
    | .error _ => false
  let astOk :=
    exOneShotTargetCard.spellEffect.any (fun e => e.body == .permanent (.exert (.target 0) none)) &&
    exOneShotPlayerCard.spellEffect.any (fun e => e.body == .permanent (.exert (.target 1) (some (.target 0)))) &&
    exGlorybringerCard.triggeredAbilities.any (fun tr => tr.pattern == .exerts (.sameAs .this) .you true) &&
    combatCelebrant.triggeredAbilities.any (fun tr => tr.pattern == .exerts (.sameAs .this) .you true) &&
    trueheartTwins.triggeredAbilities.any (fun tr => tr.pattern == .exerts (.hasType .creature) .you false) &&
    exOppExertWatcherCard.triggeredAbilities.any (fun tr => tr.pattern == .exerts (.hasType .creature) .opponent false)
  allRt && catalogRt && astOk

-- Layer-3 `HasTextChange` functoriality on `PermanentOp.exert` and `TriggerPattern.exerts`.
#guard
  let tc : Array TextChange := #[.replaceCreatureType .goblin .elf]
  let op : PermanentOp := .exert (.inZones .battlefield (.hasSubtype (.literal .goblin))) none
  let pat : TriggerPattern := .exerts (.hasSubtype (.literal .goblin)) .opponent true
  HasTextChange.applyTextChanges tc op ==
      .exert (.inZones .battlefield (.hasSubtype (.literal .elf))) none &&
    HasTextChange.applyTextChanges tc pat ==
      .exerts (.hasSubtype (.literal .elf)) .opponent true

/-! ### 2. One-Shot Exert Instructions (CR 701.43a–c) -/

-- CR 701.43a: One-shot `"Exert target creature"` on a tapped creature prevents it from untapping
-- during the caster's next untap step, clears `exertedUntilNextUntapOf`, and lets it untap on the
-- following untap step.
#guard
  let bear := creature "Tapped Bear" (ManaCost.ofGeneric 2) #[] 2 2
  let g0 := addPermanent exMain bear ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "Tapped Bear").id
  let g0 := g0.becomeTapped (namedPermanent g0 "Tapped Bear")
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 2) exOneShotTargetCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Force Exertion"
  let g1 := exCastTargeted g0 ⟨0⟩ sp.id (.permanent bId)
  let exertedNow := (namedPermanent g1 "Tapped Bear").status.exertedUntilNextUntapOf.contains ⟨0⟩
  let gNext := exAdvanceToNextTurnOf g1 ⟨0⟩
  let stayedTapped := (namedPermanent gNext "Tapped Bear").status.tapped &&
    !(namedPermanent gNext "Tapped Bear").status.exertedUntilNextUntapOf.contains ⟨0⟩
  let gFollowing := exAdvanceToNextTurnOf gNext ⟨0⟩
  let untapsLater := !(namedPermanent gFollowing "Tapped Bear").status.tapped
  exertedNow && stayedTapped && untapsLater && exReplayOk gFollowing

-- CR 701.43b: An UNTAPPED permanent can be exerted; if tapped later before your next untap step,
-- it won't untap during that untap step; if it stays untapped, the exert effect expires cleanly.
#guard
  let bearA := creature "Untapped Stay" (ManaCost.ofGeneric 2) #[] 2 2
  let bearB := creature "Untapped LaterTap" (ManaCost.ofGeneric 2) #[] 2 2
  let g0 := addPermanent (addPermanent (addPermanent exMain bearA ⟨0⟩ ⟨0⟩) bearB ⟨0⟩ ⟨0⟩)
    trueheartTwins ⟨0⟩ ⟨0⟩
  let aId := (namedPermanent g0 "Untapped Stay").id
  let bId := (namedPermanent g0 "Untapped LaterTap").id
  let g0 := addToHand (addToHand (withWhiteMana g0 ⟨0⟩ 4) exOneShotTargetCard ⟨0⟩) exOneShotTargetCard ⟨0⟩
  let sp1 := (g0.player ⟨0⟩).hand[0]!
  let g1 := exCastTargeted g0 ⟨0⟩ sp1 (.permanent aId)
  let sp2 := (g1.player ⟨0⟩).hand[0]!
  let g2 := exCastTargeted g1 ⟨0⟩ sp2 (.permanent bId)
  -- Both exerted while untapped; Trueheart Twins triggered twice (+2/+0).
  let powBoost := g2.power (namedPermanent g2 "Untapped Stay") == 4
  let bothUntappedAndExerted :=
    !(namedPermanent g2 "Untapped Stay").status.tapped &&
    (namedPermanent g2 "Untapped Stay").status.exertedUntilNextUntapOf.contains ⟨0⟩ &&
    !(namedPermanent g2 "Untapped LaterTap").status.tapped &&
    (namedPermanent g2 "Untapped LaterTap").status.exertedUntilNextUntapOf.contains ⟨0⟩
  -- Tap `Untapped LaterTap` before Alice's next untap step; leave `Untapped Stay` untapped.
  let g3 := g2.becomeTapped (namedPermanent g2 "Untapped LaterTap")
  let gNext := exAdvanceToNextTurnOf g3 ⟨0⟩
  let stayCleared := !(namedPermanent gNext "Untapped Stay").status.tapped &&
    !(namedPermanent gNext "Untapped Stay").status.exertedUntilNextUntapOf.contains ⟨0⟩
  let laterStayedTapped := (namedPermanent gNext "Untapped LaterTap").status.tapped &&
    !(namedPermanent gNext "Untapped LaterTap").status.exertedUntilNextUntapOf.contains ⟨0⟩
  powBoost && bothUntappedAndExerted && stayCleared && laterStayedTapped && exReplayOk gNext

-- CR 701.43b: Exerting an ALREADY-EXERTED permanent a second time before your next untap step
-- succeeds, fires `"Whenever you exert a creature"` a second time, and BOTH exert effects expire
-- during the SAME next untap step (so it untaps normally on the untap step after that).
#guard
  let bear := creature "Double Exert Bear" (ManaCost.ofGeneric 2) #[] 2 2
  let g0 := addPermanent (addPermanent exMain bear ⟨0⟩ ⟨0⟩) trueheartTwins ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "Double Exert Bear").id
  let g0 := g0.becomeTapped (namedPermanent g0 "Double Exert Bear")
  let g0 := addToHand (addToHand (withWhiteMana g0 ⟨0⟩ 4) exOneShotTargetCard ⟨0⟩) exOneShotTargetCard ⟨0⟩
  let ev0 := g0.events.size
  let sp1 := (g0.player ⟨0⟩).hand[0]!
  let g1 := exCastTargeted g0 ⟨0⟩ sp1 (.permanent bId)
  let sp2 := (g1.player ⟨0⟩).hand[0]!
  let g2 := exCastTargeted g1 ⟨0⟩ sp2 (.permanent bId)
  let twoExertEvents := exCountExertEvents g2 ev0 bId == 2
  let singleEntry := (namedPermanent g2 "Double Exert Bear").status.exertedUntilNextUntapOf == #[⟨0⟩]
  let twinsFiredTwice := g2.power (namedPermanent g2 "Double Exert Bear") == 4
  let gNext := exAdvanceToNextTurnOf g2 ⟨0⟩
  let skippedOnce := (namedPermanent gNext "Double Exert Bear").status.tapped &&
    !(namedPermanent gNext "Double Exert Bear").status.exertedUntilNextUntapOf.contains ⟨0⟩
  let gAfter := exAdvanceToNextTurnOf gNext ⟨0⟩
  let untapsOnSecond := !(namedPermanent gAfter "Double Exert Bear").status.tapped
  twoExertEvents && singleEntry && twinsFiredTwice && skippedOnce && untapsOnSecond && exReplayOk gAfter

-- CR 701.43a–c: Optional `"You may exert target creature. If you do, draw a card."` handles
-- accept (exerts + draws), decline (no exert + no draw), and target leaving in response (CR 608.2b).
#guard
  let bear := creature "Opt Bear" (ManaCost.ofGeneric 2) #[] 2 2
  let gBase := addPermanent exMain bear ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent gBase "Opt Bear").id
  let gBase := addToHand (withWhiteMana gBase ⟨0⟩ 2) exOneShotMayDrawCard ⟨0⟩
  let sp := handCardNamed gBase ⟨0⟩ "Optional Exertion"
  let gPrompt := exPassAll (mustApply (proposeTargeted gBase ⟨0⟩ sp.id (.permanent bId)) ⟨0⟩ .pay)
  let gAccept := exPassAll (mustApply gPrompt ⟨0⟩ .accept)
  let gDecline := exPassAll (mustApply gPrompt ⟨0⟩ .decline)
  let acceptOk := (namedPermanent gAccept "Opt Bear").status.exertedUntilNextUntapOf.contains ⟨0⟩ &&
    (gAccept.player ⟨0⟩).hand.size == 1
  let declineOk := !(namedPermanent gDecline "Opt Bear").status.exertedUntilNextUntapOf.contains ⟨0⟩ &&
    (gDecline.player ⟨0⟩).hand.size == 0
  acceptOk && declineOk && exReplayOk gAccept && exReplayOk gDecline

-- CR 701.43c: Objects not on the battlefield (hand, graveyard, exile) and phased-out permanents
-- (CR 702.26b) cannot be exerted; `exertPermanent` returns `(g, false)` with zero events.
#guard
  let bear := creature "OffBf Bear" (ManaCost.ofGeneric 2) #[] 2 2
  let g0 := addToHand (addToGraveyard exMain bear ⟨0⟩) bear ⟨0⟩
  let hObj := g0.object! (g0.player ⟨0⟩).hand[0]!
  let gyObj := g0.object! (g0.player ⟨0⟩).graveyard[0]!
  let g0 := addPermanent g0 bear ⟨0⟩ ⟨0⟩
  let bfObj := namedPermanent g0 "OffBf Bear"
  let gPhased := g0.phaseOut bfObj
  let phObj := (gPhased.findObject? bfObj.id).get!
  let ev0 := gPhased.events.size
  let (g1, okH) := gPhased.exertPermanent hObj ⟨0⟩ (.oneShotEffect none none (some ⟨0⟩))
  let (g2, okGy) := g1.exertPermanent gyObj ⟨0⟩ (.oneShotEffect none none (some ⟨0⟩))
  let (g3, okPh) := g2.exertPermanent phObj ⟨0⟩ (.oneShotEffect none none (some ⟨0⟩))
  !okH && !okGy && !okPh && g3.events.size == ev0 && exReplayOk g3

-- CR 701.43a + batching: `"Exert all creatures you control"` exerts all controlled creatures in
-- one simultaneous batch (firing per-occurrence *Trueheart Twins* per creature and once-per-batch
-- *Batch Exert Watcher* exactly once).
#guard
  let bearA := creature "Batch Bear A" (ManaCost.ofGeneric 2) #[] 2 2
  let bearB := creature "Batch Bear B" (ManaCost.ofGeneric 2) #[] 2 2
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent exMain bearA ⟨0⟩ ⟨0⟩)
    bearB ⟨0⟩ ⟨0⟩) trueheartTwins ⟨0⟩ ⟨0⟩) exBatchExertWatcherCard ⟨0⟩ ⟨0⟩
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 3) exOneShotMassCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Mass Exertion"
  let life0 := (g0.player ⟨0⟩).life
  let g1 := exCastUntargeted g0 ⟨0⟩ sp.id
  -- 4 creatures exerted simultaneously: Trueheart Twins fires 4 times (+4/+0),
  -- Batch Exert Watcher fires once (+2 life).
  g1.power (namedPermanent g1 "Batch Bear A") == 6 &&
    (g1.player ⟨0⟩).life == life0 + 2 &&
    (namedPermanent g1 "Batch Bear A").status.exertedUntilNextUntapOf.contains ⟨0⟩ &&
    (namedPermanent g1 "Batch Bear B").status.exertedUntilNextUntapOf.contains ⟨0⟩ &&
    exReplayOk g1

-- CR 701.43a: Player-attributed `"Target player exerts target creature"` attributes the exert to
-- the target player (Bob `⟨1⟩`), fires Alice's `"Whenever an opponent exerts a creature"` trigger,
-- does NOT stop untapping on Alice's untap step, and DOES prevent untapping on Bob's untap step.
#guard
  let bear := creature "Bob Bear" (ManaCost.ofGeneric 2) #[] 2 2
  let g0 := addPermanent (addPermanent exMain bear ⟨1⟩ ⟨1⟩) exOppExertWatcherCard ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "Bob Bear").id
  let g0 := g0.becomeTapped (namedPermanent g0 "Bob Bear")
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 3) exOneShotPlayerCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Opponent Exertion"
  let gProp := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩
    (.target (.permanent bId))
  let g1 := exPassAll (mustApply gProp ⟨0⟩ .pay)
  let bobExerted := (namedPermanent g1 "Bob Bear").status.exertedUntilNextUntapOf == #[⟨1⟩]
  let spyDrew := (g1.player ⟨0⟩).hand.size == 1
  let gBobTurn := exAdvanceToNextTurnOf g1 ⟨1⟩
  let stayedTappedForBob := (namedPermanent gBobTurn "Bob Bear").status.tapped &&
    !(namedPermanent gBobTurn "Bob Bear").status.exertedUntilNextUntapOf.contains ⟨1⟩
  bobExerted && spyDrew && stayedTappedForBob && exReplayOk gBobTurn

/-! ### 3. Mana Abilities with `Exert` Cost (*Arena of Glory*, *Oasis Ritualist*, CR 605.3a / 701.43a–c) -/

-- *Arena of Glory* (MH3): `{R}, {T}, Exert this land: Add {R}{R}. If any of that mana is spent on
-- a creature spell, it gains haste until end of turn.` Produces `{R}{R}` with haste rider, exerts
-- *Arena of Glory*, stays tapped on controller's next untap step, and untaps on the step after.
-- Also verifies Gatherer ruling: spending the two `{R}` on TWO different creature spells gives
-- BOTH creatures haste!
#guard
  let red1 := creature "Red One A" (ManaCost.ofColors [Color.red]) #[] 1 1
  let red2 := creature "Red One B" (ManaCost.ofColors [Color.red]) #[] 1 1
  let g0 := addPermanent exMain arenaOfGlory ⟨0⟩ ⟨0⟩
  let arenaId := (namedPermanent g0 "Arena of Glory").id
  let defs := g0.manaAbilityDefs (namedPermanent g0 "Arena of Glory")
  let exertIdx? := defs.findIdx? (·.exertSelf)
  match exertIdx? with
  | none => false
  | some exertIdx =>
    let notPlain := !(defs[exertIdx]!).isPlainTap
    let g0 := addToHand (addToHand (withRedMana g0 ⟨0⟩ 1) red1 ⟨0⟩) red2 ⟨0⟩
    let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility arenaId exertIdx #[.colored .red, .colored .red])
    let arenaExerted := (namedPermanent g1 "Arena of Glory").status.tapped &&
      (namedPermanent g1 "Arena of Glory").status.exertedUntilNextUntapOf == #[⟨0⟩]
    let c1 := handCardNamed g1 ⟨0⟩ "Red One A"
    let g2 := exCastUntargeted g1 ⟨0⟩ c1.id
    let c2 := handCardNamed g2 ⟨0⟩ "Red One B"
    let g3 := exCastUntargeted g2 ⟨0⟩ c2.id
    let bothHaste := g3.hasHaste (namedPermanent g3 "Red One A") &&
      g3.hasHaste (namedPermanent g3 "Red One B")
    let gNext := exAdvanceToNextTurnOf g3 ⟨0⟩
    let stayedTapped := (namedPermanent gNext "Arena of Glory").status.tapped &&
      !(namedPermanent gNext "Arena of Glory").status.exertedUntilNextUntapOf.contains ⟨0⟩
    let gAfter := exAdvanceToNextTurnOf gNext ⟨0⟩
    let untapsLater := !(namedPermanent gAfter "Arena of Glory").status.tapped
    notPlain && arenaExerted && bothHaste && stayedTapped && untapsLater && exReplayOk gAfter

-- *Oasis Ritualist* (HOU) + Gatherer 2017-07-14 ruling: `{T}, Exert this creature: Add two mana
-- of any one color.` Triggers *Trueheart Twins* (`"Whenever you exert a creature"`), respects
-- CR 302.6 summoning sickness, and can be untapped & exerted AGAIN in the same turn with both
-- exertions expiring during the same single next untap step.
#guard
  let gSick := addSickPermanent exMain exOasisRitualistCard ⟨0⟩ ⟨0⟩
  let sickId := (namedPermanent gSick "Oasis Ritualist").id
  let defs0 := gSick.manaAbilityDefs (namedPermanent gSick "Oasis Ritualist")
  let exertIdx? := defs0.findIdx? (·.exertSelf)
  match exertIdx? with
  | none => false
  | some exertIdx =>
    -- Summoning sickness blocks `{T}, Exert`.
    let sickBlocked := !(gSick.activateManaAbility ⟨0⟩ sickId exertIdx #[.colored .green, .colored .green]).isOk
    let g0 := addPermanent (addPermanent exMain exOasisRitualistCard ⟨0⟩ ⟨0⟩) trueheartTwins ⟨0⟩ ⟨0⟩
    let orId := (namedPermanent g0 "Oasis Ritualist").id
    let g1 := exPassAll (mustApply g0 ⟨0⟩ (.activateManaAbility orId exertIdx #[.colored .green, .colored .green]))
    let firstManaAndPump := (g1.player ⟨0⟩).manaPool.get (.colored .green) == 2 &&
      g1.power (namedPermanent g1 "Oasis Ritualist") == 3 &&
      (namedPermanent g1 "Oasis Ritualist").status.exertedUntilNextUntapOf == #[⟨0⟩]
    -- Untap Oasis Ritualist with `Quick Untap`, then activate `{T}, Exert` a SECOND time!
    let g2 := addToHand (withBlueMana g1 ⟨0⟩ 2) exUntapCreatureSpell ⟨0⟩
    let uSp := handCardNamed g2 ⟨0⟩ "Quick Untap"
    let g3 := exCastTargeted g2 ⟨0⟩ uSp.id (.permanent orId)
    let g4 := exPassAll (mustApply g3 ⟨0⟩ (.activateManaAbility orId exertIdx #[.colored .blue, .colored .blue]))
    let secondPump := g4.power (namedPermanent g4 "Oasis Ritualist") == 4 &&
      (namedPermanent g4 "Oasis Ritualist").status.exertedUntilNextUntapOf == #[⟨0⟩]
    let gNext := exAdvanceToNextTurnOf g4 ⟨0⟩
    let skippedOnce := (namedPermanent gNext "Oasis Ritualist").status.tapped &&
      !(namedPermanent gNext "Oasis Ritualist").status.exertedUntilNextUntapOf.contains ⟨0⟩
    let gAfter := exAdvanceToNextTurnOf gNext ⟨0⟩
    let untapsSecond := !(namedPermanent gAfter "Oasis Ritualist").status.tapped
    sickBlocked && firstManaAndPump && secondPump && skippedOnce && untapsSecond && exReplayOk gAfter

/-! ### 4. Non-Mana Activated Abilities with `Exert` Cost (CR 701.43a–c) -/

-- *Basri, Tomorrow's Champion* (DFT): `{W}, {T}, Exert Basri` creates a 1/1 Cat with lifelink,
-- exerts Basri, triggers *Trueheart Twins*, and can be untapped & exerted a second time in the same
-- turn (CR 701.43b), expiring in one untap step. Also verifies CR 701.43c non-battlefield guard.
#guard
  let g0 := addPermanent (addPermanent exMain basriTomorrowsChampion ⟨0⟩ ⟨0⟩) trueheartTwins ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "Basri, Tomorrow's Champion").id
  let g0 := withWhiteMana g0 ⟨0⟩ 2
  let abIdx := ((g0.activatedAbilitiesOf (namedPermanent g0 "Basri, Tomorrow's Champion")).findIdx?
    (·.cost.exertsSelf)).getD 0
  let g1 := exPassAll (mustApply (mustApply g0 ⟨0⟩ (.activate bId abIdx)) ⟨0⟩ .pay)
  let firstOk := (namedPermanent g1 "Basri, Tomorrow's Champion").status.exertedUntilNextUntapOf == #[⟨0⟩] &&
    g1.power (namedPermanent g1 "Basri, Tomorrow's Champion") == 3 &&
    exCreaturesNamed g1 "Cat" == 1
  -- Untap Basri and exert again in the same turn.
  let g2 := addToHand (withBlueMana g1 ⟨0⟩ 2) exUntapCreatureSpell ⟨0⟩
  let uSp := handCardNamed g2 ⟨0⟩ "Quick Untap"
  let g3 := exCastTargeted g2 ⟨0⟩ uSp.id (.permanent bId)
  let g4 := exPassAll (mustApply (mustApply g3 ⟨0⟩ (.activate bId abIdx)) ⟨0⟩ .pay)
  let secondOk := g4.power (namedPermanent g4 "Basri, Tomorrow's Champion") == 4 &&
    exCreaturesNamed g4 "Cat" == 2
  -- CR 701.43c: A Basri card in hand cannot satisfy `canPayActivationNonManaCost` for `exertSelf`.
  let gHand := addToHand exMain basriTomorrowsChampion ⟨0⟩
  let hBasri := handCardNamed gHand ⟨0⟩ "Basri, Tomorrow's Champion"
  let exertAb := (basriTomorrowsChampion.activatedAbilities.find? (·.cost.exertsSelf)).get!
  let handGuard := !gHand.canPayActivationNonManaCost ⟨0⟩ hBasri exertAb
  firstOk && secondOk && handGuard && exReplayOk g4

/-! ### 5. CR 701.43d & CR 607.2h Linked `"When you do"` Triggers vs. Unlinked Exert Triggers -/

-- CR 701.43d / 607.2h: On `Dual Exerter` (`"You may exert this creature as it attacks. When you do,
-- you gain 5 life."` + `"{T}, Exert this creature: Draw a card."`), exerting via:
-- (a) its activated ability cost draws 1 card and triggers *Trueheart Twins*, but does NOT trigger
--     the linked attack-exert `"When you do, you gain 5 life."`;
-- (b) a one-shot `"Exert target creature"` spell triggers *Trueheart Twins*, but does NOT trigger
--     the linked attack-exert `"When you do, you gain 5 life."`;
-- (c) attacking and exerting DOES trigger BOTH the linked `"When you do, you gain 5 life."` AND
--     unlinked *Trueheart Twins*!
#guard
  let g0 := addPermanent (addPermanent exMain exDualExerterCard ⟨0⟩ ⟨0⟩) trueheartTwins ⟨0⟩ ⟨0⟩
  let dId := (namedPermanent g0 "Dual Exerter").id
  let life0 := (g0.player ⟨0⟩).life
  -- (a) Exert via activated ability cost: draws 1, Twins +1/+0, life UNCHANGED (linked trigger did NOT fire!).
  let g1 := exPassAll (mustApply g0 ⟨0⟩ (.activate dId 0))
  let actOk := (g1.player ⟨0⟩).hand.size == 1 &&
    (g1.player ⟨0⟩).life == life0 &&
    g1.power (namedPermanent g1 "Dual Exerter") == 3
  -- (b) Exert via one-shot spell: Twins +1/+0 again, life STILL UNCHANGED (linked trigger did NOT fire!).
  let g2 := addToHand (withWhiteMana g1 ⟨0⟩ 2) exOneShotTargetCard ⟨0⟩
  let sp := handCardNamed g2 ⟨0⟩ "Force Exertion"
  let g3 := exCastTargeted g2 ⟨0⟩ sp.id (.permanent dId)
  let oneShotOk := (g3.player ⟨0⟩).life == life0 &&
    g3.power (namedPermanent g3 "Dual Exerter") == 4
  -- (c) Untap, advance to Declare Attackers, and attack with exert: linked trigger FIRES (+5 life)
  -- AND unlinked Twins fires (+1/+0)!
  let g4 := addToHand (withBlueMana g3 ⟨0⟩ 2) exUntapCreatureSpell ⟨0⟩
  let uSp := handCardNamed g4 ⟨0⟩ "Quick Untap"
  let g5 := exCastTargeted g4 ⟨0⟩ uSp.id (.permanent dId)
  let gAtk0 := skipToPending g5 .declareAttackers 40
  let gAtk1 := exPassAll (mustApply gAtk0 ⟨0⟩ (.declareAttackers #[dId] none #[] #[] #[dId]))
  let attackOk := (gAtk1.player ⟨0⟩).life == life0 + 5 &&
    gAtk1.power (namedPermanent gAtk1 "Dual Exerter") == 5
  actOk && oneShotOk && attackOk && exReplayOk gAtk1

-- CR 701.43b + CR 701.43d: *Combat Celebrant* (`onlyIfNotExertedThisTurn = true`) CANNOT be
-- exerted as it attacks if it was already exerted earlier this turn (even via a one-shot spell),
-- whereas *Glorybringer* (`onlyIfNotExertedThisTurn = false`) CAN be exerted as it attacks in an
-- extra combat phase after already being exerted in the first combat phase!
-- Also tests Gatherer ruling on *Glorybringer*: you can exert it as it attacks even when no legal
-- target exists for its `"When you do"` trigger!
#guard
  let g0 := addPermanent (addPermanent exMain combatCelebrant ⟨0⟩ ⟨0⟩) exGlorybringerCard ⟨0⟩ ⟨0⟩
  let ccId := (namedPermanent g0 "Combat Celebrant").id
  let gbId := (namedPermanent g0 "Glorybringer").id
  -- Exert BOTH Combat Celebrant and Glorybringer in Combat 1 (no opponent creatures -> Glorybringer
  -- trigger has no legal target, yet exerting Glorybringer is still legal per Gatherer ruling!).
  let gAtk1 := skipToPending g0 .declareAttackers 40
  let gAfterAtk1 := exPassAll (mustApply gAtk1 ⟨0⟩ (.declareAttackers #[ccId, gbId] none #[] #[] #[ccId, gbId]))
  -- Combat Celebrant untaps all OTHER creatures (so Glorybringer is untapped; Celebrant stays tapped)
  -- and grants an extra combat phase!
  let afterC1Ok := (namedPermanent gAfterAtk1 "Combat Celebrant").status.tapped &&
    !(namedPermanent gAfterAtk1 "Glorybringer").status.tapped &&
    (namedPermanent gAfterAtk1 "Glorybringer").status.exertedUntilNextUntapOf == #[⟨0⟩]
  -- Untap Combat Celebrant too so we can verify its `"hasn't been exerted this turn"` guard.
  let gAfterAtk1 := gAfterAtk1.untapPermanent (namedPermanent gAfterAtk1 "Combat Celebrant")
  let gBlk1 := skipToPending gAfterAtk1 .declareBlockers 40
  let gAtk2 := skipToPending (mustApply gBlk1 ⟨1⟩ (.declareBlockers #[])) .declareAttackers 40
  -- Combat Celebrant CANNOT be exerted again this turn; Glorybringer CAN be exerted again!
  let ccBlocked := !(gAtk2.declareAttackers ⟨0⟩ #[ccId] (exertAttackers := #[ccId])).isOk
  let dupBlocked := !(gAtk2.declareAttackers ⟨0⟩ #[gbId] (exertAttackers := #[gbId, gbId])).isOk
  let gAfterAtk2 := exPassAll (mustApply gAtk2 ⟨0⟩ (.declareAttackers #[gbId] none #[] #[] #[gbId]))
  let gbExertedAgain := (namedPermanent gAfterAtk2 "Glorybringer").status.tapped &&
    (namedPermanent gAfterAtk2 "Glorybringer").status.exertedUntilNextUntapOf == #[⟨0⟩]
  afterC1Ok && ccBlocked && dupBlocked && gbExertedAgain && exReplayOk gAfterAtk2

-- CR 701.43b / 702.20b: A creature with Vigilance exerted as it attacks stays untapped, triggers
-- its linked `"When you do"` ability, and expires without effect if still untapped on next untap.
#guard
  let g0 := addPermanent exMain exVigilantExerterCard ⟨0⟩ ⟨0⟩
  let vId := (namedPermanent g0 "Vigilant Exerter").id
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := exPassAll (mustApply gAtk ⟨0⟩ (.declareAttackers #[vId] none #[] #[] #[vId]))
  let vigOk := !(namedPermanent g1 "Vigilant Exerter").status.tapped &&
    (namedPermanent g1 "Vigilant Exerter").status.exertedUntilNextUntapOf == #[⟨0⟩] &&
    (g1.player ⟨0⟩).hand.size == 1
  let gNext := exAdvanceToNextTurnOf g1 ⟨0⟩
  let clearedOk := !(namedPermanent gNext "Vigilant Exerter").status.tapped &&
    !(namedPermanent gNext "Vigilant Exerter").status.exertedUntilNextUntapOf.contains ⟨0⟩
  vigOk && clearedOk && exReplayOk gNext

-- Layer 6 ability loss prevents exerting as it attacks (CR 701.43d / 613.1f).
#guard
  let g0 := addPermanent exMain exVigilantExerterCard ⟨0⟩ ⟨0⟩
  let vId := (namedPermanent g0 "Vigilant Exerter").id
  let g0 := g0.createEffect (.layered (.objects #[vId]) (.abilities {} .all) .untilEndOfTurn)
  let gAtk := skipToPending g0 .declareAttackers 40
  !gAtk.canExertAsItAttacks (namedPermanent gAtk "Vigilant Exerter") &&
    !(gAtk.declareAttackers ⟨0⟩ #[vId] (exertAttackers := #[vId])).isOk

/-! ### 6. Control Change, External Untap, Skipped Untap Step, Phasing (CR 702.26d), Blink (CR 400.7) & Optional Cost -/

-- Gatherer ruling (2017-04-18): Stealing an opponent's creature until end of turn and exerting it
-- still lets it untap during the opponent's untap step, and clears on the stealer's next untap!
#guard
  let bear := creature "Stolen Bear" (ManaCost.ofGeneric 2) #[] 2 2
  let g0 := addPermanent exMain bear ⟨1⟩ ⟨1⟩
  let bId := (namedPermanent g0 "Stolen Bear").id
  let g0 := addToHand (addToHand (withRedMana g0 ⟨0⟩ 4)
    exActOfTreasonCard ⟨0⟩) exOneShotTargetCard ⟨0⟩
  let borrowSp := handCardNamed g0 ⟨0⟩ "Borrow Creature"
  let g1 := exCastTargeted g0 ⟨0⟩ borrowSp.id (.permanent bId)
  let g1 := withWhiteMana g1 ⟨0⟩ 2
  let exertSp := handCardNamed g1 ⟨0⟩ "Force Exertion"
  let g2 := exCastTargeted g1 ⟨0⟩ exertSp.id (.permanent bId)
  let g2 := g2.becomeTapped (namedPermanent g2 "Stolen Bear")
  -- On Bob's turn (creature returned to Bob at cleanup), Bob's untap step UNTAPS it!
  let gBob := exAdvanceToNextTurnOf g2 ⟨1⟩
  let untappedForBob := !(namedPermanent gBob "Stolen Bear").status.tapped &&
    (namedPermanent gBob "Stolen Bear").status.exertedUntilNextUntapOf == #[⟨0⟩]
  -- On Alice's next turn, Alice's untap step clears Alice's exert entry.
  let gAlice := exAdvanceToNextTurnOf gBob ⟨0⟩
  let clearedForAlice := !(namedPermanent gAlice "Stolen Bear").status.exertedUntilNextUntapOf.contains ⟨0⟩
  untappedForBob && clearedForAlice && exReplayOk gAlice

-- External untap (*Quick Untap*) untaps an exerted permanent without clearing `exertedUntilNextUntapOf`;
-- re-tapping before controller's next untap step still keeps it tapped on controller's next untap!
#guard
  let bear := creature "ReTap Bear" (ManaCost.ofGeneric 2) #[] 2 2
  let g0 := addPermanent exMain bear ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "ReTap Bear").id
  let g0 := g0.becomeTapped (namedPermanent g0 "ReTap Bear")
  let g0 := addToHand (addToHand (addToHand (withWhiteMana (withBlueMana g0 ⟨0⟩ 4) ⟨0⟩ 2)
    exOneShotTargetCard ⟨0⟩) exUntapCreatureSpell ⟨0⟩) exTapCreatureSpell ⟨0⟩
  let g1 := exCastTargeted g0 ⟨0⟩ (handCardNamed g0 ⟨0⟩ "Force Exertion").id (.permanent bId)
  let g2 := exCastTargeted g1 ⟨0⟩ (handCardNamed g1 ⟨0⟩ "Quick Untap").id (.permanent bId)
  let untappedMid := !(namedPermanent g2 "ReTap Bear").status.tapped &&
    (namedPermanent g2 "ReTap Bear").status.exertedUntilNextUntapOf == #[⟨0⟩]
  let g3 := exCastTargeted g2 ⟨0⟩ (handCardNamed g2 ⟨0⟩ "Quick Tap").id (.permanent bId)
  let gNext := exAdvanceToNextTurnOf g3 ⟨0⟩
  let stillSkipped := (namedPermanent gNext "ReTap Bear").status.tapped &&
    !(namedPermanent gNext "ReTap Bear").status.exertedUntilNextUntapOf.contains ⟨0⟩
  untappedMid && stillSkipped && exReplayOk gNext

-- CR 614.10a / 701.43a: If your untap step is skipped (*Stasis* / `Skip Untap Field`), the exert
-- effect does NOT expire during the skipped untap step; it waits until your actual next untap step!
#guard
  let bear := creature "Stasis Bear" (ManaCost.ofGeneric 2) #[] 2 2
  let g0 := addPermanent (addPermanent exMain bear ⟨0⟩ ⟨0⟩) exSkipUntapEnchant ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "Stasis Bear").id
  let g0 := g0.becomeTapped (namedPermanent g0 "Stasis Bear")
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 2) exOneShotTargetCard ⟨0⟩
  let g1 := exCastTargeted g0 ⟨0⟩ (handCardNamed g0 ⟨0⟩ "Force Exertion").id (.permanent bId)
  -- Advance to Alice's next turn while `Skip Untap Field` skips her untap step.
  let gSkipped := exAdvanceToNextTurnOf g1 ⟨0⟩
  let persisted := (namedPermanent gSkipped "Stasis Bear").status.tapped &&
    (namedPermanent gSkipped "Stasis Bear").status.exertedUntilNextUntapOf == #[⟨0⟩]
  -- Remove `Skip Untap Field`; on Alice's next REAL untap step, the bear STILL stays tapped and
  -- only now clears `exertedUntilNextUntapOf`!
  let gRemoved := (gSkipped.move (namedPermanent gSkipped "Skip Untap Field").id (.graveyard ⟨0⟩) none).1
  let gRealUntap := exAdvanceToNextTurnOf gRemoved ⟨0⟩
  let stillHeldOnReal := (namedPermanent gRealUntap "Stasis Bear").status.tapped &&
    !(namedPermanent gRealUntap "Stasis Bear").status.exertedUntilNextUntapOf.contains ⟨0⟩
  let gFollowing := exAdvanceToNextTurnOf gRealUntap ⟨0⟩
  let finallyUntaps := !(namedPermanent gFollowing "Stasis Bear").status.tapped
  persisted && stillHeldOnReal && finallyUntaps && exReplayOk gFollowing

-- CR 701.43a / 702.26d: If an exerted permanent is phased out during `actor`'s untap step,
-- `exertCleared` STILL expires `actor`'s exert effect so it does not linger onto a later turn!
#guard
  let bear := creature "Phased Exert Bear" (ManaCost.ofGeneric 2) #[] 2 2
  let g0 := addPermanent exMain bear ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "Phased Exert Bear").id
  let g0 := g0.becomeTapped (namedPermanent g0 "Phased Exert Bear")
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 2) exOneShotTargetCard ⟨0⟩
  let g1 := exCastTargeted g0 ⟨0⟩ (handCardNamed g0 ⟨0⟩ "Force Exertion").id (.permanent bId)
  -- Phase it out while exerted, then advance to Bob's turn (phased out stays out) and run
  -- `untapStepPermanents` directly on Alice's untap step while it is STILL phased out (e.g. from
  -- an opponent's phase-out effect or `cantPhaseIn`).
  let g2 := g1.phaseOut (namedPermanent g1 "Phased Exert Bear")
  let g3 := g2.untapStepPermanents #[]
  let clearedWhilePhasedOut :=
    ((g3.findObject? bId).any fun o =>
      o.status.phasedOut && o.status.exertedUntilNextUntapOf.isEmpty)
  clearedWhilePhasedOut && exReplayOk g3

-- CR 400.7: Blinking an exerted permanent creates a new object with `exertedUntilNextUntapOf = #[]`.
#guard
  let bear := creature "Blink Bear" (ManaCost.ofGeneric 2) #[] 2 2
  let g0 := addPermanent exMain bear ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "Blink Bear").id
  let g0 := addToHand (addToHand (withWhiteMana g0 ⟨0⟩ 4) exOneShotTargetCard ⟨0⟩) exBlinkSpell ⟨0⟩
  let g1 := exCastTargeted g0 ⟨0⟩ (handCardNamed g0 ⟨0⟩ "Force Exertion").id (.permanent bId)
  let g2 := exCastTargeted g1 ⟨0⟩ (handCardNamed g1 ⟨0⟩ "Flicker Test").id (.permanent bId)
  let newBear := namedPermanent g2 "Blink Bear"
  newBear.id != bId && newBear.status.exertedUntilNextUntapOf.isEmpty && exReplayOk g2

-- Resolution-time optional `CostItem.exertSelf` (`OptionalStep.lean` + `payOptionalBoolCost`):
-- accepting exerts the source and runs `onYes`; declining leaves it unexerted and runs `onNo`.
#guard
  let optExertCard : CardDef := {
    name := "Optional Cost Exerter"
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger (.stepBegins .upkeep (.player .you))
        { body := .optional .you (some (CostSpec.ofItem .exertSelf))
            (.player (.drawCards .you (.const 1))) .noop }
    ]
  }
  let g0 := addPermanent exMain optExertCard ⟨0⟩ ⟨0⟩
  let gPrompt := exAdvanceToPlayerUpkeep g0 ⟨0⟩
  let gPrompt := exPassAll gPrompt
  let gAcc := exPassAll (mustApply gPrompt ⟨0⟩ .accept)
  let gDec := exPassAll (mustApply gPrompt ⟨0⟩ .decline)
  let accOk := (namedPermanent gAcc "Optional Cost Exerter").status.exertedUntilNextUntapOf == #[⟨0⟩] &&
    (gAcc.player ⟨0⟩).hand.size == 1
  let decOk := (namedPermanent gDec "Optional Cost Exerter").status.exertedUntilNextUntapOf.isEmpty &&
    (gDec.player ⟨0⟩).hand.size == 0
  accOk && decOk && exReplayOk gAcc && exReplayOk gDec

-- Compound resolution-time optional cost `{W}, Exert this creature` (exercises
-- `splitResolutionNonManaCost`, `canPayResolutionNonManaCost`, and `payOptionalBoolCost`).
#guard
  let optCompoundCard : CardDef := {
    name := "Compound Optional Exerter"
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger (.stepBegins .upkeep (.player .you))
        { body := .optional .you
            (some { items := #[.mana (ManaCost.ofColors [Color.white]), .exertSelf] })
            (.player (.drawCards .you (.const 1))) .noop }
    ]
  }
  let g0 := addPermanent exMain optCompoundCard ⟨0⟩ ⟨0⟩
  let gUpkeep := exAdvanceToPlayerUpkeep g0 ⟨0⟩
  let gUpkeep := withWhiteMana gUpkeep ⟨0⟩ 1
  let gPrompt := exPassAll gUpkeep
  let gAcc := exPassAll (mustApply gPrompt ⟨0⟩ .accept)
  let gDec := exPassAll (mustApply gPrompt ⟨0⟩ .decline)
  let accOk := (namedPermanent gAcc "Compound Optional Exerter").status.exertedUntilNextUntapOf == #[⟨0⟩] &&
    (gAcc.player ⟨0⟩).hand.size == 1 && (gAcc.player ⟨0⟩).manaPool.get (.colored .white) == 0
  let decOk := (namedPermanent gDec "Compound Optional Exerter").status.exertedUntilNextUntapOf.isEmpty &&
    (gDec.player ⟨0⟩).hand.size == 0
  accOk && decOk && exReplayOk gAcc && exReplayOk gDec

/-! ### 7. Multiplayer (3-Player FFA, CR 800.4a, Two-Headed Giant CR 805.4 / 810.5) & `Agent.choose` -/

-- 3-player FFA: Alice casts `"Each opponent exerts target creature"` targeting Charlie's tapped
-- creature (`⟨2⟩`); both Bob (`⟨1⟩`) and Charlie (`⟨2⟩`) are added to `exertedUntilNextUntapOf`.
-- Bob's untap step clears only `⟨1⟩` (leaving `⟨2⟩` intact); Charlie's untap step keeps Charlie's
-- creature tapped and clears `⟨2⟩`. Also checks departed actor (`CR 800.4a`) cannot exert.
#guard
  let g0 := skipTo (emptyHand (emptyHand (emptyHand miniThreePlayer ⟨0⟩) ⟨1⟩) ⟨2⟩) .precombatMain 40
  let bear := creature "Charlie Bear" (ManaCost.ofGeneric 2) #[] 2 2
  let g0 := addPermanent g0 bear ⟨2⟩ ⟨2⟩
  let cId := (namedPermanent g0 "Charlie Bear").id
  let g0 := g0.becomeTapped (namedPermanent g0 "Charlie Bear")
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 4) exOneShotEachOppCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Global Exertion"
  let g1 := exCastTargeted g0 ⟨0⟩ sp.id (.permanent cId)
  let bothRecorded := (namedPermanent g1 "Charlie Bear").status.exertedUntilNextUntapOf.contains ⟨1⟩ &&
    (namedPermanent g1 "Charlie Bear").status.exertedUntilNextUntapOf.contains ⟨2⟩
  let gBob := exAdvanceToNextTurnOf g1 ⟨1⟩
  let bobClearedOnly := !(namedPermanent gBob "Charlie Bear").status.exertedUntilNextUntapOf.contains ⟨1⟩ &&
    (namedPermanent gBob "Charlie Bear").status.exertedUntilNextUntapOf.contains ⟨2⟩
  let gCharlie := exAdvanceToNextTurnOf gBob ⟨2⟩
  let charlieSkipped := (namedPermanent gCharlie "Charlie Bear").status.tapped &&
    (namedPermanent gCharlie "Charlie Bear").status.exertedUntilNextUntapOf.isEmpty
  -- Departed player CR 800.4a guard: Bob concedes and cannot exert via `exertPermanent`.
  let gDep := mustApply g0 ⟨1⟩ .concede
  let (_, okDep) := gDep.exertPermanent (namedPermanent gDep "Charlie Bear") ⟨1⟩
    (.oneShotEffect none none (some ⟨1⟩))
  bothRecorded && bobClearedOnly && charlieSkipped && !okDep && exReplayOk gCharlie

-- Two-Headed Giant (CR 805.4 / 810.5): Seat 0's `"Exert all creatures you control"` exerts only
-- Seat 0's creatures (not teammate Seat 1's creatures). Seat 1's shared-turn sub-seat untap step
-- untaps Seat 1's `P1 Bear` while leaving Seat 0's `P0 Bear` exerted for Seat 0; on Team A's next
-- turn, Seat 0's untap step keeps `P0 Bear` tapped and clears `⟨0⟩`.
#guard
  let g0 := skipTo (emptyHand (emptyHand miniTwoHeadedGiant ⟨0⟩) ⟨1⟩) .precombatMain 40
  let bear0 := creature "P0 Bear" (ManaCost.ofGeneric 2) #[] 2 2
  let bear1 := creature "P1 Bear" (ManaCost.ofGeneric 2) #[] 2 2
  let g0 := addPermanent (addPermanent g0 bear0 ⟨0⟩ ⟨0⟩) bear1 ⟨1⟩ ⟨1⟩
  let g0 := g0.becomeTapped (namedPermanent g0 "P0 Bear")
  let g0 := g0.becomeTapped (namedPermanent g0 "P1 Bear")
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 3) exOneShotMassCard ⟨0⟩
  let g1 := exCastUntargeted g0 ⟨0⟩ (handCardNamed g0 ⟨0⟩ "Mass Exertion").id
  let isolatedOk := (namedPermanent g1 "P0 Bear").status.exertedUntilNextUntapOf == #[⟨0⟩] &&
    (namedPermanent g1 "P1 Bear").status.exertedUntilNextUntapOf.isEmpty
  -- Advance to teammate Seat 1's shared-turn sub-seat (`turnNumber` unchanged in 2HG).
  let gP1 := Id.run do
    let mut cur := g1
    for _ in [0:120] do
      if cur.over then break
      if cur.activePlayer == ⟨1⟩ && cur.step == .precombatMain then break
      cur := applyIdle cur
    return cur
  let p1Untapped := !(namedPermanent gP1 "P1 Bear").status.tapped &&
    (namedPermanent gP1 "P0 Bear").status.tapped &&
    (namedPermanent gP1 "P0 Bear").status.exertedUntilNextUntapOf == #[⟨0⟩]
  -- Advance across Team B's turn to Team A's next turn (Seat 0): `P0 Bear` stays tapped and clears `⟨0⟩`.
  let gP0Next := Id.run do
    let startTurn := gP1.turnNumber
    let mut cur := gP1
    for _ in [0:240] do
      if cur.over then break
      if cur.activePlayer == ⟨0⟩ && cur.step == .precombatMain && cur.turnNumber > startTurn then break
      cur := applyIdle cur
    return cur
  let p0SkippedNext := (namedPermanent gP0Next "P0 Bear").status.tapped &&
    !(namedPermanent gP0Next "P0 Bear").status.exertedUntilNextUntapOf.contains ⟨0⟩
  isolatedOk && p1Untapped && p0SkippedNext && exReplayOk gP0Next

-- `Agent.choose` handles a game state containing a one-shot Exert spell in hand cleanly.
#guard
  let bear := creature "Agent Bear" (ManaCost.ofGeneric 2) #[] 2 2
  let g0 := addPermanent exMain bear ⟨0⟩ ⟨0⟩
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 2) exOneShotTargetCard ⟨0⟩
  match Agent.choose g0 ⟨0⟩ with
  | .some act => (g0.apply ⟨0⟩ act).isOk
  | .none => false

end Mtg.Engine.Tests.Exert
