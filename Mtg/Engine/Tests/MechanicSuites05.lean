import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Catalog.MarvelSuperHeroes

/-! ## Consolidated from `Training.lean` -/

section
/-!
# Training (CR 702.149)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.149 (`702.149a–c`):
- Parser, AST, `MechanicKeyword.training`, `TriggerPattern.attacksWithGreaterPower`,
  `TriggerPattern.trains`, `PermanentOp.train`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.hasTraining`, `KeywordAbility.expand`, `KeywordAbility.displayOrder`,
  `HasTextChange` identity (CR 612.1 / 612.2 / 207.2a / 702.1), CR 122.1b non-keyword-counter
  guard, negative invalid/parameterized parse guards, explicit CR 702.149a trigger wording,
  CR 702.149c `"when/whenever <subject> trains"` triggers (self, controlled, batch, Aura host),
  and `renderFullOracle` structural `BEq CardDef` round-trips across standalone, inline,
  duplicate, explicit attack trigger, `"trains"` triggers, global/tribal/Equipment/Aura/
  temporary/mass grants, token with Training, mechanic-label (`Max speed —`, `Solved —`,
  `∞ —`), Backup, keyword-predicate (`with` / `without training`), `loseKeywords`, and
  `cantHaveKeywords` Oracle forms
- CR 702.149a core Declare-Attackers trigger semantics (CR 508.1m / 508.3a):
  - Triggers when this creature and at least one other creature with strictly greater power
    attack; does NOT trigger when attacking alone or with only equal- or lesser-power creatures
  - Triggers only ONCE per instance of Training even when multiple stronger creatures attack
    alongside it; chains of ascending-power Training creatures each evaluate independently
  - Uses signed Layer 7 power (`Int`, incl. negative powers, counters, anthems, Equipment,
    `setBasePT` Layer 7b, `switchPT` Layer 7d, and attack-time tapped static bonuses per
    CR 508.1f / 508.1m)
  - Uses the stack during Declare Attackers with a priority window before the `+1/+1` counter is
    placed, and resolves before Declare Blockers (affecting Skulk CR 702.118 and combat damage)
  - No intervening-if clause (CR 603.4): pumping this creature or shrinking/destroying the
    stronger attacker while Training is on the stack still resolves, places the counter, and
    trains; pumping an equal-power attacker after declaration does NOT retroactively trigger
  - Split destinations: attacking a planeswalker while a stronger ally attacks a player (or vice
    versa, or both attacking a planeswalker, or splitting across two opponents in 3-player FFA)
    still triggers Training
  - Non-trigger guards: entering tapped and attacking via Myriad (CR 508.4 / 702.116) or Sneak
    (CR 508.4 / 702.190), blocking alongside a stronger blocker, idle creatures, and
    non-battlefield zones (CR 113.6)
  - Simultaneous attack triggers with Mentor (CR 603.3b / 608.2b / 702.134), non-targeting
    through Shroud (CR 702.18a) and Protection (CR 702.16b) per CR 115.10a, crewed Vehicles
    (CR 702.122) retaining counters past cleanup (CR 514.2), and extra combat phases
- CR 702.149c `"When this creature trains"` triggers, counter rules, & mid-stack edge cases:
  - Self (`When`/`Whenever this creature trains`), controlled (`Whenever a creature you control
    trains`), batched (`Whenever one or more creatures you control train`), and Aura-host
    (`Whenever enchanted creature trains`) triggers fire iff a resolving training ability puts
    one or more `+1/+1` counters on this creature
  - Non-training `+1/+1` counter sources (Mentor, spells, explicit non-keyword attack trigger)
    do NOT fire `"trains"` triggers
  - `cantHaveCountersPutOn` (CR 101.2) prevents both the `+1/+1` counter and `PermanentEvent.trained`
  - CR 614.16 / 616.1 counter replacements (effect-only *Doubling Season*, *Hardened Scales*,
    and pause-safe non-commuting interactive ordering `4` vs. `3` via `WorkStep.finishTrain`),
    CR 122.6 counter trigger reaction, and CR 704.5q `+1/+1` / `-1 / -1` counter annihilation still
    counting as training
  - Mid-stack source changes: CR 113.7a ability loss (Training resolves and fires external
    watchers while removing the creature's own `"trains"` ability), CR 506.4 removal from combat,
    CR 700.7 / 122.1 becoming noncreature, CR 603.3a / 109.5 mid-stack controller change (new
    controller gets the creature's `"trains"` trigger), and destroy / bounce / exile / blink
    (CR 400.7) / phasing out (CR 702.26b) preventing both counter and `"trains"`
- CR 702.149b cumulative multiple instances: printed duplicate `Training, training` (second
  trigger still resolves and trains even when the first raised power to equal the ally's!),
  *Stifle*, quad instances (printed + dual lords + Equipment), and double-cast temporary grant
  with CR 514.2 cleanup expiry
- CR 613 Layers 1a / 3 / 6, face-down Morph masking (CR 708.2 / 708.2a / 708.8 / 116.2b),
  transforming DFCs (CR 712.11a / 712.15), CR 603.2d trigger doubling (attack-trigger doubler
  doubles Training without attack-doubling `"trains"`, general permanent doubler doubles both,
  ETB/dies doublers double neither), 3-player FFA (split opponent attacks & CR 800.4a departure),
  Two-Headed Giant combat & per-head control isolation (CR 810.5 / 810.7 / 805.10d), and
  `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Training
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def trMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def trEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def trRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def trCounters (g : Game) (id : ObjectId) (k : CounterKind := .plusOnePlusOne) : Nat :=
  (g.object! id).status.counterCount k

private def trTrainedCount (g : Game) : Nat :=
  g.events.foldl (fun acc e =>
    match e.change with
    | .rules (.permanent (.trained _ _)) => acc + 1
    | _ => acc) 0

private def trIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def trIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- Declare `attackerIds` attacking `defender` (or `planeswalkers?` / `each?`) and stop
immediately in `Step.declareAttackers` after triggers have been placed on the stack. -/
private def trDeclareAttackersToStack (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none)
    (each? : Option (Array (Option PlayerId)) := none)
    (planeswalkers? : Option (Array (Option ObjectId)) := none) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let act : Action :=
    match planeswalkers?, pwId?, each? with
    | some pws, _, _ => .declareAttackers attackerIds (defender := some defender) (planeswalkers := pws)
    | none, some pwId, _ => .declareAttackers attackerIds (planeswalkers := attackerIds.map (fun _ => some pwId))
    | none, none, some eachDefs => .declareAttackers attackerIds (each := eachDefs)
    | none, none, none => .declareAttackers attackerIds (defender := some defender)
  let g2 := mustApply g1 p act
  let rec drainStacking (st : Game) : Nat → Game
    | 0 => st
    | n + 1 =>
      match st.pending with
      | .chooseTriggerToStack _ => drainStacking (applyIdle st) n
      | _ => st
  drainStacking g2 20

/-- Advance through Declare Attackers resolution into Declare Blockers (waiting for blocks). -/
private def trAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  let gStack := trDeclareAttackersToStack g attackerIds defender pwId?
  skipToPending (Idle.settle gStack 30) .declareBlockers 40

/-- Pass priority until the stack empties or an interactive `Pending` prompt appears. -/
private def trResolveToPrompt (g : Game) : Game :=
  let rec go (st : Game) : Nat → Game
    | 0 => st
    | n + 1 =>
      if st.over || st.stack.isEmpty then st
      else
        match st.pending with
        | .none => go (mustApply st st.priority .pass) n
        | _ => st
  go g 30

/-- Advance to the next `Step.precombatMain` of `p`. -/
private def trNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (st : Game) (left : Bool) : Nat → Game
    | 0 => st
    | n + 1 =>
      if left && st.step == .precombatMain && st.activePlayer == p &&
          st.stack.isEmpty && st.pending == .none then st
      else
        let left' := left || st.step != .precombatMain || st.activePlayer != p
        go (applyIdle st) left' n
  go g false 240

/-! ### 1. Parser, Structural AST, Explicit Equivalence & Canonical `ToOracle` Round-Trips -/

private def trInitiate : CardDef :=
  fromOracle [
    "Hopeful Trainee Test", "{W}", "Creature — Human Warlock", "1/2",
    "Training (Whenever this creature and at least one other creature with power greater than this creature's power attack, put a +1/+1 counter on this creature.)"
  ]

private def trArcher : CardDef :=
  fromOracle [
    "Apprentice Archer Test", "{2}{G}", "Creature — Human Archer", "1/4",
    "Reach, training"
  ]

private def trFlyer : CardDef :=
  fromOracle [
    "Gryff Trainee Test", "{2}{W}", "Creature — Human Knight", "2/1",
    "Flying, training"
  ]

private def trTrainee22 : CardDef :=
  fromOracle [
    "Militia Trainee Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "Training"
  ]

private def trTrainee33 : CardDef :=
  fromOracle [
    "Veteran Trainee Test", "{2}{G}", "Creature — Human Warrior", "3/3",
    "Training"
  ]

private def trSkulkTrainee : CardDef :=
  fromOracle [
    "Shadow Trainee Test", "{1}{U}", "Creature — Human Rogue", "1/2",
    "Skulk, training"
  ]

private def trDoubleTraining : CardDef :=
  fromOracle [
    "Twin Trainee Test", "{1}{W}", "Creature — Human Soldier", "1/2",
    "Training, training",
    "When this creature trains, draw a card."
  ]

private def trWhenTrains : CardDef :=
  fromOracle [
    "Ollenbock Trainee Test", "{1}{W}{W}", "Creature — Human Soldier", "1/2",
    "Training",
    "When this creature trains, draw a card."
  ]

private def trWheneverTrains : CardDef :=
  fromOracle [
    "Savior Trainee Test", "{1}{W}{W}", "Creature — Human Soldier", "1/2",
    "Training",
    "Whenever Savior Trainee Test trains, you gain 1 life."
  ]

private def trTeamTrainsWatcher : CardDef :=
  fromOracle [
    "Drill Hall Training Test", "{2}{W}", "Enchantment",
    "Whenever a creature you control trains, you gain 2 life."
  ]

private def trAnyTrainsWatcher : CardDef :=
  fromOracle [
    "Grand Arena Training Test", "{2}{W}", "Enchantment",
    "Whenever a creature trains, you gain 3 life."
  ]

private def trBatchTrainsWatcher : CardDef :=
  fromOracle [
    "Parade Banner Training Test", "{2}{G}", "Enchantment",
    "Whenever one or more creatures you control train, draw a card."
  ]

private def trAuraTrainsWatcher : CardDef :=
  fromOracle [
    "Instructor's Favor Training Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Whenever enchanted creature trains, you gain 1 life."
  ]

private def trExplicitAttack : CardDef :=
  fromOracle [
    "Explicit Trainee Test", "{1}{W}", "Creature — Human Soldier", "1/2",
    "Whenever this creature and at least one other creature with power greater than this creature's power attack, put a +1/+1 counter on this creature."
  ]

private def trExplicitControlledAttack : CardDef :=
  fromOracle [
    "Tactical Mentor Enchantment Test", "{2}{W}", "Enchantment",
    "Whenever a creature you control and at least one other creature with power greater than its power attack, you gain 1 life."
  ]

private def trShroudTrainee : CardDef :=
  fromOracle [
    "Veiled Trainee Test", "{1}{U}{W}", "Creature — Human Wizard", "1/2",
    "Shroud, training"
  ]

private def trProtWhiteTrainee : CardDef :=
  fromOracle [
    "Whiteward Trainee Test", "{2}{W}", "Creature — Human Knight", "1/2",
    "Protection from white",
    "Training"
  ]

private def trMyriadTrainee : CardDef :=
  fromOracle [
    "Legion Trainee Test", "{3}{W}", "Creature — Human Soldier", "1/2",
    "Myriad, training"
  ]

private def trMyriadGiant : CardDef :=
  fromOracle [
    "Legion Giant Training Test", "{4}{W}", "Creature — Giant", "5/5",
    "Myriad"
  ]

private def trSneakTrainee : CardDef :=
  fromOracle [
    "Shadow Ninja Trainee Test", "{2}{W}", "Creature — Human Ninja", "1/2",
    "Sneak {1}{W}",
    "Training"
  ]

private def trSneakGiant : CardDef :=
  fromOracle [
    "Shadow Giant Training Test", "{4}{B}", "Creature — Giant Ninja", "5/5",
    "Sneak {2}{B}"
  ]

private def trMentor22 : CardDef :=
  fromOracle [
    "Drillmaster Training Test", "{1}{R}", "Creature — Human Soldier", "2/2",
    "Mentor"
  ]

private def trVehicleTrainee : CardDef :=
  fromOracle [
    "Training Chariot Test", "{2}", "Artifact — Vehicle", "2/2",
    "Training",
    "Crew 1"
  ]

private def trMorphTrainee : CardDef :=
  fromOracle [
    "Masked Trainee Test", "{1}{W}", "Creature — Human Soldier", "1/2",
    "Training",
    "Morph {1}"
  ]

private def trDfcTrainee : CardDef :=
  fromOracle [
    "Novice Squire DFC Test", "{1}{W}", "Creature — Human Soldier", "1/2",
    "Flying",
    "//",
    "Battle-Tested Squire DFC Test", "Creature — Human Knight", "1/2",
    "Training"
  ]

private def trVanilla11 : CardDef :=
  fromOracle ["Vanilla Squire Training Test", "{W}", "Creature — Soldier", "1/1"]

private def trVanilla22 : CardDef :=
  fromOracle ["Vanilla Bear Training Test", "{1}{G}", "Creature — Bear", "2/2"]

private def trVanilla33 : CardDef :=
  fromOracle ["Vanilla Centaur Training Test", "{2}{G}", "Creature — Centaur", "3/3"]

private def trVanilla44 : CardDef :=
  fromOracle ["Vanilla Beast Training Test", "{3}{G}", "Creature — Beast", "4/4"]

private def trVanilla02 : CardDef :=
  fromOracle ["Vanilla Walless Training Test", "{W}", "Creature — Ox", "0/2"]

private def trVanilla14 : CardDef :=
  fromOracle ["Vanilla Turtle Training Test", "{1}{U}", "Creature — Turtle", "1/4"]

private def trTappedBuffAlly : CardDef :=
  fromOracle [
    "Tapping Charger Training Test", "{1}{R}", "Creature — Human Warrior", "1/2",
    "As long as this creature is tapped, it gets +2/+0."
  ]

private def trVanillaVampire : CardDef :=
  fromOracle ["Vampire Novice Training Test", "{1}{B}", "Creature — Vampire", "1/2"]

private def trGlobalLord : CardDef :=
  fromOracle [
    "Academy Banner Training Test", "{2}{W}", "Enchantment",
    "Creatures you control have training."
  ]

private def trTribalLord : CardDef :=
  fromOracle [
    "Vampire Drill Training Test", "{2}{B}", "Enchantment",
    "Vampire creatures you control have training."
  ]

private def trEquipment : CardDef :=
  fromOracle [
    "Training Sword Test", "{1}", "Artifact — Equipment",
    "Equipped creature has training.",
    "Equip {1}"
  ]

private def trPowerSword : CardDef :=
  fromOracle [
    "Heavy Greatsword Training Test", "{2}", "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "Equip {1}"
  ]

private def trAnthem : CardDef :=
  fromOracle [
    "Glorious Anthem Training Test", "{1}{W}{W}", "Enchantment",
    "Creatures you control get +1/+1."
  ]

private def trAura : CardDef :=
  fromOracle [
    "Mentorship Aura Training Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has training."
  ]

private def trTempGrant : CardDef :=
  fromOracle [
    "Drill Surge Training Test", "{W}", "Instant",
    "Target creature gains training until end of turn."
  ]

private def trMassGrant : CardDef :=
  fromOracle [
    "Battalion Drill Training Test", "{1}{W}", "Instant",
    "Creatures you control gain training until end of turn."
  ]

private def trTokenMaker : CardDef :=
  fromOracle [
    "Summon Trainee Test", "{1}{W}", "Sorcery",
    "Create a 1/1 green and white Human Soldier creature token with training."
  ]

private def trMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Trainee Test", "{1}{W}", "Creature — Human Pilot", "1/2",
    "Max speed — Training"
  ]

private def trSolvedCase : CardDef :=
  fromOracle [
    "Case of the Training Grounds Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have training."
  ]

private def trInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Trainee Test", "{1}{W}", "Artifact Creature — Construct", "1/2",
    "{1}: Harness Harnessed Trainee Test.",
    "∞ — Training"
  ]

private def trBackupCard : CardDef :=
  fromOracle [
    "Field Instructor Training Test", "{2}{W}", "Creature — Human Advisor", "1/2",
    "Backup 1",
    "Training"
  ]

private def trPredicateBuff : CardDef :=
  fromOracle [
    "Cadet Hall Training Test", "{2}{W}", "Enchantment",
    "Creatures with training get +1/+1."
  ]

private def trPredicateDepFlying : CardDef :=
  fromOracle [
    "Sky Academy Training Test", "{2}{U}", "Enchantment",
    "Creatures with training have flying."
  ]

private def trWithoutCantBlock : CardDef :=
  fromOracle [
    "Cadet Gate Training Test", "{2}{W}", "Enchantment",
    "Creatures without training can't block."
  ]

private def trLoseTraining : CardDef :=
  fromOracle [
    "Unlearn Drill Training Test", "{U}", "Instant",
    "Target creature loses training until end of turn."
  ]

private def trCantHaveTraining : CardDef :=
  fromOracle [
    "Academy Ban Training Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have training."
  ]

private def trClone : CardDef :=
  fromOracle [
    "Trainee Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Trainee Clone Test enter as a copy of any creature on the battlefield."
  ]

private def trPumpSpell : CardDef :=
  fromOracle [
    "Giant Growth Training Test", "{G}", "Instant",
    "Target creature gets +3/+3 until end of turn."
  ]

private def trShrinkSpell : CardDef :=
  fromOracle [
    "Shrink Training Test", "{U}", "Instant",
    "Target creature gets -3/-0 until end of turn."
  ]

private def trCounterSpell : CardDef :=
  fromOracle [
    "Add Counter Training Test", "{G}", "Instant",
    "Put a +1/+1 counter on target creature."
  ]

private def trStifle : CardDef :=
  fromOracle [
    "Stifle Training Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def trMurder : CardDef :=
  fromOracle [
    "Murder Training Test", "{1}{B}", "Instant",
    "Destroy target creature."
  ]

private def trBounce : CardDef :=
  fromOracle [
    "Unsummon Training Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def trExileSpell : CardDef :=
  fromOracle [
    "Exile Training Test", "{W}", "Instant",
    "Exile target creature."
  ]

private def trBlink : CardDef :=
  fromOracle [
    "Blink Training Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def trPhaseOut : CardDef :=
  fromOracle [
    "Phase Out Training Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def trSteal : CardDef :=
  fromOracle [
    "Steal Training Test", "{2}{U}", "Instant",
    "Gain control of target creature until end of turn."
  ]

private def trRemoveFromCombat : CardDef :=
  fromOracle [
    "Recon Training Test", "{W}", "Instant",
    "Remove target attacking creature from combat."
  ]

private def trExtraCombat : CardDef :=
  fromOracle [
    "Relentless Training Test", "{3}{R}", "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def trTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Training", "{2}{W}", "Legendary Planeswalker — Tamiyo", "4",
    "+1: You gain 1 life."
  ]

private def trHardenedScales : CardDef :=
  fromOracle [
    "Hardened Scales Training Test", "{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

private def trDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Season Training Test", "{4}{G}", "Enchantment",
    "If an effect would put one or more counters on a permanent you control, it puts twice that many of those counters on that permanent instead."
  ]

private def trNoCountersAura : CardDef :=
  fromOracle [
    "Solemn Seal Training Test", "{1}{U}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't become untapped and can't have counters put on it."
  ]

private def trCounterWatcher : CardDef :=
  fromOracle [
    "Counter Scribe Training Test", "{1}{W}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature you control, you gain 1 life."
  ]

private def trPermanentDoubler : CardDef :=
  fromOracle [
    "Soldier Echo Training Test", "{3}{W}", "Enchantment",
    "If a triggered ability of a Soldier you control triggers, that ability triggers an additional time."
  ]

private def trAttackDoubler : CardDef :=
  fromOracle [
    "Isshin Echo Training Test", "{2}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def trEtbDoubler : CardDef :=
  fromOracle [
    "Panharmonicon Training Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def trDiesDoubler : CardDef :=
  fromOracle [
    "Teysa Echo Training Test", "{2}{W}{B}", "Enchantment",
    "If a creature dying causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def trAttackTriggerWatcher : CardDef :=
  fromOracle [
    "Attack Echo Watcher Training Test", "{2}{R}", "Enchantment",
    "Whenever a creature attacking causes a triggered ability of a permanent you control to trigger, you gain 1 life."
  ]

-- 1a. Structural AST, `MechanicKeyword.training`, `TriggerPattern.{attacksWithGreaterPower,trains}`,
-- `PermanentOp.train`, `HasTextChange` identity, negative parse guards, and canonical `ToOracle` round-trips
#guard
  let kw := Keyword.training
  let tag := KeywordTag.simple (.mechanic .training)
  let exp := KeywordAbility.expand kw
  let tc : Array TextChange := #[.replaceCreatureType .soldier .goblin, .replaceColorWord .white .green]
  MechanicKeyword.training.oracleName == "training" &&
  MechanicKeyword.ofName? "training" == some .training &&
  SimpleKeyword.ofName? "Training" == some (.mechanic .training) &&
  SimpleKeyword.ofName? "training" == some (.mechanic .training) &&
  Parser.parseKeywordAbility "Training" == some kw &&
  Parser.parseKeywordAbility "training" == some kw &&
  Parser.parseKeywordAbility "Training 1" == none &&
  Parser.parseKeywordAbility "Training {1}" == none &&
  Parser.parseKeywordAbility "Training — {W}" == none &&
  kw.isCumulative &&
  KeywordAbility.hasTraining #[kw] &&
  kw.matchesTag tag &&
  !Keyword.flying.matchesTag tag &&
  kw.displayOrder < (KeywordAbility.ward (CostSpec.ofMana ManaCost.empty)).displayOrder &&
  HasTextChange.applyTextChanges tc kw == kw &&
  exp.triggeredAbilities.size == 1 &&
  exp.staticAbilities.isEmpty &&
  exp.activatedAbilities.isEmpty &&
  exp.specialActions.isEmpty &&
  exp.additionalCosts.isEmpty &&
  exp.alternativeCosts.isEmpty &&
  exp.spellInstructions.isEmpty &&
  (match exp.triggeredAbilities[0]? with
   | some tr =>
     tr.word == .whenever &&
     tr.pattern == .attacksWithGreaterPower (.sameAs .this) &&
     tr.pattern.isAttackTrigger &&
     !tr.pattern.usesLookBack &&
     tr.interveningIf?.isNone &&
     tr.effect.targets.slots.isEmpty &&
     tr.effect.body == .permanent (.train .this)
   | none => false) &&
  (match trWhenTrains.triggeredAbilities[0]? with
   | some tr =>
     tr.word == .when &&
     tr.pattern == .trains (.sameAs .this) &&
     !tr.pattern.isAttackTrigger &&
     !tr.pattern.usesLookBack
   | none => false) &&
  (match trExplicitAttack.triggeredAbilities[0]? with
   | some tr =>
     tr.word == .whenever &&
     tr.pattern == .attacksWithGreaterPower (.sameAs .this) &&
     tr.pattern.isAttackTrigger &&
     tr.interveningIf?.isNone
   | none => false) &&
  CounterKind.keywordCounters.all (fun (_, k) => k != kw) &&
  -- Canonical Oracle rendering & structural `BEq CardDef` round-trips
  trRoundtripOk trInitiate &&
  trRoundtripOk trArcher &&
  trRoundtripOk trFlyer &&
  trRoundtripOk trTrainee22 &&
  trRoundtripOk trDoubleTraining &&
  trRoundtripOk trWhenTrains &&
  trRoundtripOk trWheneverTrains &&
  trRoundtripOk trTeamTrainsWatcher &&
  trRoundtripOk trAnyTrainsWatcher &&
  trRoundtripOk trBatchTrainsWatcher &&
  trRoundtripOk trAuraTrainsWatcher &&
  trRoundtripOk trExplicitAttack &&
  trRoundtripOk trExplicitControlledAttack &&
  trRoundtripOk trShroudTrainee &&
  trRoundtripOk trProtWhiteTrainee &&
  trRoundtripOk trMyriadTrainee &&
  trRoundtripOk trSneakTrainee &&
  trRoundtripOk trVehicleTrainee &&
  trRoundtripOk trMorphTrainee &&
  trRoundtripOk trDfcTrainee &&
  trRoundtripOk trGlobalLord &&
  trRoundtripOk trTribalLord &&
  trRoundtripOk trEquipment &&
  trRoundtripOk trAura &&
  trRoundtripOk trTempGrant &&
  trRoundtripOk trMassGrant &&
  trRoundtripOk trTokenMaker &&
  trRoundtripOk trMaxSpeedCard &&
  trRoundtripOk trSolvedCase &&
  trRoundtripOk trInfinityCard &&
  trRoundtripOk trBackupCard &&
  trRoundtripOk trPredicateBuff &&
  trRoundtripOk trPredicateDepFlying &&
  trRoundtripOk trWithoutCantBlock &&
  trRoundtripOk trLoseTraining &&
  trRoundtripOk trCantHaveTraining &&
  trInitiate.renderFullOracle.contains "Training" &&
  trWhenTrains.renderFullOracle.contains "When this creature trains, draw a card." &&
  trWheneverTrains.renderFullOracle.contains "Whenever this creature trains, you gain 1 life." &&
  trTeamTrainsWatcher.renderFullOracle.contains "Whenever a creature you control trains, you gain 2 life." &&
  trBatchTrainsWatcher.renderFullOracle.contains "Whenever one or more creatures you control train, draw a card." &&
  trExplicitAttack.renderFullOracle.contains "Whenever this creature and at least one other creature with power greater than this creature's power attack, put a +1/+1 counter on this permanent."

/-! ### 2. CR 702.149a Core Declare-Attackers Trigger Semantics -/

-- 2a. Power comparisons (strictly greater, equal, lesser, solo, multiple stronger allies,
-- ascending chain, negative power, Layer 7b/7c/7d, and CR 508.1f tapped-attacker static bonus)
#guard
  -- (i) 1/2 Training + 2/2 ally -> triggers once, pauses on stack before counter, resolves to 2/3
  let g0 := addPermanent (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let id1 := (namedPermanent g0 "Hopeful Trainee Test").id
  let bear := (namedPermanent g0 "Vanilla Bear Training Test").id
  let gStack := trDeclareAttackersToStack g0 #[id1, bear]
  let gRes := Idle.settle gStack 20
  let basicOk :=
    gStack.step == .declareAttackers &&
    gStack.stack.size == 1 &&
    trCounters gStack id1 == 0 &&
    trTrainedCount gStack == 0 &&
    trCounters gRes id1 == 1 &&
    gRes.power (gRes.object! id1) == 2 &&
    gRes.toughness (gRes.object! id1) == 3 &&
    trTrainedCount gRes == 1
  -- (ii) Attacking alone, equal power (2/2 + 2/2), lesser power (2/2 + 1/1) -> NO trigger!
  let gSolo := trDeclareAttackersToStack (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩)
    #[(namedPermanent (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩) "Hopeful Trainee Test").id]
  let gEq0 := addPermanent (addPermanent trMain trTrainee22 ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let gEq := trDeclareAttackersToStack gEq0
    #[(namedPermanent gEq0 "Militia Trainee Test").id, (namedPermanent gEq0 "Vanilla Bear Training Test").id]
  let gLt0 := addPermanent (addPermanent trMain trTrainee22 ⟨0⟩ ⟨0⟩) trVanilla11 ⟨0⟩ ⟨0⟩
  let gLt := trDeclareAttackersToStack gLt0
    #[(namedPermanent gLt0 "Militia Trainee Test").id, (namedPermanent gLt0 "Vanilla Squire Training Test").id]
  let noTrigSmallOk :=
    gSolo.stack.isEmpty && gEq.stack.isEmpty && gLt.stack.isEmpty &&
    trTrainedCount gSolo == 0 && trTrainedCount gEq == 0 && trTrainedCount gLt == 0
  -- (iii) Multiple stronger allies (1/2 Training + 2/2 + 4/4) -> triggers ONCE, NOT twice!
  let gMulti0 := addPermanent (addPermanent (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩) trVanilla44 ⟨0⟩ ⟨0⟩
  let mId := (namedPermanent gMulti0 "Hopeful Trainee Test").id
  let gMultiStack := trDeclareAttackersToStack gMulti0
    #[mId, (namedPermanent gMulti0 "Vanilla Bear Training Test").id, (namedPermanent gMulti0 "Vanilla Beast Training Test").id]
  let gMultiRes := Idle.settle gMultiStack 20
  let multiOnceOk := gMultiStack.stack.size == 1 && trCounters gMultiRes mId == 1 && trTrainedCount gMultiRes == 1
  -- (iv) Ascending chain: 1/2 Training + 2/2 Training + 3/3 Training -> 1/2 & 2/2 trigger, 3/3 does NOT!
  let gCh0 := addPermanent (addPermanent (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩) trTrainee22 ⟨0⟩ ⟨0⟩) trTrainee33 ⟨0⟩ ⟨0⟩
  let c1 := (namedPermanent gCh0 "Hopeful Trainee Test").id
  let c2 := (namedPermanent gCh0 "Militia Trainee Test").id
  let c3 := (namedPermanent gCh0 "Veteran Trainee Test").id
  let gChStack := trDeclareAttackersToStack gCh0 #[c1, c2, c3]
  let gChRes := Idle.settle gChStack 30
  let chainOk :=
    gChStack.stack.size == 2 &&
    trCounters gChRes c1 == 1 &&
    trCounters gChRes c2 == 1 &&
    trCounters gChRes c3 == 0 &&
    trTrainedCount gChRes == 2
  -- (v) Negative signed power: -2/2 Training + -1/2 ally -> triggers; -1/2 Training + 0/2 ally -> triggers;
  -- -2/2 Training + -2/2 ally -> does NOT trigger!
  let gNeg0 := addPermanent (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩) trVanilla11 ⟨0⟩ ⟨0⟩
  let nTr := (namedPermanent gNeg0 "Hopeful Trainee Test").id
  let nAl := (namedPermanent gNeg0 "Vanilla Squire Training Test").id
  let gNegWin := (gNeg0.createEffect (.pump nTr (-3) 0)).createEffect (.pump nAl (-2) 0)
  let gNegTie := (gNeg0.createEffect (.pump nTr (-3) 0)).createEffect (.pump nAl (-3) 0)
  let gNegZero0 := addPermanent (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩) trVanilla02 ⟨0⟩ ⟨0⟩
  let nzTr := (namedPermanent gNegZero0 "Hopeful Trainee Test").id
  let nzAl := (namedPermanent gNegZero0 "Vanilla Walless Training Test").id
  let gNegZero := gNegZero0.createEffect (.pump nzTr (-2) 0)
  let negPowOk :=
    gNegWin.power (gNegWin.object! nTr) == (-2) && gNegWin.power (gNegWin.object! nAl) == (-1) &&
    trCounters (Idle.settle (trDeclareAttackersToStack gNegWin #[nTr, nAl]) 20) nTr == 1 &&
    (trDeclareAttackersToStack gNegTie #[nTr, nAl]).stack.isEmpty &&
    trCounters (Idle.settle (trDeclareAttackersToStack gNegZero #[nzTr, nzAl]) 20) nzTr == 1
  -- (vi) Layer 7a–7d power evaluation:
  -- Anthem keeps 2/2 vs 2/2 equal (3/3 vs 3/3 -> no trigger); Equipment +2/+0 on ally breaks tie;
  -- Layer 7b setBasePT 4/4 on 1/1 ally triggers 2/2 Training;
  -- Layer 7d switchPT turns 1/4 Turtle into 4/1 -> triggers 2/2 Training;
  -- CR 508.1f tapped static bonus ("As long as this creature is tapped, it gets +2/+0") makes 1/2 ally
  -- a 3/2 tapped attacker BEFORE CR 508.1m triggers check -> triggers 2/2 Training!
  let gAnt0 := addPermanent (addPermanent (addPermanent trMain trAnthem ⟨0⟩ ⟨0⟩) trTrainee22 ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let antNoTrig := (trDeclareAttackersToStack gAnt0
    #[(namedPermanent gAnt0 "Militia Trainee Test").id, (namedPermanent gAnt0 "Vanilla Bear Training Test").id]).stack.isEmpty
  let gEqp0 := trEveryColor (addPermanent (addPermanent (addPermanent trMain trTrainee22 ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩) trPowerSword ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let eqpTr := (namedPermanent gEqp0 "Militia Trainee Test").id
  let eqpBear := (namedPermanent gEqp0 "Vanilla Bear Training Test").id
  let eqpSw := (namedPermanent gEqp0 "Heavy Greatsword Training Test").id
  let gEqp1 := Idle.settle (mustApply (mustApply (mustApply gEqp0 ⟨0⟩ (.activate eqpSw 0)) ⟨0⟩ (.target (.permanent eqpBear))) ⟨0⟩ .pay) 20
  let eqpTriggers := trCounters (Idle.settle (trDeclareAttackersToStack gEqp1 #[eqpTr, eqpBear]) 20) eqpTr == 1
  let gL7b0 := addPermanent (addPermanent trMain trTrainee22 ⟨0⟩ ⟨0⟩) trVanilla11 ⟨0⟩ ⟨0⟩
  let l7bTr := (namedPermanent gL7b0 "Militia Trainee Test").id
  let l7bAl := (namedPermanent gL7b0 "Vanilla Squire Training Test").id
  let gL7b1 := gL7b0.createEffect (.layered (.objects #[l7bAl]) (.ptSet 4 4) .untilEndOfTurn)
  let l7bTriggers := trCounters (Idle.settle (trDeclareAttackersToStack gL7b1 #[l7bTr, l7bAl]) 20) l7bTr == 1
  let gL7d0 := addPermanent (addPermanent trMain trTrainee22 ⟨0⟩ ⟨0⟩) trVanilla14 ⟨0⟩ ⟨0⟩
  let l7dTr := (namedPermanent gL7d0 "Militia Trainee Test").id
  let l7dAl := (namedPermanent gL7d0 "Vanilla Turtle Training Test").id
  let gL7d1 := gL7d0.createEffect (.layered (.objects #[l7dAl]) .ptSwitch .untilEndOfTurn)
  let l7dTriggers :=
    (trDeclareAttackersToStack gL7d0 #[l7dTr, l7dAl]).stack.isEmpty &&
    trCounters (Idle.settle (trDeclareAttackersToStack gL7d1 #[l7dTr, l7dAl]) 20) l7dTr == 1
  let gTap0 := addPermanent (addPermanent trMain trTrainee22 ⟨0⟩ ⟨0⟩) trTappedBuffAlly ⟨0⟩ ⟨0⟩
  let tapTr := (namedPermanent gTap0 "Militia Trainee Test").id
  let tapAl := (namedPermanent gTap0 "Tapping Charger Training Test").id
  let tappedBonusTriggers := trCounters (Idle.settle (trDeclareAttackersToStack gTap0 #[tapTr, tapAl]) 20) tapTr == 1
  basicOk && noTrigSmallOk && multiOnceOk && chainOk && negPowOk &&
    antNoTrig && eqpTriggers && l7bTriggers && l7dTriggers && tappedBonusTriggers

-- 2b. No intervening-if clause (CR 603.4) & split attack destinations (planeswalker / player)
#guard
  let gBase := addPermanent (addPermanent trMain trWhenTrains ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let trId := (namedPermanent gBase "Ollenbock Trainee Test").id
  let bearId := (namedPermanent gBase "Vanilla Bear Training Test").id
  -- (i) Pump Training creature (+3/+3 -> 4/5 > 2/2) while trigger is on stack -> STILL resolves & trains!
  let gPump0 := addToHand (trEveryColor gBase ⟨0⟩ 4) trPumpSpell ⟨0⟩
  let pumpSp := (handCardNamed gPump0 ⟨0⟩ "Giant Growth Training Test").id
  let gPumpStack := trEveryColor (trDeclareAttackersToStack gPump0 #[trId, bearId]) ⟨0⟩ 4
  let handBeforePump := (gPumpStack.player ⟨0⟩).hand.size - 1
  let gPumpRes := Idle.settle (mustApply (mustApply (mustApply gPumpStack ⟨0⟩ (.cast pumpSp)) ⟨0⟩ (.target (.permanent trId))) ⟨0⟩ .pay) 30
  let pumpMidOk :=
    trCounters gPumpRes trId == 1 &&
    trTrainedCount gPumpRes == 1 &&
    (gPumpRes.player ⟨0⟩).hand.size == handBeforePump + 1
  -- (ii) Shrink stronger ally (-3/-0 -> -1/2) OR destroy stronger ally while trigger is on stack -> STILL resolves & trains!
  let gShr0 := addToHand (trEveryColor gBase ⟨0⟩ 4) trShrinkSpell ⟨0⟩
  let shrSp := (handCardNamed gShr0 ⟨0⟩ "Shrink Training Test").id
  let gShrStack := trEveryColor (trDeclareAttackersToStack gShr0 #[trId, bearId]) ⟨0⟩ 4
  let gShrRes := Idle.settle (mustApply (mustApply (mustApply gShrStack ⟨0⟩ (.cast shrSp)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) 30
  let gKil0 := addToHand (trEveryColor gBase ⟨0⟩ 4) trMurder ⟨0⟩
  let kilSp := (handCardNamed gKil0 ⟨0⟩ "Murder Training Test").id
  let gKilStack := trEveryColor (trDeclareAttackersToStack gKil0 #[trId, bearId]) ⟨0⟩ 4
  let gKilRes := Idle.settle (mustApply (mustApply (mustApply gKilStack ⟨0⟩ (.cast kilSp)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) 30
  let allyChangedOk :=
    trCounters gShrRes trId == 1 && trTrainedCount gShrRes == 1 &&
    !onBattlefield gKilRes "Vanilla Bear Training Test" &&
    trCounters gKilRes trId == 1 && trTrainedCount gKilRes == 1
  -- (iii) Pumping an equal-power ally AFTER Declare Attackers does NOT retroactively trigger Training!
  let gLate0 := addToHand (trEveryColor (addPermanent (addPermanent trMain trTrainee22 ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) trPumpSpell ⟨0⟩
  let lateTr := (namedPermanent gLate0 "Militia Trainee Test").id
  let lateBear := (namedPermanent gLate0 "Vanilla Bear Training Test").id
  let lateSp := (handCardNamed gLate0 ⟨0⟩ "Giant Growth Training Test").id
  let gLateStack := trEveryColor (trDeclareAttackersToStack gLate0 #[lateTr, lateBear]) ⟨0⟩ 4
  let gLateAfter := Idle.settle (mustApply (mustApply (mustApply gLateStack ⟨0⟩ (.cast lateSp)) ⟨0⟩ (.target (.permanent lateBear))) ⟨0⟩ .pay) 20
  let noRetroOk := gLateStack.stack.isEmpty && trCounters gLateAfter lateTr == 0 && trTrainedCount gLateAfter == 0
  -- (iv) Split attack destinations: Training attacks planeswalker while stronger ally attacks player,
  -- vice versa, AND both attack the planeswalker -> ALL trigger Training!
  let gPw0 := addPermanent (addPermanent (FraRulingTests.enterPermanent trMain trTestPlaneswalker ⟨1⟩) trInitiate ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let pwId := (namedPermanent gPw0 "Test Walker Training").id
  let pwTr := (namedPermanent gPw0 "Hopeful Trainee Test").id
  let pwAl := (namedPermanent gPw0 "Vanilla Bear Training Test").id
  let gPwA := Idle.settle (trDeclareAttackersToStack gPw0 #[pwTr, pwAl] (planeswalkers? := some #[some pwId, none])) 20
  let gPwB := Idle.settle (trDeclareAttackersToStack gPw0 #[pwTr, pwAl] (planeswalkers? := some #[none, some pwId])) 20
  let gPwBoth := Idle.settle (trDeclareAttackersToStack gPw0 #[pwTr, pwAl] (pwId? := some pwId)) 20
  let splitPwOk :=
    trCounters gPwA pwTr == 1 &&
    trCounters gPwB pwTr == 1 &&
    trCounters gPwBoth pwTr == 1
  pumpMidOk && allyChangedOk && noRetroOk && splitPwOk

-- 2c. Non-trigger guards: entering attacking via Myriad (CR 508.4 / 702.116) & Sneak (CR 508.4 / 702.190),
-- blocking alongside a stronger blocker, idle creatures, and non-battlefield zones (CR 113.6)
#guard
  -- (i) Myriad in 3-player FFA:
  -- 1/2 `Myriad, training` + 5/5 `Myriad` declared attacking opp1: original 1/2 trains once from the
  -- declared 5/5, while the 1/2 Myriad token entering attacking opp2 alongside the 5/5 Myriad token
  -- NEVER triggers Training (CR 508.4)!
  -- Also: 1/2 Training attacking alone alongside a 5/5 Myriad? Wait: test 1/2 `Myriad, training`
  -- attacking alone -> creates 1/2 token, neither triggers; and 1/2 Training + 5/5 Myriad token ->
  -- 1/2 Training declared attacking + 5/5 Myriad NOT declared? Both declared -> tested above;
  -- specifically verify the entering 1/2 Myriad token has 0 counters even with the 5/5 Myriad token!
  let gMyr0 := skipTo miniThreePlayer .precombatMain 40
  let apM := gMyr0.activePlayer
  let oppsM := gMyr0.livingOpponents apM
  let oppM1 := oppsM[0]!.id
  let oppM2 := oppsM[1]!.id
  let gMyr1 := addPermanent (addPermanent gMyr0 trMyriadTrainee apM apM) trMyriadGiant apM apM
  let mTr := (namedPermanent gMyr1 "Legion Trainee Test").id
  let mGi := (namedPermanent gMyr1 "Legion Giant Training Test").id
  let gMyrBlk := skipToPending (Idle.settle (trDeclareAttackersToStack gMyr1 #[mTr, mGi] (defender := oppM1)) 40) .declareBlockers 40
  let mToks := gMyrBlk.battlefield.filter (fun o => o.printed.isToken && gMyrBlk.name o == "Legion Trainee Test")
  let myriadOk :=
    trCounters gMyrBlk mTr == 1 &&
    mToks.size == 1 &&
    mToks.all (fun t => t.status.attacking && t.status.attackingTarget == some (.player oppM2) &&
      trCounters gMyrBlk t.id == 0)
  -- (ii) Sneak (CR 702.190 / 508.4):
  -- (ii-a) 1/2 `Sneak, training` enters tapped and attacking alongside an attacking 3/3 -> NO trigger!
  let gSnkA0 := addToHand (trEveryColor (addPermanent (addPermanent trMain trVanilla11 ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) trSneakTrainee ⟨0⟩
  let snkSq := (namedPermanent gSnkA0 "Vanilla Squire Training Test").id
  let snkCen := (namedPermanent gSnkA0 "Vanilla Centaur Training Test").id
  let snkTrCard := (handCardNamed gSnkA0 ⟨0⟩ "Shadow Ninja Trainee Test").id
  let gSnkAUnb := trEveryColor (mustApply (trAttackIntoBlockers gSnkA0 #[snkSq, snkCen]) ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 6
  let gSnkARes := Idle.settle (mustApply (mustApply gSnkAUnb ⟨0⟩ (.castWithSneak snkTrCard snkSq)) ⟨0⟩ .pay) 30
  let snkAObj? := gSnkARes.battlefield.find? (fun o => gSnkARes.name o == "Shadow Ninja Trainee Test")
  -- (ii-b) 5/5 `Sneak` enters tapped and attacking alongside an attacking 1/2 Training (that attacked
  -- with a 1/1) -> does NOT trigger the 1/2 Training!
  let gSnkB0 := addToHand (trEveryColor (addPermanent (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩) trVanilla11 ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) trSneakGiant ⟨0⟩
  let snkBTr := (namedPermanent gSnkB0 "Hopeful Trainee Test").id
  let snkBSq := (namedPermanent gSnkB0 "Vanilla Squire Training Test").id
  let snkGiCard := (handCardNamed gSnkB0 ⟨0⟩ "Shadow Giant Training Test").id
  let gSnkBUnb := trEveryColor (mustApply (trAttackIntoBlockers gSnkB0 #[snkBTr, snkBSq]) ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 6
  let gSnkBRes := Idle.settle (mustApply (mustApply gSnkBUnb ⟨0⟩ (.castWithSneak snkGiCard snkBSq)) ⟨0⟩ .pay) 30
  let sneakOk :=
    snkAObj?.any (fun o => trCounters gSnkARes o.id == 0) &&
    trTrainedCount gSnkARes == 0 &&
    trCounters gSnkBRes snkBTr == 0 &&
    trTrainedCount gSnkBRes == 0
  -- (iii) Blocking alongside a stronger blocker -> NO trigger!
  let gBlk0 := addPermanent (addPermanent (addPermanent trMain trVanilla44 ⟨0⟩ ⟨0⟩) trInitiate ⟨1⟩ ⟨1⟩) trVanilla33 ⟨1⟩ ⟨1⟩
  let blkAtk := (namedPermanent gBlk0 "Vanilla Beast Training Test").id
  let blkTr := (namedPermanent gBlk0 "Hopeful Trainee Test").id
  let blkAl := (namedPermanent gBlk0 "Vanilla Centaur Training Test").id
  let gBlkAfter := Idle.settle (mustApply (trAttackIntoBlockers gBlk0 #[blkAtk]) ⟨1⟩ (.declareBlockers #[(blkTr, blkAtk), (blkAl, blkAtk)])) 20
  let blockingNoTrigOk := trCounters gBlkAfter blkTr == 0 && trTrainedCount gBlkAfter == 0
  -- (iv) Idle Training creature when stronger allies attack, AND idle stronger creature when Training attacks alone
  let gIdle0 := addPermanent (addPermanent (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩
  let idleTr := (namedPermanent gIdle0 "Hopeful Trainee Test").id
  let idle22 := (namedPermanent gIdle0 "Vanilla Bear Training Test").id
  let idle33 := (namedPermanent gIdle0 "Vanilla Centaur Training Test").id
  let idleNoTrigOk :=
    (trDeclareAttackersToStack gIdle0 #[idle22, idle33]).stack.isEmpty &&
    (trDeclareAttackersToStack gIdle0 #[idleTr]).stack.isEmpty
  -- (v) Non-battlefield zones (hand, graveyard, exile) never trigger Training (CR 113.6)
  let gZone0 := insertObject (insertObject (addToHand (addPermanent (addPermanent trMain trVanilla11 ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩) trInitiate ⟨0⟩)
    trInitiate ⟨0⟩ (.graveyard ⟨0⟩)) trInitiate ⟨0⟩ .exile
  let nonBfNoTrigOk :=
    (trDeclareAttackersToStack gZone0
      #[(namedPermanent gZone0 "Vanilla Squire Training Test").id, (namedPermanent gZone0 "Vanilla Centaur Training Test").id]).stack.isEmpty
  myriadOk && sneakOk && blockingNoTrigOk && idleNoTrigOk && nonBfNoTrigOk

-- 2d. Combat timing & interactions: Skulk (CR 702.118), Mentor + Training simultaneous trigger
-- ordering (CR 603.3b / 608.2b / 702.134), non-targeting through Shroud & Protection (CR 115.10a),
-- crewed Vehicle (CR 702.122), and extra combat phases
#guard
  -- (i) Skulk (CR 702.118): 1/2 `Skulk, training` attacks with 3/3 -> trains to 2/3 in Declare
  -- Attackers before Declare Blockers -> 2/2 blocker CAN block it! Attacking alone stays 1/2 ->
  -- 2/2 CANNOT block it!
  let gSk0 := addPermanent (addPermanent (addPermanent trMain trSkulkTrainee ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩) trVanilla22 ⟨1⟩ ⟨1⟩
  let skTr := (namedPermanent gSk0 "Shadow Trainee Test").id
  let skAl := (namedPermanent gSk0 "Vanilla Centaur Training Test").id
  let skBlk := (namedPermanent gSk0 "Vanilla Bear Training Test").id
  let gSkTrained := trAttackIntoBlockers gSk0 #[skTr, skAl]
  let gSkSolo := trAttackIntoBlockers gSk0 #[skTr]
  let skulkOk :=
    gSkTrained.power (gSkTrained.object! skTr) == 2 &&
    gSkTrained.canBlock (gSkTrained.object! skBlk) (gSkTrained.object! skTr) &&
    trIsOk (gSkTrained.declareBlockers ⟨1⟩ #[(skBlk, skTr)]) &&
    gSkSolo.power (gSkSolo.object! skTr) == 1 &&
    !gSkSolo.canBlock (gSkSolo.object! skBlk) (gSkSolo.object! skTr) &&
    trIsErr (gSkSolo.declareBlockers ⟨1⟩ #[(skBlk, skTr)])
  -- (ii) Mentor + Training simultaneous attack triggers (CR 603.3b / 608.2b / 702.134):
  -- 2/2 Mentor + 1/2 Training (`Ollenbock Trainee Test`, draws when it trains) attack together!
  let gMn0 := addPermanent (addPermanent trMain trMentor22 ⟨0⟩ ⟨0⟩) trWhenTrains ⟨0⟩ ⟨0⟩
  let mnId := (namedPermanent gMn0 "Drillmaster Training Test").id
  let trId := (namedPermanent gMn0 "Ollenbock Trainee Test").id
  let gMnDecl := mustApply (skipToPending gMn0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[mnId, trId] (defender := some ⟨1⟩))
  let (trainIdx, mentIdx) : Nat × Nat :=
    match gMnDecl.waitingTriggers.toList.zipIdx.find? (fun (t, _) => t.source.id == trId),
          gMnDecl.waitingTriggers.toList.zipIdx.find? (fun (t, _) => t.source.id == mnId) with
    | some (_, ti), some (_, mi) => (ti, mi)
    | _, _ => (0, 1)
  -- Order A: Mentor on bottom, Training on top -> Training resolves first (2/3, trains!), Mentor fizzles -> 1 counter!
  let gOrdA1 := mustApply gMnDecl ⟨0⟩ (.stackTriggers #[mentIdx, trainIdx])
  let gOrdA2 :=
    match gOrdA1.pending with
    | .chooseTargets p => mustApply gOrdA1 p (.target (.permanent trId))
    | _ => gOrdA1
  let gOrdARes := Idle.settle gOrdA2 30
  -- Order B: Training on bottom, Mentor on top -> Mentor resolves first (2/3, does NOT train!),
  -- then Training still resolves (no intervening-if!) -> 3/4, trains once -> 2 counters!
  let gOrdB1 := mustApply gMnDecl ⟨0⟩ (.stackTriggers #[trainIdx, mentIdx])
  let gOrdB2 :=
    match gOrdB1.pending with
    | .chooseTargets p => mustApply gOrdB1 p (.target (.permanent trId))
    | _ => gOrdB1
  let gOrdBRes := Idle.settle gOrdB2 30
  let mentorOrderOk :=
    gMnDecl.waitingTriggers.size == 2 &&
    trCounters gOrdARes trId == 1 && gOrdARes.power (gOrdARes.object! trId) == 2 && trTrainedCount gOrdARes == 1 &&
    trCounters gOrdBRes trId == 2 && gOrdBRes.power (gOrdBRes.object! trId) == 3 && trTrainedCount gOrdBRes == 1
  -- (iii) Non-targeting (CR 115.10a): works through Shroud (CR 702.18a) AND Protection from white (CR 702.16b)!
  let gSh0 := addPermanent (addPermanent trMain trShroudTrainee ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let shId := (namedPermanent gSh0 "Veiled Trainee Test").id
  let shAl := (namedPermanent gSh0 "Vanilla Bear Training Test").id
  let gPr0 := addPermanent (addPermanent trMain trProtWhiteTrainee ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let prId := (namedPermanent gPr0 "Whiteward Trainee Test").id
  let prAl := (namedPermanent gPr0 "Vanilla Bear Training Test").id
  let nonTargetOk :=
    trCounters (Idle.settle (trDeclareAttackersToStack gSh0 #[shId, shAl]) 20) shId == 1 &&
    trCounters (Idle.settle (trDeclareAttackersToStack gPr0 #[prId, prAl]) 20) prId == 1
  -- (iv) Crewed Vehicle (2/2 Training) attacking alongside 3/3 -> trains to 3/3 and retains counter past cleanup!
  let gVh0 := addPermanent (addPermanent (addPermanent trMain trVehicleTrainee ⟨0⟩ ⟨0⟩) trVanilla11 ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩
  let vhId := (namedPermanent gVh0 "Training Chariot Test").id
  let crewId := (namedPermanent gVh0 "Vanilla Squire Training Test").id
  let vhAl := (namedPermanent gVh0 "Vanilla Centaur Training Test").id
  let gVhCrew := Idle.settle (mustApply (mustApply gVh0 ⟨0⟩ (.activate vhId 0)) ⟨0⟩ (.choosePermanents #[crewId])) 20
  let gVhRes := Idle.settle (trDeclareAttackersToStack gVhCrew #[vhId, vhAl]) 20
  let gVhNext := trNextMainOf gVhRes ⟨1⟩
  let vehicleOk :=
    trCounters gVhRes vhId == 1 &&
    gVhRes.power (gVhRes.object! vhId) == 3 &&
    !gVhNext.isCreature (gVhNext.object! vhId) &&
    trCounters gVhNext vhId == 1
  -- (v) Extra combat phases:
  -- 1/2 Training + 3/3: Combat 1 -> trains to 2/3, Combat 2 -> 2 < 3 so trains AGAIN to 3/4!
  -- 1/2 Training + 2/2: Combat 1 -> trains to 2/3, Combat 2 -> 2 == 2 so does NOT trigger!
  let gEc30 := addToHand (trEveryColor (addPermanent (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) trExtraCombat ⟨0⟩
  let ec3Tr := (namedPermanent gEc30 "Hopeful Trainee Test").id
  let ec3Al := (namedPermanent gEc30 "Vanilla Centaur Training Test").id
  let ec3Sp := (handCardNamed gEc30 ⟨0⟩ "Relentless Training Test").id
  let gEc3C1 := skipTo (mustApply (trAttackIntoBlockers gEc30 #[ec3Tr, ec3Al]) ⟨1⟩ (.declareBlockers #[])) .postcombatMain 40
  let gEc3Extra := Idle.settle (mustApply (mustApply (trEveryColor gEc3C1 ⟨0⟩ 6) ⟨0⟩ (.cast ec3Sp)) ⟨0⟩ .pay) 30
  let gEc3C2 := Idle.settle (trDeclareAttackersToStack gEc3Extra #[ec3Tr, ec3Al]) 30
  let gEc20 := addToHand (trEveryColor (addPermanent (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) trExtraCombat ⟨0⟩
  let ec2Tr := (namedPermanent gEc20 "Hopeful Trainee Test").id
  let ec2Al := (namedPermanent gEc20 "Vanilla Bear Training Test").id
  let ec2Sp := (handCardNamed gEc20 ⟨0⟩ "Relentless Training Test").id
  let gEc2C1 := skipTo (mustApply (trAttackIntoBlockers gEc20 #[ec2Tr, ec2Al]) ⟨1⟩ (.declareBlockers #[])) .postcombatMain 40
  let gEc2Extra := Idle.settle (mustApply (mustApply (trEveryColor gEc2C1 ⟨0⟩ 6) ⟨0⟩ (.cast ec2Sp)) ⟨0⟩ .pay) 30
  let gEc2C2Stack := trDeclareAttackersToStack gEc2Extra #[ec2Tr, ec2Al]
  let extraCombatOk :=
    trCounters gEc3C1 ec3Tr == 1 && trCounters gEc3C2 ec3Tr == 2 && trTrainedCount gEc3C2 == 2 &&
    trCounters gEc2C1 ec2Tr == 1 && gEc2C2Stack.stack.isEmpty && trCounters gEc2C2Stack ec2Tr == 1
  skulkOk && mentorOrderOk && nonTargetOk && vehicleOk && extraCombatOk

/-! ### 3. CR 702.149c `"When this creature trains"`, Counter Rules, & Mid-Stack Edge Cases -/

-- 3a. CR 702.149c watchers, non-training counter exclusion, `cantHaveCountersPutOn` (CR 101.2),
-- CR 614.16 / 616.1 counter replacements (incl. pause-safe non-commuting ordering `4` vs. `3`),
-- CR 122.6 counter trigger reaction, and CR 704.5q annihilation still counting as training
#guard
  -- (i) Self (`When` & `Whenever`), team (`Whenever a creature you control trains`), batched
  -- (`Whenever one or more creatures you control train`), and Aura host (`Whenever enchanted creature trains`)
  let gW0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent trMain trWhenTrains ⟨0⟩ ⟨0⟩) trTeamTrainsWatcher ⟨0⟩ ⟨0⟩) trBatchTrainsWatcher ⟨0⟩ ⟨0⟩) trCounterWatcher ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let wTr := (namedPermanent gW0 "Ollenbock Trainee Test").id
  let wAl := (namedPermanent gW0 "Vanilla Bear Training Test").id
  let gW1 := addAttachedAura gW0 trAuraTrainsWatcher (gW0.object! wTr) ⟨0⟩ ⟨0⟩
  let handW0 := (gW1.player ⟨0⟩).hand.size
  let gWRes := Idle.settle (trDeclareAttackersToStack gW1 #[wTr, wAl]) 40
  let watchersOk :=
    trCounters gWRes wTr == 1 &&
    trTrainedCount gWRes == 1 &&
    -- Self draw (+1) + batch draw (+1) = +2 cards; team (+2) + Aura (+1) + CR 122.6 counter watcher (+1) = +4 life!
    (gWRes.player ⟨0⟩).hand.size == handW0 + 2 &&
    (gWRes.player ⟨0⟩).life == 24
  -- (ii) Non-training `+1/+1` counter sources do NOT fire `"trains"` triggers:
  -- spell putting `+1/+1` counter on `Ollenbock Trainee Test`, AND explicit non-keyword attack trigger!
  let gSp0 := addToHand (trEveryColor (addPermanent (addPermanent trMain trWhenTrains ⟨0⟩ ⟨0⟩) trTeamTrainsWatcher ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) trCounterSpell ⟨0⟩
  let spTr := (namedPermanent gSp0 "Ollenbock Trainee Test").id
  let spCard := (handCardNamed gSp0 ⟨0⟩ "Add Counter Training Test").id
  let handSp0 := (gSp0.player ⟨0⟩).hand.size - 1
  let gSpRes := Idle.settle (mustApply (mustApply (mustApply gSp0 ⟨0⟩ (.cast spCard)) ⟨0⟩ (.target (.permanent spTr))) ⟨0⟩ .pay) 20
  let gExp0 := addPermanent (addPermanent (addPermanent trMain trExplicitAttack ⟨0⟩ ⟨0⟩) trTeamTrainsWatcher ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let expTr := (namedPermanent gExp0 "Explicit Trainee Test").id
  let expAl := (namedPermanent gExp0 "Vanilla Bear Training Test").id
  let gExpRes := Idle.settle (trDeclareAttackersToStack gExp0 #[expTr, expAl]) 20
  let nonTrainingNoTrainOk :=
    trCounters gSpRes spTr == 1 && trTrainedCount gSpRes == 0 &&
    (gSpRes.player ⟨0⟩).hand.size == handSp0 && (gSpRes.player ⟨0⟩).life == 20 &&
    trCounters gExpRes expTr == 1 && trTrainedCount gExpRes == 0 && (gExpRes.player ⟨0⟩).life == 20
  -- (iii) `cantHaveCountersPutOn` (CR 101.2): Training resolves, 0 counters placed, NO `trained` event, NO draw!
  let gNoC0 := addPermanent (addPermanent trMain trWhenTrains ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let ncTr := (namedPermanent gNoC0 "Ollenbock Trainee Test").id
  let ncAl := (namedPermanent gNoC0 "Vanilla Bear Training Test").id
  let gNoC1 := addAttachedAura gNoC0 trNoCountersAura (gNoC0.object! ncTr) ⟨1⟩ ⟨1⟩
  let handNc0 := (gNoC1.player ⟨0⟩).hand.size
  let gNoCStack := trDeclareAttackersToStack gNoC1 #[ncTr, ncAl]
  let gNoCRes := Idle.settle gNoCStack 20
  let cantPutOk :=
    gNoCStack.stack.size == 1 &&
    trCounters gNoCRes ncTr == 0 &&
    trTrainedCount gNoCRes == 0 &&
    (gNoCRes.player ⟨0⟩).hand.size == handNc0
  -- (iv) Effect-only *Doubling Season* (CR 614.16) doubles Training's effect counters (1 -> 2, 1 train -> 1 draw);
  -- *Hardened Scales* adds +1 (1 -> 2, 1 train -> 1 draw);
  -- Non-commuting *Hardened Scales* + *Doubling Season* pauses with `Pending.chooseReplacement` and
  -- `WorkStep.finishTrain` resumes cleanly in BOTH orders (4 vs. 3 counters, 1 train, 1 draw)!
  let gDs0 := addPermanent (addPermanent (addPermanent trMain trDoublingSeason ⟨0⟩ ⟨0⟩) trWhenTrains ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let dsTr := (namedPermanent gDs0 "Ollenbock Trainee Test").id
  let dsAl := (namedPermanent gDs0 "Vanilla Bear Training Test").id
  let handDs0 := (gDs0.player ⟨0⟩).hand.size
  let gDsRes := Idle.settle (trDeclareAttackersToStack gDs0 #[dsTr, dsAl]) 30
  let gHs0 := addPermanent (addPermanent (addPermanent trMain trHardenedScales ⟨0⟩ ⟨0⟩) trWhenTrains ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let hsTr := (namedPermanent gHs0 "Ollenbock Trainee Test").id
  let hsAl := (namedPermanent gHs0 "Vanilla Bear Training Test").id
  let handHs0 := (gHs0.player ⟨0⟩).hand.size
  let gHsRes := Idle.settle (trDeclareAttackersToStack gHs0 #[hsTr, hsAl]) 30
  let gBoth0 := addPermanent (addPermanent (addPermanent (addPermanent trMain trHardenedScales ⟨0⟩ ⟨0⟩) trDoublingSeason ⟨0⟩ ⟨0⟩) trWhenTrains ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let bTr := (namedPermanent gBoth0 "Ollenbock Trainee Test").id
  let bAl := (namedPermanent gBoth0 "Vanilla Bear Training Test").id
  let handB0 := (gBoth0.player ⟨0⟩).hand.size
  let gBothPrompt := trResolveToPrompt (trDeclareAttackersToStack gBoth0 #[bTr, bAl])
  let replOk :=
    trCounters gDsRes dsTr == 2 && trTrainedCount gDsRes == 1 && (gDsRes.player ⟨0⟩).hand.size == handDs0 + 1 &&
    trCounters gHsRes hsTr == 2 && trTrainedCount gHsRes == 1 && (gHsRes.player ⟨0⟩).hand.size == handHs0 + 1 &&
    (match gBothPrompt.pending with
     | .chooseReplacement p choices =>
       match choices.find? (·.kind == .extraPlusOneCounter), choices.find? (·.kind == .multiplyCountersPut) with
       | some scId, some dbId =>
         let g4 := Idle.settle (mustApply gBothPrompt p (.chooseReplacement scId)) 30
         let g3 := Idle.settle (mustApply gBothPrompt p (.chooseReplacement dbId)) 30
         trCounters g4 bTr == 4 && trTrainedCount g4 == 1 && (g4.player ⟨0⟩).hand.size == handB0 + 1 &&
         trCounters g3 bTr == 3 && trTrainedCount g3 == 1 && (g3.player ⟨0⟩).hand.size == handB0 + 1
       | _, _ => false
     | _ => false)
  -- (v) CR 704.5q `+1/+1` and `-1/-1` counter annihilation: 2/2 Training with a `-1/-1` counter (1/1)
  -- attacks alongside 2/2 -> Training puts a `+1/+1` counter AND trains (CR 702.149c), THEN SBA
  -- CR 704.5q annihilates both counters (leaving 0/+0 counters, 2/2, AND the `"trains"` trigger still resolves)!
  let gAnn0 := addPermanent (addPermanent (addPermanent trMain trTrainee22 ⟨0⟩ ⟨0⟩) trTeamTrainsWatcher ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let annTr := (namedPermanent gAnn0 "Militia Trainee Test").id
  let annAl := (namedPermanent gAnn0 "Vanilla Bear Training Test").id
  let gAnn1 := gAnn0.recordPutCounters annTr .minusOneMinusOne 1 (byPlayer := some ⟨1⟩)
  let gAnnRes := Idle.settle (trDeclareAttackersToStack gAnn1 #[annTr, annAl]) 30
  let annihilateOk :=
    gAnn1.power (gAnn1.object! annTr) == 1 &&
    trCounters gAnnRes annTr .plusOnePlusOne == 0 &&
    trCounters gAnnRes annTr .minusOneMinusOne == 0 &&
    gAnnRes.power (gAnnRes.object! annTr) == 2 &&
    trTrainedCount gAnnRes == 1 &&
    (gAnnRes.player ⟨0⟩).life == 22
  watchersOk && nonTrainingNoTrainOk && cantPutOk && replOk && annihilateOk

-- 3b. Mid-stack source changes: CR 113.7a ability loss, CR 506.4 removal from combat,
-- CR 700.7 / 122.1 becoming noncreature, CR 603.3a / 109.5 mid-stack controller change,
-- and destroy / bounce / exile / blink (CR 400.7) / phasing out (CR 702.26b)
#guard
  let gBase := addPermanent (addPermanent trMain trWheneverTrains ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let trId := (namedPermanent gBase "Savior Trainee Test").id
  let alId := (namedPermanent gBase "Vanilla Bear Training Test").id
  -- (i) CR 113.7a ability loss mid-stack: Training STILL resolves, places counter, and emits `trained`!
  -- Creature's own `"trains"` ability was removed (so +0 from self), while external `Drill Hall` STILL fires (+2)!
  let gLa0 := addPermanent gBase trTeamTrainsWatcher ⟨0⟩ ⟨0⟩
  let gLaStack := (trDeclareAttackersToStack gLa0 #[trId, alId]).createEffect
    (.layered (.objects #[trId]) (.abilities {} .all) .untilEndOfTurn)
  let gLaRes := Idle.settle gLaStack 30
  let loseAllMidOk :=
    trCounters gLaRes trId == 1 &&
    trTrainedCount gLaRes == 1 &&
    (gLaRes.player ⟨0⟩).life == 22
  -- (ii) CR 506.4 removed from combat mid-stack -> STILL places counter and trains (+1 life)!
  let gRf0 := addToHand gBase trRemoveFromCombat ⟨0⟩
  let rfSp := (handCardNamed gRf0 ⟨0⟩ "Recon Training Test").id
  let gRfRes := Idle.settle (mustApply (mustApply (mustApply (trEveryColor (trDeclareAttackersToStack gRf0 #[trId, alId]) ⟨0⟩ 4) ⟨0⟩ (.cast rfSp)) ⟨0⟩ (.target (.permanent trId))) ⟨0⟩ .pay) 30
  let removedFromCombatOk :=
    !(gRfRes.object! trId).status.attacking &&
    trCounters gRfRes trId == 1 &&
    trTrainedCount gRfRes == 1 &&
    (gRfRes.player ⟨0⟩).life == 21
  -- (iii) CR 700.7 / 122.1 becoming noncreature mid-stack -> STILL places counter and trains!
  let gNcStack := (trDeclareAttackersToStack gBase #[trId, alId]).createEffect
    (.layered (.objects #[trId]) (.types .add #[.artifact] #[] #[] #[.creature] #[] #[] false) .untilEndOfTurn)
  let gNcRes := Idle.settle gNcStack 30
  let becameNoncreatureOk :=
    !gNcRes.isCreature (gNcRes.object! trId) &&
    trCounters gNcRes trId == 1 &&
    trTrainedCount gNcRes == 1 &&
    (gNcRes.player ⟨0⟩).life == 21
  -- (iv) CR 603.3a / 109.5 mid-stack controller change: P1 steals `Savior Trainee Test` while P0's
  -- Training trigger is on the stack -> Training resolves putting a `+1/+1` counter on it, and
  -- `"Whenever Savior Trainee Test trains, you gain 1 life"` triggers under P1's control (P1=21, P0=20)!
  let gSt0 := addToHand gBase trSteal ⟨1⟩
  let stSp := (handCardNamed gSt0 ⟨1⟩ "Steal Training Test").id
  let gStStack := trEveryColor (mustApply (trDeclareAttackersToStack gSt0 #[trId, alId]) ⟨0⟩ .pass) ⟨1⟩ 4
  let gStRes := Idle.settle (mustApply (mustApply (mustApply gStStack ⟨1⟩ (.cast stSp)) ⟨1⟩ (.target (.permanent trId))) ⟨1⟩ .pay) 30
  let stolenMidOk :=
    gStRes.controlledBy (gStRes.object! trId) ⟨1⟩ &&
    trCounters gStRes trId == 1 &&
    trTrainedCount gStRes == 1 &&
    (gStRes.player ⟨1⟩).life == 21 &&
    (gStRes.player ⟨0⟩).life == 20
  -- (v) Destroyed, bounced, exiled, blinked (CR 400.7), or phased out (CR 702.26b) mid-stack ->
  -- NO counter, NO `trained` event, NO life gain!
  let gDes0 := addToHand gBase trMurder ⟨0⟩
  let desSp := (handCardNamed gDes0 ⟨0⟩ "Murder Training Test").id
  let gDesRes := Idle.settle (mustApply (mustApply (mustApply (trEveryColor (trDeclareAttackersToStack gDes0 #[trId, alId]) ⟨0⟩ 4) ⟨0⟩ (.cast desSp)) ⟨0⟩ (.target (.permanent trId))) ⟨0⟩ .pay) 30
  let gBnc0 := addToHand gBase trBounce ⟨0⟩
  let bncSp := (handCardNamed gBnc0 ⟨0⟩ "Unsummon Training Test").id
  let gBncRes := Idle.settle (mustApply (mustApply (mustApply (trEveryColor (trDeclareAttackersToStack gBnc0 #[trId, alId]) ⟨0⟩ 4) ⟨0⟩ (.cast bncSp)) ⟨0⟩ (.target (.permanent trId))) ⟨0⟩ .pay) 30
  let gExl0 := addToHand gBase trExileSpell ⟨0⟩
  let exlSp := (handCardNamed gExl0 ⟨0⟩ "Exile Training Test").id
  let gExlRes := Idle.settle (mustApply (mustApply (mustApply (trEveryColor (trDeclareAttackersToStack gExl0 #[trId, alId]) ⟨0⟩ 4) ⟨0⟩ (.cast exlSp)) ⟨0⟩ (.target (.permanent trId))) ⟨0⟩ .pay) 30
  let gBlk0 := addToHand gBase trBlink ⟨0⟩
  let blkSp := (handCardNamed gBlk0 ⟨0⟩ "Blink Training Test").id
  let gBlkRes := Idle.settle (mustApply (mustApply (mustApply (trEveryColor (trDeclareAttackersToStack gBlk0 #[trId, alId]) ⟨0⟩ 4) ⟨0⟩ (.cast blkSp)) ⟨0⟩ (.target (.permanent trId))) ⟨0⟩ .pay) 30
  let trBlkNew := (namedPermanent gBlkRes "Savior Trainee Test").id
  let gPh0 := addToHand gBase trPhaseOut ⟨0⟩
  let phSp := (handCardNamed gPh0 ⟨0⟩ "Phase Out Training Test").id
  let gPhRes := Idle.settle (mustApply (mustApply (mustApply (trEveryColor (trDeclareAttackersToStack gPh0 #[trId, alId]) ⟨0⟩ 4) ⟨0⟩ (.cast phSp)) ⟨0⟩ (.target (.permanent trId))) ⟨0⟩ .pay) 30
  let goneMidOk :=
    !onBattlefield gDesRes "Savior Trainee Test" && trTrainedCount gDesRes == 0 && (gDesRes.player ⟨0⟩).life == 20 &&
    !onBattlefield gBncRes "Savior Trainee Test" && trTrainedCount gBncRes == 0 && (gBncRes.player ⟨0⟩).life == 20 &&
    !onBattlefield gExlRes "Savior Trainee Test" && trTrainedCount gExlRes == 0 && (gExlRes.player ⟨0⟩).life == 20 &&
    trBlkNew != trId && trCounters gBlkRes trBlkNew == 0 && trTrainedCount gBlkRes == 0 && (gBlkRes.player ⟨0⟩).life == 20 &&
    (gPhRes.object! trId).status.phasedOut && trCounters gPhRes trId == 0 && trTrainedCount gPhRes == 0 && (gPhRes.player ⟨0⟩).life == 20
  loseAllMidOk && removedFromCombatOk && becameNoncreatureOk && stolenMidOk && goneMidOk

/-! ### 4. CR 702.149b Cumulative Multiple Instances -/

#guard
  -- (i) Printed duplicate `Training, training` on 1/2 attacking alongside 2/2:
  -- Both trigger (2 > 1); Trigger 1 resolves -> 2/3 & trains #1 (1st draw); Trigger 2 STILL resolves
  -- (no intervening-if even though now 2 == 2!) -> 3/4 & trains #2 (2nd draw)!
  let gDup0 := addPermanent (addPermanent trMain trDoubleTraining ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let dTr := (namedPermanent gDup0 "Twin Trainee Test").id
  let dAl := (namedPermanent gDup0 "Vanilla Bear Training Test").id
  let handDup0 := (gDup0.player ⟨0⟩).hand.size
  let gDupStack := trDeclareAttackersToStack gDup0 #[dTr, dAl]
  let gDupRes := Idle.settle gDupStack 30
  let dupOk :=
    gDupStack.stack.size == 2 &&
    trCounters gDupRes dTr == 2 &&
    gDupRes.power (gDupRes.object! dTr) == 3 &&
    trTrainedCount gDupRes == 2 &&
    (gDupRes.player ⟨0⟩).hand.size == handDup0 + 2
  -- (ii) *Stifle* countering one of two Training triggers -> 1 counter, 1 train, 1 draw!
  let gStif0 := addToHand gDup0 trStifle ⟨1⟩
  let stifSp := (handCardNamed gStif0 ⟨1⟩ "Stifle Training Test").id
  let gStifStack := trEveryColor (mustApply (trDeclareAttackersToStack gStif0 #[dTr, dAl]) ⟨0⟩ .pass) ⟨1⟩ 4
  let topTrigId := gStifStack.stack.back!.objectId
  let gStifRes := Idle.settle (mustApply (mustApply (mustApply gStifStack ⟨1⟩ (.cast stifSp)) ⟨1⟩ (.target (.card topTrigId))) ⟨1⟩ .pay) 30
  let stifleOk :=
    trCounters gStifRes dTr == 1 &&
    trTrainedCount gStifRes == 1 &&
    (gStifRes.player ⟨0⟩).hand.size == handDup0 + 1
  -- (iii) Printed + 2 global lords + Equipment = 4 independent Training triggers -> 4 counters, 4 trains!
  let gQuad0 := trEveryColor (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩) trGlobalLord ⟨0⟩ ⟨0⟩) trGlobalLord ⟨0⟩ ⟨0⟩) trEquipment ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let qTr := (namedPermanent gQuad0 "Hopeful Trainee Test").id
  let qAl := (namedPermanent gQuad0 "Vanilla Bear Training Test").id
  let qEq := (namedPermanent gQuad0 "Training Sword Test").id
  let gQuad1 := Idle.settle (mustApply (mustApply (mustApply gQuad0 ⟨0⟩ (.activate qEq 0)) ⟨0⟩ (.target (.permanent qTr))) ⟨0⟩ .pay) 20
  let gQuadStack := trDeclareAttackersToStack gQuad1 #[qTr, qAl]
  let gQuadRes := Idle.settle gQuadStack 40
  let quadOk := gQuadStack.stack.size == 4 && trCounters gQuadRes qTr == 4 && trTrainedCount gQuadRes == 4
  -- (iv) Double-cast temporary grant -> 2 triggers this turn, expires cleanly at cleanup (CR 514.2)!
  let gTmp0 := addToHand (addToHand (trEveryColor (addPermanent (addPermanent trMain trVanilla11 ⟨0⟩ ⟨0⟩) trVanilla44 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) trTempGrant ⟨0⟩) trTempGrant ⟨0⟩
  let tSq := (namedPermanent gTmp0 "Vanilla Squire Training Test").id
  let tAl := (namedPermanent gTmp0 "Vanilla Beast Training Test").id
  let tmpSp1 := (handCardNamed gTmp0 ⟨0⟩ "Drill Surge Training Test").id
  let gTmp1 := Idle.settle (mustApply (mustApply (mustApply gTmp0 ⟨0⟩ (.cast tmpSp1)) ⟨0⟩ (.target (.permanent tSq))) ⟨0⟩ .pay) 20
  let tmpSp2 := (handCardNamed gTmp1 ⟨0⟩ "Drill Surge Training Test").id
  let gTmp2 := Idle.settle (mustApply (mustApply (mustApply gTmp1 ⟨0⟩ (.cast tmpSp2)) ⟨0⟩ (.target (.permanent tSq))) ⟨0⟩ .pay) 20
  let gTmpStack := trDeclareAttackersToStack gTmp2 #[tSq, tAl]
  let gTmpRes := Idle.settle gTmpStack 30
  let gTmpNext := trNextMainOf gTmpRes ⟨0⟩
  let gTmpNextStack := trDeclareAttackersToStack gTmpNext #[tSq, tAl]
  let tempGrantOk :=
    gTmpStack.stack.size == 2 &&
    trCounters gTmpRes tSq == 2 &&
    !(gTmpNext.effectiveKeywords (gTmpNext.object! tSq)).contains Keyword.training &&
    gTmpNextStack.stack.isEmpty
  dupOk && stifleOk && quadOk && tempGrantOk

/-! ### 5. Layers 1a / 3 / 6, Morph, Transforming DFCs, Doubling, 3-Player FFA, 2HG & Replay -/

-- 5a. Layer 1a copies (Clone CR 707.5 & token copy CR 707.2) & Layer 3 text-change immunity (CR 612.2)
#guard
  let gCl0 := addToHand (trEveryColor (addPermanent (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) trClone ⟨0⟩
  let origId := (namedPermanent gCl0 "Hopeful Trainee Test").id
  let bearId := (namedPermanent gCl0 "Vanilla Bear Training Test").id
  let clCard := (handCardNamed gCl0 ⟨0⟩ "Trainee Clone Test").id
  let gClCast := mustApply (mustApply (mustApply (mustApply gCl0 ⟨0⟩ (.cast clCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gClEntered : Game :=
    match gClCast.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origId) with
      | some cid => Idle.settle (mustApply gClCast p (.chooseReplacement cid)) 20
      | none => Idle.settle gClCast 20
    | _ => Idle.settle gClCast 20
  let clPerm := (gClEntered.battlefield.find? (fun o => o.id != origId && gClEntered.name o == "Hopeful Trainee Test")).get!.id
  let gClReady := trNextMainOf gClEntered ⟨0⟩
  let gClRes := Idle.settle (trDeclareAttackersToStack gClReady #[clPerm, bearId]) 20
  let cloneOk :=
    (gClReady.effectiveKeywords (gClReady.object! clPerm)).contains Keyword.training &&
    trCounters gClRes clPerm == 1 && trTrainedCount gClRes == 1
  -- Layer 3 text-change effect (`Soldier -> Goblin`, `white -> green`) leaves Training intact
  let gTcBase := addPermanent (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let rTc := (namedPermanent gTcBase "Hopeful Trainee Test").id
  let alTc := (namedPermanent gTcBase "Vanilla Bear Training Test").id
  let gTc0 := (gTcBase.createEffect (.layered (.objects #[rTc]) (.text (.replaceCreatureType .warlock .goblin)) .untilEndOfTurn)).createEffect
    (.layered (.objects #[rTc]) (.text (.replaceColorWord .white .green)) .untilEndOfTurn)
  let gTcRes := Idle.settle (trDeclareAttackersToStack gTc0 #[rTc, alTc]) 20
  let textChangeOk :=
    (gTc0.effectiveKeywords (gTc0.object! rTc)).contains Keyword.training &&
    trCounters gTcRes rTc == 1 && trTrainedCount gTcRes == 1
  cloneOk && textChangeOk

-- 5b. Layer 6 grants: tribal lord, Aura, Emblem, token with Training, `Max speed —` (incl.
-- CR 702.178b non-battlefield guard), `Solved —`, `∞ —`, and Backup (CR 702.165)
#guard
  -- Tribal lord: Vampire gets Training, Bear does not
  let gTr0 := addPermanent (addPermanent (addPermanent (addPermanent trMain trTribalLord ⟨0⟩ ⟨0⟩) trVanillaVampire ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩) trVanilla44 ⟨0⟩ ⟨0⟩
  let trVamp := (namedPermanent gTr0 "Vampire Novice Training Test").id
  let trBear := (namedPermanent gTr0 "Vanilla Bear Training Test").id
  let trBig := (namedPermanent gTr0 "Vanilla Beast Training Test").id
  let gTrRes := Idle.settle (trDeclareAttackersToStack gTr0 #[trVamp, trBear, trBig]) 20
  let tribalOk := trCounters gTrRes trVamp == 1 && trCounters gTrRes trBear == 0
  -- Aura grant
  let gAu0 := addPermanent (addPermanent trMain trVanilla11 ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩
  let auSq := (namedPermanent gAu0 "Vanilla Squire Training Test").id
  let auAl := (namedPermanent gAu0 "Vanilla Centaur Training Test").id
  let gAu1 := addAttachedAura gAu0 trAura (gAu0.object! auSq) ⟨0⟩ ⟨0⟩
  let auraOk := trCounters (Idle.settle (trDeclareAttackersToStack gAu1 #[auSq, auAl]) 20) auSq == 1
  -- Command-zone Emblem granting Training
  let embSpec : EmblemSpec := {
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] }
        (.grantKeywords #[Keyword.training])]
  }
  let gEmb0 := (addPermanent (addPermanent trMain trVanilla11 ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩).applyAbilityEffect ⟨0⟩
    { body := .create (.emblem .you embSpec) } #[] none
  let embSq := (namedPermanent gEmb0 "Vanilla Squire Training Test").id
  let embAl := (namedPermanent gEmb0 "Vanilla Centaur Training Test").id
  let emblemOk := trCounters (Idle.settle (trDeclareAttackersToStack gEmb0 #[embSq, embAl]) 20) embSq == 1
  -- Token with Training
  let gTok0 := addToHand (trEveryColor (addPermanent trMain trVanilla33 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) trTokenMaker ⟨0⟩
  let tokAl := (namedPermanent gTok0 "Vanilla Centaur Training Test").id
  let tokSp := (handCardNamed gTok0 ⟨0⟩ "Summon Trainee Test").id
  let gTok1 := trNextMainOf (Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast tokSp)) ⟨0⟩ .pay) 20) ⟨0⟩
  let tokId := (gTok1.battlefield.find? (·.printed.isToken)).get!.id
  let tokenOk := trCounters (Idle.settle (trDeclareAttackersToStack gTok1 #[tokId, tokAl]) 20) tokId == 1
  -- `Max speed — Training` (active at speed 4 on battlefield; inactive at speed 3 and in hand per CR 702.178b!)
  let gMs0 := addToHand (addPermanent (addPermanent trMain trMaxSpeedCard ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩) trMaxSpeedCard ⟨0⟩
  let msBf := (namedPermanent gMs0 "Speed Trainee Test").id
  let msAl := (namedPermanent gMs0 "Vanilla Centaur Training Test").id
  let msHand := (handCardNamed gMs0 ⟨0⟩ "Speed Trainee Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let maxSpeedOk :=
    (trDeclareAttackersToStack gMs3 #[msBf, msAl]).stack.isEmpty &&
    !(gMs4.effectiveKeywords (gMs4.object! msHand)).contains Keyword.training &&
    trCounters (Idle.settle (trDeclareAttackersToStack gMs4 #[msBf, msAl]) 20) msBf == 1
  -- `Solved — Creatures you control have training.`
  let gSol0 := addPermanent (addPermanent (addPermanent trMain trSolvedCase ⟨0⟩ ⟨0⟩) trVanilla11 ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩
  let solCase := (namedPermanent gSol0 "Case of the Training Grounds Test").id
  let solSq := (namedPermanent gSol0 "Vanilla Squire Training Test").id
  let solAl := (namedPermanent gSol0 "Vanilla Centaur Training Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCase)
  let solvedOk :=
    (trDeclareAttackersToStack gSol0 #[solSq, solAl]).stack.isEmpty &&
    trCounters (Idle.settle (trDeclareAttackersToStack gSol1 #[solSq, solAl]) 20) solSq == 1
  -- `∞ — Training` (unharnessed vs harnessed)
  let gInf0 := addPermanent (addPermanent trMain trInfinityCard ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Trainee Test").id
  let infAl := (namedPermanent gInf0 "Vanilla Centaur Training Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (trDeclareAttackersToStack gInf0 #[infId, infAl]).stack.isEmpty &&
    trCounters (Idle.settle (trDeclareAttackersToStack gInf1 #[infId, infAl]) 20) infId == 1
  -- Backup 1 + Training transfers Training onto another creature until EOT (CR 702.165)!
  let gBk0 := addPermanent (addPermanent (addToHand (trEveryColor trMain ⟨0⟩ 6) trBackupCard ⟨0⟩) trVanilla11 ⟨0⟩ ⟨0⟩) trVanilla44 ⟨0⟩ ⟨0⟩
  let bkSq := (namedPermanent gBk0 "Vanilla Squire Training Test").id
  let bkAl := (namedPermanent gBk0 "Vanilla Beast Training Test").id
  let bkCard := (handCardNamed gBk0 ⟨0⟩ "Field Instructor Training Test").id
  let gBkEtb := mustApply (mustApply (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkSq))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkAfter := Idle.settle (trDeclareAttackersToStack gBkResolved #[bkSq, bkAl]) 20
  let backupOk :=
    trCounters gBkResolved bkSq == 1 &&
    trCounters gBkAfter bkSq == 2 &&
    trTrainedCount gBkAfter == 1
  tribalOk && auraOk && emblemOk && tokenOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 5c. Layer 6 removals, CR 613.7a–b timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8
-- dependencies, and keyword predicates (`with` / `without training`, battlefield & graveyard)
#guard
  -- Selective `loseKeywords` removes Training while preserving Flying on `Flying, training`
  let gRem0 := addToHand (trEveryColor (addPermanent (addPermanent trMain trFlyer ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) trLoseTraining ⟨0⟩
  let remId := (namedPermanent gRem0 "Gryff Trainee Test").id
  let remAl := (namedPermanent gRem0 "Vanilla Centaur Training Test").id
  let remSp := (handCardNamed gRem0 ⟨0⟩ "Unlearn Drill Training Test").id
  let gRem1 := Idle.settle (mustApply (mustApply (mustApply gRem0 ⟨0⟩ (.cast remSp)) ⟨0⟩ (.target (.permanent remId))) ⟨0⟩ .pay) 20
  let selectiveLoseOk :=
    gRem1.hasFlying (gRem1.object! remId) &&
    !(gRem1.effectiveKeywords (gRem1.object! remId)).contains Keyword.training &&
    (trDeclareAttackersToStack gRem1 #[remId, remAl]).stack.isEmpty
  -- `loseAllAbilities` before Declare Attackers prevents Training from triggering
  let gLa0 := addPermanent (addPermanent trMain trInitiate ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩
  let laId := (namedPermanent gLa0 "Hopeful Trainee Test").id
  let laAl := (namedPermanent gLa0 "Vanilla Centaur Training Test").id
  let gLa1 := gLa0.createEffect (.layered (.objects #[laId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllBeforeOk := (trDeclareAttackersToStack gLa1 #[laId, laAl]).stack.isEmpty
  -- CR 613.7a static timestamps & CR 613.7b resolving-effect timestamps
  let trHumility : CardDef := fromOracle [
    "Humility Training Test", "{2}{W}{W}", "Enchantment",
    "Creatures lose all abilities."
  ]
  let gStTsA := addPermanent (addPermanent (addPermanent (addPermanent trMain trVanilla11 ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩) trHumility ⟨1⟩ ⟨1⟩) trGlobalLord ⟨0⟩ ⟨0⟩
  let stSqA := (namedPermanent gStTsA "Vanilla Squire Training Test").id
  let stAlA := (namedPermanent gStTsA "Vanilla Centaur Training Test").id
  let gStTsB := addPermanent (addPermanent (addPermanent (addPermanent trMain trVanilla11 ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩) trGlobalLord ⟨0⟩ ⟨0⟩) trHumility ⟨1⟩ ⟨1⟩
  let stSqB := (namedPermanent gStTsB "Vanilla Squire Training Test").id
  let stAlB := (namedPermanent gStTsB "Vanilla Centaur Training Test").id
  let gTs0 := addPermanent (addPermanent trMain trVanilla11 ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩
  let tsSq := (namedPermanent gTs0 "Vanilla Squire Training Test").id
  let tsAl := (namedPermanent gTs0 "Vanilla Centaur Training Test").id
  let gTsA := (gTs0.createEffect (.layered (.objects #[tsSq]) (.abilities {} .all) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsSq]) (.abilities { keywords := #[Keyword.training] } .none) .untilEndOfTurn)
  let gTsB := (gTs0.createEffect
    (.layered (.objects #[tsSq]) (.abilities { keywords := #[Keyword.training] } .none) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsSq]) (.abilities {} .all) .untilEndOfTurn)
  let timestampsOk :=
    trCounters (Idle.settle (trDeclareAttackersToStack gStTsA #[stSqA, stAlA]) 20) stSqA == 1 &&
    (trDeclareAttackersToStack gStTsB #[stSqB, stAlB]).stack.isEmpty &&
    trCounters (Idle.settle (trDeclareAttackersToStack gTsA #[tsSq, tsAl]) 20) tsSq == 1 &&
    (trDeclareAttackersToStack gTsB #[tsSq, tsAl]).stack.isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses both printed AND later-granted Training!
  let gCh0 := addPermanent (addPermanent (addPermanent trMain trDoubleTraining ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩) trCantHaveTraining ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Twin Trainee Test").id
  let chAl := (namedPermanent gCh0 "Vanilla Centaur Training Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[Keyword.training] } .none) .untilEndOfTurn)
  let cantHaveOk :=
    !(gCh1.effectiveKeywords (gCh1.object! chId)).contains Keyword.training &&
    (trDeclareAttackersToStack gCh1 #[chId, chAl]).stack.isEmpty
  -- CR 613.8 Layer 6 dependency: `"Creatures with training have flying."` +
  -- `"Creatures you control have training."` in BOTH timestamp orders!
  let gDep1 := addPermanent (addPermanent (addPermanent trMain trPredicateDepFlying ⟨0⟩ ⟨0⟩) trVanilla11 ⟨0⟩ ⟨0⟩) trGlobalLord ⟨0⟩ ⟨0⟩
  let depSq1 := (namedPermanent gDep1 "Vanilla Squire Training Test").id
  let gDep2 := addPermanent (addPermanent (addPermanent trMain trGlobalLord ⟨0⟩ ⟨0⟩) trVanilla11 ⟨0⟩ ⟨0⟩) trPredicateDepFlying ⟨0⟩ ⟨0⟩
  let depSq2 := (namedPermanent gDep2 "Vanilla Squire Training Test").id
  let depOk := gDep1.hasFlying (gDep1.object! depSq1) && gDep2.hasFlying (gDep2.object! depSq2)
  -- Keyword predicates: `"Creatures with training get +1/+1"`, `"Creatures without training can't block"`,
  -- and graveyard creature-with-training query!
  let gPr0 := insertObject
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent trMain trPredicateBuff ⟨0⟩ ⟨0⟩) trWithoutCantBlock ⟨0⟩ ⟨0⟩) trInitiate ⟨0⟩ ⟨0⟩) trVanilla22 ⟨1⟩ ⟨1⟩) trInitiate ⟨1⟩ ⟨1⟩)
    trFlyer ⟨0⟩ (.graveyard ⟨0⟩)
  let prAtk := (gPr0.battlefield.find? fun o => gPr0.name o == "Hopeful Trainee Test" && gPr0.controlledBy o ⟨0⟩).get!.id
  let prVan := (namedPermanent gPr0 "Vanilla Bear Training Test").id
  let prBlk := (gPr0.battlefield.find? fun o => gPr0.name o == "Hopeful Trainee Test" && gPr0.controlledBy o ⟨1⟩).get!.id
  let gPrBlk := trAttackIntoBlockers gPr0 #[prAtk]
  let gyTrainingMatches :=
    EvalExpr.evalObjects gPr0 { controller := ⟨0⟩ }
      (.inZones .yourGraveyard (.all #[.hasType .creature, .hasKeyword (.simple (.mechanic .training))]))
  let predOk :=
    gPr0.power (gPr0.object! prAtk) == 2 && gPr0.toughness (gPr0.object! prAtk) == 3 &&
    gPr0.power (gPr0.object! prVan) == 2 &&
    !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prAtk) &&
    gPrBlk.canBlock (gPrBlk.object! prBlk) (gPrBlk.object! prAtk) &&
    trIsErr (gPrBlk.declareBlockers ⟨1⟩ #[(prVan, prAtk)]) &&
    trIsOk (gPrBlk.declareBlockers ⟨1⟩ #[(prBlk, prAtk)]) &&
    gyTrainingMatches.size == 1
  selectiveLoseOk && loseAllBeforeOk && timestampsOk && cantHaveOk && depOk && predOk

-- 5d. Face-down Morph masking (CR 708.2 / 708.2a / 708.8 / 116.2b) & transforming DFCs (CR 712.11a / 712.15)
#guard
  let gFd0 := trEveryColor (addPermanent (addPermanent trMain trMorphTrainee ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let mId := (namedPermanent gFd0 "Masked Trainee Test").id
  let mAl := (namedPermanent gFd0 "Vanilla Centaur Training Test").id
  let gFd := setFaceDown gFd0 mId true
  -- (i) Face down (2/2 without Training) attacking alongside 3/3 -> NO Training trigger
  let gFdStack := trDeclareAttackersToStack gFd #[mId, mAl]
  let faceDownNoTrig := gFdStack.stack.isEmpty && trCounters gFdStack mId == 0
  -- (ii) Turning face up AFTER Declare Attackers does NOT retroactively trigger Training!
  let gTurnedAfter := Idle.settle (mustApply (mustApply (trEveryColor gFdStack ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let afterDeclNoRetroOk :=
    !(gTurnedAfter.object! mId).status.faceDown &&
    gTurnedAfter.stack.isEmpty &&
    trCounters gTurnedAfter mId == 0
  -- (iii) Turning face up BEFORE Declare Attackers (in Beginning of Combat) -> Training triggers!
  let gBoc := skipTo gFd .beginningOfCombat 30
  let gTurnedBefore := Idle.settle (mustApply (mustApply (trEveryColor gBoc ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gBeforeStack := trDeclareAttackersToStack gTurnedBefore #[mId, mAl]
  let gBeforeRes := Idle.settle gBeforeStack 20
  let beforeDeclTriggersOk :=
    !(gBeforeRes.object! mId).status.faceDown &&
    gBeforeStack.stack.size == 1 &&
    trCounters gBeforeRes mId == 1
  -- (iv) Layer 6 grant to face-down Morph (2/2) attacking alongside 3/3 -> triggers while still face down!
  let gFdGrant := gFd.createEffect
    (.layered (.objects #[mId]) (.abilities { keywords := #[Keyword.training] } .none) .untilEndOfTurn)
  let gFdGrantStack := trDeclareAttackersToStack gFdGrant #[mId, mAl]
  let gFdGrantRes := Idle.settle gFdGrantStack 20
  let faceDownGrantOk :=
    (gFdGrantRes.object! mId).status.faceDown &&
    gFdGrantStack.stack.size == 1 &&
    trCounters gFdGrantRes mId == 1
  -- (v) Transforming DFCs (CR 712.11a / 712.15): front face has Flying (no Training), back face has
  -- Training -> front face does not trigger, transforming in place into back face DOES trigger!
  let gDfc0 := addPermanent (addPermanent trMain trDfcTrainee ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩
  let dfcId := (namedPermanent gDfc0 "Novice Squire DFC Test").id
  let dfcAl := (namedPermanent gDfc0 "Vanilla Centaur Training Test").id
  let gDfcFrontNo := trDeclareAttackersToStack gDfc0 #[dfcId, dfcAl]
  let gDfcBack0 := gDfc0.transformPermanent ⟨0⟩ (some dfcId)
  let gDfcBackRes := Idle.settle (trDeclareAttackersToStack gDfcBack0 #[dfcId, dfcAl]) 20
  let dfcOk :=
    gDfcFrontNo.stack.isEmpty &&
    trCounters gDfcBackRes dfcId == 1 &&
    trTrainedCount gDfcBackRes == 1
  faceDownNoTrig && afterDeclNoRetroOk && beforeDeclTriggersOk && faceDownGrantOk && dfcOk

-- 5e. CR 603.2d trigger doubling (attack-trigger doubler vs. permanent doubler vs. ETB/dies
-- non-doublers, plus `causedByAttack` watcher), 3-player FFA (split opponent attacks & CR 800.4a
-- departure), Two-Headed Giant combat & per-head control isolation (CR 810.5 / 810.7 / 805.10d),
-- and `Game.replayEvents` determinism
#guard
  -- (i) Attack-trigger doubler (*Isshin*): doubles Training (2 counters, 2 trains -> 2 draws),
  -- does NOT double `"When this creature trains"` (NOT 4 draws!)!
  -- General permanent doubler (`Soldier Echo`): doubles BOTH Training (2 counters) AND `"When this
  -- creature trains"` (2 × 2 = 4 draws)!
  -- `causedByAttack` watcher (`Attack Echo Watcher`): triggers once for Training, NOT for `"trains"`!
  let gAd0 := addPermanent (addPermanent (addPermanent trMain trAttackDoubler ⟨0⟩ ⟨0⟩) trWhenTrains ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩
  let adTr := (namedPermanent gAd0 "Ollenbock Trainee Test").id
  let adAl := (namedPermanent gAd0 "Vanilla Centaur Training Test").id
  let handAd0 := (gAd0.player ⟨0⟩).hand.size
  let gAdStack := trDeclareAttackersToStack gAd0 #[adTr, adAl]
  let gAdRes := Idle.settle gAdStack 40
  let gPd0 := addPermanent (addPermanent (addPermanent trMain trPermanentDoubler ⟨0⟩ ⟨0⟩) trWhenTrains ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩
  let pdTr := (namedPermanent gPd0 "Ollenbock Trainee Test").id
  let pdAl := (namedPermanent gPd0 "Vanilla Centaur Training Test").id
  let handPd0 := (gPd0.player ⟨0⟩).hand.size
  let gPdStack := trDeclareAttackersToStack gPd0 #[pdTr, pdAl]
  let gPdRes := Idle.settle gPdStack 50
  let gAw0 := addPermanent (addPermanent (addPermanent trMain trAttackTriggerWatcher ⟨0⟩ ⟨0⟩) trWhenTrains ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩
  let awTr := (namedPermanent gAw0 "Ollenbock Trainee Test").id
  let awAl := (namedPermanent gAw0 "Vanilla Centaur Training Test").id
  let gAwRes := Idle.settle (trDeclareAttackersToStack gAw0 #[awTr, awAl]) 40
  let doublersOk :=
    gAdStack.stack.size == 2 && trCounters gAdRes adTr == 2 && trTrainedCount gAdRes == 2 &&
    (gAdRes.player ⟨0⟩).hand.size == handAd0 + 2 &&
    gPdStack.stack.size == 2 && trCounters gPdRes pdTr == 2 && trTrainedCount gPdRes == 2 &&
    (gPdRes.player ⟨0⟩).hand.size == handPd0 + 4 &&
    trCounters gAwRes awTr == 1 && (gAwRes.player ⟨0⟩).life == 21
  -- (ii) ETB-only (*Panharmonicon*) and dies-only (*Teysa*) doublers double NEITHER Training NOR `"trains"`!
  let gEtb0 := addPermanent (addPermanent (addPermanent trMain trEtbDoubler ⟨0⟩ ⟨0⟩) trWhenTrains ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩
  let etbTr := (namedPermanent gEtb0 "Ollenbock Trainee Test").id
  let etbAl := (namedPermanent gEtb0 "Vanilla Centaur Training Test").id
  let handEtb0 := (gEtb0.player ⟨0⟩).hand.size
  let gEtbRes := Idle.settle (trDeclareAttackersToStack gEtb0 #[etbTr, etbAl]) 30
  let gDie0 := addPermanent (addPermanent (addPermanent trMain trDiesDoubler ⟨0⟩ ⟨0⟩) trWhenTrains ⟨0⟩ ⟨0⟩) trVanilla33 ⟨0⟩ ⟨0⟩
  let dieTr := (namedPermanent gDie0 "Ollenbock Trainee Test").id
  let dieAl := (namedPermanent gDie0 "Vanilla Centaur Training Test").id
  let handDie0 := (gDie0.player ⟨0⟩).hand.size
  let gDieRes := Idle.settle (trDeclareAttackersToStack gDie0 #[dieTr, dieAl]) 30
  let wrongDoublersOk :=
    trCounters gEtbRes etbTr == 1 && (gEtbRes.player ⟨0⟩).hand.size == handEtb0 + 1 &&
    trCounters gDieRes dieTr == 1 && (gDieRes.player ⟨0⟩).hand.size == handDie0 + 1
  -- (iii) 3-player FFA multiplayer:
  -- Split attacks: 1/2 Training attacks opp3A while 3/3 attacks opp3B -> STILL triggers Training!
  -- CR 800.4a defending player departure while Training is on stack -> Training still resolves!
  -- CR 800.4a attacking player departure while Training is on stack -> trigger leaves stack cleanly!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let g3Split := addPermanent (addPermanent g3p0 trInitiate ap3 ap3) trVanilla33 ap3 ap3
  let tr3 := (namedPermanent g3Split "Hopeful Trainee Test").id
  let al3 := (namedPermanent g3Split "Vanilla Centaur Training Test").id
  let g3Stack := trDeclareAttackersToStack g3Split #[tr3, al3] (each? := some #[some opp3A, some opp3B])
  let g3Res := Idle.settle g3Stack 30
  let g3DefDep := Idle.settle (mustApply g3Stack opp3A .concede) 30
  let g3AtkDep := Idle.settle (mustApply g3Stack ap3 .concede) 30
  let ffaOk :=
    g3Stack.stack.size == 1 &&
    trCounters g3Res tr3 == 1 && trTrainedCount g3Res == 1 &&
    !g3DefDep.stillInGame opp3A && trCounters g3DefDep tr3 == 1 &&
    !g3AtkDep.stillInGame ap3 && g3AtkDep.stack.isEmpty
  -- (iv) Two-Headed Giant (CR 810.5 per-head control isolation, CR 810.7 / 805.10d joint blocking):
  -- Active head `p0` attacks oppA with 1/2 Training and oppB with 3/3; teammate `p1` controls both
  -- `Drill Hall` ("Whenever a creature you control trains, you gain 2 life") + `Doubling Season`
  -- (neither applies to `p0`'s creature per CR 810.5!) AND `Grand Arena` ("Whenever a creature
  -- trains, you gain 3 life", which DOES fire for `p0`'s creature, raising shared team life 30 -> 33)!
  -- Before joint blocking, `p0`'s Training resolves to 2/3, so oppB's 2/2 blocking `p0`'s 2/3 trades
  -- instead of surviving!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let p1 := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let oppTeam := g2h0.livingPlayers.filter fun pl => pl.id != p0 && !g2h0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g2h1 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g2h0 trInitiate p0 p0) trVanilla33 p0 p0) trTeamTrainsWatcher p1 p1) trDoublingSeason p1 p1) trAnyTrainsWatcher p1 p1) trVanilla22 oppB oppB
  let tr2h := (namedPermanent g2h1 "Hopeful Trainee Test").id
  let al2h := (namedPermanent g2h1 "Vanilla Centaur Training Test").id
  let blk2h := (namedPermanent g2h1 "Vanilla Bear Training Test").id
  let g2hBlk := skipToPending (Idle.settle (trDeclareAttackersToStack g2h1 #[tr2h, al2h] (each? := some #[some oppA, some oppB])) 40) .declareBlockers 40
  let g2hPostCombat := skipTo (mustApply g2hBlk oppA (.declareBlockers #[(blk2h, tr2h)])) .postcombatMain 40
  let twoHgOk :=
    trCounters g2hBlk tr2h == 1 &&
    g2hBlk.power (g2hBlk.object! tr2h) == 2 &&
    g2hBlk.toughness (g2hBlk.object! tr2h) == 3 &&
    -- Shared team life: 30 + 3 (Grand Arena) = 33 (NOT +2 from p1's Drill Hall, NOT doubled by p1's Doubling Season!)
    (g2hBlk.player p0).life == 33 &&
    (g2hBlk.player p1).life == 33 &&
    -- 2/3 Training kills oppB's 2/2 blocker and survives!
    onBattlefield g2hPostCombat "Hopeful Trainee Test" &&
    !onBattlefield g2hPostCombat "Vanilla Bear Training Test"
  -- (v) `Game.replayEvents` determinism on a multi-trigger Training + `"trains"` + interactive
  -- CR 616.1 counter-replacement sequence
  let gRep0 := addPermanent (addPermanent (addPermanent (addPermanent trMain trHardenedScales ⟨0⟩ ⟨0⟩) trDoublingSeason ⟨0⟩ ⟨0⟩) trDoubleTraining ⟨0⟩ ⟨0⟩) trVanilla22 ⟨0⟩ ⟨0⟩
  let rRep := (namedPermanent gRep0 "Twin Trainee Test").id
  let alRep := (namedPermanent gRep0 "Vanilla Bear Training Test").id
  let gRepP1 := trResolveToPrompt (trDeclareAttackersToStack gRep0 #[rRep, alRep])
  let gRepAfter1 :=
    match gRepP1.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == ReplacementEffectKind.extraPlusOneCounter) with
      | some scId => trResolveToPrompt (mustApply gRepP1 p (.chooseReplacement scId))
      | none => gRepP1
    | _ => gRepP1
  let gRepEnd :=
    match gRepAfter1.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == ReplacementEffectKind.multiplyCountersPut) with
      | some dbId => Idle.settle (mustApply gRepAfter1 p (.chooseReplacement dbId)) 40
      | none => Idle.settle gRepAfter1 40
    | _ => Idle.settle gRepAfter1 40
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    trCounters replayed rRep == 7 &&
    trTrainedCount replayed == 2
  doublersOk && wrongDoublersOk && ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Training
end

/-! ## Consolidated from `Transmute.lean` -/

section
/-!
# Transmute (CR 702.53)

End-to-end parser, canonical `ToOracle` round-trip, CR 903.4 Commander color identity,
and runtime gameplay tests covering every aspect of CR 702.53 (`702.53a–b`):
- Parser, AST, `ParamKeywordTag.transmute`, `ActivationMechanicTag.transmute`,
  `KeywordAbility.transmute`, `KeywordAbility.transmuteCosts`, `KeywordAbility.hasTransmute`,
  `Keyword.transmute`, `KeywordAbility.isCumulative`, `KeywordAbility.matchesTag`,
  `KeywordAbility.displayOrder`, `KeywordAbility.expand`, `ActivatedAbility.transmuteAbility`,
  `ActivatedAbility.isTransmute`, `ActivatedAbility.isFromHand`, `ActivatedAbility.isSorcerySpeed`,
  `!isCycling` (CR 702.29 separation), `!isManaAbility` (CR 605.1a), `keywordColors` /
  `cardFullColorIdentity` (CR 903.4), `HasTextChange` (mana-symbol immunity vs. color-word
  and creature-type transformation inside non-mana costs, CR 612.2), negative invalid parse guards,
  and `renderFullOracle` structural `BEq CardDef` round-trips across official Gatherer Transmute
  cards (*Muddle the Mixture*, *Tolaria West*, *Drift of Phantasms*, *Dimir House Guard*,
  *Dizzy Spell*, *Brainspoil*, *Dimir Infiltrator*) plus `Transmute {0}`, `Transmute {X}{U}`,
  hybrid/Phyrexian `Transmute {U/B}{U/P}`, non-mana Transmute costs (`Transmute—Pay 2 life.`,
  `Transmute—Discard a card.`, `Transmute—{1}, Discard a card.`, `Transmute—Discard a white card.`,
  `Transmute—Sacrifice a Goblin.`, `Transmute—Tap an untapped creature you control.`,
  `Transmute—Mill two cards.`), dual distinct Transmute costs, coexistence with explicit printed
  abilities, hand & battlefield static/emblem/Equipment/Aura/temporary/token/mechanic-label
  (`Max speed —`, `Solved —`, `∞ —`)/Backup grants, `loseKeywords`, `cantHaveKeywords`,
  `"with"`/`"without transmute"` predicates, and hand-scoped cost reduction
- CR 702.53a / 307.5 / 602 / 605.1a core gameplay: hand-zone-only sorcery-speed activation
  (precombat & postcombat main phases with empty stack only; rejected during upkeep, draw, combat,
  end step, opponent's turn, or with any spell/ability on stack); immediate cost discard before
  priority passes (card already in graveyard while Transmute sits on stack); triggers normal discard
  watchers (CR 701.9) without triggering cycling watchers (CR 702.29) or Prowess/cast watchers
  (works under *Silence* `cantCastSpellsThisTurn`); library search matches ANY card type with the
  exact same mana value as the discarded card (creatures, instants, sorceries, artifacts,
  enchantments, planeswalkers, lands at MV 0, `{X}` cards with `X = 0` off-stack per CR 202.3e,
  Adventurer normal-face MV per CR 716.4, DFC front-face MV per CR 712.8a, and split-card combined
  MV per CR 202.3d / 709.4b, while excluding other mana values); found card is revealed
  (`PlayerEvent.revealed`, CR 701.20) and put into hand (not cast, not onto battlefield), then
  library shuffles (`PlayerEvent.shuffled`, CR 701.24e); fail-to-find (CR 701.23b) with matching
  cards present, with no matching cards present, and on an empty 0-card library (no reveal event,
  still shuffles); Land *Tolaria West* (MV 0, searches lands & 0-MV spells, does not consume a land
  play, still playable as a land); Instant/Creature/Sorcery cards preserving normal casting; zone
  exclusivity rejecting battlefield, graveyard, exile, library, stack, and opponent's hand;
  `Transmute {0}`, `Transmute {X}{U}` (chosen `X` does not alter off-stack MV per CR 202.3e), and
  hybrid/Phyrexian costs
- CR 702.53b multi-zone existence & LKI mana value (CR 608.2h / 202.3 / 709.4b / 712.8a / 716.4):
  Transmute continues to exist in `activatedAbilitiesOf` across battlefield, graveyard, exile,
  library, and stack; *Necrotic Ooze* (`copyActivatedFrom` graveyard creature cards) copies
  Transmute onto the battlefield (exists in `activatedAbilitiesOf` per 702.53b, cannot be activated
  from the battlefield per 702.53a); LKI mana value for discarded split card (combined MV 4),
  `{X}`-cost card (`X = 0`), DFC (front-face MV), Adventurer (normal-face MV), *Rest in Peace*
  exile replacement, *Library of Leng* unable to replace cost discards, mid-stack graveyard exile
  independence (CR 113.7a), stack-copied Transmute (both copies search with the discarded card's
  hand LKI mana value), and *Stifle* countering Transmute on the stack
- Non-mana Transmute costs, CR 118.3 fail-closed guards (duplicate self-discard, discard +
  exile-self from hand, discard + return-self, and battlefield-only `{T}` / `{Q}` /
  `Sacrifice this permanent`), CR 602.2 / 734.1 proposal reversal, *Opposition Agent*, *Pithing Needle*,
  Split Second (CR 702.61a), *Training Grounds* vs. hand-scoped cost reductions, dual distinct
  instances (CR 113.2c), and explicit printed ability coexistence
- CR 613 Layers 1a, 3, and 6 & face-down Morph masking (CR 708.2a / 708.8): *Clone* & token copies
  (CR 707.2 / 702.53b), Layer 3 text changes (CR 612.2 non-mana cost transformation at runtime),
  Layer 6 static & emblem hand grants, battlefield static/Equipment/Aura/temporary/`Solved —`/
  `∞ —`/Backup grants, `Max speed — Transmute {1}{U}` (CR 702.178b: inactive at speed 3, active &
  activatable from hand at speed 4, active on battlefield at speed 4, NOT granted in graveyard/
  exile/library/stack at speed 4), Layer 6 removals (`loseAllAbilities`, wildcard & selective
  `loseKeywords`), CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies,
  `"with"`/`"without transmute"` predicates, `"no abilities"` exclusion, and Morph face-down masking
- 3-player FFA multiplayer (incl. CR 800.4a controller departure), Two-Headed Giant per-head hand,
  mana, & library isolation (CR 810.5), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Transmute
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def tmMainWithLibs : Game :=
  emptyHand (emptyHand (skipTo miniAfterDraw .precombatMain 40) ⟨0⟩) ⟨1⟩

private def tmMain : Game :=
  emptyLibrary (emptyLibrary tmMainWithLibs ⟨0⟩) ⟨1⟩

private def tmEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def tmRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Advance from `g` to a target `Step` during `p`'s turn with `p` holding priority. -/
private def tmAdvanceToStep (g : Game) (p : PlayerId) (targetStep : Step) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.step == targetStep && g.activePlayer == p && g.priority == p && g.pending == .none then g
      else go (applyIdle g) n
  go g 100

/-- Advance from `g` to `p`'s next precombat main phase. -/
private def tmNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      let g' := applyIdle g
      if g'.step == .precombatMain && g'.activePlayer == p && g'.priority == p && g'.pending == .none then
        g'
      else go g' n
  go g 100

/-- Find the first Transmute activated-ability index on `o` in `g`. -/
private def tmTransmuteIdx? (g : Game) (o : GameObject) : Option Nat :=
  (g.activatedAbilitiesOf o).findIdx? (·.isTransmute)

/-- Place a permanent on the battlefield with summoning sickness explicitly configured. -/
private def tmAddPerm (g : Game) (c : CardDef) (ctrl : PlayerId) (sick : Bool := false) :
    Game × ObjectId :=
  let g1 := insertObject g c ctrl .battlefield (some ctrl) { summoningSick := sick }
  (g1, g1.battlefield.back!.id)

/-- Activate the `abIdx`-th ability of `oid` for `p`, paying its mana cost (if prompted),
returning the game state with Transmute on the stack (before resolution). -/
private def tmActivateManaOnlyToStack (g : Game) (p : PlayerId) (oid : ObjectId) (abIdx : Nat) : Game :=
  let g1 := mustApply g p (.activate oid abIdx)
  match g1.pending with
  | .activateManaAbilities _ => mustApply g1 p .pay
  | _ => g1

/-- Extract candidate object IDs from a `Pending.resolutionChoice _ (.chooseObjects spec)`. -/
private def tmSearchCandidates (g : Game) : Array ObjectId :=
  match g.pending with
  | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
  | _ => #[]

/-- Names of the candidate objects offered by the active library-search prompt. -/
private def tmSearchCandidateNames (g : Game) : Array String :=
  (tmSearchCandidates g).filterMap fun cid => (g.findObject? cid).map g.name

/-- Choose the first library-search candidate named `targetName` and settle. -/
private def tmPickSearchByName (g : Game) (p : PlayerId) (targetName : String) : Game :=
  match (tmSearchCandidates g).find? (fun cid => (g.findObject? cid).any (fun o => g.name o == targetName)) with
  | some cid => Idle.settle (mustApply g p (.choosePermanents #[cid])) 30
  | none => g

/-- Choose the first library-search candidate named `targetName` and resolve only any resulting
pending shuffle, leaving remaining stack items intact. -/
private def tmPickSearchStep (g : Game) (p : PlayerId) (targetName : String) : Game :=
  match (tmSearchCandidates g).find? (fun cid => (g.findObject? cid).any (fun o => g.name o == targetName)) with
  | some cid =>
    let g1 := mustApply g p (.choosePermanents #[cid])
    match g1.pending with
    | .resolveRandom _ => applyIdle g1
    | _ => g1
  | none => g

/-- Count `PlayerEvent.shuffled` events for `p` starting at index `sinceIdx`. -/
private def tmShuffleCountSince (g : Game) (p : PlayerId) (sinceIdx : Nat) : Nat :=
  (g.events.extract sinceIdx g.events.size).foldl (fun acc e =>
    match e.change with
    | .rules (.player (.shuffled q _)) => if q == p then acc + 1 else acc
    | _ => acc) 0

/-- Count `PlayerEvent.revealed` events for `p` starting at index `sinceIdx`. -/
private def tmRevealCountSince (g : Game) (p : PlayerId) (sinceIdx : Nat) : Nat :=
  (g.events.extract sinceIdx g.events.size).foldl (fun acc e =>
    match e.change with
    | .rules (.player (.revealed q _)) => if q == p then acc + 1 else acc
    | _ => acc) 0

/-- Count `PlayerEvent.searched` events for `p` starting at index `sinceIdx`. -/
private def tmSearchCountSince (g : Game) (p : PlayerId) (sinceIdx : Nat) : Nat :=
  (g.events.extract sinceIdx g.events.size).foldl (fun acc e =>
    match e.change with
    | .rules (.player (.searched q _ _)) => if q == p then acc + 1 else acc
    | _ => acc) 0

/-- True when a card named `name` is in `p`'s hand. -/
private def tmInHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

/-- True when a card named `name` is in `p`'s graveyard. -/
private def tmInGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.name == name

/-- True when a card named `name` is in exile. -/
private def tmInExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.name == name

/-- Current life total of player `p`. -/
private def tmLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

/-- Pass priority around the table until the stack is empty or a pending choice pauses resolution. -/
private def tmPassToSearch (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.pending != .none || g.stack.isEmpty then g
    else tmPassToSearch (mustApply g g.priority .pass) n

/-! ### Test Card Fixtures -/

/-- Official Gatherer Oracle text for *Muddle the Mixture* (Ravnica: City of Guilds, MV 2 Instant). -/
private def tmMuddleTheMixture : CardDef :=
  fromOracle [
    "Muddle the Mixture", "{U}{U}", "Instant",
    "Counter target instant or sorcery spell.",
    "Transmute {1}{U}{U} ({1}{U}{U}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

/-- Official Gatherer Oracle text for *Tolaria West* (Future Sight, MV 0 Land). -/
private def tmTolariaWest : CardDef :=
  fromOracle [
    "Tolaria West", "Land",
    "This land enters tapped.",
    "{T}: Add {U}.",
    "Transmute {1}{U}{U} ({1}{U}{U}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

/-- Official Gatherer Oracle text for *Drift of Phantasms* (Ravnica, MV 3 Creature). -/
private def tmDriftOfPhantasms : CardDef :=
  fromOracle [
    "Drift of Phantasms", "{2}{U}", "Creature — Spirit", "0/5",
    "Defender",
    "Flying",
    "Transmute {1}{U}{U} ({1}{U}{U}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

/-- Official Gatherer Oracle text for *Dimir House Guard* (Ravnica, MV 4 Creature). -/
private def tmDimirHouseGuard : CardDef :=
  fromOracle [
    "Dimir House Guard", "{3}{B}", "Creature — Skeleton", "2/3",
    "Fear (This creature can't be blocked except by artifact creatures and/or black creatures.)",
    "Sacrifice a creature: Regenerate this creature.",
    "Transmute {1}{B}{B} ({1}{B}{B}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

/-- Official Gatherer Oracle text for *Dizzy Spell* (Ravnica, MV 1 Instant). -/
private def tmDizzySpell : CardDef :=
  fromOracle [
    "Dizzy Spell", "{U}", "Instant",
    "Target creature gets -3/-0 until end of turn.",
    "Transmute {1}{U}{U} ({1}{U}{U}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

/-- Official Gatherer Oracle text for *Brainspoil* (Ravnica, MV 5 Sorcery). -/
private def tmBrainspoil : CardDef :=
  fromOracle [
    "Brainspoil", "{3}{B}{B}", "Sorcery",
    "Destroy target creature. It can't be regenerated.",
    "Transmute {1}{B}{B} ({1}{B}{B}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

/-- Official Gatherer Oracle text for *Dimir Infiltrator* (Ravnica, MV 2 Creature). -/
private def tmDimirInfiltrator : CardDef :=
  fromOracle [
    "Dimir Infiltrator", "{U}{B}", "Creature — Spirit", "1/3",
    "This creature can't be blocked.",
    "Transmute {1}{U}{B} ({1}{U}{B}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

private def tmColorlessBlackTransmute : CardDef :=
  fromOracle [
    "Obsidian Lens Transmute Test", "{2}", "Artifact",
    "Transmute {1}{B}{B}"
  ]

private def tmCost0 : CardDef :=
  fromOracle [
    "Free Transmute Test", "{1}{U}", "Instant",
    "You gain 1 life.",
    "Transmute {0}"
  ]

private def tmCostXU : CardDef :=
  fromOracle [
    "Variable Transmute Test", "{X}{U}{U}", "Sorcery",
    "You gain 1 life.",
    "Transmute {X}{U}"
  ]

private def tmHybridPhyrexian : CardDef :=
  fromOracle [
    "Phyrexian Transmute Test", "{1}{U}", "Creature — Spirit", "1/2",
    "Transmute {U/B}{U/P}"
  ]

private def tmDualDistinct : CardDef :=
  fromOracle [
    "Dual Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute {1}{U}{U}",
    "Transmute {2}{B}"
  ]

private def tmCoexistExplicit : CardDef :=
  fromOracle [
    "Coexist Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "{1}: You gain 1 life.",
    "Transmute {1}{U}"
  ]

private def tmPayLife : CardDef :=
  fromOracle [
    "Blood Transmute Test", "{1}{B}", "Creature — Spirit", "2/2",
    "Transmute—Pay 2 life."
  ]

private def tmDiscardOther : CardDef :=
  fromOracle [
    "Mind Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—Discard a card."
  ]

private def tmManaDiscard : CardDef :=
  fromOracle [
    "Mana Discard Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—{1}, Discard a card."
  ]

private def tmDiscardWhite : CardDef :=
  fromOracle [
    "White Discard Transmute Test", "{1}{W}", "Creature — Spirit", "2/2",
    "Transmute—Discard a white card."
  ]

private def tmSacGoblin : CardDef :=
  fromOracle [
    "Goblin Transmute Test", "{1}{R}", "Creature — Goblin", "2/2",
    "Transmute—Sacrifice a Goblin."
  ]

private def tmTapCreature : CardDef :=
  fromOracle [
    "Tap Creature Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—Tap an untapped creature you control."
  ]

private def tmMillTwo : CardDef :=
  fromOracle [
    "Mill Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—Mill two cards."
  ]

-- CR 118.3 / 602.2b invalid hand-cost conflict fixtures
private def tmDoubleDiscard : CardDef :=
  fromOracle [
    "Double Discard Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—Discard this card."
  ]

private def tmExileSelfHand : CardDef :=
  fromOracle [
    "Exile Self Hand Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—Exile this card from your hand."
  ]

private def tmReturnSelfConflict : CardDef :=
  fromOracle [
    "Return Self Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—Return this permanent to its owner's hand."
  ]

private def tmTapSelfConflict : CardDef :=
  fromOracle [
    "Tap Self Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—{T}."
  ]

private def tmSacSelfConflict : CardDef :=
  fromOracle [
    "Sac Self Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—Sacrifice this permanent."
  ]

private def tmUntapQConflict : CardDef :=
  fromOracle [
    "Untap Q Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—{Q}."
  ]

-- Special-layout Transmute source cards (split, DFC, Adventurer)
private def tmSplitTransmute : CardDef :=
  fromOracle [
    "Left Echo Transmute Test", "{1}{U}", "Instant",
    "You gain 1 life.",
    "Transmute {1}{U}",
    "//SPLIT//",
    "Right Echo Transmute Test", "{1}{R}", "Instant",
    "You gain 1 life."
  ]

private def tmDfcTransmute : CardDef :=
  fromOracle [
    "Front Spirit Transmute Test", "{2}{U}", "Creature — Spirit", "2/2",
    "Transmute {1}{U}",
    "//",
    "Back Shade Transmute Test", "Creature — Shade", "4/4",
    "Color indicator: Black"
  ]

private def tmAdvTransmute : CardDef :=
  fromOracle [
    "Questing Spirit Transmute Test", "{2}{U}", "Creature — Spirit", "2/3",
    "Transmute {1}{U}",
    "//ADV//",
    "Quick Whisper Transmute Test", "{U}", "Instant — Adventure",
    "You gain 1 life."
  ]

-- Library search target cards across all card types and mana values
private def tmLandMv0 : CardDef :=
  fromOracle ["Island Transmute Test", "Basic Land — Island"]

private def tmSpellMv0 : CardDef :=
  fromOracle ["Ornithopter Transmute Test", "{0}", "Artifact Creature — Thopter", "0/2", "Flying"]

private def tmInstantMv1 : CardDef :=
  fromOracle ["Optic Spark Transmute Test", "{U}", "Instant", "You gain 1 life."]

private def tmCreatureMv2 : CardDef :=
  fromOracle ["Bear Transmute Test", "{1}{G}", "Creature — Bear", "2/2"]

private def tmInstantMv2 : CardDef :=
  fromOracle ["Pulse Transmute Test", "{1}{U}", "Instant", "You gain 2 life."]

private def tmSorceryMv2 : CardDef :=
  fromOracle ["Ponderous Transmute Test", "{1}{B}", "Sorcery", "You gain 2 life."]

private def tmArtifactMv2 : CardDef :=
  fromOracle ["Signet Transmute Test", "{2}", "Artifact"]

private def tmEnchantmentMv2 : CardDef :=
  fromOracle ["Aura Rune Transmute Test", "{1}{W}", "Enchantment"]

private def tmXSpellMv2 : CardDef :=
  fromOracle ["Variable Bolt Transmute Test", "{X}{R}{R}", "Sorcery", "You gain 1 life."]

private def tmDfcFrontMv2 : CardDef :=
  fromOracle [
    "Front Relic Transmute Test", "{1}{U}", "Artifact",
    "//",
    "Back Monster Transmute Test", "Creature — Horror", "5/5",
    "Color indicator: Blue"
  ]

private def tmAdvNormalMv2 : CardDef :=
  fromOracle [
    "Wandering Mage Transmute Test", "{1}{U}", "Creature — Wizard", "2/1",
    "//ADV//",
    "Tiny Bolt Transmute Test", "{R}", "Instant — Adventure",
    "You gain 1 life."
  ]

private def tmSplitMv4 : CardDef :=
  fromOracle [
    "Twin Left Transmute Test", "{1}{U}", "Instant",
    "You gain 1 life.",
    "//SPLIT//",
    "Twin Right Transmute Test", "{1}{R}", "Instant",
    "You gain 1 life."
  ]

private def tmCreatureMv3 : CardDef :=
  fromOracle ["Courser Transmute Test", "{2}{G}", "Creature — Centaur", "3/3"]

private def tmPlaneswalkerMv3 : CardDef :=
  fromOracle [
    "Adept Walker Transmute Test", "{1}{U}{U}", "Legendary Planeswalker — Jace", "Loyalty: 3",
    "+1: You gain 1 life."
  ]

private def tmCreatureMv4 : CardDef :=
  fromOracle ["Goliath Transmute Test", "{2}{G}{G}", "Creature — Beast", "4/4"]

private def tmCreatureMv5 : CardDef :=
  fromOracle ["Giant Transmute Test", "{4}{G}", "Creature — Giant", "5/5"]

private def tmEtbCreatureMv2 : CardDef :=
  fromOracle [
    "Etb Bear Transmute Test", "{1}{G}", "Creature — Bear", "2/2",
    "When this creature enters, you gain 3 life."
  ]

private def tmVanillaGoblin : CardDef :=
  fromOracle ["Goblin Grunt Transmute Test", "{R}", "Creature — Goblin", "1/1"]

private def tmVanillaElf : CardDef :=
  fromOracle ["Elf Scout Transmute Test", "{G}", "Creature — Elf", "1/1"]

private def tmWhiteDummy : CardDef :=
  fromOracle ["White Squire Transmute Test", "{W}", "Creature — Human", "1/1"]

private def tmBlueDummy : CardDef :=
  fromOracle ["Blue Squire Transmute Test", "{U}", "Creature — Human", "1/1"]

-- Watchers, disruptors, replacements, and Layer 6 fixtures
private def tmDiscardWatcher : CardDef :=
  fromOracle [
    "Discard Scribe Transmute Test", "{1}{B}", "Enchantment",
    "Whenever you discard a card, you gain 1 life."
  ]

private def tmCycleWatcher : CardDef := {
  name := "Cycle Scribe Transmute Test"
  manaCost := ManaCost.ofGenericAndColor 1 .white
  types := #[.enchantment]
  triggeredAbilities := #[{
    pattern := .discard .you .anyObject (mustBeCycle := true)
    effect := { body := .life (.gain .you (.const 4)) }
  }]
}

private def tmProwessMonk : CardDef :=
  fromOracle [
    "Prowess Monk Transmute Test", "{U}", "Creature — Monk", "1/1",
    "Prowess"
  ]

private def tmSilenceLock : CardDef :=
  fromOracle [
    "Silence Lock Transmute Test", "{W}", "Instant",
    "Your opponents can't cast spells this turn."
  ]

private def tmOppositionAgent : CardDef :=
  fromOracle [
    "Opposition Agent",
    "{2}{B}",
    "Creature — Human Rogue",
    "3/2",
    "Flash",
    "You control your opponents while they're searching their libraries.",
    "While an opponent is searching their library, they exile each card they find. You may play those cards for as long as they remain exiled, and you may spend mana as though it were mana of any color to cast them."
  ]

private def tmStifle : CardDef :=
  fromOracle [
    "Stifle Transmute Test", "{U}", "Instant",
    "Counter target activated or triggered ability."
  ]

private def tmExileGyInstant : CardDef :=
  fromOracle [
    "Cremate Transmute Test", "{B}", "Instant",
    "Exile target card from a graveyard."
  ]

private def tmCopyAbilityEngine : CardDef :=
  fromOracle [
    "Copy Engine Transmute Test", "{2}", "Artifact",
    "{1}, {T}: Copy target activated or triggered ability you control. You may choose new targets for the copy."
  ]

private def tmSplitSecondSpell : CardDef :=
  fromOracle [
    "Sudden Pause Transmute Test", "{U}", "Instant",
    "Split second",
    "You gain 1 life."
  ]

private def tmRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace Transmute Test", "{1}{W}", "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def tmLibraryOfLeng : CardDef :=
  fromOracle [
    "Library of Leng Transmute Test", "{1}", "Artifact",
    "If an effect causes you to discard a card, discard it, but you may put it on top of your library instead of into your graveyard."
  ]

private def tmPithingNeedle : CardDef :=
  fromOracle [
    "Pithing Needle Transmute Test", "{1}", "Artifact",
    "As Pithing Needle Transmute Test enters, choose a nonland card name.",
    "Activated abilities of sources with the chosen name can't be activated unless they're mana abilities."
  ]

private def tmTrainingGrounds : CardDef :=
  fromOracle [
    "Training Grounds Transmute Test", "{U}", "Enchantment",
    "Activated abilities of creatures you control cost {2} less to activate. This effect can't reduce the mana in that cost to less than one mana."
  ]

private def tmHandCostReducer : CardDef :=
  fromOracle [
    "Hand Conduit Transmute Test", "{1}{U}", "Enchantment",
    "Activated abilities of cards in your hand cost {1} less to activate."
  ]

private def tmNecroticOoze : CardDef :=
  fromOracle [
    "Necrotic Ooze Transmute Test", "{2}{B}{B}", "Creature — Ooze", "4/3",
    "This creature has all activated abilities of all creature cards in your graveyard."
  ]

private def tmClone : CardDef :=
  fromOracle [
    "Clone Transmute Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def tmStaticHandGrant : CardDef :=
  fromOracle [
    "Hand Transmute Anthem Test", "{2}{U}", "Enchantment",
    "Creature cards in your hand have transmute {1}{U}."
  ]

private def tmStaticInstantHandGrant : CardDef :=
  fromOracle [
    "Instant Transmute Anthem Test", "{2}{U}", "Enchantment",
    "Instant cards in your hand have transmute {1}{U}."
  ]

private def tmStaticBfGrant : CardDef :=
  fromOracle [
    "Bf Transmute Anthem Test", "{2}{U}", "Enchantment",
    "Creatures you control have transmute {1}{U}{U}."
  ]

private def tmStaticNonManaGrant : CardDef :=
  fromOracle [
    "NonMana Transmute Anthem Test", "{2}{B}", "Enchantment",
    "Creatures you control have \"Transmute—Pay 2 life.\""
  ]

private def tmEquipGrant : CardDef :=
  fromOracle [
    "Transmute Blade Test", "{2}", "Artifact — Equipment",
    "Equipped creature has transmute {1}{U}.",
    "Equip {1}"
  ]

private def tmAuraGrant : CardDef :=
  fromOracle [
    "Transmute Aura Test", "{1}{U}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has transmute {1}{U}."
  ]

private def tmTempGrantSpell : CardDef :=
  fromOracle [
    "Temp Transmute Spell Test", "{U}", "Instant",
    "Target creature gains transmute {1}{U} until end of turn."
  ]

private def tmTempNonManaGrantSpell : CardDef :=
  fromOracle [
    "Temp NonMana Transmute Spell Test", "{U}", "Instant",
    "Target creature gains \"Transmute—{1}, Discard a card.\" until end of turn."
  ]

private def tmTokenCreator : CardDef :=
  fromOracle [
    "Transmute Summoner Test", "{2}{U}", "Sorcery",
    "Create a 2/2 blue Spirit creature token with transmute {1}{U}."
  ]

private def tmMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Max speed — Transmute {1}{U}"
  ]

private def tmSolvedCase : CardDef :=
  fromOracle [
    "Case of the Transmute Test", "{1}{U}", "Enchantment — Case",
    "To solve — You control three or more creatures.",
    "Solved — Creatures you control have transmute {1}{U}."
  ]

private def tmInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Transmute Test", "{2}{U}", "Creature — Spirit", "2/2",
    "∞ — Transmute {1}{U}"
  ]

private def tmBackupCard : CardDef :=
  fromOracle [
    "Backup Transmute Test", "{2}{U}", "Creature — Spirit", "2/2",
    "Backup 1",
    "Transmute {1}{U}"
  ]

private def tmMorphTransmute : CardDef :=
  fromOracle [
    "Masked Transmute Test", "{2}{U}", "Creature — Spirit", "2/2",
    "Morph {1}{U}",
    "Transmute {1}{U}{U}"
  ]

private def tmStaticLoseAll : CardDef :=
  fromOracle [
    "Dress Down Transmute Test", "{1}{U}", "Enchantment",
    "Creatures lose all abilities."
  ]

private def tmStaticLoseTm1UU : CardDef :=
  fromOracle [
    "Suppress Transmute Test", "{1}{U}", "Enchantment",
    "Creatures lose transmute {1}{U}{U}."
  ]

private def tmLoseTm1UUSpell : CardDef :=
  fromOracle [
    "Strip Transmute Test", "{U}", "Instant",
    "Target creature loses transmute {1}{U}{U} until end of turn."
  ]

private def tmCantHaveTm1UU : CardDef :=
  fromOracle [
    "Forbid Transmute Test", "{1}{W}", "Enchantment",
    "Creatures your opponents control can't have transmute {1}{U}{U}."
  ]

private def tmPredDepVigilance : CardDef :=
  fromOracle [
    "Transmute Banner Test", "{2}{W}", "Enchantment",
    "Creatures you control with transmute have vigilance."
  ]

private def tmPredBuff : CardDef :=
  fromOracle [
    "Transmute Lord Test", "{2}{U}", "Enchantment",
    "Creatures with transmute get +1/+1."
  ]

private def tmWithoutCantBlock : CardDef :=
  fromOracle [
    "Without Transmute Lock Test", "{2}{R}", "Enchantment",
    "Creatures without transmute can't block."
  ]

/-! ### 1. Parser, AST, `KeywordAbility`, `ActivatedAbility`, `Deck` Color Identity, `HasTextChange`, & `ToOracle` Round-Trips -/

#guard
  let mc1UU := ManaCost.ofGenericAndColors 1 [.blue, .blue]
  let mc2B := ManaCost.ofGenericAndColor 2 .black
  let kw1UU : KeywordAbility := Keyword.transmute (CostSpec.ofMana mc1UU)
  let kw2B : KeywordAbility := Keyword.transmute (CostSpec.ofMana mc2B)
  let ab1UU := ActivatedAbility.transmuteAbility (CostSpec.ofMana mc1UU)
  let tag := KeywordTag.param .transmute
  -- ParamKeywordTag & KeywordTag round-trips
  ParamKeywordTag.transmute.oracleName == "transmute" &&
  ParamKeywordTag.ofOracle? "transmute" == some .transmute &&
  ParamKeywordTag.ofOracle? "TRANSMUTE" == some .transmute &&
  KeywordTag.ofOracle? "transmute" == some tag &&
  -- KeywordAbility metadata & helpers
  !kw1UU.isCumulative &&
  kw1UU.matchesTag tag &&
  !Keyword.flying.matchesTag tag &&
  kw1UU.displayOrder == 162 &&
  KeywordAbility.hasTransmute #[Keyword.flying, kw1UU] &&
  !KeywordAbility.hasTransmute #[Keyword.flying, Keyword.transfigure (CostSpec.ofMana mc1UU)] &&
  KeywordAbility.transmuteCosts #[Keyword.flying, kw1UU, kw2B] ==
    #[CostSpec.ofMana mc1UU, CostSpec.ofMana mc2B] &&
  -- Non-cumulative merge deduplicates identical entries while keeping distinct entries
  KeywordAbility.merge #[kw1UU] #[kw1UU] == #[kw1UU] &&
  KeywordAbility.merge #[kw1UU] #[kw2B] == #[kw1UU, kw2B] &&
  -- KeywordAbility.expand & ActivatedAbility.transmuteAbility properties (CR 702.53a–b / 605.1a / 702.29)
  (let exp := KeywordAbility.expand kw1UU
   exp.activatedAbilities == #[ab1UU] &&
   exp.triggeredAbilities.isEmpty &&
   exp.staticAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   exp.additionalCosts.isEmpty &&
   exp.alternativeCosts.isEmpty &&
   exp.spellInstructions.isEmpty &&
   ab1UU.isTransmute &&
   ab1UU.isFromHand &&
   ab1UU.isSorcerySpeed &&
   ab1UU.timing == .sorcery &&
   ab1UU.activeZones == #[.hand] &&
   !ab1UU.isCycling &&
   !ab1UU.isModal &&
   !ab1UU.isManaAbility &&
   ab1UU.cost.discardSource &&
   ab1UU.effect.targets == {}) &&
  -- CR 903.4 Commander color identity includes colored mana symbols inside Transmute costs
  (keywordColors kw1UU == ColorSet.singleton .blue &&
   cardFullColorIdentity tmTolariaWest == ColorSet.singleton .blue &&
   cardFullColorIdentity tmColorlessBlackTransmute == ColorSet.singleton .black) &&
  -- HasTextChange: mana-cost immune; non-mana color words & creature types transform (CR 612.2)
  (let whiteToBlue : Array TextChange := #[.replaceColorWord .white .blue]
   let gobToElf : Array TextChange := #[.replaceCreatureType .goblin .elf]
   let discWhiteKw := tmDiscardWhite.keywords[0]!
   let sacGobKw := tmSacGoblin.keywords[0]!
   HasTextChange.applyTextChanges whiteToBlue kw1UU == kw1UU &&
   HasTextChange.applyTextChanges whiteToBlue discWhiteKw != discWhiteKw &&
   (ToOracle.toOracle { capitalize := true } (HasTextChange.applyTextChanges whiteToBlue discWhiteKw) ==
      "Transmute—Discard a blue card.") &&
   HasTextChange.applyTextChanges gobToElf sacGobKw != sacGobKw &&
   (ToOracle.toOracle { capitalize := true } (HasTextChange.applyTextChanges gobToElf sacGobKw) ==
      "Transmute—Sacrifice an Elf.")) &&
  -- Negative parse guards
  Parser.parseKeywordAbility "Transmute" == none &&
  Parser.parseKeywordAbility "Transmute—" == none &&
  Parser.parseKeywordAbility "Transmute notacost" == none &&
  Parser.parseKeywordAbility "Transmute 2 {U}" == none &&
  -- Canonical ToOracle round-trip across all official Gatherer & synthetic fixtures
  [tmMuddleTheMixture, tmTolariaWest, tmDriftOfPhantasms, tmDimirHouseGuard, tmDizzySpell,
   tmBrainspoil, tmDimirInfiltrator, tmColorlessBlackTransmute, tmCost0, tmCostXU,
   tmHybridPhyrexian, tmDualDistinct, tmCoexistExplicit, tmPayLife, tmDiscardOther,
   tmManaDiscard, tmDiscardWhite, tmSacGoblin, tmTapCreature, tmMillTwo, tmDoubleDiscard,
   tmExileSelfHand, tmReturnSelfConflict, tmTapSelfConflict, tmSacSelfConflict,
   tmUntapQConflict, tmSplitTransmute, tmDfcTransmute, tmAdvTransmute, tmStaticHandGrant,
   tmStaticInstantHandGrant, tmStaticBfGrant, tmStaticNonManaGrant, tmEquipGrant, tmAuraGrant,
   tmTempGrantSpell, tmTempNonManaGrantSpell, tmTokenCreator, tmMaxSpeedCard, tmSolvedCase,
   tmInfinityCard, tmBackupCard, tmMorphTransmute, tmStaticLoseAll, tmStaticLoseTm1UU,
   tmLoseTm1UUSpell, tmCantHaveTm1UU, tmPredDepVigilance, tmPredBuff, tmWithoutCantBlock,
   tmHandCostReducer].all tmRoundtripOk &&
  tmMuddleTheMixture.renderFullOracle.contains "Transmute {1}{U}{U}" &&
  tmTolariaWest.renderFullOracle.contains "Transmute {1}{U}{U}" &&
  tmDriftOfPhantasms.renderFullOracle.contains "Transmute {1}{U}{U}" &&
  tmDimirHouseGuard.renderFullOracle.contains "Transmute {1}{B}{B}" &&
  tmDizzySpell.renderFullOracle.contains "Transmute {1}{U}{U}" &&
  tmBrainspoil.renderFullOracle.contains "Transmute {1}{B}{B}" &&
  tmDimirInfiltrator.renderFullOracle.contains "Transmute {1}{U}{B}" &&
  tmCost0.renderFullOracle.contains "Transmute {0}" &&
  tmPayLife.renderFullOracle.contains "Transmute—Pay 2 life." &&
  tmManaDiscard.renderFullOracle.contains "Transmute—{1}, Discard a card." &&
  tmStaticHandGrant.renderFullOracle.contains "Creature cards in your hand have transmute {1}{U}." &&
  tmStaticBfGrant.renderFullOracle.contains "Creatures you control have transmute {1}{U}{U}." &&
  tmStaticNonManaGrant.renderFullOracle.contains "Creatures you control have \"Transmute—Pay 2 life.\"" &&
  tmTempGrantSpell.renderFullOracle.contains "Target creature gains transmute {1}{U} until end of turn." &&
  tmTempNonManaGrantSpell.renderFullOracle.contains "Target creature gains \"Transmute—{1}, Discard a card.\" until end of turn." &&
  tmLoseTm1UUSpell.renderFullOracle.contains "Target creature loses transmute {1}{U}{U} until end of turn." &&
  tmCantHaveTm1UU.renderFullOracle.contains "Creatures your opponents control can't have transmute {1}{U}{U}."

/-! ### 2. Core CR 702.53a Gameplay: Hand-Zone Sorcery Speed, Cost Discard, Exact-MV All-Type Filtering, Reveal/Shuffle & Fail-to-Find -/

-- 2a. Basic activation (*Muddle the Mixture* MV 2): immediate discard as cost before priority,
-- discard trigger fires while cycling trigger & Prowess do NOT, exact-MV all-type filtering
-- (Creature, Instant, Sorcery, Artifact, Enchantment, `{X}` off-stack CR 202.3e, DFC front-face
-- CR 712.8a, Adventurer normal-face CR 716.4 vs. excluded other MVs), reveal event + into hand
-- (no ETB/cast) + library shuffle (CR 701.24e), and works under *Silence*.
#guard
  let libCards : Array CardDef := #[
    tmLandMv0, tmSpellMv0, tmInstantMv1, tmCreatureMv2, tmInstantMv2, tmSorceryMv2,
    tmArtifactMv2, tmEnchantmentMv2, tmXSpellMv2, tmDfcFrontMv2, tmAdvNormalMv2,
    tmEtbCreatureMv2, tmCreatureMv3, tmSplitMv4, tmCreatureMv4, tmCreatureMv5
  ]
  let g0 := libCards.foldl (fun g c => addToLibraryTop g c ⟨0⟩)
    (addPermanent (addPermanent (addPermanent (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩)
      tmProwessMonk ⟨0⟩ ⟨0⟩) tmDiscardWatcher ⟨0⟩ ⟨0⟩) tmCycleWatcher ⟨0⟩ ⟨0⟩)
  let mmObj := handCardNamed g0 ⟨0⟩ "Muddle the Mixture"
  let tmIdx := (tmTransmuteIdx? g0 mmObj).get!
  let life0 := tmLife g0 ⟨0⟩
  let evBefore := g0.events.size
  let gStack := tmActivateManaOnlyToStack g0 ⟨0⟩ mmObj.id tmIdx
  -- Immediately on stack (before resolution): card is already in graveyard; discard watcher triggered,
  -- cycling watcher did NOT, Prowess did NOT!
  let onStackOk :=
    (gStack.handObjects ⟨0⟩).isEmpty &&
    tmInGraveyard gStack ⟨0⟩ "Muddle the Mixture" &&
    gStack.stack.size == 2 &&
    gStack.power (namedPermanent gStack "Prowess Monk Transmute Test") == 1
  -- Let discard trigger resolve, then pass to Transmute search prompt
  let gSearch := tmPassToSearch gStack 20
  let candNames := tmSearchCandidateNames gSearch
  let filterOk :=
    candNames.size == 9 &&
    candNames.contains "Bear Transmute Test" &&
    candNames.contains "Pulse Transmute Test" &&
    candNames.contains "Ponderous Transmute Test" &&
    candNames.contains "Signet Transmute Test" &&
    candNames.contains "Aura Rune Transmute Test" &&
    candNames.contains "Variable Bolt Transmute Test" &&
    candNames.contains "Front Relic Transmute Test" &&
    candNames.contains "Wandering Mage Transmute Test" &&
    candNames.contains "Etb Bear Transmute Test" &&
    !candNames.contains "Island Transmute Test" &&
    !candNames.contains "Ornithopter Transmute Test" &&
    !candNames.contains "Optic Spark Transmute Test" &&
    !candNames.contains "Courser Transmute Test" &&
    !candNames.contains "Twin Left Transmute Test" &&
    !candNames.contains "Goliath Transmute Test" &&
    !candNames.contains "Giant Transmute Test"
  -- Pick `Etb Bear Transmute Test`: revealed, put into hand (NOT battlefield — no +3 ETB life!), shuffled!
  let gDone := tmPickSearchByName gSearch ⟨0⟩ "Etb Bear Transmute Test"
  let resolveOk :=
    tmInHand gDone ⟨0⟩ "Etb Bear Transmute Test" &&
    !onBattlefield gDone "Etb Bear Transmute Test" &&
    tmLife gDone ⟨0⟩ == life0 + 1 && -- +1 from Discard Scribe only (0 Cycle Scribe, 0 ETB Bear!)
    gDone.power (namedPermanent gDone "Prowess Monk Transmute Test") == 1 &&
    tmRevealCountSince gDone ⟨0⟩ evBefore == 1 &&
    tmSearchCountSince gDone ⟨0⟩ evBefore == 1 &&
    tmShuffleCountSince gDone ⟨0⟩ evBefore == 1
  -- Also works under *Silence* (`cantCastSpellsThisTurn`) because Transmute is an activated ability, not a spell!
  let gSil0 := addToLibraryTop
    (addToHand (addToHand (tmEveryColor (tmEveryColor tmMain ⟨0⟩ 6) ⟨1⟩ 6) tmSilenceLock ⟨1⟩) tmMuddleTheMixture ⟨0⟩)
    tmInstantMv2 ⟨0⟩
  let gSilP1 := mustApply gSil0 ⟨0⟩ .pass
  let silId := (handCardNamed gSilP1 ⟨1⟩ "Silence Lock Transmute Test").id
  let gSilLocked := Idle.settle (mustApply (mustApply gSilP1 ⟨1⟩ (.cast silId)) ⟨1⟩ .pay) 20
  let silMm := handCardNamed gSilLocked ⟨0⟩ "Muddle the Mixture"
  let gSilSearch := tmPassToSearch (tmActivateManaOnlyToStack gSilLocked ⟨0⟩ silMm.id (tmTransmuteIdx? gSilLocked silMm).get!) 10
  let gSilDone := tmPickSearchByName gSilSearch ⟨0⟩ "Pulse Transmute Test"
  let silenceOk :=
    !(gSilLocked.castSpell ⟨0⟩ silMm.id).isOk &&
    tmInHand gSilDone ⟨0⟩ "Pulse Transmute Test"
  onStackOk && filterOk && resolveOk && silenceOk

-- 2b. Fail-to-find (CR 701.23b) with matching cards present, with no matching cards in non-empty
-- library, and on an empty 0-card library: no reveal event, card stays discarded, library shuffles (CR 701.24e)!
#guard
  -- (i) Matching card exists in library, player chooses to find nothing (`#[]`)
  let gFtf0 := addToLibraryTop (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let ev0 := gFtf0.events.size
  let ftfMm := handCardNamed gFtf0 ⟨0⟩ "Muddle the Mixture"
  let gFtfSearch := tmPassToSearch (tmActivateManaOnlyToStack gFtf0 ⟨0⟩ ftfMm.id (tmTransmuteIdx? gFtf0 ftfMm).get!) 10
  let gFtfDone := Idle.settle (mustApply gFtfSearch ⟨0⟩ (.choosePermanents #[])) 20
  let ftfWithMatchOk :=
    (gFtfDone.handObjects ⟨0⟩).isEmpty &&
    tmInGraveyard gFtfDone ⟨0⟩ "Muddle the Mixture" &&
    (gFtfDone.player ⟨0⟩).library.size == 1 &&
    tmRevealCountSince gFtfDone ⟨0⟩ ev0 == 0 &&
    tmSearchCountSince gFtfDone ⟨0⟩ ev0 == 1 &&
    tmShuffleCountSince gFtfDone ⟨0⟩ ev0 == 1
  -- (ii) Non-empty library with NO matching MV cards
  let gNoM0 := addToLibraryTop (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩) tmCreatureMv5 ⟨0⟩
  let ev1 := gNoM0.events.size
  let noMMm := handCardNamed gNoM0 ⟨0⟩ "Muddle the Mixture"
  let gNoMSearch := tmPassToSearch (tmActivateManaOnlyToStack gNoM0 ⟨0⟩ noMMm.id (tmTransmuteIdx? gNoM0 noMMm).get!) 10
  let gNoMDone := Idle.settle (mustApply gNoMSearch ⟨0⟩ (.choosePermanents #[])) 20
  let noMatchOk :=
    (tmSearchCandidates gNoMSearch).isEmpty &&
    (gNoMDone.handObjects ⟨0⟩).isEmpty &&
    (gNoMDone.player ⟨0⟩).library.size == 1 &&
    tmRevealCountSince gNoMDone ⟨0⟩ ev1 == 0 &&
    tmShuffleCountSince gNoMDone ⟨0⟩ ev1 == 1
  -- (iii) Completely empty 0-card library still searches & emits CR 701.24e shuffle without revealing
  let gEmp0 := addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩
  let ev2 := gEmp0.events.size
  let empMm := handCardNamed gEmp0 ⟨0⟩ "Muddle the Mixture"
  let gEmpDone := Idle.settle (tmActivateManaOnlyToStack gEmp0 ⟨0⟩ empMm.id (tmTransmuteIdx? gEmp0 empMm).get!) 20
  let emptyLibOk :=
    (gEmpDone.handObjects ⟨0⟩).isEmpty &&
    tmInGraveyard gEmpDone ⟨0⟩ "Muddle the Mixture" &&
    tmRevealCountSince gEmpDone ⟨0⟩ ev2 == 0 &&
    tmSearchCountSince gEmpDone ⟨0⟩ ev2 == 1 &&
    tmShuffleCountSince gEmpDone ⟨0⟩ ev2 == 1
  ftfWithMatchOk && noMatchOk && emptyLibOk

-- 2c. *Tolaria West* (MV 0 Land: finds Lands & 0-MV spells, does NOT consume a land play, works
-- after land drop, still playable as a tapped land), *Drift of Phantasms* (MV 3 Creature finding
-- Planeswalker), *Brainspoil* (MV 5 Sorcery), *Dizzy Spell* (MV 1 Instant), `Transmute {0}`,
-- `Transmute {X}{U}` (CR 202.3e `X = 0` off-stack), & hybrid/Phyrexian `Transmute {U/B}{U/P}`!
#guard
  -- (i) Tolaria West: play a land first, then still transmute Tolaria West to find Island OR Ornithopter!
  let gTw0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (addToHand (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmLandMv0 ⟨0⟩) tmTolariaWest ⟨0⟩)
    tmLandMv0 ⟨0⟩) tmSpellMv0 ⟨0⟩) tmInstantMv1 ⟨0⟩
  let islandHandId := (handCardNamed gTw0 ⟨0⟩ "Island Transmute Test").id
  let gTwPlayedLand := mustApply gTw0 ⟨0⟩ (.playLand islandHandId)
  let twObj := handCardNamed gTwPlayedLand ⟨0⟩ "Tolaria West"
  let gTwSearch := tmPassToSearch
    (tmActivateManaOnlyToStack gTwPlayedLand ⟨0⟩ twObj.id (tmTransmuteIdx? gTwPlayedLand twObj).get!) 10
  let twCands := tmSearchCandidateNames gTwSearch
  let gTwFoundSpell := tmPickSearchByName gTwSearch ⟨0⟩ "Ornithopter Transmute Test"
  let gTwFoundLand := tmPickSearchByName gTwSearch ⟨0⟩ "Island Transmute Test"
  -- Can also play Tolaria West normally as a tapped land!
  let gTwPlayNormal := mustApply (addToHand tmMain tmTolariaWest ⟨0⟩) ⟨0⟩
    (.playLand (handCardNamed (addToHand tmMain tmTolariaWest ⟨0⟩) ⟨0⟩ "Tolaria West").id)
  let tolariaWestOk :=
    twCands.size == 2 &&
    twCands.contains "Island Transmute Test" &&
    twCands.contains "Ornithopter Transmute Test" &&
    !twCands.contains "Optic Spark Transmute Test" &&
    tmInHand gTwFoundSpell ⟨0⟩ "Ornithopter Transmute Test" &&
    tmInHand gTwFoundLand ⟨0⟩ "Island Transmute Test" &&
    onBattlefield gTwPlayNormal "Tolaria West" &&
    (namedPermanent gTwPlayNormal "Tolaria West").status.tapped
  -- (ii) Drift of Phantasms (MV 3 Creature -> finds Planeswalker MV 3), Brainspoil (MV 5), Dizzy Spell (MV 1)
  let gDr0 := addToLibraryTop (addToLibraryTop (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩)
    tmPlaneswalkerMv3 ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let drObj := handCardNamed gDr0 ⟨0⟩ "Drift of Phantasms"
  let gDrSearch := tmPassToSearch (tmActivateManaOnlyToStack gDr0 ⟨0⟩ drObj.id (tmTransmuteIdx? gDr0 drObj).get!) 10
  let gDrDone := tmPickSearchByName gDrSearch ⟨0⟩ "Adept Walker Transmute Test"
  let gBr0 := addToLibraryTop (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmBrainspoil ⟨0⟩) tmCreatureMv5 ⟨0⟩
  let brObj := handCardNamed gBr0 ⟨0⟩ "Brainspoil"
  let gBrDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gBr0 ⟨0⟩ brObj.id (tmTransmuteIdx? gBr0 brObj).get!) 10)
    ⟨0⟩ "Giant Transmute Test"
  let gDz0 := addToLibraryTop (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmDizzySpell ⟨0⟩) tmInstantMv1 ⟨0⟩
  let dzObj := handCardNamed gDz0 ⟨0⟩ "Dizzy Spell"
  let gDzDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gDz0 ⟨0⟩ dzObj.id (tmTransmuteIdx? gDz0 dzObj).get!) 10)
    ⟨0⟩ "Optic Spark Transmute Test"
  let iconicCardsOk :=
    tmSearchCandidateNames gDrSearch == #["Adept Walker Transmute Test"] &&
    tmInHand gDrDone ⟨0⟩ "Adept Walker Transmute Test" &&
    tmInHand gBrDone ⟨0⟩ "Giant Transmute Test" &&
    tmInHand gDzDone ⟨0⟩ "Optic Spark Transmute Test"
  -- (iii) `Transmute {0}` (0 mana), `Transmute {X}{U}` on `{X}{U}{U}` (choosing X=3 STILL has off-stack
  --       MV 2 per CR 202.3e, NOT 5!), and hybrid/Phyrexian `Transmute {U/B}{U/P}` paid with 2 life!
  let g0Cost := addToLibraryTop (addToHand tmMain tmCost0 ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let c0Obj := handCardNamed g0Cost ⟨0⟩ "Free Transmute Test"
  let g0Done := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack g0Cost ⟨0⟩ c0Obj.id (tmTransmuteIdx? g0Cost c0Obj).get!) 10)
    ⟨0⟩ "Bear Transmute Test"
  let gX0 := addToLibraryTop (addToLibraryTop
    (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmCostXU ⟨0⟩) tmCreatureMv2 ⟨0⟩) tmCreatureMv5 ⟨0⟩
  let xObj := handCardNamed gX0 ⟨0⟩ "Variable Transmute Test"
  let gXStep1 := mustApply gX0 ⟨0⟩ (.activate xObj.id (tmTransmuteIdx? gX0 xObj).get!)
  let gXStep2 := mustApply gXStep1 ⟨0⟩ (.chooseX 3)
  let gXStack := match gXStep2.pending with | .activateManaAbilities _ => mustApply gXStep2 ⟨0⟩ .pay | _ => gXStep2
  let gXSearch := tmPassToSearch gXStack 10
  let gXDone := tmPickSearchByName gXSearch ⟨0⟩ "Bear Transmute Test"
  let gPh0 := addToLibraryTop (addToHand (withMana tmMain ⟨0⟩ .black 1) tmHybridPhyrexian ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let phObj := handCardNamed gPh0 ⟨0⟩ "Phyrexian Transmute Test"
  let phLife0 := tmLife gPh0 ⟨0⟩
  let gPh1 := mustApply gPh0 ⟨0⟩ (.activate phObj.id (tmTransmuteIdx? gPh0 phObj).get!)
  let gPh2 :=
    match gPh1.pending with
    | .resolutionChoice p (.chooseBool ..) => mustApply gPh1 p .accept -- pay 2 life for {U/P}
    | _ => gPh1
  let gPhStack :=
    match gPh2.pending with
    | .activateManaAbilities _ => mustApply gPh2 ⟨0⟩ .pay
    | _ => gPh2
  let gPhDone := tmPickSearchByName (tmPassToSearch gPhStack 10) ⟨0⟩ "Bear Transmute Test"
  let costVariantsOk :=
    tmInHand g0Done ⟨0⟩ "Bear Transmute Test" &&
    tmSearchCandidateNames gXSearch == #["Bear Transmute Test"] &&
    tmInHand gXDone ⟨0⟩ "Bear Transmute Test" &&
    tmLife gPhDone ⟨0⟩ == phLife0 - 2 &&
    tmInHand gPhDone ⟨0⟩ "Bear Transmute Test"
  tolariaWestOk && iconicCardsOk && costVariantsOk

-- 2d. Sorcery-speed timing (CR 307.5 / 702.53a) & strict hand-zone exclusivity!
#guard
  let gBase := addToLibraryTop (addToHand (tmEveryColor tmMainWithLibs ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let gPost := tmEveryColor (tmAdvanceToStep gBase ⟨0⟩ .postcombatMain) ⟨0⟩ 6
  let gUpkeep := tmEveryColor (tmAdvanceToStep gBase ⟨0⟩ .upkeep) ⟨0⟩ 6
  let gEnd := tmEveryColor (tmAdvanceToStep gBase ⟨0⟩ .end) ⟨0⟩ 6
  let gOppTurn := tmEveryColor (tmNextMainOf gBase ⟨1⟩) ⟨0⟩ 6
  let gOppP0Prio := mustApply gOppTurn ⟨1⟩ .pass
  -- Stack non-empty in own main phase: cast Instant first, try to activate Transmute in response -> REJECTED!
  let gWithStack0 := addToHand gBase tmInstantMv1 ⟨0⟩
  let instId := (handCardNamed gWithStack0 ⟨0⟩ "Optic Spark Transmute Test").id
  let gWithStack := mustApply (mustApply gWithStack0 ⟨0⟩ (.cast instId)) ⟨0⟩ .pay
  let mmPost := handCardNamed gPost ⟨0⟩ "Muddle the Mixture"
  let mmUp := handCardNamed gUpkeep ⟨0⟩ "Muddle the Mixture"
  let mmEnd := handCardNamed gEnd ⟨0⟩ "Muddle the Mixture"
  let mmOpp := handCardNamed gOppP0Prio ⟨0⟩ "Muddle the Mixture"
  let mmStk := handCardNamed gWithStack ⟨0⟩ "Muddle the Mixture"
  let gPostDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gPost ⟨0⟩ mmPost.id (tmTransmuteIdx? gPost mmPost).get!) 10)
    ⟨0⟩ "Bear Transmute Test"
  let timingOk :=
    tmInHand gPostDone ⟨0⟩ "Bear Transmute Test" &&
    !(gUpkeep.activateAbility ⟨0⟩ mmUp.id (tmTransmuteIdx? gUpkeep mmUp).get!).isOk &&
    !(gEnd.activateAbility ⟨0⟩ mmEnd.id (tmTransmuteIdx? gEnd mmEnd).get!).isOk &&
    !(gOppP0Prio.activateAbility ⟨0⟩ mmOpp.id (tmTransmuteIdx? gOppP0Prio mmOpp).get!).isOk &&
    !(gWithStack.activateAbility ⟨0⟩ mmStk.id (tmTransmuteIdx? gWithStack mmStk).get!).isOk
  -- Zone exclusivity: rejected from battlefield, graveyard, exile, library, stack, and opponent's hand!
  let (gBf, bfId) := tmAddPerm (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩
  let gGy := addToGraveyard (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩
  let gyId := (gGy.player ⟨0⟩).graveyard[0]!
  let gEx := insertObject (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩ .exile
  let exId := (gEx.objects.find? fun o => o.zone == .exile && o.name == "Drift of Phantasms").get!.id
  let gLib := addToLibraryTop (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩
  let libId := (gLib.player ⟨0⟩).library.back!
  let gCast0 := addToHand (tmEveryColor tmMain ⟨0⟩ 8) tmDriftOfPhantasms ⟨0⟩
  let castCardId := (handCardNamed gCast0 ⟨0⟩ "Drift of Phantasms").id
  let gOnStack := mustApply (mustApply gCast0 ⟨0⟩ (.cast castCardId)) ⟨0⟩ .pay
  let stackSpellId := gOnStack.stack.back!.objectId
  let gOppHand := addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨1⟩
  let oppHandObj := handCardNamed gOppHand ⟨1⟩ "Drift of Phantasms"
  let zoneExclOk :=
    !(gBf.activateAbility ⟨0⟩ bfId (tmTransmuteIdx? gBf (gBf.object! bfId)).get!).isOk &&
    !(gGy.activateAbility ⟨0⟩ gyId (tmTransmuteIdx? gGy (gGy.object! gyId)).get!).isOk &&
    !(gEx.activateAbility ⟨0⟩ exId (tmTransmuteIdx? gEx (gEx.object! exId)).get!).isOk &&
    !(gLib.activateAbility ⟨0⟩ libId (tmTransmuteIdx? gLib (gLib.object! libId)).get!).isOk &&
    !(gOnStack.activateAbility ⟨0⟩ stackSpellId (tmTransmuteIdx? gOnStack (gOnStack.object! stackSpellId)).get!).isOk &&
    !(gOppHand.activateAbility ⟨0⟩ oppHandObj.id (tmTransmuteIdx? gOppHand oppHandObj).get!).isOk
  timingOk && zoneExclOk

/-! ### 3. CR 702.53b Multi-Zone Existence & LKI Mana Value Edge Cases -/

-- 3a. CR 702.53b: Transmute continues to exist as an activated ability across ALL zones
-- (battlefield, graveyard, exile, library, stack) and is copied by *Necrotic Ooze* on the
-- battlefield (present in `activatedAbilitiesOf`, not activatable from the battlefield)!
#guard
  let (gBf, bfId) := tmAddPerm (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩
  let gGy := addToGraveyard (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩
  let gyObj := gGy.object! (gGy.player ⟨0⟩).graveyard[0]!
  let gEx := insertObject (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩ .exile
  let exObj := (gEx.objects.find? fun o => o.zone == .exile && o.name == "Drift of Phantasms").get!
  let gLib := addToLibraryTop (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩
  let libObj := gLib.object! (gLib.player ⟨0⟩).library.back!
  let gCast0 := addToHand (tmEveryColor tmMain ⟨0⟩ 8) tmDriftOfPhantasms ⟨0⟩
  let gOnStack := mustApply (mustApply gCast0 ⟨0⟩ (.cast (handCardNamed gCast0 ⟨0⟩ "Drift of Phantasms").id)) ⟨0⟩ .pay
  let stackObj := gOnStack.object! gOnStack.stack.back!.objectId
  let (gOoze0, oozeId) := tmAddPerm (addToGraveyard (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩)
    tmNecroticOoze ⟨0⟩
  let oozeObj := gOoze0.object! oozeId
  let oozeTmIdx? := tmTransmuteIdx? gOoze0 oozeObj
  (tmTransmuteIdx? gBf (gBf.object! bfId)).isSome &&
  (tmTransmuteIdx? gGy gyObj).isSome &&
  (tmTransmuteIdx? gEx exObj).isSome &&
  (tmTransmuteIdx? gLib libObj).isSome &&
  (tmTransmuteIdx? gOnStack stackObj).isSome &&
  oozeTmIdx?.isSome &&
  !(gOoze0.activateAbility ⟨0⟩ oozeId oozeTmIdx?.get!).isOk

-- 3b. LKI mana value across special card layouts (Split card combined MV 4 per CR 202.3d / 709.4b,
-- DFC front-face MV 3 per CR 712.8a, Adventurer normal-face MV 3 per CR 716.4), *Rest in Peace*,
-- *Library of Leng* (cannot replace cost discard), mid-stack graveyard exile (CR 113.7a),
-- stack-copied Transmute (both copies search with discarded card's hand LKI MV), and *Stifle*!
#guard
  -- (i) Split card with Transmute (`{1}{U} // {1}{R}`, combined off-stack MV 4): finds MV 4 cards
  --     including another split card (`Twin Left // Twin Right`, MV 4), NOT MV 2!
  let gSp0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmSplitTransmute ⟨0⟩)
    tmCreatureMv4 ⟨0⟩) tmSplitMv4 ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let spCard := handCardNamed gSp0 ⟨0⟩ "Left Echo Transmute Test"
  let gSpSearch := tmPassToSearch (tmActivateManaOnlyToStack gSp0 ⟨0⟩ spCard.id (tmTransmuteIdx? gSp0 spCard).get!) 10
  let spCands := tmSearchCandidateNames gSpSearch
  let gSpDone := tmPickSearchByName gSpSearch ⟨0⟩ "Twin Left Transmute Test"
  -- (ii) DFC with Transmute (front MV 3, back MV 0): finds MV 3, NOT MV 0!
  let gDfc0 := addToLibraryTop (addToLibraryTop
    (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmDfcTransmute ⟨0⟩) tmCreatureMv3 ⟨0⟩) tmSpellMv0 ⟨0⟩
  let dfcCard := handCardNamed gDfc0 ⟨0⟩ "Front Spirit Transmute Test"
  let gDfcSearch := tmPassToSearch (tmActivateManaOnlyToStack gDfc0 ⟨0⟩ dfcCard.id (tmTransmuteIdx? gDfc0 dfcCard).get!) 10
  let gDfcDone := tmPickSearchByName gDfcSearch ⟨0⟩ "Courser Transmute Test"
  -- (iii) Adventurer with Transmute (normal MV 3, adventure MV 1): finds MV 3, NOT MV 1!
  let gAdv0 := addToLibraryTop (addToLibraryTop
    (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmAdvTransmute ⟨0⟩) tmCreatureMv3 ⟨0⟩) tmInstantMv1 ⟨0⟩
  let advCard := handCardNamed gAdv0 ⟨0⟩ "Questing Spirit Transmute Test"
  let gAdvSearch := tmPassToSearch (tmActivateManaOnlyToStack gAdv0 ⟨0⟩ advCard.id (tmTransmuteIdx? gAdv0 advCard).get!) 10
  let gAdvDone := tmPickSearchByName gAdvSearch ⟨0⟩ "Courser Transmute Test"
  let specialLayoutOk :=
    spCands.size == 2 &&
    spCands.contains "Goliath Transmute Test" &&
    spCands.contains "Twin Left Transmute Test" &&
    !spCands.contains "Bear Transmute Test" &&
    tmInHand gSpDone ⟨0⟩ "Twin Left Transmute Test" &&
    tmSearchCandidateNames gDfcSearch == #["Courser Transmute Test"] &&
    tmInHand gDfcDone ⟨0⟩ "Courser Transmute Test" &&
    tmSearchCandidateNames gAdvSearch == #["Courser Transmute Test"] &&
    tmInHand gAdvDone ⟨0⟩ "Courser Transmute Test"
  -- (iv) *Rest in Peace* exiles discarded card instead of graveyard, Transmute STILL finds MV 2!
  --      *Library of Leng* CANNOT replace a cost discard (no prompt; card goes to graveyard)!
  let gRip0 := addToLibraryTop
    (addPermanent (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩) tmRestInPeace ⟨0⟩ ⟨0⟩)
    tmCreatureMv2 ⟨0⟩
  let ripMm := handCardNamed gRip0 ⟨0⟩ "Muddle the Mixture"
  let gRipDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gRip0 ⟨0⟩ ripMm.id (tmTransmuteIdx? gRip0 ripMm).get!) 10)
    ⟨0⟩ "Bear Transmute Test"
  let gLeng0 := addToLibraryTop
    (addPermanent (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩) tmLibraryOfLeng ⟨0⟩ ⟨0⟩)
    tmCreatureMv2 ⟨0⟩
  let lengMm := handCardNamed gLeng0 ⟨0⟩ "Muddle the Mixture"
  let gLengStack := tmActivateManaOnlyToStack gLeng0 ⟨0⟩ lengMm.id (tmTransmuteIdx? gLeng0 lengMm).get!
  let gLengDone := tmPickSearchByName (tmPassToSearch gLengStack 10) ⟨0⟩ "Bear Transmute Test"
  let replOk :=
    (gRipDone.player ⟨0⟩).graveyard.isEmpty &&
    tmInExile gRipDone "Muddle the Mixture" &&
    tmInHand gRipDone ⟨0⟩ "Bear Transmute Test" &&
    gLengStack.pending == .none &&
    tmInGraveyard gLengDone ⟨0⟩ "Muddle the Mixture" &&
    tmInHand gLengDone ⟨0⟩ "Bear Transmute Test"
  -- (v) CR 113.7a: exiling discarded Muddle the Mixture from graveyard in response does NOT stop resolution!
  let gEx0 := addToLibraryTop
    (addToHand (addToHand (tmEveryColor (tmEveryColor tmMain ⟨0⟩ 6) ⟨1⟩ 6) tmMuddleTheMixture ⟨0⟩)
      tmExileGyInstant ⟨1⟩)
    tmCreatureMv2 ⟨0⟩
  let exMm := handCardNamed gEx0 ⟨0⟩ "Muddle the Mixture"
  let gExStack := tmActivateManaOnlyToStack gEx0 ⟨0⟩ exMm.id (tmTransmuteIdx? gEx0 exMm).get!
  let gExP1 := mustApply gExStack ⟨0⟩ .pass
  let gyMmId := (gExP1.player ⟨0⟩).graveyard[0]!
  let cremId := (handCardNamed gExP1 ⟨1⟩ "Cremate Transmute Test").id
  let gExAfterCrem := tmPassToSearch (mustApply (proposeTargeted gExP1 ⟨1⟩ cremId (.card gyMmId)) ⟨1⟩ .pay) 20
  let gExDone := tmPickSearchByName gExAfterCrem ⟨0⟩ "Bear Transmute Test"
  -- (vi) Copying Transmute on the stack: BOTH copy and original search using discarded card's hand LKI MV!
  let gCp0 := addToLibraryTop (addToLibraryTop
    (addPermanent (addToHand (tmEveryColor tmMain ⟨0⟩ 8) tmMuddleTheMixture ⟨0⟩) tmCopyAbilityEngine ⟨0⟩ ⟨0⟩)
    tmCreatureMv2 ⟨0⟩) tmInstantMv2 ⟨0⟩
  let cpMm := handCardNamed gCp0 ⟨0⟩ "Muddle the Mixture"
  let gCp1 := tmActivateManaOnlyToStack gCp0 ⟨0⟩ cpMm.id (tmTransmuteIdx? gCp0 cpMm).get!
  let engId := (namedPermanent gCp1 "Copy Engine Transmute Test").id
  let origAbId := gCp1.stack.back!.objectId
  let gCp2 := mustApply (mustApply (mustApply gCp1 ⟨0⟩ (.activate engId 0)) ⟨0⟩ (.target (.card origAbId))) ⟨0⟩ .pay
  let gCp3 := passBoth gCp2 -- Copy Engine resolves -> copy of Transmute pushed on stack
  let gCpSearch1 := passBoth gCp3 -- Copy of Transmute resolves -> search #1
  let gCpSearch2 := passBoth (tmPickSearchStep gCpSearch1 ⟨0⟩ "Bear Transmute Test") -- Original resolves -> search #2
  let gCpDone := tmPickSearchByName gCpSearch2 ⟨0⟩ "Pulse Transmute Test"
  -- (vii) *Stifle* counters Transmute on stack: cost stays paid, card stays in graveyard, 0 searches/reveals/shuffles!
  let gSt0 := addToLibraryTop
    (addToHand (addToHand (tmEveryColor (tmEveryColor tmMain ⟨0⟩ 6) ⟨1⟩ 6) tmMuddleTheMixture ⟨0⟩)
      tmStifle ⟨1⟩)
    tmCreatureMv2 ⟨0⟩
  let evSt := gSt0.events.size
  let stMm := handCardNamed gSt0 ⟨0⟩ "Muddle the Mixture"
  let gStStack := tmActivateManaOnlyToStack gSt0 ⟨0⟩ stMm.id (tmTransmuteIdx? gSt0 stMm).get!
  let gStP1 := mustApply gStStack ⟨0⟩ .pass
  let stId := (handCardNamed gStP1 ⟨1⟩ "Stifle Transmute Test").id
  let stAbId := gStP1.stack.back!.objectId
  let gStDone := Idle.settle (mustApply (proposeTargeted gStP1 ⟨1⟩ stId (.card stAbId)) ⟨1⟩ .pay) 20
  let stackEdgeOk :=
    tmInExile gExDone "Muddle the Mixture" &&
    tmInHand gExDone ⟨0⟩ "Bear Transmute Test" &&
    tmInHand gCpDone ⟨0⟩ "Bear Transmute Test" &&
    tmInHand gCpDone ⟨0⟩ "Pulse Transmute Test" &&
    (gStDone.handObjects ⟨0⟩).isEmpty &&
    tmInGraveyard gStDone ⟨0⟩ "Muddle the Mixture" &&
    tmSearchCountSince gStDone ⟨0⟩ evSt == 0 &&
    tmRevealCountSince gStDone ⟨0⟩ evSt == 0 &&
    tmShuffleCountSince gStDone ⟨0⟩ evSt == 0
  specialLayoutOk && replOk && stackEdgeOk

/-! ### 4. Non-Mana Costs, CR 118.3 Fail-Closed Guards, Proposal Reversal, Disruptors & Cost Modifiers -/

-- 4a. Non-mana Transmute costs (life, discard another card, `{1}, Discard a card`, sacrifice Goblin,
-- tap untapped creature, mill 2 cards), insufficient-resource rejection, CR 118.3 fail-closed
-- conflicts, and CR 602.2 / 734.1 proposal reversal!
#guard
  -- (i) Pay 2 life + insufficient life rejection
  let gLife0 := addToLibraryTop (addToHand tmMain tmPayLife ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let l0 := tmLife gLife0 ⟨0⟩
  let plCard := handCardNamed gLife0 ⟨0⟩ "Blood Transmute Test"
  let gLifeDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gLife0 ⟨0⟩ plCard.id (tmTransmuteIdx? gLife0 plCard).get!) 10)
    ⟨0⟩ "Bear Transmute Test"
  let gLowLife := gLife0.setLifeTotal ⟨0⟩ 1
  let payLifeOk :=
    tmLife gLifeDone ⟨0⟩ == l0 - 2 &&
    tmInHand gLifeDone ⟨0⟩ "Bear Transmute Test" &&
    !(gLowLife.activateAbility ⟨0⟩ plCard.id (tmTransmuteIdx? gLowLife plCard).get!).isOk
  -- (ii) Discard another card (cannot self-discard twice when alone in hand!) & `{1}, Discard a card`
  let gDiscAlone := addToLibraryTop (addToHand tmMain tmDiscardOther ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let daCard := handCardNamed gDiscAlone ⟨0⟩ "Mind Transmute Test"
  let gDiscTwo := addToHand gDiscAlone tmBlueDummy ⟨0⟩
  let d2Card := handCardNamed gDiscTwo ⟨0⟩ "Mind Transmute Test"
  let d2OtherId := (handCardNamed gDiscTwo ⟨0⟩ "Blue Squire Transmute Test").id
  let gDisc1 := mustApply gDiscTwo ⟨0⟩ (.activate d2Card.id (tmTransmuteIdx? gDiscTwo d2Card).get!)
  let gDisc2 := mustApply gDisc1 ⟨0⟩ (.choosePermanents #[d2OtherId])
  let gDiscDone := tmPickSearchByName (tmPassToSearch gDisc2 10) ⟨0⟩ "Bear Transmute Test"
  let gMd0 := addToLibraryTop (addToHand (addToHand (tmEveryColor tmMain ⟨0⟩ 4) tmManaDiscard ⟨0⟩) tmBlueDummy ⟨0⟩)
    tmCreatureMv2 ⟨0⟩
  let mdCard := handCardNamed gMd0 ⟨0⟩ "Mana Discard Transmute Test"
  let mdOtherId := (handCardNamed gMd0 ⟨0⟩ "Blue Squire Transmute Test").id
  let gMd1 := mustApply gMd0 ⟨0⟩ (.activate mdCard.id (tmTransmuteIdx? gMd0 mdCard).get!)
  let gMd2 := mustApply gMd1 ⟨0⟩ .pay
  let gMd3 := mustApply gMd2 ⟨0⟩ (.choosePermanents #[mdOtherId])
  let gMdDone := tmPickSearchByName (tmPassToSearch gMd3 10) ⟨0⟩ "Bear Transmute Test"
  let discardOtherOk :=
    !(gDiscAlone.activateAbility ⟨0⟩ daCard.id (tmTransmuteIdx? gDiscAlone daCard).get!).isOk &&
    tmInHand gDiscDone ⟨0⟩ "Bear Transmute Test" &&
    tmInGraveyard gDiscDone ⟨0⟩ "Mind Transmute Test" &&
    tmInGraveyard gDiscDone ⟨0⟩ "Blue Squire Transmute Test" &&
    tmInHand gMdDone ⟨0⟩ "Bear Transmute Test"
  -- (iii) Sacrifice a Goblin, Tap an untapped creature, Mill two cards (incl. CR 701.17b < 2 library rejection!)
  let gGobNo := addToLibraryTop (addToHand tmMain tmSacGoblin ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let gobNoCard := handCardNamed gGobNo ⟨0⟩ "Goblin Transmute Test"
  let (gGob0, gobId) := tmAddPerm gGobNo tmVanillaGoblin ⟨0⟩
  let gobCard := handCardNamed gGob0 ⟨0⟩ "Goblin Transmute Test"
  let gGob1 := mustApply gGob0 ⟨0⟩ (.activate gobCard.id (tmTransmuteIdx? gGob0 gobCard).get!)
  let gGob2 := mustApply gGob1 ⟨0⟩ (.choosePermanents #[gobId])
  let gGobDone := tmPickSearchByName (tmPassToSearch gGob2 10) ⟨0⟩ "Bear Transmute Test"
  let gTapNo := addToLibraryTop (addToHand tmMain tmTapCreature ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let tapNoCard := handCardNamed gTapNo ⟨0⟩ "Tap Creature Transmute Test"
  let (gTap0, tapCrId) := tmAddPerm gTapNo tmVanillaElf ⟨0⟩ (sick := true)
  let tapCard := handCardNamed gTap0 ⟨0⟩ "Tap Creature Transmute Test"
  let gTap1 := mustApply gTap0 ⟨0⟩ (.activate tapCard.id (tmTransmuteIdx? gTap0 tapCard).get!)
  let gTap2 := mustApply gTap1 ⟨0⟩ (.choosePermanents #[tapCrId])
  let gTapDone := tmPickSearchByName (tmPassToSearch gTap2 10) ⟨0⟩ "Bear Transmute Test"
  let gMillShort := addToLibraryTop (addToHand tmMain tmMillTwo ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let millShortCard := handCardNamed gMillShort ⟨0⟩ "Mill Transmute Test"
  let gMill0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (addToHand tmMain tmMillTwo ⟨0⟩) tmCreatureMv2 ⟨0⟩) tmInstantMv1 ⟨0⟩) tmCreatureMv5 ⟨0⟩
  let millCard := handCardNamed gMill0 ⟨0⟩ "Mill Transmute Test"
  let gMillDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gMill0 ⟨0⟩ millCard.id (tmTransmuteIdx? gMill0 millCard).get!) 10)
    ⟨0⟩ "Bear Transmute Test"
  let nonManaOtherOk :=
    !(gGobNo.activateAbility ⟨0⟩ gobNoCard.id (tmTransmuteIdx? gGobNo gobNoCard).get!).isOk &&
    tmInHand gGobDone ⟨0⟩ "Bear Transmute Test" &&
    !onBattlefield gGobDone "Goblin Grunt Transmute Test" &&
    !(gTapNo.activateAbility ⟨0⟩ tapNoCard.id (tmTransmuteIdx? gTapNo tapNoCard).get!).isOk &&
    tmInHand gTapDone ⟨0⟩ "Bear Transmute Test" &&
    (gTapDone.object! tapCrId).status.tapped &&
    !(gMillShort.activateAbility ⟨0⟩ millShortCard.id (tmTransmuteIdx? gMillShort millShortCard).get!).isOk &&
    tmInHand gMillDone ⟨0⟩ "Bear Transmute Test" &&
    tmInGraveyard gMillDone ⟨0⟩ "Giant Transmute Test" &&
    tmInGraveyard gMillDone ⟨0⟩ "Optic Spark Transmute Test"
  -- (iv) CR 118.3 / 602.2b fail-closed hand-cost conflict guards
  let checkHandRejected (c : CardDef) : Bool :=
    let g := addToHand (tmEveryColor tmMain ⟨0⟩ 6) c ⟨0⟩
    let o := handCardNamed g ⟨0⟩ c.name
    match tmTransmuteIdx? g o with
    | some idx => !(g.activateAbility ⟨0⟩ o.id idx).isOk
    | none => false
  let failClosedOk :=
    [tmDoubleDiscard, tmExileSelfHand, tmReturnSelfConflict,
     tmTapSelfConflict, tmSacSelfConflict, tmUntapQConflict].all checkHandRejected
  -- (v) CR 602.2 / 734.1 proposal reversal: attempting `Muddle the Mixture` without enough mana
  --     and failing payment cleanly reverses the proposal (card stays in hand, mana unspent)!
  let gRev0 := addToHand (withMana tmMain ⟨0⟩ .blue 1) tmMuddleTheMixture ⟨0⟩
  let revCard := handCardNamed gRev0 ⟨0⟩ "Muddle the Mixture"
  let gRev1 := mustApply gRev0 ⟨0⟩ (.activate revCard.id (tmTransmuteIdx? gRev0 revCard).get!)
  let gRev2 := mustApply gRev1 ⟨0⟩ .pay
  let reversalOk :=
    gRev2.pending == .none &&
    gRev2.stack.isEmpty &&
    tmInHand gRev2 ⟨0⟩ "Muddle the Mixture" &&
    (gRev2.player ⟨0⟩).graveyard.isEmpty &&
    (gRev2.player ⟨0⟩).manaPool.blue == 1
  payLifeOk && discardOtherOk && nonManaOtherOk && failClosedOk && reversalOk

-- 4b. *Opposition Agent*, *Pithing Needle*, Split Second (CR 702.61a), *Training Grounds* vs.
-- hand-scoped cost reduction, dual distinct instances (CR 113.2c), & explicit printed coexistence!
#guard
  -- (i) *Opposition Agent*: opponent P1 controls P0's Transmute search, exiles the found card
  --     instead of putting it into P0's hand, and gains play-from-exile permission!
  let gOa0 := addToLibraryTop
    (addPermanent (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩) tmOppositionAgent ⟨1⟩ ⟨1⟩)
    tmCreatureMv2 ⟨0⟩
  let oaMm := handCardNamed gOa0 ⟨0⟩ "Muddle the Mixture"
  let gOaSearch := tmPassToSearch (tmActivateManaOnlyToStack gOa0 ⟨0⟩ oaMm.id (tmTransmuteIdx? gOa0 oaMm).get!) 10
  let oaChooserOk :=
    match gOaSearch.pending with
    | .resolutionChoice p (.chooseObjects _) => p == ⟨1⟩
    | _ => false
  let gOaDone := tmPickSearchByName gOaSearch ⟨1⟩ "Bear Transmute Test"
  let oppAgentOk :=
    oaChooserOk &&
    !tmInHand gOaDone ⟨0⟩ "Bear Transmute Test" &&
    tmInExile gOaDone "Bear Transmute Test"
  -- (ii) *Pithing Needle* naming "Muddle the Mixture" blocks Transmute from hand (CR 602.5),
  --      while naming a different card does NOT block it!
  let (gPn0, pnId) := tmAddPerm
    (addToLibraryTop (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩) tmCreatureMv2 ⟨0⟩)
    tmPithingNeedle ⟨1⟩
  let gPnBlocked := gPn0.change (.object pnId (.chosenName (some "Muddle the Mixture")))
  let gPnOther := gPn0.change (.object pnId (.chosenName (some "Bear Transmute Test")))
  let pnMm := handCardNamed gPn0 ⟨0⟩ "Muddle the Mixture"
  let pnIdx := (tmTransmuteIdx? gPn0 pnMm).get!
  let gPnOtherDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gPnOther ⟨0⟩ pnMm.id pnIdx) 10)
    ⟨0⟩ "Bear Transmute Test"
  let pithingNeedleOk :=
    !(gPnBlocked.activateAbility ⟨0⟩ pnMm.id pnIdx).isOk &&
    tmInHand gPnOtherDone ⟨0⟩ "Bear Transmute Test"
  -- (iii) Split Second blocks activating Transmute from hand (CR 702.61a)
  let gSs0 := addToHand (addToHand (tmEveryColor tmMain ⟨0⟩ 8) tmSplitSecondSpell ⟨0⟩) tmMuddleTheMixture ⟨0⟩
  let ssId := (handCardNamed gSs0 ⟨0⟩ "Sudden Pause Transmute Test").id
  let gSsOnStack := mustApply (mustApply gSs0 ⟨0⟩ (.cast ssId)) ⟨0⟩ .pay
  let ssMm := handCardNamed gSsOnStack ⟨0⟩ "Muddle the Mixture"
  let splitSecondOk :=
    !(gSsOnStack.activateAbility ⟨0⟩ ssMm.id (tmTransmuteIdx? gSsOnStack ssMm).get!).isOk
  -- (iv) *Training Grounds* (`creatures you control`) does NOT reduce Transmute in hand (CR 109.2),
  --      whereas hand-scoped `"Activated abilities of cards in your hand cost {1} less"` DOES reduce
  --      `Transmute {1}{U}{U}` to `{U}{U}`!
  let gTg0 := addToLibraryTop
    (addPermanent (addToHand (withMana tmMain ⟨0⟩ .blue 2) tmDriftOfPhantasms ⟨0⟩) tmTrainingGrounds ⟨0⟩ ⟨0⟩)
    tmCreatureMv3 ⟨0⟩
  let tgDr := handCardNamed gTg0 ⟨0⟩ "Drift of Phantasms"
  let tgIdx := (tmTransmuteIdx? gTg0 tgDr).get!
  let tgAb := (gTg0.activatedAbilitiesOf tgDr)[tgIdx]!
  let gHr0 := addToLibraryTop
    (addPermanent (addToHand (withMana tmMain ⟨0⟩ .blue 2) tmDriftOfPhantasms ⟨0⟩) tmHandCostReducer ⟨0⟩ ⟨0⟩)
    tmCreatureMv3 ⟨0⟩
  let hrDr := handCardNamed gHr0 ⟨0⟩ "Drift of Phantasms"
  let hrIdx := (tmTransmuteIdx? gHr0 hrDr).get!
  let hrAb := (gHr0.activatedAbilitiesOf hrDr)[hrIdx]!
  let gHrDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gHr0 ⟨0⟩ hrDr.id hrIdx) 10)
    ⟨0⟩ "Courser Transmute Test"
  let costReductionOk :=
    gTg0.activationManaCost ⟨0⟩ tgAb (some tgDr) == ManaCost.ofGenericAndColors 1 [.blue, .blue] &&
    gHr0.activationManaCost ⟨0⟩ hrAb (some hrDr) == ManaCost.ofColors [.blue, .blue] &&
    tmInHand gHrDone ⟨0⟩ "Courser Transmute Test"
  -- (v) Dual distinct Transmute costs (CR 113.2c) & explicit printed ability coexistence
  let gDual0 := addToLibraryTop (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmDualDistinct ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let dualCard := handCardNamed gDual0 ⟨0⟩ "Dual Transmute Test"
  let dualAbs := gDual0.activatedAbilitiesOf dualCard
  let gDualA := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gDual0 ⟨0⟩ dualCard.id 0) 10) ⟨0⟩ "Bear Transmute Test"
  let gDualB := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gDual0 ⟨0⟩ dualCard.id 1) 10) ⟨0⟩ "Bear Transmute Test"
  let gCoex0 := addToHand tmMain tmCoexistExplicit ⟨0⟩
  let coexAbs := gCoex0.activatedAbilitiesOf (handCardNamed gCoex0 ⟨0⟩ "Coexist Transmute Test")
  let multiAndCoexOk :=
    dualAbs.size == 2 &&
    dualAbs.all (·.isTransmute) &&
    tmInHand gDualA ⟨0⟩ "Bear Transmute Test" &&
    tmInHand gDualB ⟨0⟩ "Bear Transmute Test" &&
    coexAbs.size == 2 &&
    coexAbs.any (·.isTransmute) &&
    coexAbs.any (!·.isTransmute)
  oppAgentOk && pithingNeedleOk && splitSecondOk && costReductionOk && multiAndCoexOk

/-! ### 5. CR 613 Layers 1a/3/6, Face-Down Morph Masking, Multiplayer (3P FFA & 2HG), & `replayEvents` -/

#guard
  -- (i) Layer 1a *Clone* copies Transmute on battlefield (CR 707.2 / 702.53b: present, not activatable from battlefield)
  let (gCl0, drBfId) := tmAddPerm (addToHand (tmEveryColor tmMain ⟨0⟩ 8) tmClone ⟨0⟩) tmDriftOfPhantasms ⟨0⟩
  let clCardId := (handCardNamed gCl0 ⟨0⟩ "Clone Transmute Test").id
  let gClCast := mustApply (mustApply gCl0 ⟨0⟩ (.cast clCardId)) ⟨0⟩ .pay
  let gClPaused := passBoth gClCast
  let gClDone :=
    match gClPaused.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersAsCopy && c.grantor == some drBfId) with
      | some cId => Idle.settle (mustApply gClPaused p (.chooseReplacement cId)) 20
      | none => Idle.settle gClPaused 20
    | _ => Idle.settle gClPaused 20
  let cloneObj? := gClDone.battlefield.find? (fun o : GameObject => o.id != drBfId && gClDone.name o == "Drift of Phantasms")
  let copyOk :=
    match cloneObj? with
    | some cl =>
      gClDone.hasTransmute cl &&
      (tmTransmuteIdx? gClDone cl).isSome &&
      !(gClDone.activateAbility ⟨0⟩ cl.id (tmTransmuteIdx? gClDone cl).get!).isOk
    | none => false
  -- (ii) Layer 3 text change (CR 612.2): `Transmute—Discard a white card.` changed to blue at runtime!
  let gTc0 := addToLibraryTop (addToHand (addToHand tmMain tmDiscardWhite ⟨0⟩) tmBlueDummy ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let tcCard := handCardNamed gTc0 ⟨0⟩ "White Discard Transmute Test"
  let tcBlueId := (handCardNamed gTc0 ⟨0⟩ "Blue Squire Transmute Test").id
  let gTcChanged := gTc0.createEffect
    (.layered (.objects #[tcCard.id]) (.text (.replaceColorWord .white .blue)) .indefinite)
  let gTc1 := mustApply gTcChanged ⟨0⟩ (.activate tcCard.id (tmTransmuteIdx? gTcChanged tcCard).get!)
  let gTc2 := mustApply gTc1 ⟨0⟩ (.choosePermanents #[tcBlueId])
  let gTcDone := tmPickSearchByName (tmPassToSearch gTc2 10) ⟨0⟩ "Bear Transmute Test"
  let textChangeOk :=
    !(gTc0.activateAbility ⟨0⟩ tcCard.id (tmTransmuteIdx? gTc0 tcCard).get!).isOk &&
    tmInHand gTcDone ⟨0⟩ "Bear Transmute Test"
  -- (iii) Layer 6 grants: static hand grant, emblem hand grant, battlefield static/Equipment/Aura/
  --       temporary/token/`Solved —`/`∞ —`/Backup grants, and `Max speed — Transmute {1}{U}`
  --       (CR 702.178b: inactive at speed 3, active & activatable from hand at speed 4, active on
  --       battlefield at speed 4, NOT granted in graveyard/exile/library/stack at speed 4)!
  let gHg0 := addToLibraryTop
    (addPermanent (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmCreatureMv2 ⟨0⟩) tmStaticHandGrant ⟨0⟩ ⟨0⟩)
    tmInstantMv2 ⟨0⟩
  let handBear := handCardNamed gHg0 ⟨0⟩ "Bear Transmute Test"
  let gHgDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gHg0 ⟨0⟩ handBear.id (tmTransmuteIdx? gHg0 handBear).get!) 10)
    ⟨0⟩ "Pulse Transmute Test"
  let handEmblemDef : CardDef := {
    name := "Transmute Hand Emblem"
    types := #[]
    staticAbilities := tmStaticInstantHandGrant.staticAbilities
  }
  let gEmb0 := addToLibraryTop
    (addToHand ((tmEveryColor tmMain ⟨0⟩ 6).createCommandObject ⟨0⟩ handEmblemDef) tmInstantMv2 ⟨0⟩)
    tmArtifactMv2 ⟨0⟩
  let embInst := handCardNamed gEmb0 ⟨0⟩ "Pulse Transmute Test"
  let gEmbDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gEmb0 ⟨0⟩ embInst.id (tmTransmuteIdx? gEmb0 embInst).get!) 10)
    ⟨0⟩ "Signet Transmute Test"
  let (gBfGr0, bfGrBearId) := tmAddPerm (addPermanent tmMain tmStaticBfGrant ⟨0⟩ ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let (gEq0, eqBearId) := tmAddPerm tmMain tmCreatureMv2 ⟨0⟩
  let (gEq1, _) := gEq0.allocObject tmEquipGrant ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some eqBearId)
  let (gAu0, auBearId) := tmAddPerm tmMain tmCreatureMv2 ⟨0⟩
  let gAu1 := addAttachedAura gAu0 tmAuraGrant (gAu0.object! auBearId) ⟨0⟩ ⟨0⟩
  let (gTmp0, tmpBearId) := tmAddPerm (addToHand (tmEveryColor tmMainWithLibs ⟨0⟩ 6) tmTempGrantSpell ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let tmpSpId := (handCardNamed gTmp0 ⟨0⟩ "Temp Transmute Spell Test").id
  let gTmp1 := Idle.settle (mustApply (proposeTargeted gTmp0 ⟨0⟩ tmpSpId (.permanent tmpBearId)) ⟨0⟩ .pay) 20
  let gTmpNext := tmNextMainOf gTmp1 ⟨0⟩
  let gTok0 := addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmTokenCreator ⟨0⟩
  let tokSpId := (handCardNamed gTok0 ⟨0⟩ "Transmute Summoner Test").id
  let gTok1 := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast tokSpId)) ⟨0⟩ .pay) 20
  let tokObj? := gTok1.battlefield.find? (fun o => o.printed.isToken && gTok1.controlledBy o ⟨0⟩)
  let tokenGrantOk :=
    match tokObj? with
    | some tok =>
      gTok1.hasTransmute tok &&
      !gTok1.objectHasNoAbilities tok &&
      (tmTransmuteIdx? gTok1 tok).isSome &&
      !(gTok1.activateAbility ⟨0⟩ tok.id (tmTransmuteIdx? gTok1 tok).get!).isOk
    | none => false
  let (gBk0, bkBearId) := tmAddPerm (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmBackupCard ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let bkSpId := (handCardNamed gBk0 ⟨0⟩ "Backup Transmute Test").id
  let gBkCast := passBoth (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkSpId)) ⟨0⟩ .pay)
  let gBk1 :=
    match gBkCast.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkCast p (.target (.permanent bkBearId))) 20
    | _ => Idle.settle gBkCast 20
  let (gSol0, solBearId) := tmAddPerm (addPermanent tmMain tmSolvedCase ⟨0⟩ ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let solCaseId := (namedPermanent gSol0 "Case of the Transmute Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCaseId)
  let (gInf0, infId) := tmAddPerm tmMain tmInfinityCard ⟨0⟩
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let gSp3 := tmEveryColor (tmMain.record (GameEvent.speedSet tmMain.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))) ⟨0⟩ 6
  let gSp4 := tmEveryColor (tmMain.record (GameEvent.speedSet tmMain.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))) ⟨0⟩ 6
  let gMs3 := addToLibraryTop (addToHand gSp3 tmMaxSpeedCard ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let gMs4 := addToLibraryTop (addToHand gSp4 tmMaxSpeedCard ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let (gMs4Bf, ms4BfId) := tmAddPerm gSp4 tmMaxSpeedCard ⟨0⟩
  let gMs4Gy := addToGraveyard gSp4 tmMaxSpeedCard ⟨0⟩
  let gMs4Ex := insertObject gSp4 tmMaxSpeedCard ⟨0⟩ .exile
  let gMs4Lib := addToLibraryTop gSp4 tmMaxSpeedCard ⟨0⟩
  let ms3Card := handCardNamed gMs3 ⟨0⟩ "Speed Transmute Test"
  let ms4Card := handCardNamed gMs4 ⟨0⟩ "Speed Transmute Test"
  let gMs4Done := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gMs4 ⟨0⟩ ms4Card.id (tmTransmuteIdx? gMs4 ms4Card).get!) 10)
    ⟨0⟩ "Bear Transmute Test"
  let grantsOk :=
    tmInHand gHgDone ⟨0⟩ "Pulse Transmute Test" &&
    tmInHand gEmbDone ⟨0⟩ "Signet Transmute Test" &&
    gBfGr0.hasTransmute (gBfGr0.object! bfGrBearId) &&
    (tmTransmuteIdx? gBfGr0 (gBfGr0.object! bfGrBearId)).isSome &&
    gEq1.hasTransmute (gEq1.object! eqBearId) &&
    gAu1.hasTransmute (gAu1.object! auBearId) &&
    gTmp1.hasTransmute (gTmp1.object! tmpBearId) &&
    !gTmpNext.hasTransmute (gTmpNext.object! tmpBearId) &&
    tokenGrantOk &&
    (gBk1.object! bkBearId).status.plusOnePlusOne == 1 &&
    gBk1.hasTransmute (gBk1.object! bkBearId) &&
    !gSol0.hasTransmute (gSol0.object! solBearId) &&
    gSol1.hasTransmute (gSol1.object! solBearId) &&
    !gInf0.hasTransmute (gInf0.object! infId) &&
    gInf1.hasTransmute (gInf1.object! infId) &&
    -- Max speed CR 702.178b: hand + battlefield at speed 4, NOT speed 3, NOT gy/exile/library!
    (tmTransmuteIdx? gMs3 ms3Card).isNone &&
    !gMs3.hasTransmute ms3Card &&
    tmInHand gMs4Done ⟨0⟩ "Bear Transmute Test" &&
    gMs4Bf.hasTransmute (gMs4Bf.object! ms4BfId) &&
    !gMs4Gy.hasTransmute (gMs4Gy.object! (gMs4Gy.player ⟨0⟩).graveyard[0]!) &&
    !gMs4Ex.hasTransmute (gMs4Ex.objects.find? (fun o => o.zone == .exile && o.name == "Speed Transmute Test")).get! &&
    !gMs4Lib.hasTransmute (gMs4Lib.object! (gMs4Lib.player ⟨0⟩).library.back!)
  -- (iv) Layer 6 removals (`loseAllAbilities`, wildcard `loseKeywords #[.transmute CostSpec.empty]`,
  --      selective `loseKeywords`), CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8
  --      dependencies, `"with"`/`"without transmute"` predicates, `"no abilities"` exclusion,
  --      and face-down Morph masking (CR 708.2a / 708.8)!
  let (gAll0, allId) := tmAddPerm (addPermanent tmMain tmStaticLoseAll ⟨0⟩ ⟨0⟩) tmDualDistinct ⟨0⟩
  let (gWild0, wildId) := tmAddPerm tmMain tmDualDistinct ⟨0⟩
  let gWild1 := gWild0.createEffect
    (.layered (.objects #[wildId]) (.abilities {} (.loseKeywords #[.transmute CostSpec.empty])) .indefinite)
  let (gSel0, selId) := tmAddPerm (addPermanent tmMain tmStaticLoseTm1UU ⟨0⟩ ⟨0⟩) tmDualDistinct ⟨0⟩
  let selAbs := gSel0.activatedAbilitiesOf (gSel0.object! selId)
  let (gTsA, tsAId) := tmAddPerm (addPermanent (addPermanent tmMain tmStaticLoseTm1UU ⟨0⟩ ⟨0⟩) tmStaticBfGrant ⟨0⟩ ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let (gTsB, tsBId) := tmAddPerm (addPermanent (addPermanent tmMain tmStaticBfGrant ⟨0⟩ ⟨0⟩) tmStaticLoseTm1UU ⟨0⟩ ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let (gCh0, chId) := tmAddPerm (addPermanent (addPermanent tmMain tmCantHaveTm1UU ⟨1⟩ ⟨1⟩) tmStaticBfGrant ⟨0⟩ ⟨0⟩) tmDualDistinct ⟨0⟩
  let chAbs := gCh0.activatedAbilitiesOf (gCh0.object! chId)
  let (gDepA, depAId) := tmAddPerm (addPermanent (addPermanent tmMain tmPredDepVigilance ⟨0⟩ ⟨0⟩) tmStaticBfGrant ⟨0⟩ ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let (gDepB, depBId) := tmAddPerm (addPermanent (addPermanent tmMain tmStaticBfGrant ⟨0⟩ ⟨0⟩) tmPredDepVigilance ⟨0⟩ ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let gPred0 := addPermanent (addPermanent (addPermanent (addPermanent tmMain tmPredBuff ⟨0⟩ ⟨0⟩)
    tmWithoutCantBlock ⟨0⟩ ⟨0⟩) tmDriftOfPhantasms ⟨1⟩ ⟨1⟩) tmCreatureMv2 ⟨1⟩ ⟨1⟩
  let predDr := namedPermanent gPred0 "Drift of Phantasms"
  let predBear := namedPermanent gPred0 "Bear Transmute Test"
  let gM0 := addToHand (tmEveryColor tmMainWithLibs ⟨0⟩ 8) tmMorphTransmute ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Masked Transmute Test").id
  let gMRes := Idle.settle
    (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 20
  let mPerm := gMRes.battlefield.find? (fun o => o.status.faceDown && gMRes.controlledBy o ⟨0⟩)
  let morphOk :=
    match mPerm with
    | some mp =>
      !gMRes.hasTransmute mp &&
      (tmTransmuteIdx? gMRes mp).isNone &&
      (let gMNext := tmEveryColor (tmNextMainOf gMRes ⟨0⟩) ⟨0⟩ 6
       let gTurnUp := Idle.settle (mustApply (mustApply gMNext ⟨0⟩ (.activate mp.id 0)) ⟨0⟩ .pay) 20
       let upObj := gTurnUp.object! mp.id
       !upObj.status.faceDown &&
       gTurnUp.hasTransmute upObj &&
       (tmTransmuteIdx? gTurnUp upObj).isSome)
    | none => false
  let layer6RemAndPredOk :=
    (gAll0.activatedAbilitiesOf (gAll0.object! allId)).isEmpty &&
    !gWild1.hasTransmute (gWild1.object! wildId) &&
    (gWild1.activatedAbilitiesOf (gWild1.object! wildId)).isEmpty &&
    selAbs.size == 1 &&
    selAbs[0]!.cost.manaCost == ManaCost.ofGenericAndColor 2 .black &&
    gSel0.transmuteCosts (gSel0.object! selId) == #[CostSpec.ofMana (ManaCost.ofGenericAndColor 2 .black)] &&
    gTsA.hasTransmute (gTsA.object! tsAId) &&
    !gTsB.hasTransmute (gTsB.object! tsBId) &&
    chAbs.size == 1 &&
    chAbs[0]!.cost.manaCost == ManaCost.ofGenericAndColor 2 .black &&
    gDepA.hasVigilance (gDepA.object! depAId) &&
    gDepB.hasVigilance (gDepB.object! depBId) &&
    gPred0.power predDr == 1 &&
    gPred0.power predBear == 2 &&
    gPred0.mayDeclareAsBlocker predDr &&
    !gPred0.mayDeclareAsBlocker predBear &&
    !gPred0.objectHasNoAbilities predDr &&
    morphOk
  -- (v) 3-player FFA (incl. CR 800.4a departed activator's Transmute ability exiled from stack)
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let g3p1 := addToLibraryTop (addToHand (tmEveryColor (emptyLibrary g3p0 ap3) ap3 6) tmMuddleTheMixture ap3)
    tmCreatureMv2 ap3
  let mm3 := handCardNamed g3p1 ap3 "Muddle the Mixture"
  let g3pStack := tmActivateManaOnlyToStack g3p1 ap3 mm3.id (tmTransmuteIdx? g3p1 mm3).get!
  let g3pDone := tmPickSearchByName (tmPassToSearch g3pStack 10) ap3 "Bear Transmute Test"
  let g3pConcede := Idle.settle (mustApply g3pStack ap3 .concede) 20
  let threePlayerOk :=
    g3pStack.stack.size == 1 &&
    tmInHand g3pDone ap3 "Bear Transmute Test" &&
    !g3pConcede.over &&
    !g3pConcede.stillInGame ap3 &&
    g3pConcede.stack.isEmpty
  -- (vi) Two-Headed Giant (CR 810.5): per-head hand ownership, mana pool, & library isolation
  --      (teammate cannot activate your hand's Transmute, and your Transmute searches ONLY your
  --      own library, never your teammate's library)!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let g2h1 := addToLibraryTop (addToLibraryTop
    (addToHand (tmEveryColor (tmEveryColor (emptyLibrary (emptyLibrary g2h0 p0) mate) p0 6) mate 6)
      tmMuddleTheMixture p0)
    tmCreatureMv2 p0) tmInstantMv2 mate
  let p0Mm := handCardNamed g2h1 p0 "Muddle the Mixture"
  let p0MmIdx := (tmTransmuteIdx? g2h1 p0Mm).get!
  let g2hMatePrio := mustApply g2h1 p0 .pass
  let g2hSearch := tmPassToSearch (tmActivateManaOnlyToStack g2h1 p0 p0Mm.id p0MmIdx) 20
  let g2hDone := tmPickSearchByName g2hSearch p0 "Bear Transmute Test"
  let twoHgOk :=
    !(g2hMatePrio.activateAbility mate p0Mm.id p0MmIdx).isOk &&
    tmSearchCandidateNames g2hSearch == #["Bear Transmute Test"] &&
    tmInHand g2hDone p0 "Bear Transmute Test" &&
    !tmInHand g2hDone mate "Bear Transmute Test"
  -- (vii) `Game.replayEvents` determinism across full Transmute activation, search, reveal, & shuffle!
  let gRep0 := addToLibraryTop (addToLibraryTop
    (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩)
    tmCreatureMv2 ⟨0⟩) tmInstantMv2 ⟨0⟩
  let repMm := handCardNamed gRep0 ⟨0⟩ "Muddle the Mixture"
  let gRepEnd := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gRep0 ⟨0⟩ repMm.id (tmTransmuteIdx? gRep0 repMm).get!) 10)
    ⟨0⟩ "Pulse Transmute Test"
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    tmInHand replayed ⟨0⟩ "Pulse Transmute Test" &&
    tmInGraveyard replayed ⟨0⟩ "Muddle the Mixture"
  copyOk && textChangeOk && grantsOk && layer6RemAndPredOk && threePlayerOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Transmute
end

/-! ## Consolidated from `Outlast.lean` -/

section
/-!
# Outlast (CR 702.107)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.107 (`702.107a`):
- Parser, AST, `ParamKeywordTag.outlast`, `ActivationMechanicTag.outlast`,
  `KeywordAbility.outlast`, `KeywordAbility.outlastCosts`, `KeywordAbility.hasOutlast`,
  `KeywordAbility.isCumulative`, `KeywordAbility.matchesTag`, `KeywordAbility.displayOrder`,
  `KeywordAbility.expand`, `ActivatedAbility.outlastAbility`, `ActivatedAbility.isOutlast`,
  `ActivatedAbility.isManaAbility = false`, `HasTextChange` (mana-symbol immunity vs.
  color-word and creature-type transformation inside non-mana costs), negative invalid parse
  guards, and `renderFullOracle` structural `BEq CardDef` round-trips across classic Khans of
  Tarkir Outlast cards with reminder text, `Outlast {0}`, `Outlast {X}`, non-mana Outlast costs
  (`Outlast—Pay 2 life.`, `Outlast—Discard a card.`, `Outlast—{1}, Discard a card.`,
  `Outlast—Sacrifice a Goblin.`, `Outlast—Tap an untapped creature you control.`), dual distinct
  Outlast costs, static/tribal/Equipment/Aura/temporary/token/mechanic-label (`Max speed —`,
  `Solved —`, `∞ —`)/Backup grants, keyword-predicate (`with` / `without outlast`),
  `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.107a / 302.6 / 307.5 / 602 / 605.1a core gameplay: summoning sickness blocks Outlast
  on entry turn; Haste (CR 702.10b) and `activateAsThoughHaste` (*Thousand-Year Elixir*) bypass
  summoning sickness; next turn Outlast pays `[cost]` and `{T}`, places a non-mana activated
  ability on the stack with a priority window before counter placement, and puts a `+1/+1`
  counter on the creature on resolution; sorcery-speed timing works in both precombat and
  postcombat main phases with an empty stack and is rejected during upkeep, draw, combat, end
  step, opponent's turn, or with any spell/ability on the stack; already-tapped creatures
  cannot activate Outlast (CR 118.3), while untapping mid-main-phase permits activating Outlast
  multiple times in the same turn; `Outlast {0}` and `Outlast {X}`
- Non-mana Outlast costs (pay life, discard, mana + discard, sacrifice subtype, tap another
  untapped creature excluding self), insufficient-resource rejection, proposal reversal leaving
  the creature untapped (CR 602.2 / 734.1), fail-closed repeated `{T}` (`Outlast—{T}.`, CR 118.3),
  CR 107.6 / 601.2h compound `{Q}` + `{T}` (`Outlast—{Q}.`: dry untapped creature pays `{T}` then
  `{Q}`, while summoning-sick or tapped-with-stun-counter fails), and coexistence of `Outlast {W}`
  alongside an explicit printed `"{W}, {T}: Put a +1/+1 counter on this creature. Activate only as a sorcery."`
- Counter, SBA, and Abzan lord interactions: CR 616.1 counter replacements (*Hardened Scales*,
  *Doubling Season*, and interactive non-commuting ordering yielding 3 vs. 4 counters), CR 101.2
  `cantHaveCountersPutOn` (*Solemnity* — activation succeeds and resolves placing 0 counters),
  CR 704.5q `+1/+1` and `-1 / -1` counter annihilation SBA, and Abzan `+1/+1` counter lord synergy
  (*Abzan Falconer* style)
- Mid-stack & CR 113.7a / 400.7 / 609.3 / 700.7 / 702.26b edge cases: *Stifle* countering
  Outlast (cost stays paid, creature stays tapped, 0 counters), losing all abilities mid-stack
  (CR 113.7a — still places counter), destroy/bounce/exile/blink before resolution (CR 400.7 /
  609.3 — no counter on old or new object), phasing out before resolution (CR 702.26b), control
  change mid-stack (`.this` remains on battlefield so counter is still placed), and noncreature
  permanents with Outlast (CR 700.7 / 302.6 — Artifact & uncrewed Vehicle have no summoning
  sickness on entry turn and still receive a `+1/+1` counter)
- Multiple distinct Outlast instances (CR 113.2c), activated-ability cost reductions
  (*Training Grounds* style, CR 602.2b / 601.2f), and activation locks (`cantActivateAbilities`
  via Aura/enchantment)
- CR 613 Layers 1a, 3, and 6 & face-down masking (CR 708.2a / 708.8): clones & token copies
  (CR 707.2), Layer 3 text changes (CR 612.2: mana-cost immunity vs. color-word/creature-type
  transformation in non-mana Outlast costs), Layer 6 grants (static, Equipment, Aura, Emblem,
  temporary, `Max speed —` incl. CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup,
  and `copyActivatedFrom` *Necrotic Ooze* copying Outlast from graveyard), Layer 6 removals
  (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps, CR 101.2
  `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, `"with"`/`"without outlast"` predicates
  (battlefield & graveyard), and Morph face-down masking
- 3-player FFA multiplayer (incl. CR 800.4a controller departure), Two-Headed Giant per-head
  control & mana isolation (CR 810.5), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Outlast
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def olMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def olEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def olRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Advance from `g` to `p`'s next precombat main phase (clearing summoning sickness for
permanents `p` controlled before that turn began). -/
private def olNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      let g' := applyIdle g
      if g'.step == .precombatMain && g'.activePlayer == p && g'.priority == p && g'.pending == .none then
        g'
      else go g' n
  go g 80

/-- Advance from `g` to a target `Step` during `p`'s turn with `p` holding priority. -/
private def olAdvanceToStep (g : Game) (p : PlayerId) (targetStep : Step) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.step == targetStep && g.activePlayer == p && g.priority == p && g.pending == .none then g
      else go (applyIdle g) n
  go g 80

/-- Find the first Outlast activated-ability index on `o` in `g`. -/
private def olOutlastIdx? (g : Game) (o : GameObject) : Option Nat :=
  (g.activatedAbilitiesOf o).findIdx? (·.isOutlast)

/-- Activate the `k`-th Outlast ability of permanent `oid` for player `p`, pay its mana cost,
and return the game state with Outlast sitting on the stack (before resolution). -/
private def olActivateManaOnlyToStack (g : Game) (p : PlayerId) (oid : ObjectId) (abIdx : Nat) : Game :=
  let g1 := mustApply g p (.activate oid abIdx)
  match g1.pending with
  | .activateManaAbilities _ => mustApply g1 p .pay
  | _ => g1

/-- Place a permanent on the battlefield with summoning sickness explicitly configured. -/
private def olAddPerm (g : Game) (c : CardDef) (ctrl : PlayerId) (sick : Bool := false) : Game × ObjectId :=
  let g1 := insertObject g c ctrl .battlefield (some ctrl) { summoningSick := sick }
  (g1, g1.battlefield.back!.id)

/-! ### Test Card Fixtures -/

private def olAbzanFalconer : CardDef :=
  fromOracle [
    "Abzan Falconer Outlast Test", "{2}{W}", "Creature — Human Soldier", "2/3",
    "Outlast {W} ({W}, {T}: Put a +1/+1 counter on this creature. Outlast only as a sorcery.)",
    "Each creature you control with a +1/+1 counter on it has flying."
  ]

private def olAinokBondKin : CardDef :=
  fromOracle [
    "Ainok Bond-Kin Outlast Test", "{1}{W}", "Creature — Dog Soldier", "2/1",
    "Outlast {1}{W} ({1}{W}, {T}: Put a +1/+1 counter on this creature. Outlast only as a sorcery.)",
    "Each creature you control with a +1/+1 counter on it has first strike."
  ]

private def olTuskguardCaptain : CardDef :=
  fromOracle [
    "Tuskguard Captain Outlast Test", "{2}{G}", "Creature — Human Warrior", "2/3",
    "Outlast {G}",
    "Each creature you control with a +1/+1 counter on it has trample."
  ]

private def olPlainWhite : CardDef :=
  fromOracle [
    "Outlast Squire Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "Outlast {W}"
  ]

private def olCost2W : CardDef :=
  fromOracle [
    "Expensive Outlast Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Outlast {2}{W}"
  ]

private def olCost0 : CardDef :=
  fromOracle [
    "Free Outlast Test", "{1}{W}", "Creature — Human Soldier", "1/1",
    "Outlast {0}"
  ]

private def olCostX : CardDef :=
  fromOracle [
    "Variable Outlast Test", "{1}{W}", "Creature — Human Soldier", "1/1",
    "Outlast {X}"
  ]

private def olHasteOutlast : CardDef :=
  fromOracle [
    "Swift Outlast Test", "{1}{R}", "Creature — Human Warrior", "2/2",
    "Haste",
    "Outlast {W}"
  ]

private def olDualDistinct : CardDef :=
  fromOracle [
    "Dual Outlast Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Outlast {W}",
    "Outlast {1}{B}"
  ]

private def olCoexistExplicit : CardDef :=
  fromOracle [
    "Coexist Outlast Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Outlast {W}",
    "{W}, {T}: Put a +1/+1 counter on this creature. Activate only as a sorcery."
  ]

private def olPayLifeOutlast : CardDef :=
  fromOracle [
    "Blood Outlast Test", "{1}{B}", "Creature — Human Warrior", "2/2",
    "Outlast—Pay 2 life."
  ]

private def olDiscardOutlast : CardDef :=
  fromOracle [
    "Mind Outlast Test", "{1}{B}", "Creature — Human Wizard", "2/2",
    "Outlast—Discard a card."
  ]

private def olManaDiscardOutlast : CardDef :=
  fromOracle [
    "Mana Discard Outlast Test", "{1}{U}", "Creature — Human Wizard", "2/2",
    "Outlast—{1}, Discard a card."
  ]

private def olDiscardWhiteOutlast : CardDef :=
  fromOracle [
    "White Discard Outlast Test", "{1}{W}", "Creature — Human Cleric", "2/2",
    "Outlast—Discard a white card."
  ]

private def olSacGoblinOutlast : CardDef :=
  fromOracle [
    "Goblin Outlast Test", "{1}{R}", "Creature — Goblin Warrior", "2/2",
    "Outlast—Sacrifice a Goblin."
  ]

private def olTapCreatureOutlast : CardDef :=
  fromOracle [
    "Convoy Outlast Test", "{2}{G}", "Creature — Human Scout", "2/2",
    "Outlast—Tap an untapped creature you control."
  ]

private def olDoubleTapOutlast : CardDef :=
  fromOracle [
    "Double Tap Outlast Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "Outlast—{T}."
  ]

private def olUntapCostOutlast : CardDef :=
  fromOracle [
    "Untap Cost Outlast Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "Outlast—{Q}."
  ]

private def olNoncreatureArtifact : CardDef :=
  fromOracle [
    "Outlast Relic Test", "{2}", "Artifact",
    "Outlast {W}"
  ]

private def olVehicleOutlast : CardDef :=
  fromOracle [
    "Outlast Chariot Test", "{2}", "Artifact — Vehicle", "3/3",
    "Outlast {W}",
    "Crew 1"
  ]

private def olVanillaBear : CardDef :=
  fromOracle [
    "Vanilla Bear Outlast Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def olVanillaGoblin : CardDef :=
  fromOracle [
    "Goblin Grunt Outlast Test", "{R}", "Creature — Goblin", "1/1"
  ]

private def olVanillaElf : CardDef :=
  fromOracle [
    "Elf Scout Outlast Test", "{G}", "Creature — Elf", "1/1"
  ]

private def olWhiteCard : CardDef :=
  fromOracle [
    "White Squire Outlast Test", "{W}", "Creature — Human", "1/1"
  ]

private def olBlueCard : CardDef :=
  fromOracle [
    "Blue Squire Outlast Test", "{U}", "Creature — Human", "1/1"
  ]

private def olStaticGrant : CardDef :=
  fromOracle [
    "Outlast Banner Test", "{2}{W}", "Enchantment",
    "Creatures you control have outlast {W}."
  ]

private def olStaticNonManaGrant : CardDef :=
  fromOracle [
    "Blood Banner Outlast Test", "{2}{B}", "Enchantment",
    "Creatures you control have \"Outlast—Pay 2 life.\""
  ]

private def olStaticMultiItemGrant : CardDef :=
  fromOracle [
    "Mind Banner Outlast Test", "{2}{U}", "Enchantment",
    "Creatures you control have \"Outlast—{1}, Discard a card.\""
  ]

private def olEquipGrant : CardDef :=
  fromOracle [
    "Outlast Spear Test", "{2}", "Artifact — Equipment",
    "Equipped creature has outlast {1}{G}.",
    "Equip {1}"
  ]

private def olAuraGrant : CardDef :=
  fromOracle [
    "Outlast Blessing Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has outlast {W}."
  ]

private def olTempGrantSpell : CardDef :=
  fromOracle [
    "Instant Training Outlast Test", "{W}", "Instant",
    "Target creature gains outlast {W} until end of turn."
  ]

private def olTempNonManaGrantSpell : CardDef :=
  fromOracle [
    "Temp Discard Outlast Test", "{U}", "Instant",
    "Target creature gains \"Outlast—{1}, Discard a card.\" until end of turn."
  ]

private def olTokenCreator : CardDef :=
  fromOracle [
    "Outlast Summoner Test", "{2}{W}", "Sorcery",
    "Create a 2/2 white Soldier creature token with outlast {W}."
  ]

private def olMaxSpeedCreature : CardDef :=
  fromOracle [
    "Speed Outlast Test", "{2}{W}", "Creature — Human Pilot", "2/2",
    "Max speed — Outlast {W}"
  ]

private def olSolvedCase : CardDef :=
  fromOracle [
    "Case of the Enduring Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Creatures you control have outlast {W}."
  ]

private def olInfinityCreature : CardDef :=
  fromOracle [
    "Harnessed Outlast Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "∞ — Outlast {W}"
  ]

private def olBackupCreature : CardDef :=
  fromOracle [
    "Outlast Mentor Test", "{2}{W}", "Creature — Human Soldier", "1/1",
    "Backup 1",
    "Outlast {W}"
  ]

private def olMorphOutlast : CardDef :=
  fromOracle [
    "Masked Outlast Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Outlast {W}",
    "Morph {1}"
  ]

private def olNecroticOoze : CardDef :=
  fromOracle [
    "Ooze Outlast Test", "{2}{B}{B}", "Creature — Ooze", "4/3",
    "This creature has all activated abilities of all creature cards in your graveyard."
  ]

private def olClone : CardDef :=
  fromOracle [
    "Clone Outlast Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def olStaticLoseOutlastW : CardDef :=
  fromOracle [
    "Dampen Outlast Test", "{1}{U}", "Enchantment",
    "Creatures lose outlast {W}."
  ]

private def olLoseOutlastWSpell : CardDef :=
  fromOracle [
    "Strip Outlast Test", "{U}", "Instant",
    "Target creature loses outlast {W} until end of turn."
  ]

private def olLoseAllSpell : CardDef :=
  fromOracle [
    "Humbling Bolt Outlast Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def olStaticLoseAll : CardDef :=
  fromOracle [
    "Humility Field Outlast Test", "{3}{W}", "Enchantment",
    "Creatures lose all abilities."
  ]

private def olCantHaveOutlastW : CardDef :=
  fromOracle [
    "Forbid Outlast Test", "{1}{W}", "Enchantment",
    "Creatures your opponents control can't have outlast {W}."
  ]

private def olPredDepVigilance : CardDef :=
  fromOracle [
    "Outlast Vigilance Test", "{2}{W}", "Enchantment",
    "Creatures you control with outlast have vigilance."
  ]

private def olPredBuff : CardDef :=
  fromOracle [
    "Outlast Anthem Test", "{2}{W}", "Enchantment",
    "Creatures with outlast get +1/+1."
  ]

private def olWithoutCantBlock : CardDef :=
  fromOracle [
    "Endurance Gate Test", "{2}{W}", "Enchantment",
    "Creatures without outlast can't block."
  ]

private def olTrainingGrounds : CardDef :=
  fromOracle [
    "Training Grounds Outlast Test", "{U}", "Enchantment",
    "Activated abilities of creatures you control cost {2} less to activate. This effect can't reduce the mana in that cost to less than one mana."
  ]

private def olElixirHaste : CardDef :=
  fromOracle [
    "Elixir Outlast Test", "{3}", "Artifact",
    "You may activate abilities of creatures you control as though those creatures had haste."
  ]

private def olArrestAura : CardDef :=
  fromOracle [
    "Arrest Outlast Test", "{2}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted permanent can't attack or block, and its activated abilities can't be activated."
  ]

private def olHardenedScales : CardDef :=
  fromOracle [
    "Hardened Scales Outlast Test", "{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

private def olDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Outlast Test", "{4}{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on it instead."
  ]

private def olNoCountersAura : CardDef :=
  fromOracle [
    "Solemn Seal Outlast Test", "{1}{U}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't become untapped and can't have counters put on it."
  ]

private def olUntapInstant : CardDef :=
  fromOracle [
    "Twiddle Outlast Test", "{U}", "Instant",
    "Untap target creature."
  ]

private def olStifle : CardDef :=
  fromOracle [
    "Stifle Outlast Test", "{U}", "Instant",
    "Counter target activated or triggered ability."
  ]

private def olDestroyInstant : CardDef :=
  fromOracle [
    "Murder Outlast Test", "{1}{B}{B}", "Instant",
    "Destroy target creature."
  ]

private def olBounceInstant : CardDef :=
  fromOracle [
    "Unsummon Outlast Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def olBlinkInstant : CardDef :=
  fromOracle [
    "Ephemerate Outlast Test", "{W}", "Instant",
    "Exile target creature, then return it to the battlefield under its owner's control."
  ]

private def olPhaseOutInstant : CardDef :=
  fromOracle [
    "Slip Out Outlast Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def olStealInstant : CardDef :=
  fromOracle [
    "Act of Control Outlast Test", "{2}{U}", "Instant",
    "Gain control of target creature."
  ]

private def olCounterWatcher : CardDef :=
  fromOracle [
    "Counter Scribe Outlast Test", "{1}{W}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature you control, you gain 1 life."
  ]

/-! ### 1. Parser, AST, `KeywordAbility`, `ActivatedAbility`, `HasTextChange`, & `ToOracle` Round-Trips -/

#guard
  let wCost := CostSpec.ofMana (ManaCost.ofColor .white)
  let bCost := CostSpec.ofMana (ManaCost.ofGenericAndColor 1 .black)
  let kwW := KeywordAbility.outlast wCost
  let kwB := KeywordAbility.outlast bCost
  let tag := KeywordTag.param .outlast
  -- ParamKeywordTag & KeywordTag round-trips
  ParamKeywordTag.outlast.oracleName == "outlast" &&
  ParamKeywordTag.ofOracle? "outlast" == some .outlast &&
  ParamKeywordTag.ofOracle? "OUTLAST" == some .outlast &&
  KeywordTag.ofOracle? "outlast" == some tag &&
  -- KeywordAbility helpers & displayOrder
  !kwW.isCumulative &&
  kwW.matchesTag tag &&
  !kwW.matchesTag (.param .ward) &&
  !Keyword.flying.matchesTag tag &&
  KeywordAbility.hasOutlast #[kwW] &&
  !KeywordAbility.hasOutlast #[Keyword.flying] &&
  KeywordAbility.outlastCosts #[Keyword.flying, kwW, kwB] == #[wCost, bCost] &&
  KeywordAbility.merge #[kwW] #[kwW] == #[kwW] &&
  KeywordAbility.merge #[kwW] #[kwB] == #[kwW, kwB] &&
  kwW.displayOrder == 153 &&
  (KeywordAbility.cumulativeUpkeep wCost).displayOrder < kwW.displayOrder &&
  -- KeywordAbility.expand & ActivatedAbility.outlastAbility properties
  (let exp := KeywordAbility.expand kwW
   let ab := ActivatedAbility.outlastAbility wCost
   exp.activatedAbilities == #[ab] &&
   exp.triggeredAbilities.isEmpty &&
   exp.staticAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   exp.additionalCosts.isEmpty &&
   exp.alternativeCosts.isEmpty &&
   exp.spellInstructions.isEmpty &&
   ab.timing == .sorcery &&
   ab.isSorcerySpeed &&
   ab.activeZones == #[.battlefield] &&
   ab.isOutlast &&
   !ab.isManaAbility &&
   ab.cost.tap &&
   ab.cost.manaCost == ManaCost.ofColor .white &&
   ab.effect.body == .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this)) &&
  -- HasTextChange: immune for mana cost {W}, transforms color word / subtype in non-mana costs
  HasTextChange.applyTextChanges #[.replaceColorWord .white .blue] kwW == kwW &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .goblin .elf] kwW == kwW &&
  (match olDiscardWhiteOutlast.keywords[0]? with
   | some kw =>
     let changed := HasTextChange.applyTextChanges #[.replaceColorWord .white .blue] kw
     changed != kw &&
     (KeywordAbility.toOracleStr { capitalize := true } changed) == "Outlast—Discard a blue card."
   | none => false) &&
  (match olSacGoblinOutlast.keywords[0]? with
   | some kw =>
     let changed := HasTextChange.applyTextChanges #[.replaceCreatureType .goblin .elf] kw
     changed != kw &&
     (KeywordAbility.toOracleStr { capitalize := true } changed) == "Outlast—Sacrifice an Elf."
   | none => false) &&
  -- Negative parse guards: bare `Outlast`, numeric `Outlast 2`, invalid cost `Outlast foo`
  Parser.parseKeywordAbility "Outlast" == none &&
  Parser.parseKeywordAbility "Outlast 2" == none &&
  Parser.parseKeywordAbility "Outlast foo" == none &&
  Parser.parseKeywordAbility "Outlast—" == none &&
  -- Canonical `renderFullOracle` structural `BEq CardDef` round-trips across all test cards
  [olAbzanFalconer, olAinokBondKin, olTuskguardCaptain, olPlainWhite, olCost2W, olCost0, olCostX,
   olHasteOutlast, olDualDistinct, olCoexistExplicit, olPayLifeOutlast, olDiscardOutlast,
   olManaDiscardOutlast, olDiscardWhiteOutlast, olSacGoblinOutlast, olTapCreatureOutlast,
   olDoubleTapOutlast, olUntapCostOutlast, olNoncreatureArtifact, olVehicleOutlast,
   olStaticGrant, olStaticNonManaGrant, olStaticMultiItemGrant, olEquipGrant, olAuraGrant,
   olTempGrantSpell, olTempNonManaGrantSpell, olTokenCreator, olMaxSpeedCreature, olSolvedCase,
   olInfinityCreature, olBackupCreature, olMorphOutlast, olNecroticOoze, olStaticLoseOutlastW,
   olLoseOutlastWSpell, olCantHaveOutlastW, olPredDepVigilance, olPredBuff, olWithoutCantBlock,
   olTrainingGrounds, olElixirHaste].all olRoundtripOk &&
  olAbzanFalconer.renderFullOracle.contains "Outlast {W}" &&
  olAinokBondKin.renderFullOracle.contains "Outlast {1}{W}" &&
  olCost0.renderFullOracle.contains "Outlast {0}" &&
  olCostX.renderFullOracle.contains "Outlast {X}" &&
  olPayLifeOutlast.renderFullOracle.contains "Outlast—Pay 2 life." &&
  olManaDiscardOutlast.renderFullOracle.contains "Outlast—{1}, Discard a card." &&
  olStaticGrant.renderFullOracle.contains "Creatures you control have outlast {W}." &&
  olStaticNonManaGrant.renderFullOracle.contains "Creatures you control have \"Outlast—Pay 2 life.\"" &&
  olStaticMultiItemGrant.renderFullOracle.contains "Creatures you control have \"Outlast—{1}, Discard a card.\"" &&
  olTempGrantSpell.renderFullOracle.contains "Target creature gains outlast {W} until end of turn." &&
  olTempNonManaGrantSpell.renderFullOracle.contains "Target creature gains \"Outlast—{1}, Discard a card.\" until end of turn." &&
  olLoseOutlastWSpell.renderFullOracle.contains "Target creature loses outlast {W} until end of turn." &&
  olCantHaveOutlastW.renderFullOracle.contains "Creatures your opponents control can't have outlast {W}."

/-! ### 2. Core CR 702.107a Gameplay: Summoning Sickness, Haste, Stack Timing, Sorcery Speed, Tap/Untap, `{0}`/`{X}` -/

-- 2a. Casting & summoning sickness (CR 302.6 / 602.5a), Haste (CR 702.10b), Elixir
-- (`activateAsThoughHaste`), stack priority window (CR 605.1a), and +1/+1 counter placement.
#guard
  -- (i) Cast Outlast Squire onto battlefield -> summoning sick -> cannot activate Outlast on entry turn
  let gCast0 := addToHand (olEveryColor olMain ⟨0⟩ 6) olPlainWhite ⟨0⟩
  let sqCardId := (handCardNamed gCast0 ⟨0⟩ "Outlast Squire Test").id
  let gCast1 := Idle.settle (mustApply (mustApply gCast0 ⟨0⟩ (.cast sqCardId)) ⟨0⟩ .pay) 20
  let sqObj := namedPermanent gCast1 "Outlast Squire Test"
  let sickBlockedOk :=
    gCast1.hasSummoningSickness sqObj &&
    match olOutlastIdx? gCast1 sqObj with
    | some idx =>
      !gCast1.canActivate ⟨0⟩ sqObj ((gCast1.activatedAbilitiesOf sqObj)[idx]!) &&
      !(gCast1.activateAbility ⟨0⟩ sqObj.id idx).isOk
    | none => false
  -- (ii) On next turn's main phase (no summoning sickness): Outlast pays {W} & taps as cost,
  -- goes on the stack (not a mana ability) with 0 counters until resolved, then places +1/+1 counter!
  let gNext := olEveryColor (olNextMainOf gCast1 ⟨0⟩) ⟨0⟩ 4
  let sqNext := gNext.object! sqObj.id
  let nextTurnOk :=
    !gNext.hasSummoningSickness sqNext &&
    match olOutlastIdx? gNext sqNext with
    | some idx =>
      let gStack := olActivateManaOnlyToStack gNext ⟨0⟩ sqNext.id idx
      let sqOnStack := gStack.object! sqNext.id
      let onStackOk :=
        gStack.stack.size == 1 &&
        sqOnStack.status.tapped &&
        sqOnStack.status.plusOnePlusOne == 0 &&
        gStack.power sqOnStack == 2 &&
        gStack.toughness sqOnStack == 2
      let gRes := Idle.settle gStack 20
      let sqRes := gRes.object! sqNext.id
      let afterResOk :=
        gRes.stack.isEmpty &&
        sqRes.status.tapped &&
        sqRes.status.plusOnePlusOne == 1 &&
        gRes.power sqRes == 3 &&
        gRes.toughness sqRes == 3 &&
        -- Already tapped -> cannot activate Outlast again (CR 118.3)
        !(gRes.activateAbility ⟨0⟩ sqRes.id idx).isOk
      -- Untapping mid-main-phase lets Outlast be activated a second time in the same turn!
      let gUntap0 := addToHand (olEveryColor gRes ⟨0⟩ 4) olUntapInstant ⟨0⟩
      let untapId := (handCardNamed gUntap0 ⟨0⟩ "Twiddle Outlast Test").id
      let gUntapped := Idle.settle (mustApply (proposeTargeted gUntap0 ⟨0⟩ untapId (.permanent sqRes.id)) ⟨0⟩ .pay) 20
      let gRes2 := Idle.settle (olActivateManaOnlyToStack gUntapped ⟨0⟩ sqRes.id idx) 20
      let sqRes2 := gRes2.object! sqRes.id
      let secondActivationOk :=
        sqRes2.status.tapped &&
        sqRes2.status.plusOnePlusOne == 2 &&
        gRes2.power sqRes2 == 4 &&
        gRes2.toughness sqRes2 == 4
      onStackOk && afterResOk && secondActivationOk
    | none => false
  -- (iii) Haste bypasses summoning sickness on entry turn (CR 702.10b)
  let (gHaste0, hId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olHasteOutlast ⟨0⟩ (sick := true)
  let hObj := gHaste0.object! hId
  let hasteOk :=
    match olOutlastIdx? gHaste0 hObj with
    | some idx =>
      let gHRes := Idle.settle (olActivateManaOnlyToStack gHaste0 ⟨0⟩ hId idx) 20
      (gHRes.object! hId).status.tapped &&
      (gHRes.object! hId).status.plusOnePlusOne == 1
    | none => false
  -- (iv) `activateAsThoughHaste` (*Thousand-Year Elixir*) also bypasses summoning sickness
  let (gEl0, eCrId) := olAddPerm (addPermanent (olEveryColor olMain ⟨0⟩ 4) olElixirHaste ⟨0⟩ ⟨0⟩)
    olPlainWhite ⟨0⟩ (sick := true)
  let elixirOk :=
    match olOutlastIdx? gEl0 (gEl0.object! eCrId) with
    | some idx =>
      let gElRes := Idle.settle (olActivateManaOnlyToStack gEl0 ⟨0⟩ eCrId idx) 20
      (gElRes.object! eCrId).status.plusOnePlusOne == 1
    | none => false
  -- (v) CR 113.6: Outlast functions ONLY on the battlefield (cannot activate from hand or graveyard)
  let gZone0 := addToGraveyard (addToHand (olEveryColor olMain ⟨0⟩ 4) olPlainWhite ⟨0⟩) olPlainWhite ⟨0⟩
  let handSqId := (handCardNamed gZone0 ⟨0⟩ "Outlast Squire Test").id
  let gySqId := (namedGraveyardCard gZone0 ⟨0⟩ "Outlast Squire Test").id
  let offBattlefieldBlockedOk :=
    !(gZone0.activateAbility ⟨0⟩ handSqId 0).isOk &&
    !(gZone0.activateAbility ⟨0⟩ gySqId 0).isOk
  -- (vi) Creature token created with Outlast (`Create a 2/2 white Soldier creature token with outlast {W}.`)
  let gTok0 := addToHand (olEveryColor olMain ⟨0⟩ 6) olTokenCreator ⟨0⟩
  let tokSpellId := (handCardNamed gTok0 ⟨0⟩ "Outlast Summoner Test").id
  let gTok1 := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast tokSpellId)) ⟨0⟩ .pay) 20
  let tokObj? := gTok1.battlefield.find? fun o => o.printed.isToken && gTok1.controlledBy o ⟨0⟩
  let tokenOutlastOk :=
    match tokObj? with
    | some tok =>
      let gTokNext := olEveryColor (olNextMainOf gTok1 ⟨0⟩) ⟨0⟩ 4
      match olOutlastIdx? gTokNext (gTokNext.object! tok.id) with
      | some tIdx =>
        let gTokRes := Idle.settle (olActivateManaOnlyToStack gTokNext ⟨0⟩ tok.id tIdx) 20
        (gTokRes.object! tok.id).status.plusOnePlusOne == 1 &&
        gTokRes.power (gTokRes.object! tok.id) == 3
      | none => false
    | none => false
  sickBlockedOk && nextTurnOk && hasteOk && elixirOk && offBattlefieldBlockedOk && tokenOutlastOk

-- 2b. Sorcery-speed timing enforcement (CR 702.107a / 307.5) & `Outlast {0}` / `Outlast {X}`
#guard
  let (gBase, sqId) := olAddPerm (olEveryColor olMain ⟨0⟩ 6) olPlainWhite ⟨0⟩ (sick := false)
  let idx := (olOutlastIdx? gBase (gBase.object! sqId)).get!
  -- (i) Rejected when a spell is on the stack (even in your own main phase)
  let gStackSpell0 := addToHand gBase olUntapInstant ⟨0⟩
  let uId := (handCardNamed gStackSpell0 ⟨0⟩ "Twiddle Outlast Test").id
  let gStackSpell := mustApply (proposeTargeted gStackSpell0 ⟨0⟩ uId (.permanent sqId)) ⟨0⟩ .pay
  let stackNonEmptyBlocked :=
    !gStackSpell.stack.isEmpty &&
    !(gStackSpell.activateAbility ⟨0⟩ sqId idx).isOk
  -- (ii) Rejected during combat (beginning of combat), end step, opponent's main phase, and own upkeep
  let gCombat := olEveryColor (olAdvanceToStep gBase ⟨0⟩ .beginningOfCombat) ⟨0⟩ 4
  let gPostMain := olEveryColor (olAdvanceToStep gBase ⟨0⟩ .postcombatMain) ⟨0⟩ 4
  let gEndStep := olEveryColor (olAdvanceToStep gBase ⟨0⟩ .end) ⟨0⟩ 4
  let gOppMain := olEveryColor (olAdvanceToStep gBase ⟨1⟩ .precombatMain) ⟨0⟩ 4
  let gOppMainP0Prio := mustApply gOppMain ⟨1⟩ .pass
  let gNextUpkeep := olEveryColor (olAdvanceToStep gOppMain ⟨0⟩ .upkeep) ⟨0⟩ 4
  let timingGuardsOk :=
    !(gCombat.activateAbility ⟨0⟩ sqId idx).isOk &&
    !(gEndStep.activateAbility ⟨0⟩ sqId idx).isOk &&
    !(gOppMainP0Prio.activateAbility ⟨0⟩ sqId idx).isOk &&
    !(gNextUpkeep.activateAbility ⟨0⟩ sqId idx).isOk &&
    -- Allowed in postcombat main phase when stack is empty!
    (let gPostRes := Idle.settle (olActivateManaOnlyToStack gPostMain ⟨0⟩ sqId idx) 20
     (gPostRes.object! sqId).status.plusOnePlusOne == 1)
  -- (iii) `Outlast {0}` requires zero mana (only `{T}`) and places a +1/+1 counter
  let (gZero0, zId) := olAddPerm olMain olCost0 ⟨0⟩ (sick := false)
  let zeroOk :=
    match olOutlastIdx? gZero0 (gZero0.object! zId) with
    | some zIdx =>
      let gZRes := Idle.settle (olActivateManaOnlyToStack gZero0 ⟨0⟩ zId zIdx) 20
      (gZRes.object! zId).status.tapped &&
      (gZRes.object! zId).status.plusOnePlusOne == 1 &&
      gZRes.power (gZRes.object! zId) == 2
    | none => false
  -- (iv) `Outlast {X}` prompts for X, accepts X = 0 (or X = 2), and places a +1/+1 counter
  let (gX0, xId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olCostX ⟨0⟩ (sick := false)
  let xOk :=
    match olOutlastIdx? gX0 (gX0.object! xId) with
    | some xIdx =>
      let gX1 := mustApply gX0 ⟨0⟩ (.activate xId xIdx)
      let gX2 := mustApply gX1 ⟨0⟩ (.chooseX 2)
      let gX3 := mustApply gX2 ⟨0⟩ .pay
      let gXRes := Idle.settle gX3 20
      (gXRes.object! xId).status.tapped &&
      (gXRes.object! xId).status.plusOnePlusOne == 1 &&
      (gXRes.player ⟨0⟩).manaPool.total == (gX0.player ⟨0⟩).manaPool.total - 2
    | none => false
  stackNonEmptyBlocked && timingGuardsOk && zeroOk && xOk

/-! ### 3. Non-Mana Outlast Costs, Proposal Reversal, Fail-Closed Guards, & Coexistence -/

#guard
  -- (i) `Outlast—Pay 2 life.`
  let (gLife0, lId) := olAddPerm olMain olPayLifeOutlast ⟨0⟩ (sick := false)
  let life0 := (gLife0.player ⟨0⟩).life
  let lIdx := (olOutlastIdx? gLife0 (gLife0.object! lId)).get!
  let gLifeRes := Idle.settle (olActivateManaOnlyToStack gLife0 ⟨0⟩ lId lIdx) 20
  let payLifeOk :=
    (gLifeRes.player ⟨0⟩).life == life0 - 2 &&
    (gLifeRes.object! lId).status.tapped &&
    (gLifeRes.object! lId).status.plusOnePlusOne == 1
  -- Insufficient life (1 life left -> cannot pay 2 life, CR 119.4)
  let gLowLife := gLife0.applyAbilityEffect ⟨0⟩ { body := .life (.set .you (.const 1)) } #[] none
  let lowLifeBlocked := !(gLowLife.activateAbility ⟨0⟩ lId lIdx).isOk
  -- (ii) `Outlast—Discard a card.` (rejected with empty hand; succeeds when discarding a card)
  let (gDiscEmpty, dId) := olAddPerm olMain olDiscardOutlast ⟨0⟩ (sick := false)
  let dIdx := (olOutlastIdx? gDiscEmpty (gDiscEmpty.object! dId)).get!
  let discEmptyBlocked := !(gDiscEmpty.activateAbility ⟨0⟩ dId dIdx).isOk
  let gDisc1 := addToHand gDiscEmpty olWhiteCard ⟨0⟩
  let handCardId := (handCardNamed gDisc1 ⟨0⟩ "White Squire Outlast Test").id
  let gDiscAct := mustApply gDisc1 ⟨0⟩ (.activate dId dIdx)
  let gDiscRes := Idle.settle (mustApply gDiscAct ⟨0⟩ (.choosePermanents #[handCardId])) 20
  let discardOk :=
    (gDiscRes.handObjects ⟨0⟩).isEmpty &&
    (gDiscRes.object! dId).status.tapped &&
    (gDiscRes.object! dId).status.plusOnePlusOne == 1
  -- (iii) `Outlast—{1}, Discard a card.` (combined mana + non-mana + `{T}`)
  let (gMd0, mdId) := olAddPerm (addToHand (olEveryColor olMain ⟨0⟩ 2) olBlueCard ⟨0⟩) olManaDiscardOutlast ⟨0⟩ (sick := false)
  let mdIdx := (olOutlastIdx? gMd0 (gMd0.object! mdId)).get!
  let mdCardId := (handCardNamed gMd0 ⟨0⟩ "Blue Squire Outlast Test").id
  let gMd1 := mustApply gMd0 ⟨0⟩ (.activate mdId mdIdx)
  let gMd2 := mustApply gMd1 ⟨0⟩ .pay
  let gMdRes := Idle.settle (mustApply gMd2 ⟨0⟩ (.choosePermanents #[mdCardId])) 20
  let manaDiscardOk :=
    (gMdRes.handObjects ⟨0⟩).isEmpty &&
    (gMdRes.object! mdId).status.tapped &&
    (gMdRes.object! mdId).status.plusOnePlusOne == 1
  -- (iv) `Outlast—Tap an untapped creature you control.` excludes self (cannot tap self for both `{T}` and tap-creature cost!)
  let (gTapSolo, tId) := olAddPerm olMain olTapCreatureOutlast ⟨0⟩ (sick := false)
  let tIdx := (olOutlastIdx? gTapSolo (gTapSolo.object! tId)).get!
  let tapSelfExcludedOk := !(gTapSolo.activateAbility ⟨0⟩ tId tIdx).isOk
  let (gTapPair, helperId) := olAddPerm gTapSolo olVanillaBear ⟨0⟩ (sick := true)
  let gTapAct := mustApply gTapPair ⟨0⟩ (.activate tId tIdx)
  let gTapRes := Idle.settle (mustApply gTapAct ⟨0⟩ (.choosePermanents #[helperId])) 20
  let tapOtherOk :=
    (gTapRes.object! tId).status.tapped &&
    (gTapRes.object! helperId).status.tapped &&
    (gTapRes.object! tId).status.plusOnePlusOne == 1
  -- (v) Proposal reversal (CR 602.2 / 734.1): insufficient mana reverses cleanly leaving creature untapped!
  let (gRev0, revId) := olAddPerm olMain olPlainWhite ⟨0⟩ (sick := false)
  let revIdx := (olOutlastIdx? gRev0 (gRev0.object! revId)).get!
  let gRevAct := mustApply gRev0 ⟨0⟩ (.activate revId revIdx)
  let gRevAfter := mustApply gRevAct ⟨0⟩ .pay
  let reversalOk :=
    gRevAfter.stack.isEmpty &&
    gRevAfter.pending == .none &&
    !(gRevAfter.object! revId).status.tapped &&
    (gRevAfter.object! revId).status.plusOnePlusOne == 0
  -- (vi) Fail-closed repeated `{T}` (`Outlast—{T}.`, CR 118.3) and CR 107.6 / 601.2h compound `{Q}` + `{T}` (`Outlast—{Q}.`)
  let (gDupT, dupTId) := olAddPerm olMain olDoubleTapOutlast ⟨0⟩ (sick := false)
  let dupTIdx := (olOutlastIdx? gDupT (gDupT.object! dupTId)).get!
  let (gUntapQ, qId) := olAddPerm olMain olUntapCostOutlast ⟨0⟩ (sick := false)
  let qIdx := (olOutlastIdx? gUntapQ (gUntapQ.object! qId)).get!
  let gUntapQRes := Idle.settle (mustApply gUntapQ ⟨0⟩ (.activate qId qIdx)) 20
  let (gUntapQSick, qSickId) := olAddPerm olMain olUntapCostOutlast ⟨0⟩ (sick := true)
  let qSickIdx := (olOutlastIdx? gUntapQSick (gUntapQSick.object! qSickId)).get!
  let gUntapQStun := insertObject olMain olUntapCostOutlast ⟨0⟩ .battlefield (some ⟨0⟩)
    { summoningSick := false, tapped := true, counters := ({} : CounterBag).add .stun 1 }
  let qStunId := gUntapQStun.battlefield.back!.id
  let qStunIdx := (olOutlastIdx? gUntapQStun (gUntapQStun.object! qStunId)).get!
  let failClosedOk :=
    !(gDupT.activateAbility ⟨0⟩ dupTId dupTIdx).isOk &&
    !(gUntapQSick.activateAbility ⟨0⟩ qSickId qSickIdx).isOk &&
    !(gUntapQStun.activateAbility ⟨0⟩ qStunId qStunIdx).isOk &&
    !(gUntapQRes.object! qId).status.tapped &&
    (gUntapQRes.object! qId).status.plusOnePlusOne == 1
  -- (vii) Coexistence: `Outlast {W}` alongside explicit printed `"{W}, {T}: Put a +1/+1 counter..."`
  let (gCo0, coId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olCoexistExplicit ⟨0⟩ (sick := false)
  let coAbs := gCo0.activatedAbilitiesOf (gCo0.object! coId)
  let coexistOk :=
    coAbs.size == 2 &&
    coAbs.any (·.isOutlast) &&
    coAbs.any (!·.isOutlast)
  payLifeOk && lowLifeBlocked && discEmptyBlocked && discardOk && manaDiscardOk &&
    tapSelfExcludedOk && tapOtherOk && reversalOk && failClosedOk && coexistOk

/-! ### 4. Counter Replacements (CR 616.1), Prevention (CR 101.2), Counter Annihilation (CR 704.5q), & Abzan Lords -/

#guard
  -- (i) Hardened Scales (+1 -> 2 counters) & Doubling Season (×2 -> 2 counters)
  let (gHs0, hsId) := olAddPerm (addPermanent (olEveryColor olMain ⟨0⟩ 4) olHardenedScales ⟨0⟩ ⟨0⟩)
    olPlainWhite ⟨0⟩ (sick := false)
  let hsIdx := (olOutlastIdx? gHs0 (gHs0.object! hsId)).get!
  let gHsRes := Idle.settle (olActivateManaOnlyToStack gHs0 ⟨0⟩ hsId hsIdx) 20
  let (gDs0, dsId) := olAddPerm (addPermanent (olEveryColor olMain ⟨0⟩ 4) olDoublingSeason ⟨0⟩ ⟨0⟩)
    olPlainWhite ⟨0⟩ (sick := false)
  let dsIdx := (olOutlastIdx? gDs0 (gDs0.object! dsId)).get!
  let gDsRes := Idle.settle (olActivateManaOnlyToStack gDs0 ⟨0⟩ dsId dsIdx) 20
  let singleReplOk :=
    (gHsRes.object! hsId).status.plusOnePlusOne == 2 &&
    (gDsRes.object! dsId).status.plusOnePlusOne == 2
  -- (ii) Non-commuting CR 616.1 interactive replacement ordering (Hardened Scales + Doubling Season -> 4 or 3!)
  let (gBoth0, bId) := olAddPerm
    (addPermanent (addPermanent (olEveryColor olMain ⟨0⟩ 4) olHardenedScales ⟨0⟩ ⟨0⟩) olDoublingSeason ⟨0⟩ ⟨0⟩)
    olPlainWhite ⟨0⟩ (sick := false)
  let bIdx := (olOutlastIdx? gBoth0 (gBoth0.object! bId)).get!
  let gBothStack := olActivateManaOnlyToStack gBoth0 ⟨0⟩ bId bIdx
  let gBothPaused := mustApply (mustApply gBothStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let nonCommutingOk :=
    match gBothPaused.pending with
    | .chooseReplacement p choices =>
      let scales? := choices.find? (·.kind == .extraPlusOneCounter)
      let doubler? := choices.find? (·.kind == .multiplyCountersPut)
      match scales?, doubler? with
      | some scId, some dbId =>
        let g4 := Idle.settle (mustApply gBothPaused p (.chooseReplacement scId)) 20
        let g3 := Idle.settle (mustApply gBothPaused p (.chooseReplacement dbId)) 20
        (g4.object! bId).status.plusOnePlusOne == 4 &&
        (g3.object! bId).status.plusOnePlusOne == 3
      | _, _ => false
    | _ => false
  -- (iii) Counter-placement prevention (`cantHaveCountersPutOn`, CR 101.2): Outlast activates, taps, resolves with 0 counters!
  let (gPrev0, pId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olPlainWhite ⟨0⟩ (sick := false)
  let gPrev1 := addAttachedAura gPrev0 olNoCountersAura (gPrev0.object! pId) ⟨1⟩ ⟨1⟩
  let pIdx := (olOutlastIdx? gPrev1 (gPrev1.object! pId)).get!
  let gPrevRes := Idle.settle (olActivateManaOnlyToStack gPrev1 ⟨0⟩ pId pIdx) 20
  let preventionOk :=
    (gPrevRes.object! pId).status.tapped &&
    (gPrevRes.object! pId).status.plusOnePlusOne == 0
  -- (iv) CR 704.5q counter annihilation: creature with a -1/-1 counter activates Outlast -> both cancel out!
  let (gAnn0, aId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olPlainWhite ⟨0⟩ (sick := false)
  let gAnn1 := gAnn0.recordPutCounters aId .minusOneMinusOne 1 (byPlayer := some ⟨1⟩)
  let aIdx := (olOutlastIdx? gAnn1 (gAnn1.object! aId)).get!
  let gAnnRes := Idle.settle (olActivateManaOnlyToStack gAnn1 ⟨0⟩ aId aIdx) 20
  let annihilationOk :=
    (gAnnRes.object! aId).status.plusOnePlusOne == 0 &&
    (gAnnRes.object! aId).status.minusOneMinusOne == 0 &&
    gAnnRes.power (gAnnRes.object! aId) == 2 &&
    gAnnRes.toughness (gAnnRes.object! aId) == 2
  -- (v) Abzan Falconer synergy + counter-placed trigger watcher
  let (gAbz0, fId) := olAddPerm (addPermanent (olEveryColor olMain ⟨0⟩ 4) olCounterWatcher ⟨0⟩ ⟨0⟩)
    olAbzanFalconer ⟨0⟩ (sick := false)
  let lifeBefore := (gAbz0.player ⟨0⟩).life
  let fIdx := (olOutlastIdx? gAbz0 (gAbz0.object! fId)).get!
  let gAbzRes := Idle.settle (olActivateManaOnlyToStack gAbz0 ⟨0⟩ fId fIdx) 20
  let abzanOk :=
    !gAbz0.hasFlying (gAbz0.object! fId) &&
    gAbzRes.hasFlying (gAbzRes.object! fId) &&
    (gAbzRes.object! fId).status.plusOnePlusOne == 1 &&
    (gAbzRes.player ⟨0⟩).life == lifeBefore + 1
  singleReplOk && nonCommutingOk && preventionOk && annihilationOk && abzanOk

/-! ### 5. Mid-Stack & CR 113.7a / 400.7 / 609.3 / 700.7 / 702.26b Edge Cases -/

#guard
  let (gBase, sqId) := olAddPerm (olEveryColor olMain ⟨0⟩ 8) olPlainWhite ⟨0⟩ (sick := false)
  let idx := (olOutlastIdx? gBase (gBase.object! sqId)).get!
  let gStack := olActivateManaOnlyToStack gBase ⟨0⟩ sqId idx
  let abStackId := gStack.stack.back!.objectId
  -- (i) Stifle counters Outlast on stack (CR 605.1a): creature stays tapped, 0 counters
  let gStif0 := addToHand (olEveryColor gStack ⟨1⟩ 4) olStifle ⟨1⟩
  let gStif1 := mustApply gStif0 ⟨0⟩ .pass
  let stifCardId := (handCardNamed gStif1 ⟨1⟩ "Stifle Outlast Test").id
  let gStifRes := Idle.settle (mustApply (proposeTargeted gStif1 ⟨1⟩ stifCardId (.card abStackId)) ⟨1⟩ .pay) 20
  let stifleOk :=
    gStifRes.stack.isEmpty &&
    (gStifRes.object! sqId).status.tapped &&
    (gStifRes.object! sqId).status.plusOnePlusOne == 0
  -- (ii) Creature loses all abilities mid-stack (CR 113.7a) -> Outlast STILL places +1/+1 counter!
  let gLose0 := addToHand (olEveryColor gStack ⟨1⟩ 4) olLoseAllSpell ⟨1⟩
  let gLose1 := mustApply gLose0 ⟨0⟩ .pass
  let loseCardId := (handCardNamed gLose1 ⟨1⟩ "Humbling Bolt Outlast Test").id
  let gLoseRes := Idle.settle (mustApply (proposeTargeted gLose1 ⟨1⟩ loseCardId (.permanent sqId)) ⟨1⟩ .pay) 20
  let loseAbilitiesMidStackOk :=
    (gLoseRes.object! sqId).status.plusOnePlusOne == 1 &&
    (gLoseRes.activatedAbilitiesOf (gLoseRes.object! sqId)).isEmpty
  -- (iii) Creature destroyed before resolution (CR 400.7 / 609.3) -> resolves doing nothing
  let gDest0 := addToHand (olEveryColor gStack ⟨1⟩ 4) olDestroyInstant ⟨1⟩
  let gDest1 := mustApply gDest0 ⟨0⟩ .pass
  let destCardId := (handCardNamed gDest1 ⟨1⟩ "Murder Outlast Test").id
  let gDestRes := Idle.settle (mustApply (proposeTargeted gDest1 ⟨1⟩ destCardId (.permanent sqId)) ⟨1⟩ .pay) 20
  let destroyMidStackOk :=
    gDestRes.stack.isEmpty &&
    !onBattlefield gDestRes "Outlast Squire Test"
  -- (iv) Creature bounced before resolution (CR 400.7 / 609.3) -> resolves doing nothing
  let gBnc0 := addToHand (olEveryColor gStack ⟨1⟩ 4) olBounceInstant ⟨1⟩
  let gBnc1 := mustApply gBnc0 ⟨0⟩ .pass
  let bncCardId := (handCardNamed gBnc1 ⟨1⟩ "Unsummon Outlast Test").id
  let gBncRes := Idle.settle (mustApply (proposeTargeted gBnc1 ⟨1⟩ bncCardId (.permanent sqId)) ⟨1⟩ .pay) 20
  let bounceMidStackOk :=
    gBncRes.stack.isEmpty &&
    !onBattlefield gBncRes "Outlast Squire Test" &&
    (gBncRes.handObjects ⟨0⟩).any (fun o => o.name == "Outlast Squire Test" && o.status.plusOnePlusOne == 0)
  -- (v) Creature blinked before resolution (CR 400.7) -> new battlefield object gets 0 counters!
  let gBlk0 := addToHand (olEveryColor gStack ⟨0⟩ 4) olBlinkInstant ⟨0⟩
  let blkCardId := (handCardNamed gBlk0 ⟨0⟩ "Ephemerate Outlast Test").id
  let gBlkRes := Idle.settle (mustApply (proposeTargeted gBlk0 ⟨0⟩ blkCardId (.permanent sqId)) ⟨0⟩ .pay) 20
  let blinkedObj := namedPermanent gBlkRes "Outlast Squire Test"
  let blinkMidStackOk :=
    blinkedObj.id != sqId &&
    blinkedObj.status.plusOnePlusOne == 0 &&
    !blinkedObj.status.tapped
  -- (vi) Creature phased out before resolution (CR 702.26b) -> resolves doing nothing (0 counters)!
  let gPh0 := addToHand (olEveryColor gStack ⟨0⟩ 4) olPhaseOutInstant ⟨0⟩
  let phCardId := (handCardNamed gPh0 ⟨0⟩ "Slip Out Outlast Test").id
  let gPhRes := Idle.settle (mustApply (proposeTargeted gPh0 ⟨0⟩ phCardId (.permanent sqId)) ⟨0⟩ .pay) 20
  let phaseOutMidStackOk :=
    (gPhRes.object! sqId).status.phasedOut &&
    (gPhRes.object! sqId).status.plusOnePlusOne == 0
  -- (vii) Opponent steals creature mid-stack -> `.this` is still on battlefield, so it STILL gets a +1/+1 counter!
  let gStl0 := addToHand (olEveryColor gStack ⟨1⟩ 4) olStealInstant ⟨1⟩
  let gStl1 := mustApply gStl0 ⟨0⟩ .pass
  let stlCardId := (handCardNamed gStl1 ⟨1⟩ "Act of Control Outlast Test").id
  let gStlRes := Idle.settle (mustApply (proposeTargeted gStl1 ⟨1⟩ stlCardId (.permanent sqId)) ⟨1⟩ .pay) 20
  let stealMidStackOk :=
    gStlRes.controlledBy (gStlRes.object! sqId) ⟨1⟩ &&
    (gStlRes.object! sqId).status.plusOnePlusOne == 1
  -- (viii) Noncreature permanents with Outlast (CR 700.7 / 302.6): Artifact & uncrewed Vehicle
  -- have NO summoning sickness on entry turn and still receive a +1/+1 counter!
  let (gArt0, artId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olNoncreatureArtifact ⟨0⟩ (sick := true)
  let artIdx := (olOutlastIdx? gArt0 (gArt0.object! artId)).get!
  let gArtRes := Idle.settle (olActivateManaOnlyToStack gArt0 ⟨0⟩ artId artIdx) 20
  let (gVeh0, vehId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olVehicleOutlast ⟨0⟩ (sick := true)
  let vehIdx := (olOutlastIdx? gVeh0 (gVeh0.object! vehId)).get!
  let gVehRes := Idle.settle (olActivateManaOnlyToStack gVeh0 ⟨0⟩ vehId vehIdx) 20
  let noncreatureOk :=
    !gArt0.hasSummoningSickness (gArt0.object! artId) &&
    (gArtRes.object! artId).status.tapped &&
    (gArtRes.object! artId).status.plusOnePlusOne == 1 &&
    !gVeh0.isCreature (gVeh0.object! vehId) &&
    !gVeh0.hasSummoningSickness (gVeh0.object! vehId) &&
    (gVehRes.object! vehId).status.tapped &&
    (gVehRes.object! vehId).status.plusOnePlusOne == 1
  stifleOk && loseAbilitiesMidStackOk && destroyMidStackOk && bounceMidStackOk &&
    blinkMidStackOk && phaseOutMidStackOk && stealMidStackOk && noncreatureOk

/-! ### 6. Multiple Instances (CR 113.2c), Cost Reductions (CR 602.2b), & Activation Locks -/

#guard
  -- (i) Multiple distinct Outlast instances (`Outlast {W}` + `Outlast {1}{B}`): both function separately!
  let (gDual0, dId) := olAddPerm (olEveryColor olMain ⟨0⟩ 6) olDualDistinct ⟨0⟩ (sick := false)
  let dualAbs := gDual0.activatedAbilitiesOf (gDual0.object! dId)
  let dualOk :=
    dualAbs.size == 2 &&
    dualAbs.all (·.isOutlast) &&
    -- Activate the second Outlast (`{1}{B}`), untap, then activate the first Outlast (`{W}`)!
    (let g1 := Idle.settle (olActivateManaOnlyToStack gDual0 ⟨0⟩ dId 1) 20
     let g2 := addToHand g1 olUntapInstant ⟨0⟩
     let uId := (handCardNamed g2 ⟨0⟩ "Twiddle Outlast Test").id
     let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ uId (.permanent dId)) ⟨0⟩ .pay) 20
     let g4 := Idle.settle (olActivateManaOnlyToStack g3 ⟨0⟩ dId 0) 20
     (g4.object! dId).status.plusOnePlusOne == 2)
  -- (ii) Training Grounds reduces `Outlast {2}{W}` to `{W}` (CR 602.2b / 601.2f)
  let (gTg0, tgId) := olAddPerm (addPermanent (withWhiteMana olMain ⟨0⟩ 1) olTrainingGrounds ⟨0⟩ ⟨0⟩)
    olCost2W ⟨0⟩ (sick := false)
  let tgIdx := (olOutlastIdx? gTg0 (gTg0.object! tgId)).get!
  let tgAb := (gTg0.activatedAbilitiesOf (gTg0.object! tgId))[tgIdx]!
  let gTgRes := Idle.settle (olActivateManaOnlyToStack gTg0 ⟨0⟩ tgId tgIdx) 20
  let costReductionOk :=
    gTg0.activationManaCost ⟨0⟩ tgAb (some (gTg0.object! tgId)) == ManaCost.ofColor .white &&
    (gTgRes.object! tgId).status.plusOnePlusOne == 1 &&
    (gTgRes.player ⟨0⟩).manaPool.total == 0
  -- (iii) Activation lock (`Enchanted permanent ... its activated abilities can't be activated`) blocks Outlast!
  let (gLock0, lkId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olPlainWhite ⟨0⟩ (sick := false)
  let gLock1 := addAttachedAura gLock0 olArrestAura (gLock0.object! lkId) ⟨1⟩ ⟨1⟩
  let lkIdx := (olOutlastIdx? gLock1 (gLock1.object! lkId)).get!
  let lockOk := !(gLock1.activateAbility ⟨0⟩ lkId lkIdx).isOk
  dualOk && costReductionOk && lockOk

/-! ### 7. CR 613 Layers 1a, 3, and 6 & Face-Down Masking (CR 708.2a / 708.8) -/

-- 7a. Layer 1a clones/copies (CR 707.2) & Layer 3 text changes (CR 612.2)
#guard
  -- (i) Clone copying Outlast Squire inherits Outlast {W} and can activate it next turn!
  let (gCp0, origId) := olAddPerm (addToHand (olEveryColor olMain ⟨0⟩ 6) olClone ⟨0⟩) olPlainWhite ⟨0⟩ (sick := false)
  let cloneCardId := (handCardNamed gCp0 ⟨0⟩ "Clone Outlast Test").id
  let gCpCast := mustApply (mustApply gCp0 ⟨0⟩ (.cast cloneCardId)) ⟨0⟩ .pay
  let gCpPrompt := mustApply (mustApply gCpCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpDone : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gCpPrompt 20
    | _ => Idle.settle gCpPrompt 20
  let copyObj? := gCpDone.battlefield.find? fun o => o.id != origId && gCpDone.name o == "Outlast Squire Test"
  let copyOk :=
    match copyObj? with
    | some cp =>
      let gCpNext := olEveryColor (olNextMainOf gCpDone ⟨0⟩) ⟨0⟩ 4
      let cpNext := gCpNext.object! cp.id
      match olOutlastIdx? gCpNext cpNext with
      | some cIdx =>
        let gCpRes := Idle.settle (olActivateManaOnlyToStack gCpNext ⟨0⟩ cp.id cIdx) 20
        (gCpRes.object! cp.id).status.plusOnePlusOne == 1
      | none => false
    | none => false
  -- (ii) Layer 3 text changes (CR 612.2):
  -- Color-word change white->blue does NOT change `Outlast {W}`, DOES change `Outlast—Discard a white card.` -> blue!
  let (gTcW0, tcWId) := olAddPerm (withWhiteMana olMain ⟨0⟩ 1) olPlainWhite ⟨0⟩ (sick := false)
  let gTcW1 := gTcW0.createEffect (.layered (.objects #[tcWId]) (.text (.replaceColorWord .white .blue)) .untilEndOfTurn)
  let tcWIdx := (olOutlastIdx? gTcW1 (gTcW1.object! tcWId)).get!
  let gTcWRes := Idle.settle (olActivateManaOnlyToStack gTcW1 ⟨0⟩ tcWId tcWIdx) 20
  let manaImmuneOk := (gTcWRes.object! tcWId).status.plusOnePlusOne == 1
  let (gTcDisc0, tcDId) := olAddPerm (addToHand olMain olBlueCard ⟨0⟩) olDiscardWhiteOutlast ⟨0⟩ (sick := false)
  let tcDIdx := (olOutlastIdx? gTcDisc0 (gTcDisc0.object! tcDId)).get!
  let beforeBlueBlocked := !(gTcDisc0.activateAbility ⟨0⟩ tcDId tcDIdx).isOk
  let gTcDisc1 := gTcDisc0.createEffect (.layered (.objects #[tcDId]) (.text (.replaceColorWord .white .blue)) .untilEndOfTurn)
  let blueHandId := (handCardNamed gTcDisc1 ⟨0⟩ "Blue Squire Outlast Test").id
  let gTcDiscAct := mustApply gTcDisc1 ⟨0⟩ (.activate tcDId tcDIdx)
  let gTcDiscRes := Idle.settle (mustApply gTcDiscAct ⟨0⟩ (.choosePermanents #[blueHandId])) 20
  let colorWordChangedOk := beforeBlueBlocked && (gTcDiscRes.object! tcDId).status.plusOnePlusOne == 1
  -- Creature-type change Goblin->Elf transforms `Outlast—Sacrifice a Goblin.` into Elf!
  let (gTcGob0, tcGId) := olAddPerm (addPermanent olMain olVanillaElf ⟨0⟩ ⟨0⟩) olSacGoblinOutlast ⟨0⟩ (sick := false)
  let elfId := (namedPermanent gTcGob0 "Elf Scout Outlast Test").id
  let tcGIdx := (olOutlastIdx? gTcGob0 (gTcGob0.object! tcGId)).get!
  let gTcGob1 := gTcGob0.createEffect (.layered (.objects #[tcGId]) (.text (.replaceCreatureType .goblin .elf)) .untilEndOfTurn)
  let gTcGobAct := mustApply gTcGob1 ⟨0⟩ (.activate tcGId tcGIdx)
  let gTcGobRes := Idle.settle (mustApply gTcGobAct ⟨0⟩ (.choosePermanents #[elfId])) 20
  let subtypeChangedOk :=
    !onBattlefield gTcGobRes "Elf Scout Outlast Test" &&
    (gTcGobRes.object! tcGId).status.plusOnePlusOne == 1
  copyOk && manaImmuneOk && colorWordChangedOk && subtypeChangedOk

-- 7b. Layer 6 grants: static, Equipment, Aura, Emblem, temporary, `Max speed —` (incl. CR 702.178b
-- non-battlefield guard), `Solved —`, `∞ —`, Backup, and `copyActivatedFrom` (*Necrotic Ooze*)!
#guard
  -- (i) Static grant (`Creatures you control have outlast {W}`) + Emblem grant
  let (gSt0, bearId) := olAddPerm (addPermanent (olEveryColor olMain ⟨0⟩ 4) olStaticGrant ⟨0⟩ ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let stIdx := (olOutlastIdx? gSt0 (gSt0.object! bearId)).get!
  let gStRes := Idle.settle (olActivateManaOnlyToStack gSt0 ⟨0⟩ bearId stIdx) 20
  let staticGrantOk := (gStRes.object! bearId).status.plusOnePlusOne == 1
  let emblemDef : CardDef := {
    name := "Outlast Emblem"
    types := #[]
    staticAbilities := olStaticGrant.staticAbilities
  }
  let (gEmb0, embBearId) := olAddPerm ((olEveryColor olMain ⟨0⟩ 4).createCommandObject ⟨0⟩ emblemDef)
    olVanillaBear ⟨0⟩ (sick := false)
  let embIdx := (olOutlastIdx? gEmb0 (gEmb0.object! embBearId)).get!
  let gEmbRes := Idle.settle (olActivateManaOnlyToStack gEmb0 ⟨0⟩ embBearId embIdx) 20
  let emblemGrantOk := (gEmbRes.object! embBearId).status.plusOnePlusOne == 1
  -- (ii) Equipment & Aura & Temporary grant
  let (gEq0, eqBearId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olVanillaBear ⟨0⟩ (sick := false)
  let (gEq1, _) := gEq0.allocObject olEquipGrant ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some eqBearId)
  let eqIdx := (olOutlastIdx? gEq1 (gEq1.object! eqBearId)).get!
  let gEqRes := Idle.settle (olActivateManaOnlyToStack gEq1 ⟨0⟩ eqBearId eqIdx) 20
  let (gAu0, auBearId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olVanillaBear ⟨0⟩ (sick := false)
  let gAu1 := addAttachedAura gAu0 olAuraGrant (gAu0.object! auBearId) ⟨0⟩ ⟨0⟩
  let auIdx := (olOutlastIdx? gAu1 (gAu1.object! auBearId)).get!
  let gAuRes := Idle.settle (olActivateManaOnlyToStack gAu1 ⟨0⟩ auBearId auIdx) 20
  let (gTmp0, tmpBearId) := olAddPerm (addToHand (olEveryColor olMain ⟨0⟩ 4) olTempGrantSpell ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let tmpCardId := (handCardNamed gTmp0 ⟨0⟩ "Instant Training Outlast Test").id
  let gTmp1 := Idle.settle (mustApply (proposeTargeted gTmp0 ⟨0⟩ tmpCardId (.permanent tmpBearId)) ⟨0⟩ .pay) 20
  let tmpIdx := (olOutlastIdx? gTmp1 (gTmp1.object! tmpBearId)).get!
  let gTmpRes := Idle.settle (olActivateManaOnlyToStack gTmp1 ⟨0⟩ tmpBearId tmpIdx) 20
  let equipAuraTempOk :=
    (gEqRes.object! eqBearId).status.plusOnePlusOne == 1 &&
    (gAuRes.object! auBearId).status.plusOnePlusOne == 1 &&
    (gTmpRes.object! tmpBearId).status.plusOnePlusOne == 1
  -- (iii) `Max speed — Outlast {W}` (inactive at speed 3, active at speed 4, NOT granted in hand per CR 702.178b!)
  let gSp3 := olEveryColor (olMain.record (GameEvent.speedSet olMain.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))) ⟨0⟩ 4
  let gSp4 := olEveryColor (olMain.record (GameEvent.speedSet olMain.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))) ⟨0⟩ 4
  let (gMs3, ms3Id) := olAddPerm gSp3 olMaxSpeedCreature ⟨0⟩ (sick := false)
  let (gMs4, ms4Id) := olAddPerm gSp4 olMaxSpeedCreature ⟨0⟩ (sick := false)
  let gMsHand := addToHand gSp4 olMaxSpeedCreature ⟨0⟩
  let msHandObj := handCardNamed gMsHand ⟨0⟩ "Speed Outlast Test"
  let maxSpeedOk :=
    (olOutlastIdx? gMs3 (gMs3.object! ms3Id)).isNone &&
    !gMsHand.hasKeyword msHandObj (·.matchesTag (.param .outlast)) &&
    match olOutlastIdx? gMs4 (gMs4.object! ms4Id) with
    | some msIdx =>
      let gMsRes := Idle.settle (olActivateManaOnlyToStack gMs4 ⟨0⟩ ms4Id msIdx) 20
      (gMsRes.object! ms4Id).status.plusOnePlusOne == 1
    | none => false
  -- (iv) `Solved — Creatures you control have outlast {W}.` & `∞ — Outlast {W}`
  let (gSol0, solBearId) := olAddPerm (addPermanent (olEveryColor olMain ⟨0⟩ 4) olSolvedCase ⟨0⟩ ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let solCaseId := (namedPermanent gSol0 "Case of the Enduring Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCaseId)
  let solvedOk :=
    (olOutlastIdx? gSol0 (gSol0.object! solBearId)).isNone &&
    match olOutlastIdx? gSol1 (gSol1.object! solBearId) with
    | some sIdx =>
      let gSolRes := Idle.settle (olActivateManaOnlyToStack gSol1 ⟨0⟩ solBearId sIdx) 20
      (gSolRes.object! solBearId).status.plusOnePlusOne == 1
    | none => false
  let (gInf0, infId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olInfinityCreature ⟨0⟩ (sick := false)
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (olOutlastIdx? gInf0 (gInf0.object! infId)).isNone &&
    match olOutlastIdx? gInf1 (gInf1.object! infId) with
    | some iIdx =>
      let gInfRes := Idle.settle (olActivateManaOnlyToStack gInf1 ⟨0⟩ infId iIdx) 20
      (gInfRes.object! infId).status.plusOnePlusOne == 1
    | none => false
  -- (v) `Backup 1` grants `Outlast {W}` to target creature until end of turn, and target can activate it!
  let (gBk0, bkBearId) := olAddPerm (addToHand (olEveryColor olMain ⟨0⟩ 8) olBackupCreature ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let bkCardId := (handCardNamed gBk0 ⟨0⟩ "Outlast Mentor Test").id
  let gBkCast := mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let gBkEtb := mustApply (mustApply gBkCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkTarget :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBearId))) 20
    | _ => Idle.settle gBkEtb 20
  let backupOk :=
    (gBkTarget.object! bkBearId).status.plusOnePlusOne == 1 &&
    match olOutlastIdx? gBkTarget (gBkTarget.object! bkBearId) with
    | some bIdx =>
      let gBkRes := Idle.settle (olActivateManaOnlyToStack gBkTarget ⟨0⟩ bkBearId bIdx) 20
      (gBkRes.object! bkBearId).status.plusOnePlusOne == 2
    | none => false
  -- (vi) `copyActivatedFrom` (*Necrotic Ooze*): copies Outlast from a creature card in your graveyard!
  let (gOoze0, oozeId) := olAddPerm (addToGraveyard (olEveryColor olMain ⟨0⟩ 4) olPlainWhite ⟨0⟩)
    olNecroticOoze ⟨0⟩ (sick := false)
  let oozeOk :=
    match olOutlastIdx? gOoze0 (gOoze0.object! oozeId) with
    | some oIdx =>
      let gOozeRes := Idle.settle (olActivateManaOnlyToStack gOoze0 ⟨0⟩ oozeId oIdx) 20
      (gOozeRes.object! oozeId).status.tapped &&
      (gOozeRes.object! oozeId).status.plusOnePlusOne == 1
    | none => false
  staticGrantOk && emblemGrantOk && equipAuraTempOk && maxSpeedOk && solvedOk &&
    infinityOk && backupOk && oozeOk

-- 7c. Layer 6 removals, CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies,
-- `"with"`/`"without outlast"` predicates (battlefield & graveyard), & Morph face-down masking!
#guard
  -- (i) `loseAllAbilities` & selective `loseKeywords` (removing Outlast {W} keeps Outlast {1}{B}!)
  let (gAll0, allId) := olAddPerm (addPermanent olMain olStaticLoseAll ⟨0⟩ ⟨0⟩) olPlainWhite ⟨0⟩ (sick := false)
  let (gSel0, selId) := olAddPerm (addPermanent (olEveryColor olMain ⟨0⟩ 6) olStaticLoseOutlastW ⟨0⟩ ⟨0⟩)
    olDualDistinct ⟨0⟩ (sick := false)
  let selAbs := gSel0.activatedAbilitiesOf (gSel0.object! selId)
  let removalsOk :=
    (gAll0.activatedAbilitiesOf (gAll0.object! allId)).isEmpty &&
    selAbs.size == 1 &&
    selAbs[0]!.cost.manaCost == ManaCost.ofGenericAndColor 1 .black &&
    (let gSelRes := Idle.settle (olActivateManaOnlyToStack gSel0 ⟨0⟩ selId 0) 20
     (gSelRes.object! selId).status.plusOnePlusOne == 1)
  -- (ii) CR 613.7a timestamps: lose Outlast {W} THEN grant Outlast {W} -> has it; grant THEN lose -> loses it!
  let (gTsA, tsAId) := olAddPerm (addPermanent (addPermanent olMain olStaticLoseOutlastW ⟨0⟩ ⟨0⟩) olStaticGrant ⟨0⟩ ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let (gTsB, tsBId) := olAddPerm (addPermanent (addPermanent olMain olStaticGrant ⟨0⟩ ⟨0⟩) olStaticLoseOutlastW ⟨0⟩ ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let timestampsOk :=
    (olOutlastIdx? gTsA (gTsA.object! tsAId)).isSome &&
    (olOutlastIdx? gTsB (gTsB.object! tsBId)).isNone
  -- (iii) CR 101.2 `cantHaveKeywords`: suppresses opponent's Outlast {W} (even granted later), keeps Outlast {1}{B}!
  let (gCh0, chId) := olAddPerm (addPermanent (addPermanent olMain olCantHaveOutlastW ⟨1⟩ ⟨1⟩) olStaticGrant ⟨0⟩ ⟨0⟩)
    olDualDistinct ⟨0⟩ (sick := false)
  let chAbs := gCh0.activatedAbilitiesOf (gCh0.object! chId)
  let cantHaveOk :=
    chAbs.size == 1 &&
    chAbs[0]!.cost.manaCost == ManaCost.ofGenericAndColor 1 .black
  -- (iv) CR 613.8 Layer 6 dependency: `Creatures you control with outlast have vigilance` sees
  -- `Creatures you control have outlast {W}` regardless of entry order!
  let (gDepA, depAId) := olAddPerm (addPermanent (addPermanent olMain olPredDepVigilance ⟨0⟩ ⟨0⟩) olStaticGrant ⟨0⟩ ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let (gDepB, depBId) := olAddPerm (addPermanent (addPermanent olMain olStaticGrant ⟨0⟩ ⟨0⟩) olPredDepVigilance ⟨0⟩ ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let depOk :=
    gDepA.hasVigilance (gDepA.object! depAId) &&
    gDepB.hasVigilance (gDepB.object! depBId)
  -- (v) `with` / `without outlast` predicates (battlefield & graveyard) + `Strip Outlast Test`
  let gPred0 := addPermanent (addPermanent (addPermanent (addPermanent (olEveryColor olMain ⟨0⟩ 6)
    olPredBuff ⟨0⟩ ⟨0⟩) olWithoutCantBlock ⟨0⟩ ⟨0⟩) olPlainWhite ⟨1⟩ ⟨1⟩) olVanillaBear ⟨1⟩ ⟨1⟩
  let predSq := namedPermanent gPred0 "Outlast Squire Test"
  let predBear := namedPermanent gPred0 "Vanilla Bear Outlast Test"
  let predBeforeOk :=
    gPred0.power predSq == 3 &&
    gPred0.power predBear == 2 &&
    gPred0.mayDeclareAsBlocker predSq &&
    !gPred0.mayDeclareAsBlocker predBear
  let gPredHand := addToHand gPred0 olLoseOutlastWSpell ⟨0⟩
  let stripId := (handCardNamed gPredHand ⟨0⟩ "Strip Outlast Test").id
  let gPredAfter := Idle.settle (mustApply (proposeTargeted gPredHand ⟨0⟩ stripId (.permanent predSq.id)) ⟨0⟩ .pay) 20
  let predAfterOk :=
    gPredAfter.power (gPredAfter.object! predSq.id) == 2 &&
    !gPredAfter.mayDeclareAsBlocker (gPredAfter.object! predSq.id)
  let gGy := addToGraveyard olMain olPlainWhite ⟨0⟩
  let gyObj := gGy.object! (gGy.player ⟨0⟩).graveyard[0]!
  let gyPredOk := gGy.hasKeyword gyObj (·.matchesTag (.param .outlast))
  -- (vi) Morph face-down masking (CR 708.2a / 708.8): no Outlast while face down; gains Outlast once turned face up!
  let gM0 := addToHand (olEveryColor olMain ⟨0⟩ 8) olMorphOutlast ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Masked Outlast Test").id
  let gMRes := Idle.settle
    (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 20
  let mPerm := gMRes.battlefield.find? (fun o => o.status.faceDown && gMRes.controlledBy o ⟨0⟩)
  let morphOk :=
    match mPerm with
    | some mp =>
      (olOutlastIdx? gMRes mp).isNone &&
      !gMRes.hasKeyword mp (·.matchesTag (.param .outlast)) &&
      (let gMNext := olEveryColor (olNextMainOf gMRes ⟨0⟩) ⟨0⟩ 6
       let gTurnUp := Idle.settle (mustApply (mustApply gMNext ⟨0⟩ (.activate mp.id 0)) ⟨0⟩ .pay) 20
       let upObj := gTurnUp.object! mp.id
       !upObj.status.faceDown &&
       gTurnUp.hasKeyword upObj (·.matchesTag (.param .outlast)) &&
       match olOutlastIdx? gTurnUp upObj with
       | some mIdx =>
         let gOutRes := Idle.settle (olActivateManaOnlyToStack gTurnUp ⟨0⟩ mp.id mIdx) 20
         (gOutRes.object! mp.id).status.plusOnePlusOne == 1
       | none => false)
    | none => false
  removalsOk && timestampsOk && cantHaveOk && depOk && predBeforeOk && predAfterOk && gyPredOk && morphOk

/-! ### 8. Multiplayer (3-Player FFA & Two-Headed Giant) & `Game.replayEvents` Determinism -/

#guard
  -- (i) 3-player FFA: active player activates Outlast -> priority passes around both opponents;
  -- if active player concedes while Outlast is on the stack (CR 800.4a), ability is removed cleanly!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let (g3p1, sq3Id) := olAddPerm (olEveryColor g3p0 ap3 4) olPlainWhite ap3 (sick := false)
  let idx3 := (olOutlastIdx? g3p1 (g3p1.object! sq3Id)).get!
  let g3pStack := olActivateManaOnlyToStack g3p1 ap3 sq3Id idx3
  let g3pDone := Idle.settle g3pStack 20
  let g3pConcede := Idle.settle (mustApply g3pStack ap3 .concede) 20
  let threePlayerOk :=
    g3pStack.stack.size == 1 &&
    (g3pDone.object! sq3Id).status.plusOnePlusOne == 1 &&
    !g3pConcede.over &&
    !g3pConcede.stillInGame ap3 &&
    g3pConcede.stack.isEmpty
  -- (ii) Two-Headed Giant (CR 810.5): per-head control & mana isolation
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let opp := (g2h0.livingOpponents p0)[0]!.id
  let (g2h1, p0CrId) := olAddPerm (olEveryColor g2h0 p0 4) olPlainWhite p0 (sick := false)
  let (g2h2, oppCrId) := olAddPerm (olEveryColor g2h1 opp 4) olPlainWhite opp (sick := false)
  let p0Idx := (olOutlastIdx? g2h2 (g2h2.object! p0CrId)).get!
  let oppIdx := (olOutlastIdx? g2h2 (g2h2.object! oppCrId)).get!
  -- Teammate cannot activate P0's creature even when holding priority; opposing team cannot activate during P0's turn
  let g2hMatePrio := mustApply g2h2 p0 .pass
  let g2hRes := Idle.settle (olActivateManaOnlyToStack g2h2 p0 p0CrId p0Idx) 20
  let twoHgOk :=
    !(g2hMatePrio.activateAbility mate p0CrId p0Idx).isOk &&
    !(g2h2.activateAbility opp oppCrId oppIdx).isOk &&
    (g2hRes.object! p0CrId).status.plusOnePlusOne == 1 &&
    (g2hRes.object! oppCrId).status.plusOnePlusOne == 0
  -- (iii) `Game.replayEvents` determinism across Outlast + non-commuting CR 616.1 choice + resolution
  let (gRep0, repId) := olAddPerm
    (addPermanent (addPermanent (olEveryColor olMain ⟨0⟩ 4) olHardenedScales ⟨0⟩ ⟨0⟩) olDoublingSeason ⟨0⟩ ⟨0⟩)
    olPlainWhite ⟨0⟩ (sick := false)
  let repIdx := (olOutlastIdx? gRep0 (gRep0.object! repId)).get!
  let gRepStack := olActivateManaOnlyToStack gRep0 ⟨0⟩ repId repIdx
  let gRepPaused := mustApply (mustApply gRepStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let gRepEnd :=
    match gRepPaused.pending with
    | .chooseReplacement p choices =>
      match choices.find? (·.kind == .extraPlusOneCounter) with
      | some scId => Idle.settle (mustApply gRepPaused p (.chooseReplacement scId)) 20
      | none => Idle.settle gRepPaused 20
    | _ => Idle.settle gRepPaused 20
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    (replayed.object! repId).status.plusOnePlusOne == 4 &&
    (replayed.object! repId).status.tapped
  threePlayerOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Outlast
end

/-! ## Consolidated from `Infinity.lean` -/

section
/-!
# `∞` (Infinity, CR 702.186) & Harness (CR 701.64)

End-to-end parser, `ToOracle` round-trip, and runtime gameplay tests covering
CR 702.186 (`702.186a–b`), CR 701.64 (`701.64a–b`), and official Gatherer
rulings 423, 455, and 671:
- `∞ — [Ability]` parses strictly as a static ability granting `[Ability]` while
  this permanent is harnessed (CR 702.186a–b), never as a printed keyword,
  activated ability, or triggered ability
- Off-battlefield and unharnessed battlefield permanents do not have the ability
  listed after `∞` (CR 702.186b / Ruling 671), while still possessing the `∞`
  static ability itself
- `∞ — [Keyword]` abilities: bare inline keywords, Ward, Equip, and Prowess
- `∞ — [Activated]` abilities: regular activated abilities, activated mana
  abilities with `ManaSolver` integration (CR 605.1a), Equip with cost
  reduction, and Exhaust
- `∞ — [Triggered]` abilities: *The Mind Stone* end-step trigger, cast triggers
  resolving after source removal (CR 113.7a), look-back dies triggers
  (CR 603.10a), state-triggered abilities (CR 603.8), and triggered mana
  abilities (CR 605.1b)
- `∞ — [Static]` abilities: Layer 7c buffs, Layer 6 peer keyword and Chromatic
  Lantern mana grants, Layer 6 `cantHaveKeywords` prohibitions, cost reductions,
  replacement effects, and player rules
- Explicit `"As long as this permanent is harnessed, it has ..."` wording
  canonicalizes to `∞ — [Ability]`, while non-grant harnessed statics remain
  distinct and round-trip cleanly
- CR 701.64a–b: Harness idempotence, persistence across control change, phasing,
  Layer 6 ability removal, and copy effects; CR 613.7a timestamps; reset on
  leaving the battlefield; and non-copiability (Rulings 423, 455)
-/

namespace Mtg.Engine.Tests.Infinity
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def infMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

private def infNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "infNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def infRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Harness `oid` by activating its index-0 `Harness` ability (or direct effect). -/
private def harnessViaEffect (g : Game) (p : PlayerId) (oid : ObjectId) : Game :=
  g.applyAbilityEffect p { body := .permanent (.setDesignation .this .harnessed true) } #[] (some oid)

/-! ### 1. Parser, Structural CR 702.186a AST & Canonical `ToOracle` Round-Trip -/

private def infKeywordCard : CardDef :=
  fromOracle [
    "Sky Stone", "{2}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Sky Stone.",
    "∞ — Flying, lifelink"
  ]

private def infKeywordExplicitCard : CardDef :=
  fromOracle [
    "Sky Stone", "{2}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Sky Stone.",
    "As long as Sky Stone is harnessed, it has flying and lifelink."
  ]

private def infWardCard : CardDef :=
  fromOracle [
    "Aegis Stone", "{2}", "Artifact",
    "{1}: Harness Aegis Stone.",
    "∞ — Ward {2}"
  ]

private def infEquipCard : CardDef :=
  fromOracle [
    "Blade Stone", "{2}", "Artifact — Equipment",
    "{1}: Harness Blade Stone.",
    "Equipped creature gets +2/+0.",
    "∞ — Equip {2}"
  ]

private def infProwessCard : CardDef :=
  fromOracle [
    "Spark Stone", "{2}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Spark Stone.",
    "∞ — Prowess"
  ]

private def infActivatedDrawCard : CardDef :=
  fromOracle [
    "Tome Stone", "{2}", "Artifact",
    "{1}: Harness Tome Stone.",
    "∞ — {1}: Draw a card."
  ]

private def infActivatedDrawExplicitCard : CardDef :=
  fromOracle [
    "Tome Stone", "{2}", "Artifact",
    "{1}: Harness Tome Stone.",
    "As long as Tome Stone is harnessed, it has \"{1}: Draw a card.\""
  ]

private def infActivatedManaCard : CardDef :=
  fromOracle [
    "Prism Stone", "{2}", "Artifact",
    "{1}: Harness Prism Stone.",
    "∞ — {T}: Add {W}."
  ]

private def infActivatedExhaustCard : CardDef :=
  fromOracle [
    "Surge Stone", "{2}", "Artifact",
    "{1}: Harness Surge Stone.",
    "∞ — Exhaust — {1}: Draw a card."
  ]

private def infActivatedEquipReductionCard : CardDef :=
  fromOracle [
    "Forge Stone", "{2}", "Artifact — Equipment",
    "{1}: Harness Forge Stone.",
    "Equipped creature gets +2/+2.",
    "∞ — Equip {3}. This ability costs {1} less to activate for each Equipment you control."
  ]

private def infTriggeredCastCard : CardDef :=
  fromOracle [
    "Echo Stone", "{2}", "Artifact",
    "{1}: Harness Echo Stone.",
    "∞ — Whenever you cast an instant or sorcery spell, draw a card."
  ]

private def infTriggeredCastExplicitCard : CardDef :=
  fromOracle [
    "Echo Stone", "{2}", "Artifact",
    "{1}: Harness Echo Stone.",
    "As long as Echo Stone is harnessed, it has \"Whenever you cast an instant or sorcery spell, draw a card.\""
  ]

private def infTriggeredDiesCard : CardDef :=
  fromOracle [
    "Legacy Stone", "{2}", "Artifact",
    "{1}: Harness Legacy Stone.",
    "∞ — When Legacy Stone dies, draw two cards."
  ]

private def infStateTriggerCard : CardDef :=
  fromOracle [
    "Fragile Stone", "{2}", "Artifact",
    "{1}: Harness Fragile Stone.",
    "∞ — When you control no creatures, sacrifice Fragile Stone."
  ]

private def infStateCounterCard : CardDef :=
  fromOracle [
    "Charged Stone", "{2}", "Artifact",
    "{1}: Harness Charged Stone.",
    "∞ — When there are two or more charge counters on this artifact, exile it."
  ]

private def infTriggeredManaCard : CardDef :=
  fromOracle [
    "Bloom Stone", "{2}", "Artifact",
    "{1}: Harness Bloom Stone.",
    "∞ — Whenever you tap a land for mana, add an additional {G}."
  ]

private def infStaticLordCard : CardDef :=
  fromOracle [
    "Banner Stone", "{2}", "Artifact",
    "{1}: Harness Banner Stone.",
    "∞ — Creatures you control get +1/+1."
  ]

private def infStaticLordExplicitCard : CardDef :=
  fromOracle [
    "Banner Stone", "{2}", "Artifact",
    "{1}: Harness Banner Stone.",
    "As long as Banner Stone is harnessed, it has \"Creatures you control get +1/+1.\""
  ]

private def infStaticPeerFlyCard : CardDef :=
  fromOracle [
    "Gale Stone", "{2}", "Artifact",
    "{1}: Harness Gale Stone.",
    "∞ — Creatures you control have flying."
  ]

private def infStaticLanternCard : CardDef :=
  fromOracle [
    "Rainbow Stone", "{2}", "Artifact",
    "{1}: Harness Rainbow Stone.",
    "∞ — Lands you control have \"{T}: Add one mana of any color.\""
  ]

private def infStaticCostCard : CardDef :=
  fromOracle [
    "Focus Stone", "{2}", "Artifact",
    "{1}: Harness Focus Stone.",
    "∞ — Instant and sorcery spells you cast cost {1} less to cast."
  ]

private def infStaticReplCard : CardDef :=
  fromOracle [
    "Vitality Stone", "{2}", "Artifact",
    "{1}: Harness Vitality Stone.",
    "∞ — If you would gain life, you gain twice that much life instead."
  ]

private def infStaticPlayerHexproofCard : CardDef :=
  fromOracle [
    "Sanctuary Stone", "{2}", "Artifact",
    "{1}: Harness Sanctuary Stone.",
    "∞ — You have hexproof."
  ]

private def infStaticCantHaveHexproofCard : CardDef :=
  fromOracle [
    "Beacon Stone", "{2}", "Artifact",
    "{1}: Harness Beacon Stone.",
    "∞ — Creatures your opponents control can't have hexproof."
  ]

private def infNonGrantHarnessStaticCard : CardDef :=
  fromOracle [
    "Golem Stone", "{2}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Golem Stone.",
    "As long as Golem Stone is harnessed, it gets +2/+2."
  ]

private def infModalActivatedCard : CardDef :=
  fromOracle [
    "Oracle Stone", "{2}", "Artifact",
    "{1}: Harness Oracle Stone.",
    "∞ — {T}: Choose one —",
    "• Draw a card.",
    "• You gain 2 life."
  ]

private def infQuotedGrantEquipCard : CardDef :=
  fromOracle [
    "Infinity Harness", "{2}", "Artifact — Equipment",
    "Equipped creature has \"∞ — Flying.\"",
    "Equip {1}"
  ]

private def infQuotedCantHaveEquipCard : CardDef :=
  fromOracle [
    "Beacon Harness", "{2}", "Artifact — Equipment",
    "Equipped creature has \"∞ — Creatures your opponents control can't have hexproof.\"",
    "Equip {1}"
  ]

private def infManaSpentPrintedCard : CardDef :=
  fromOracle [
    "Wellspring Stone", "{2}", "Artifact",
    "{1}: Harness Wellspring Stone.",
    "∞ — {T}: Add {G}. When that mana is spent to cast a spell, draw a card."
  ]

private def infQuotedManaSpentEquipCard : CardDef :=
  fromOracle [
    "Wellspring Harness", "{2}", "Artifact — Equipment",
    "Equipped creature has \"∞ — {T}: Add {G}. When that mana is spent to cast a spell, draw a card.\"",
    "Equip {1}"
  ]

private def infQuotedAncestryEquipCard : CardDef :=
  fromOracle [
    "Ancestry Harness", "{2}", "Artifact — Equipment",
    "Equipped creature has \"∞ — {T}: Add one mana of any color in your commander's color identity. When that mana is spent to cast a creature spell that shares a creature type with your commander, scry 1.\"",
    "Equip {1}"
  ]

private def infModalTriggeredCard : CardDef :=
  fromOracle [
    "Prophet Stone", "{2}", "Artifact",
    "{1}: Harness Prophet Stone.",
    "∞ — At the beginning of your end step, choose one —",
    "• Draw a card.",
    "• You gain 2 life."
  ]

private def infCompoundHarnessExplicitCard : CardDef :=
  fromOracle [
    "Dual Stone", "{2}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Dual Stone.",
    "As long as Dual Stone is harnessed, it has flying and \"{1}: Draw a card.\""
  ]

-- Structural CR 702.186a checks: `∞ — [Ability]` lives strictly on `staticAbilities`, never on
-- `keywords`, `activatedAbilities`, or `triggeredAbilities`; direct activated/triggered parsers reject `∞ —`.
#guard
  theMindStone.triggeredAbilities.isEmpty &&
    theMindStone.staticAbilities.size == 1 &&
    infRoundtripOk theMindStone &&
    theMindStone.renderFullOracle.contains "∞ — At the beginning of your end step," &&
    infKeywordCard.keywords.isEmpty && infKeywordCard.staticAbilities.size == 1 &&
    infWardCard.keywords.isEmpty && infWardCard.staticAbilities.size == 1 &&
    infEquipCard.keywords.isEmpty && infEquipCard.activatedAbilities.size == 1 &&
    infProwessCard.keywords.isEmpty && infProwessCard.staticAbilities.size == 1 &&
    infActivatedDrawCard.activatedAbilities.size == 1 && infActivatedDrawCard.staticAbilities.size == 1 &&
    infActivatedManaCard.activatedAbilities.size == 1 && infActivatedManaCard.staticAbilities.size == 1 &&
    infActivatedExhaustCard.activatedAbilities.size == 1 && infActivatedExhaustCard.staticAbilities.size == 1 &&
    infActivatedEquipReductionCard.activatedAbilities.size == 1 &&
    infTriggeredCastCard.triggeredAbilities.isEmpty && infTriggeredCastCard.staticAbilities.size == 1 &&
    infTriggeredDiesCard.triggeredAbilities.isEmpty && infTriggeredDiesCard.staticAbilities.size == 1 &&
    infStateTriggerCard.triggeredAbilities.isEmpty && infStateTriggerCard.staticAbilities.size == 1 &&
    infTriggeredManaCard.triggeredAbilities.isEmpty && infTriggeredManaCard.staticAbilities.size == 1 &&
    infStaticLordCard.staticAbilities.size == 1 &&
    infStaticPeerFlyCard.staticAbilities.size == 1 &&
    infStaticLanternCard.staticAbilities.size == 1 &&
    infStaticCostCard.staticAbilities.size == 1 &&
    infStaticReplCard.staticAbilities.size == 1 &&
    infStaticPlayerHexproofCard.staticAbilities.size == 1 &&
    infStaticCantHaveHexproofCard.staticAbilities.size == 1 &&
    infManaSpentPrintedCard.staticAbilities.size == 1 &&
    infManaSpentPrintedCard.activatedAbilities.size == 1 &&
    infManaSpentPrintedCard.triggeredAbilities.isEmpty &&
    (Parser.parseActivatedAbilityComp "∞ — {T}: Draw a card.").isNone &&
    (Parser.parseTriggeredAbilityComp "∞ — At the beginning of your end step, draw a card.").isNone

-- Canonical `ToOracle` round-trip across all `∞ —` forms and explicit CR 702.186b equivalence.
#guard infRoundtripOk infKeywordCard
#guard infRoundtripOk infWardCard
#guard infRoundtripOk infEquipCard
#guard infRoundtripOk infProwessCard
#guard infRoundtripOk infActivatedDrawCard
#guard infRoundtripOk infActivatedManaCard
#guard infRoundtripOk infActivatedExhaustCard
#guard infRoundtripOk infActivatedEquipReductionCard
#guard infRoundtripOk infTriggeredCastCard
#guard infRoundtripOk infTriggeredDiesCard
#guard infRoundtripOk infStateCounterCard
#guard infRoundtripOk infTriggeredManaCard
#guard infRoundtripOk infStaticLordCard
#guard infRoundtripOk infStaticPeerFlyCard
#guard infRoundtripOk infStaticLanternCard
#guard infRoundtripOk infStaticCostCard
#guard infRoundtripOk infStaticReplCard
#guard infRoundtripOk infStaticPlayerHexproofCard
#guard infRoundtripOk infStaticCantHaveHexproofCard
#guard infRoundtripOk infNonGrantHarnessStaticCard
#guard infRoundtripOk infModalActivatedCard
#guard infRoundtripOk infModalTriggeredCard
#guard infRoundtripOk infCompoundHarnessExplicitCard
#guard infRoundtripOk infQuotedGrantEquipCard
#guard infRoundtripOk infQuotedCantHaveEquipCard
#guard infRoundtripOk infManaSpentPrintedCard
#guard infManaSpentPrintedCard.renderFullOracle.contains
  "∞ — {T}: Add {G}. When that mana is spent to cast a spell, draw a card."
#guard infRoundtripOk infQuotedManaSpentEquipCard
#guard infQuotedManaSpentEquipCard.renderFullOracle.contains
  "Equipped creature has \"∞ — {T}: Add {G}. When that mana is spent to cast a spell, draw a card.\""
#guard infRoundtripOk infQuotedAncestryEquipCard
#guard infKeywordExplicitCard == infKeywordCard
#guard infActivatedDrawExplicitCard == infActivatedDrawCard
#guard infTriggeredCastExplicitCard == infTriggeredCastCard
#guard infStaticLordExplicitCard == infStaticLordCard
#guard infNonGrantHarnessStaticCard.renderFullOracle.contains "As long as this permanent is harnessed, this creature gets +2/+2."

/-! ### 2. CR 702.186b & Ruling 671: No Granted Ability While Unharnessed or Off Battlefield -/

#guard
  let gBf := addPermanent infMain theMindStone ⟨0⟩ ⟨0⟩
  let bfStone := namedPermanent gBf "The Mind Stone"
  let gHand := addToHand infMain theMindStone ⟨0⟩
  let handStone := handCardNamed gHand ⟨0⟩ "The Mind Stone"
  let gGy := addToGraveyard infMain theMindStone ⟨0⟩
  let gyStone := namedGraveyardCard gGy ⟨0⟩ "The Mind Stone"
  let (gEx, exStone) := infMain.allocObject theMindStone ⟨0⟩ .exile none
  let (gStk, stkStone) := infMain.allocObject theMindStone ⟨0⟩ .stack (some ⟨0⟩)
  -- Off-battlefield and unharnessed battlefield Mind Stone does not have its ∞ trigger (Ruling 671).
  let noTrigUnharnessed := (gBf.triggeredAbilities bfStone).isEmpty
  let noTrigOffBf :=
    (gHand.triggeredAbilities handStone).isEmpty &&
    (gGy.triggeredAbilities gyStone).isEmpty &&
    (gEx.triggeredAbilities exStone).isEmpty &&
    (gStk.triggeredAbilities stkStone).isEmpty
  -- Once harnessed on the battlefield, it gains its ∞ trigger.
  let gHar := harnessViaEffect gBf ⟨0⟩ bfStone.id
  let hasTrigHarnessed := (gHar.triggeredAbilities (gHar.object! bfStone.id)).size == 1
  -- Same check for keyword/activated ∞ cards off the battlefield, plus `noAbilities` = false (it has the ∞ static!).
  let gKwHand := addToHand infMain infKeywordCard ⟨0⟩
  let kwHand := handCardNamed gKwHand ⟨0⟩ "Sky Stone"
  let gKwBf := addPermanent infMain infKeywordCard ⟨0⟩ ⟨0⟩
  let kwBf := namedPermanent gKwBf "Sky Stone"
  let kwOffBfAndNoAb :=
    !gKwHand.hasFlying kwHand && !gKwBf.hasFlying kwBf && !gKwBf.objectHasNoAbilities kwBf
  noTrigUnharnessed && noTrigOffBf && hasTrigHarnessed && kwOffBfAndNoAb

/-! ### 3. CR 702.186b: `∞ — [Keyword]` Abilities (Flying/Lifelink, Ward, Equip, Prowess) -/

#guard
  -- (a) Flying & lifelink (checked in real combat declaration!)
  let g0 := addPermanent (addPermanent infMain infKeywordCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let sid := (namedPermanent g0 "Sky Stone").id
  let bid := (namedPermanent g0 "Grizzly Bears").id
  let gAtkU := mustApply (skipToPending g0 .declareAttackers 20) ⟨0⟩ (.declareAttackers #[sid])
  let unharNoKw := !g0.hasFlying (g0.object! sid) && !g0.hasLifelink (g0.object! sid) &&
    gAtkU.canBlock (gAtkU.object! bid) (gAtkU.object! sid)
  let gH := harnessViaEffect g0 ⟨0⟩ sid
  let gAtkH := mustApply (skipToPending gH .declareAttackers 20) ⟨0⟩ (.declareAttackers #[sid])
  let harHasKw := gH.hasFlying (gH.object! sid) && gH.hasLifelink (gH.object! sid) &&
    !gAtkH.canBlock (gAtkH.object! bid) (gAtkH.object! sid)
  -- (b) Ward {2}
  let gW0 := addPermanent infMain infWardCard ⟨0⟩ ⟨0⟩
  let wid := (namedPermanent gW0 "Aegis Stone").id
  let unharNoWard := (gW0.wardCostsOn (gW0.object! wid)).isEmpty
  let gWH := harnessViaEffect gW0 ⟨0⟩ wid
  let harHasWard := (gWH.wardCostsOn (gWH.object! wid)).size == 1
  -- (c) Equip {2}
  let gE0 := withWhiteMana (addPermanent (addPermanent infMain infEquipCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let eid := (namedPermanent gE0 "Blade Stone").id
  let eBear := (namedPermanent gE0 "Grizzly Bears").id
  let unharNoEquip := (gE0.activatedAbilitiesOf (gE0.object! eid)).size == 1
  let gEH := harnessViaEffect gE0 ⟨0⟩ eid
  let harHasEquip := (gEH.activatedAbilitiesOf (gEH.object! eid)).size == 2
  let gEq := mustApply (mustApply gEH ⟨0⟩ (.activate eid 1)) ⟨0⟩ (.target (.permanent eBear))
  let gEq := Idle.settle (mustApply gEq ⟨0⟩ .pay) 20
  let equippedAfterHarness := (gEq.object! eid).attachedTo == some eBear &&
    gEq.power (gEq.object! eBear) == 4
  -- (d) Prowess
  let ping := fromOracle ["Tiny Spark", "{U}", "Instant", "You gain 1 life."]
  let gP0 := addToHand (withBlueMana (addPermanent infMain infProwessCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) ping ⟨0⟩
  let pid := (namedPermanent gP0 "Spark Stone").id
  let gPU := Idle.settle (mustApply (mustApply gP0 ⟨0⟩ (.cast (handCardNamed gP0 ⟨0⟩ "Tiny Spark").id)) ⟨0⟩ .pay) 20
  let unharNoProwess := gPU.power (gPU.object! pid) == 2
  let gPH := harnessViaEffect gP0 ⟨0⟩ pid
  let gPH := Idle.settle (mustApply (mustApply gPH ⟨0⟩ (.cast (handCardNamed gPH ⟨0⟩ "Tiny Spark").id)) ⟨0⟩ .pay) 20
  let harProwessPumps := gPH.power (gPH.object! pid) == 3 && gPH.toughness (gPH.object! pid) == 3
  unharNoKw && harHasKw && unharNoWard && harHasWard &&
    unharNoEquip && harHasEquip && equippedAfterHarness &&
    unharNoProwess && harProwessPumps

/-! ### 4. CR 702.186b: `∞ — [Activated]` Abilities (Regular, Mana + `ManaSolver`, Exhaust) -/

#guard
  -- (a) Regular activated ability `{1}: Draw a card.`
  let g0 := withWhiteMana (addPermanent infMain infActivatedDrawCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let tid := (namedPermanent g0 "Tome Stone").id
  let unharNoAct := (g0.activatedAbilitiesOf (g0.object! tid)).size == 1 &&
    !(g0.applyAction ⟨0⟩ (.activate tid 1)).isOk
  -- Activate index 0 (`{1}: Harness Tome Stone.`) through normal gameplay!
  let gH := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate tid 0)) ⟨0⟩ .pay) 20
  let handBefore := (gH.player ⟨0⟩).hand.size
  let gDraw := Idle.settle (mustApply (mustApply gH ⟨0⟩ (.activate tid 1)) ⟨0⟩ .pay) 20
  let harActDrew := (gH.object! tid).status.harnessed &&
    (gH.activatedAbilitiesOf (gH.object! tid)).size == 2 &&
    (gDraw.player ⟨0⟩).hand.size == handBefore + 1
  -- (b) Activated mana ability (`∞ — {T}: Add {W}.`) + `ManaSolver`
  let whiteSpell := fromOracle ["White Gleam", "{W}", "Instant", "You gain 1 life."]
  let gM0 := addToHand (addPermanent infMain infActivatedManaCard ⟨0⟩ ⟨0⟩) whiteSpell ⟨0⟩
  let mid := (namedPermanent gM0 "Prism Stone").id
  let spId := (handCardNamed gM0 ⟨0⟩ "White Gleam").id
  let sp0 := gM0.object! spId
  let unharNoMana := (gM0.manaAbilityDefs (gM0.object! mid)).isEmpty &&
    !gM0.canPaySpellCostFromSources ⟨0⟩ sp0 (gM0.playManaCost sp0 sp0.printed)
  let gMH := harnessViaEffect gM0 ⟨0⟩ mid
  let spH := gMH.object! spId
  let harSolverReady := gMH.canPaySpellCostFromSources ⟨0⟩ spH (gMH.playManaCost spH spH.printed)
  let gMTap := mustApply gMH ⟨0⟩ (.activateManaAbility mid 0 #[.colored .white])
  let harManaStackless := gMTap.stack.isEmpty && (gMTap.player ⟨0⟩).manaPool.white == 1
  let lifeBefore := (gMTap.player ⟨0⟩).life
  let gMCast := Idle.settle (mustApply (mustApply gMTap ⟨0⟩ (.cast spId)) ⟨0⟩ .pay) 20
  let harCastOk := (gMCast.player ⟨0⟩).life == lifeBefore + 1 && (gMCast.object! mid).status.tapped
  -- (c) `∞ — Exhaust — {1}: Draw a card.`
  let gX0 := withWhiteMana (addPermanent infMain infActivatedExhaustCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let xid := (namedPermanent gX0 "Surge Stone").id
  let unharNoExh := !(gX0.applyAction ⟨0⟩ (.activate xid 1)).isOk
  let gXH := harnessViaEffect gX0 ⟨0⟩ xid
  let xHand0 := (gXH.player ⟨0⟩).hand.size
  let gX1 := Idle.settle (mustApply (mustApply gXH ⟨0⟩ (.activate xid 1)) ⟨0⟩ .pay) 20
  let exhOnceOk := (gX1.player ⟨0⟩).hand.size == xHand0 + 1
  let exhTwiceBlocked := !(gX1.applyAction ⟨0⟩ (.activate xid 1)).isOk
  unharNoAct && harActDrew && unharNoMana && harSolverReady && harManaStackless && harCastOk &&
    unharNoExh && exhOnceOk && exhTwiceBlocked

/-! ### 5. CR 702.186b: `∞ — [Triggered]` Abilities (Mind Stone, Destroy-in-Response, LKI Dies, State, Mana) -/

#guard
  let ping := fromOracle ["Quick Note", "{U}", "Instant", "You gain 1 life."]
  let shatter := fromOracle ["Shatter Test", "{R}", "Instant", "Destroy target artifact."]
  let doom := fromOracle ["Doom Test", "{B}", "Instant", "Destroy target creature."]
  -- (a) The Mind Stone end-step trigger via real `{5}{W}, {T}: Harness The Mind Stone.` activation
  let gMS0 := withWhiteMana (addPermanent (addPermanent infMain theMindStone ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let msId := (namedPermanent gMS0 "The Mind Stone").id
  let gMSEndU := skipTo gMS0 .end 40
  let msUnharNoTrig := gMSEndU.stack.isEmpty && gMSEndU.pending == .none
  let gMSHar := Idle.settle (mustApply (mustApply gMS0 ⟨0⟩ (.activate msId 1)) ⟨0⟩ .pay) 20
  let gMSEndH := skipTo gMSHar .end 40
  let msHarPrompted := (gMSHar.object! msId).status.harnessed && gMSEndH.stack.size == 1 &&
    (Idle.settle gMSEndH 20).log.any (fun s => mentions s "exiled, then returned")
  -- (b) Cast trigger + destroying harnessed permanent in response still resolves (CR 113.7a)
  let gC0 := addToHand (withBlueMana (addPermanent infMain infTriggeredCastCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) ping ⟨0⟩
  let cid := (namedPermanent gC0 "Echo Stone").id
  let gCU := mustApply (mustApply gC0 ⟨0⟩ (.cast (handCardNamed gC0 ⟨0⟩ "Quick Note").id)) ⟨0⟩ .pay
  let castUnharNoTrig := gCU.stack.size == 1
  let gCH := addToHand (withRedMana (harnessViaEffect gC0 ⟨0⟩ cid) ⟨1⟩ 2) shatter ⟨1⟩
  let cHand0 := (gCH.player ⟨0⟩).hand.size
  let gCHCast := mustApply (mustApply gCH ⟨0⟩ (.cast (handCardNamed gCH ⟨0⟩ "Quick Note").id)) ⟨0⟩ .pay
  let castHarTrigOnStack := gCHCast.stack.size == 2
  let gCHPass := mustApply gCHCast ⟨0⟩ .pass
  let gCHResp := proposeTargeted gCHPass ⟨1⟩ (handCardNamed gCHPass ⟨1⟩ "Shatter Test").id (.permanent cid)
  let gCHResp := Idle.settle (mustApply gCHResp ⟨1⟩ .pay) 20
  let castStillResolved := !onBattlefield gCHResp "Echo Stone" &&
    (gCHResp.player ⟨0⟩).hand.size == cHand0 - 1 + 1
  -- (c) CR 603.10a look-back dies trigger: unharnessed dies -> no draw; harnessed dies -> draws 2!
  let gDU := addToHand (withRedMana (addPermanent infMain infTriggeredDiesCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) shatter ⟨0⟩
  let duId := (namedPermanent gDU "Legacy Stone").id
  let duHand := (gDU.player ⟨0⟩).hand.size
  let gDU := Idle.settle (mustApply (proposeTargeted gDU ⟨0⟩ (handCardNamed gDU ⟨0⟩ "Shatter Test").id (.permanent duId)) ⟨0⟩ .pay) 20
  let diesUnharNoDraw := !onBattlefield gDU "Legacy Stone" && (gDU.player ⟨0⟩).hand.size == duHand - 1
  let gDH := addToHand (withRedMana (addPermanent infMain infTriggeredDiesCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) shatter ⟨0⟩
  let dhId := (namedPermanent gDH "Legacy Stone").id
  let gDH := harnessViaEffect gDH ⟨0⟩ dhId
  let dhHand := (gDH.player ⟨0⟩).hand.size
  let gDH := Idle.settle (mustApply (proposeTargeted gDH ⟨0⟩ (handCardNamed gDH ⟨0⟩ "Shatter Test").id (.permanent dhId)) ⟨0⟩ .pay) 20
  let diesHarDrewTwo := !onBattlefield gDH "Legacy Stone" && (gDH.player ⟨0⟩).hand.size == dhHand - 1 + 2
  -- (d) CR 603.8 state trigger: unharnessed w/ no creatures stays; harnessed w/ no creatures sacrifices itself!
  let gStU := Idle.settle (addPermanent infMain infStateTriggerCard ⟨0⟩ ⟨0⟩) 10
  let stUnharStays := onBattlefield gStU "Fragile Stone"
  let gStH := addPermanent (addPermanent infMain infStateTriggerCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gStH := harnessViaEffect gStH ⟨0⟩ (namedPermanent gStH "Fragile Stone").id
  let gStH := addToHand (withBlackMana gStH ⟨0⟩ 2) doom ⟨0⟩
  let stStaysWithBear := onBattlefield gStH "Fragile Stone"
  let gStH := Idle.settle (mustApply (proposeTargeted gStH ⟨0⟩ (handCardNamed gStH ⟨0⟩ "Doom Test").id
    (.permanent (namedPermanent gStH "Grizzly Bears").id)) ⟨0⟩ .pay) 20
  let stFiresNoCreatures := !onBattlefield gStH "Fragile Stone"
  -- (e) CR 605.1b triggered mana ability + `ManaSolver`
  let twoGreen := fromOracle ["Double Leaf", "{G}{G}", "Instant", "You gain 2 life."]
  let gTM0 := addToHand (addForests (addPermanent infMain infTriggeredManaCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) twoGreen ⟨0⟩
  let fid := (namedPermanent gTM0 "Forest").id
  let bsid := (namedPermanent gTM0 "Bloom Stone").id
  let spId := (handCardNamed gTM0 ⟨0⟩ "Double Leaf").id
  let gTMU := mustApply gTM0 ⟨0⟩ (.tapForMana fid (.colored .green))
  let tmUnharOneG := gTMU.stack.isEmpty && (gTMU.player ⟨0⟩).manaPool.green == 1 &&
    !gTM0.canPaySpellCostFromSources ⟨0⟩ (gTM0.object! spId) (gTM0.playManaCost (gTM0.object! spId) (gTM0.object! spId).printed)
  let gTMH := harnessViaEffect gTM0 ⟨0⟩ bsid
  let tmHarSolverOk := gTMH.canPaySpellCostFromSources ⟨0⟩ (gTMH.object! spId)
    (gTMH.playManaCost (gTMH.object! spId) (gTMH.object! spId).printed)
  let gTMHTap := mustApply gTMH ⟨0⟩ (.tapForMana fid (.colored .green))
  let tmHarTwoG := gTMHTap.stack.isEmpty && (gTMHTap.player ⟨0⟩).manaPool.green == 2
  msUnharNoTrig && msHarPrompted && castUnharNoTrig && castHarTrigOnStack && castStillResolved &&
    diesUnharNoDraw && diesHarDrewTwo && stUnharStays && stStaysWithBear && stFiresNoCreatures &&
    tmUnharOneG && tmHarSolverOk && tmHarTwoG

/-! ### 6. CR 702.186b: `∞ — [Static]` Abilities (Layers 6/7, Cost Mod, Replacement, Player & Game Rules) -/

#guard
  -- (a) Layer 7c buff (`∞ — Creatures you control get +1/+1.`)
  let gL0 := addPermanent (addPermanent infMain infStaticLordCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let lBear := (namedPermanent gL0 "Grizzly Bears").id
  let lUnhar := gL0.power (gL0.object! lBear) == 2 && gL0.toughness (gL0.object! lBear) == 2
  let gLH := harnessViaEffect gL0 ⟨0⟩ (namedPermanent gL0 "Banner Stone").id
  let lHar := gLH.power (gLH.object! lBear) == 3 && gLH.toughness (gLH.object! lBear) == 3
  -- (b) Layer 6 peer keyword grant (`∞ — Creatures you control have flying.`)
  let gF0 := addPermanent (addPermanent infMain infStaticPeerFlyCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let fBear := (namedPermanent gF0 "Grizzly Bears").id
  let fUnhar := !gF0.hasFlying (gF0.object! fBear)
  let gFH := harnessViaEffect gF0 ⟨0⟩ (namedPermanent gF0 "Gale Stone").id
  let fHar := gFH.hasFlying (gFH.object! fBear)
  -- (c) Layer 6 peer Chromatic Lantern (`∞ — Lands you control have "{T}: Add one mana of any color."`)
  let gLan0 := addForests (addPermanent infMain infStaticLanternCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let lanF := (namedPermanent gLan0 "Forest").id
  let lanUnhar := !gLan0.landHasLanternGrant (gLan0.object! lanF) &&
    !(gLan0.manaAbilitiesOf (gLan0.object! lanF)).contains (.colored .blue)
  let gLanH := harnessViaEffect gLan0 ⟨0⟩ (namedPermanent gLan0 "Rainbow Stone").id
  let lanHar := gLanH.landHasLanternGrant (gLanH.object! lanF) &&
    (gLanH.manaAbilitiesOf (gLanH.object! lanF)).contains (.colored .blue)
  -- (d) Cost reduction (`∞ — Instant and sorcery spells you cast cost {1} less to cast.`)
  let redSpell := fromOracle ["Arcane Spark", "{1}{R}", "Instant", "You gain 1 life."]
  let gCost0 := addToHand (withRedMana (addPermanent infMain infStaticCostCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) redSpell ⟨0⟩
  let cSpId := (handCardNamed gCost0 ⟨0⟩ "Arcane Spark").id
  let costUnhar := !gCost0.canPaySpellCostFromSources ⟨0⟩ (gCost0.object! cSpId)
    (gCost0.playManaCost (gCost0.object! cSpId) (gCost0.object! cSpId).printed)
  let gCostH := harnessViaEffect gCost0 ⟨0⟩ (namedPermanent gCost0 "Focus Stone").id
  let costHar := gCostH.canPaySpellCostFromSources ⟨0⟩ (gCostH.object! cSpId)
    (gCostH.playManaCost (gCostH.object! cSpId) (gCostH.object! cSpId).printed)
  -- (e) Replacement effect (`∞ — If you would gain life, you gain twice that much life instead.`)
  let heal := fromOracle ["Heal Test", "{W}", "Instant", "You gain 2 life."]
  let gR0 := addToHand (withWhiteMana (addPermanent infMain infStaticReplCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) heal ⟨0⟩
  let rLife0 := (gR0.player ⟨0⟩).life
  let gRU := Idle.settle (mustApply (mustApply gR0 ⟨0⟩ (.cast (handCardNamed gR0 ⟨0⟩ "Heal Test").id)) ⟨0⟩ .pay) 20
  let replUnhar := (gRU.player ⟨0⟩).life == rLife0 + 2
  let gRH := harnessViaEffect gR0 ⟨0⟩ (namedPermanent gR0 "Vitality Stone").id
  let gRH := Idle.settle (mustApply (mustApply gRH ⟨0⟩ (.cast (handCardNamed gRH ⟨0⟩ "Heal Test").id)) ⟨0⟩ .pay) 20
  let replHar := (gRH.player ⟨0⟩).life == rLife0 + 4
  -- (f) Player rule (`∞ — You have hexproof.`)
  let gP0 := addPermanent infMain infStaticPlayerHexproofCard ⟨0⟩ ⟨0⟩
  let pUnhar := !gP0.playerHasHexproof ⟨0⟩
  let gPH := harnessViaEffect gP0 ⟨0⟩ (namedPermanent gP0 "Sanctuary Stone").id
  let pHar := gPH.playerHasHexproof ⟨0⟩
  -- (g) Layer 6 keyword prohibition (`∞ — Creatures your opponents control can't have hexproof.`)
  let hexBear := fromOracle ["Slippery Bear", "{1}{G}", "Creature — Bear", "2/2", "Hexproof"]
  let gH0 := addPermanent (addPermanent infMain infStaticCantHaveHexproofCard ⟨0⟩ ⟨0⟩) hexBear ⟨1⟩ ⟨1⟩
  let hBear := (namedPermanent gH0 "Slippery Bear").id
  let hexUnhar := gH0.hasHexproof (gH0.object! hBear)
  let gHH := harnessViaEffect gH0 ⟨0⟩ (namedPermanent gH0 "Beacon Stone").id
  let hexHar := !gHH.hasHexproof (gHH.object! hBear)
  lUnhar && lHar && fUnhar && fHar && lanUnhar && lanHar &&
    costUnhar && costHar && replUnhar && replHar && pUnhar && pHar && hexUnhar && hexHar

/-! ### 7. CR 701.64a–b & CR 613.7–8: Idempotence, Persistence, Timestamps, Reset & Non-Copiability -/

#guard
  -- (a) CR 701.64a idempotence: harnessing an already-harnessed permanent emits no second designation event.
  let g0 := addPermanent infMain infActivatedManaCard ⟨0⟩ ⟨0⟩
  let mid := (namedPermanent g0 "Prism Stone").id
  let countHarnessEvents (g : Game) : Nat :=
    (g.events.filter fun ev =>
      match ev.change with
      | .rules (.permanent (.designation eo .harnessed true)) => eo.id == some mid
      | _ => false).size
  let gH1 := harnessViaEffect g0 ⟨0⟩ mid
  let gH2 := harnessViaEffect gH1 ⟨0⟩ mid
  let idempotentOk := (gH1.object! mid).status.harnessed &&
    (gH2.object! mid).status.harnessed &&
    countHarnessEvents gH1 == 1 &&
    countHarnessEvents gH2 == 1 &&
    (gH2.log.filter (fun s => mentions s "is harnessed")).size == 1
  -- (b) Control change (CR 701.64b): opponent steals harnessed Stone -> stays harnessed, opponent can tap it for {W}!
  let gStolen := gH1.createEffect (.layered (.objects #[mid]) (.control ⟨1⟩) .indefinite)
  let staysHarOnSteal := (gStolen.object! mid).status.harnessed &&
    gStolen.controllerOf (gStolen.object! mid) == some ⟨1⟩
  let gP1Turn := infNextMainOf gStolen ⟨1⟩
  let gP1Tap := mustApply gP1Turn ⟨1⟩ (.activateManaAbility mid 0 #[.colored .white])
  let newCtrlActivates := (gP1Tap.player ⟨1⟩).manaPool.white == 1
  -- (c) Phasing (CR 701.64b / 702.26d): phased-out harnessed Stone stays harnessed, pauses buff, resumes on phase-in!
  let gPh0 := addPermanent (addPermanent infMain infStaticLordCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let phStone := (namedPermanent gPh0 "Banner Stone").id
  let phBear := (namedPermanent gPh0 "Grizzly Bears").id
  let gPhH := harnessViaEffect gPh0 ⟨0⟩ phStone
  let gPhOut := gPhH.phaseOut (gPhH.object! phStone)
  let phasedOutOk := (gPhOut.object! phStone).status.phasedOut &&
    (gPhOut.object! phStone).status.harnessed &&
    gPhOut.power (gPhOut.object! phBear) == 2
  let gPhIn := infNextMainOf gPhOut ⟨0⟩
  let phasedInOk := !(gPhIn.object! phStone).status.phasedOut &&
    (gPhIn.object! phStone).status.harnessed &&
    gPhIn.power (gPhIn.object! phBear) == 3
  -- (d) Layer 6 `loseAllAbilities` (CR 613.8 / 701.64b): harnessed designation survives ability loss,
  -- ∞ ability disappears while abilities are lost, and resumes when ability loss ends.
  let gLost := gH1.createEffect (.layered (.objects #[mid]) (.abilities {} .all) .untilEndOfTurn)
  let harSurvivesLoseAll := (gLost.object! mid).status.harnessed &&
    (gLost.manaAbilityDefs (gLost.object! mid)).isEmpty
  let gRec := infNextMainOf gLost ⟨0⟩
  let harResumesAfterLoseAll := (gRec.object! mid).status.harnessed &&
    !(gRec.manaAbilityDefs (gRec.object! mid)).isEmpty
  -- (e) CR 613.7a timestamps: Artifact with `∞ — Creatures you control have flying.` uses its entry timestamp,
  -- NOT the harness timestamp, relative to `Creatures lose all abilities`!
  let dressDownTest := fromOracle ["Humility Blanket", "{1}{U}", "Enchantment", "Creatures lose all abilities."]
  let gTsA := addPermanent (addPermanent (addPermanent infMain infStaticPeerFlyCard ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) dressDownTest ⟨1⟩ ⟨1⟩
  let gTsA := harnessViaEffect gTsA ⟨0⟩ (namedPermanent gTsA "Gale Stone").id
  let tsStoneBeforeBlanketNoFly := !gTsA.hasFlying (namedPermanent gTsA "Grizzly Bears")
  let gTsB := addPermanent (addPermanent (addPermanent infMain dressDownTest ⟨1⟩ ⟨1⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) infStaticPeerFlyCard ⟨0⟩ ⟨0⟩
  let gTsB := harnessViaEffect gTsB ⟨0⟩ (namedPermanent gTsB "Gale Stone").id
  let tsStoneAfterBlanketHasFly := gTsB.hasFlying (namedPermanent gTsB "Grizzly Bears")
  -- (f) Leaving the battlefield resets harnessed (CR 701.64b / 400.7)
  let (gEx, exId) := gH1.move mid .exile none
  let (gRet, retId) := gEx.putOntoBattlefield exId ⟨0⟩
  let resetOnBlink := !(gRet.object! retId).status.harnessed &&
    (gRet.manaAbilityDefs (gRet.object! retId)).isEmpty
  -- (g) Non-copiability (CR 701.64b / Ruling 455):
  --   1. Another permanent copying a harnessed Stone is NOT harnessed and lacks its ∞ ability.
  --   2. A harnessed Stone temporarily copying Grizzly Bears stays harnessed (without ∞ while copying)
  --      and regains its ∞ ability when the copy effect ends.
  --   3. A harnessed Stone becoming a copy of a different Infinity card stays harnessed and immediately
  --      gains the copied card's ∞ ability!
  let gCp0 := addPermanent gH1 grizzlyBears ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent gCp0 "Grizzly Bears").id
  let gCp1 := gCp0.createEffect (.copy bearId infActivatedManaCard)
  let copyNotHarnessed := !(gCp1.object! bearId).status.harnessed &&
    (gCp1.manaAbilityDefs (gCp1.object! bearId)).isEmpty
  let gCpTemp := gH1.createEffect (.layered (.objects #[mid]) (.copy grizzlyBears) .untilEndOfTurn)
  let tempCopyStillHarNoMana := (gCpTemp.object! mid).status.harnessed &&
    (gCpTemp.manaAbilityDefs (gCpTemp.object! mid)).isEmpty
  let gCpEnded := infNextMainOf gCpTemp ⟨0⟩
  let afterTempCopyRegainsMana := (gCpEnded.object! mid).status.harnessed &&
    !(gCpEnded.manaAbilityDefs (gCpEnded.object! mid)).isEmpty
  let gCpOther := gH1.createEffect (.copy mid infKeywordCard)
  let harCopyGainsOtherInf := (gCpOther.object! mid).status.harnessed &&
    gCpOther.hasFlying (gCpOther.object! mid)
  -- (h) Quoted `∞ —` granted by an Equipment to another permanent: applies only when the equipped creature is harnessed!
  let gQ0 := withWhiteMana (addPermanent (addPermanent infMain infQuotedGrantEquipCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let qEqId := (namedPermanent gQ0 "Infinity Harness").id
  let qBearId := (namedPermanent gQ0 "Grizzly Bears").id
  let gQEq := Idle.settle (mustApply (mustApply (mustApply gQ0 ⟨0⟩ (.activate qEqId 0)) ⟨0⟩ (.target (.permanent qBearId))) ⟨0⟩ .pay) 20
  let quotedUnharNoFly := !gQEq.hasFlying (gQEq.object! qBearId)
  let gQHar := harnessViaEffect gQEq ⟨0⟩ qBearId
  let quotedHarHasFly := gQHar.hasFlying (gQHar.object! qBearId)
  -- (i) Quoted `∞ —` `cantHaveKeywords` granted by Equipment onto a vanilla creature (empty printed statics)
  let hexBear := fromOracle ["Hex Bear", "{1}{G}", "Creature — Bear", "2/2", "Hexproof"]
  let gQC0 := withWhiteMana (addPermanent (addPermanent (addPermanent infMain infQuotedCantHaveEquipCard ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hexBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let qcEqId := (namedPermanent gQC0 "Beacon Harness").id
  let qcBearId := (namedPermanent gQC0 "Grizzly Bears").id
  let qcHexId := (namedPermanent gQC0 "Hex Bear").id
  let gQCEq := Idle.settle (mustApply (mustApply (mustApply gQC0 ⟨0⟩ (.activate qcEqId 0)) ⟨0⟩ (.target (.permanent qcBearId))) ⟨0⟩ .pay) 20
  let quotedCantHaveUnhar := gQCEq.hasHexproof (gQCEq.object! qcHexId)
  let gQCHar := harnessViaEffect gQCEq ⟨0⟩ qcBearId
  let quotedCantHaveHar := !gQCHar.hasHexproof (gQCHar.object! qcHexId)
  -- (j) Quoted `∞ —` linked mana ability + `"When that mana is spent ..."` trigger preserves BOTH abilities
  -- via `qp.parseStatic` (`·[0]?`) and fires the draw trigger when that mana is spent!
  let sproutSpell := fromOracle ["Sprout Pulse", "{G}", "Sorcery", "You gain 1 life."]
  let gQM0 := infNextMainOf (addPermanent (addPermanent infMain infQuotedManaSpentEquipCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gQM0 := withWhiteMana (emptyHand gQM0 ⟨0⟩) ⟨0⟩ 1
  let qmEqId := (namedPermanent gQM0 "Wellspring Harness").id
  let qmBearId := (namedPermanent gQM0 "Grizzly Bears").id
  let gQMEq := Idle.settle (mustApply (mustApply (mustApply gQM0 ⟨0⟩ (.activate qmEqId 0)) ⟨0⟩ (.target (.permanent qmBearId))) ⟨0⟩ .pay) 20
  let quotedManaSpentUnhar :=
    (gQMEq.manaAbilityDefs (gQMEq.object! qmBearId)).isEmpty &&
      (gQMEq.triggeredAbilities (gQMEq.object! qmBearId)).isEmpty
  let gQMHar := harnessViaEffect gQMEq ⟨0⟩ qmBearId
  let quotedManaSpentHarHasBoth :=
    (gQMHar.manaAbilityDefs (gQMHar.object! qmBearId)).size == 1 &&
      (gQMHar.triggeredAbilities (gQMHar.object! qmBearId)).size == 1
  let gQMCast0 := addToHand gQMHar sproutSpell ⟨0⟩
  let sproutId := (handCardNamed gQMCast0 ⟨0⟩ "Sprout Pulse").id
  let lifeBefore := (gQMCast0.player ⟨0⟩).life
  let gQMTapped := mustApply gQMCast0 ⟨0⟩ (.activateManaAbility qmBearId 0 #[.colored .green])
  let gQMCast := Idle.settle (mustApply (mustApply gQMTapped ⟨0⟩ (.cast sproutId)) ⟨0⟩ .pay) 40
  let quotedManaSpentTriggered :=
    (gQMCast.player ⟨0⟩).life == lifeBefore + 1 &&
      (gQMCast.player ⟨0⟩).hand.size == 1
  -- (k) Quoted `∞ —` Path of Ancestry mana + scry trigger preserves `isManaSpentCastScry` when harnessed
  let gQA0 := withWhiteMana (addPermanent (addPermanent infMain infQuotedAncestryEquipCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let qaEqId := (namedPermanent gQA0 "Ancestry Harness").id
  let qaBearId := (namedPermanent gQA0 "Grizzly Bears").id
  let gQAEq := Idle.settle (mustApply (mustApply (mustApply gQA0 ⟨0⟩ (.activate qaEqId 0)) ⟨0⟩ (.target (.permanent qaBearId))) ⟨0⟩ .pay) 20
  let gQAHar := harnessViaEffect gQAEq ⟨0⟩ qaBearId
  let quotedAncestryPreserved :=
    (gQAEq.triggeredAbilities (gQAEq.object! qaBearId)).isEmpty &&
      (gQAHar.manaAbilityDefs (gQAHar.object! qaBearId)).size == 1 &&
      (gQAHar.triggeredAbilities (gQAHar.object! qaBearId)).any (·.isManaSpentCastScry)
  idempotentOk && staysHarOnSteal && newCtrlActivates &&
    phasedOutOk && phasedInOk && harSurvivesLoseAll && harResumesAfterLoseAll &&
    tsStoneBeforeBlanketNoFly && tsStoneAfterBlanketHasFly &&
    resetOnBlink && copyNotHarnessed && tempCopyStillHarNoMana &&
    afterTempCopyRegainsMana && harCopyGainsOtherInf &&
    quotedUnharNoFly && quotedHarHasFly &&
    quotedCantHaveUnhar && quotedCantHaveHar &&
    quotedManaSpentUnhar && quotedManaSpentHarHasBoth &&
    quotedManaSpentTriggered && quotedAncestryPreserved

end Mtg.Engine.Tests.Infinity
end
