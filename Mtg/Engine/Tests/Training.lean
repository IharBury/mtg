import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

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

namespace Mtg.Engine.Tests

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

end Mtg.Engine.Tests
