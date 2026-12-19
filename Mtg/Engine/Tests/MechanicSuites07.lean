import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Catalog.FinalFantasy

/-! ## Consolidated from `Flanking.lean` -/

section
/-!
# Flanking (CR 702.25)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.25 (`702.25a–b`) and `TriggerPattern.becomesBlockedBy`
(CR 509.3d):
- Parser, AST, `MechanicKeyword.flanking`, `TriggerPattern.becomesBlockedBy`,
  `KeywordTag`, `KeywordAbility.isCumulative`, `KeywordAbility.hasFlanking`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `HasTextChange` identity
  (CR 612.1 / 612.2 / 207.2a / 702.1), negative invalid/parameterized parse guards,
  explicit CR 702.25a trigger wording equivalence, and `renderFullOracle` structural
  `BEq CardDef` round-trips across standalone, inline, duplicate, explicit trigger,
  *Cavalry Master* self-referencing flanking lord, global/tribal/temporary/mass grant,
  Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup,
  keyword-predicate (`with` / `without flanking`), `loseKeywords`, and `cantHaveKeywords`
  Oracle forms
- CR 702.25a core declare-blockers trigger semantics (CR 509.1h / 509.3d):
  - Triggers in `Step.declareBlockers` with a priority window before giving each
    blocking creature without flanking `-1 / -1` until end of turn, applying BEFORE
    combat damage
  - Kills 1-toughness non-flanking blockers via CR 704.5f 0-toughness SBA in Declare
    Blockers before combat damage (including Indestructible CR 702.12b and First strike
    CR 702.7 blockers), while the attacker remains blocked (CR 509.1h) and deals 0
    combat damage to the defending player unless it has Trample (CR 702.19b)
  - Per-blocker CR 509.3d firing: triggers once for each blocking creature without
    flanking (multi-blocked by two non-flanking creatures queues two separate triggers;
    mixed flanking + non-flanking blockers triggers only for the non-flanking blocker;
    flanking-vs-flanking triggers zero times even against multiple flanking instances)
  - Non-trigger guards: unblocked flanking attacker, flanking creature blocking a
    non-flanking attacker, entering attacking after blockers via Sneak (CR 508.4 /
    702.190), becoming blocked by an effect rather than a creature (`becameBlocked`
    with empty blockers `#[]`, CR 509.3d vs. 509.3c), idle creatures, and
    non-battlefield zones (CR 113.6)
  - No intervening-if clause (CR 603.4): granting flanking to the blocking creature in
    response still resolves `-1 / -1`; stripping flanking from a flanking blocker after
    blockers are declared does NOT retroactively trigger flanking
  - Non-targeting (CR 115.10a): works through Shroud (CR 702.18a), Hexproof
    (CR 702.11b), and Protection from white (CR 702.16b,e — `-1 / -1` is not DEBT)
  - APNAP ordering with Bushido 1 (CR 603.3b / 101.4 / 702.45a): defending 1/1 with
    Bushido 1 resolves Bushido first (2/2) and Flanking second (1/1), surviving
  - Combat paths: Myriad entering attacking before Declare Blockers (CR 508.4 / 702.116),
    planeswalker attacks including CR 506.4c planeswalker destruction before resolution,
    crewed Vehicles (CR 702.122), Menace (CR 702.111), First strike / Double strike,
    Lifelink, and 0-power flanking attackers
- Mid-stack resolution edge cases, cleanup expiry & multiple combats:
  - Attacker ability loss (CR 113.7a), destroy, bounce, blink (CR 400.7), phasing out
    (CR 702.26b), removal from combat (CR 506.4), or control change mid-stack all still
    resolve and give the blocking creature `-1 / -1` until end of turn
  - Blocker removed from combat while remaining on the battlefield (CR 506.4) still
    receives `-1 / -1`; blocker destroyed, bounced, blinked (CR 400.7), or phased out
    (CR 702.26b) mid-stack resolves cleanly with no effect on the gone/new/phased object
  - Cleanup expiry (CR 514.2) and multiple combat phases stacking `-1 / -1` twice
- CR 702.25b cumulative multiple instances:
  - Printed duplicate `Flanking, flanking`, 2x flanking × 2 blockers (4 independent
    triggers), *Cavalry Master* + *Benalish Cavalry*, dual *Cavalry Master*s (3
    instances on *Benalish Cavalry*), *Stifle* countering one trigger while the other
    resolves, printed + tribal lord + Equipment (3 instances), and double-cast temporary
    grant with CR 514.2 cleanup expiry
- CR 613 Layers 1a, 3, 6, and 7b–7d:
  - Clones/copies (CR 707.2), Layer 3 text-change immunity (CR 612.2), Layer 7b
    `setBasePT` (CR 613.4b) & Layer 7d `switchPT` (CR 613.4d) with Layer 7c Flanking
    (CR 613.4c), Layer 6 grants (global/tribal/*Cavalry Master*, Equipment, Aura,
    Emblem, tokens, `Max speed —` incl. CR 702.178b non-battlefield guard, `Solved —`,
    `∞ —`, Backup CR 702.165) on both attackers and blockers, Layer 6 removals
    (`loseAllAbilities`, selective `loseKeywords`) on both attackers and blockers,
    CR 613.7a–b timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies
    (*Jabari's Banner* + *Cavalry Master*), and `"with"`/`"without flanking"` predicates
    (battlefield & graveyard)
- Face-down Morph masking (CR 708.2 / 708.2a / 708.8) on both attackers and blockers
- CR 603.2d trigger doubling (permanent doubler doubles Flanking; attack-trigger-only,
  ETB-only, and combat-damage-only doublers do not per CR 509.3d)
- Multiplayer 3-player FFA (incl. CR 800.4a defending-player & attacking-player
  departure while Flanking is on the stack), Two-Headed Giant joint blocking across
  teammates (CR 810.7 / 805.10d), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Flanking
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def flMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def flEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def flRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def flIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def flIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def flStackWaitingTriggers (g : Game) : Game :=
  let rec go (st : Game) : Nat → Game
    | 0 => st
    | n + 1 =>
      match st.pending with
      | .chooseTriggerToStack _ => go (applyIdle st) n
      | _ => st
  go g 20

/-- Advance from precombat main into declare blockers with `attackerIds` attacking `defender`
(or `pwId?` if attacking a planeswalker). -/
private def flAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let act : Action :=
    match pwId? with
    | some pwId => .declareAttackers attackerIds (planeswalkers := attackerIds.map (fun _ => some pwId))
    | none => .declareAttackers attackerIds (defender := some defender)
  let g2 := mustApply g1 p act
  skipToPending (Idle.settle g2 30) .declareBlockers 40

/-- Declare blockers and place all triggered abilities onto the stack without resolving them. -/
private def flDeclareBlockersToStack (g : Game) (blocks : Array (ObjectId × ObjectId)) : Game :=
  let bp := g.currentBlockersPlayer
  flStackWaitingTriggers (mustApply g bp (.declareBlockers blocks))

/-- Advance to the next `Step.precombatMain` of `p`. -/
private def flNextMainOf (g : Game) (p : PlayerId) : Game :=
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

private def flCavalry : CardDef :=
  fromOracle [
    "Benalish Cavalry Test", "{1}{W}", "Creature — Human Knight", "2/2",
    "Flanking (Whenever a creature without flanking blocks this creature, the blocking creature gets -1/-1 until end of turn.)"
  ]

private def flFirstStrikeKnight : CardDef :=
  fromOracle [
    "Knight of Sursi Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "First strike, flanking"
  ]

private def flSwiftKnight : CardDef :=
  fromOracle [
    "Swift Lancer Test", "{2}{W}{R}", "Creature — Human Knight", "2/2",
    "Flying, haste, flanking"
  ]

private def flTrampleKnight : CardDef :=
  fromOracle [
    "Trampling Lancer Test", "{2}{W}{G}", "Creature — Human Knight", "2/2",
    "Trample, flanking"
  ]

private def flDoubleStrikeKnight : CardDef :=
  fromOracle [
    "Twinblade Lancer Test", "{2}{W}{W}", "Creature — Human Knight", "2/2",
    "Double strike, flanking"
  ]

private def flLifelinkKnight : CardDef :=
  fromOracle [
    "Vampiric Lancer Test", "{2}{W}{B}", "Creature — Vampire Knight", "2/2",
    "Lifelink, flanking"
  ]

private def flMenaceKnight : CardDef :=
  fromOracle [
    "Dread Lancer Test", "{2}{B}{R}", "Creature — Human Knight", "2/2",
    "Menace, flanking"
  ]

private def flZeroPowerKnight : CardDef :=
  fromOracle [
    "Shieldbearer Lancer Test", "{1}{W}", "Creature — Human Knight", "0/3",
    "Flanking"
  ]

private def flDoubleFlanking : CardDef :=
  fromOracle [
    "Twin Flanker Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "Flanking, flanking"
  ]

private def flExplicitFlanking : CardDef :=
  fromOracle [
    "Explicit Flanker Test", "{1}{W}", "Creature — Human Knight", "2/2",
    "Whenever this creature becomes blocked by a creature without flanking, the blocking creature gets -1/-1 until end of turn."
  ]

private def flCavalryMaster : CardDef :=
  fromOracle [
    "Cavalry Master Test", "{2}{W}{W}", "Creature — Human Knight", "3/3",
    "Flanking",
    "Other creatures you control with flanking have flanking."
  ]

private def flMyriadFlanker : CardDef :=
  fromOracle [
    "Legion Cavalry Test", "{3}{W}", "Creature — Human Knight", "2/2",
    "Myriad, flanking"
  ]

private def flSneakFlanker : CardDef :=
  fromOracle [
    "Shadow Cavalry Test", "{3}{W}", "Creature — Human Ninja", "2/2",
    "Sneak {1}{W}",
    "Flanking"
  ]

private def flVehicleFlanker : CardDef :=
  fromOracle [
    "Flanking Chariot Test", "{3}", "Artifact — Vehicle", "3/3",
    "Flanking",
    "Crew 1"
  ]

private def flMorphFlanker : CardDef :=
  fromOracle [
    "Masked Cavalry Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "Flanking",
    "Morph {1}"
  ]

private def flVanilla11 : CardDef :=
  fromOracle ["Vanilla Soldier Flanking Test", "{W}", "Creature — Human Soldier", "1/1"]

private def flVanilla22 : CardDef :=
  fromOracle ["Vanilla Bear Flanking Test", "{1}{G}", "Creature — Bear", "2/2"]

private def flReach22 : CardDef :=
  fromOracle [
    "Reach Guard Flanking Test", "{1}{G}", "Creature — Spider", "2/2",
    "Reach"
  ]

private def flVanilla33 : CardDef :=
  fromOracle ["Vanilla Centaur Flanking Test", "{2}{G}", "Creature — Centaur", "3/3"]

private def flVanilla33B : CardDef :=
  fromOracle ["Vanilla Centaur B Flanking Test", "{2}{G}", "Creature — Centaur", "3/3"]

private def flVanilla14 : CardDef :=
  fromOracle ["Shield Guard Flanking Test", "{1}{W}", "Creature — Human Soldier", "1/4"]

private def flVanillaKnight : CardDef :=
  fromOracle ["Squire Knight Flanking Test", "{1}{W}", "Creature — Human Knight", "2/2"]

private def flIndestructible11 : CardDef :=
  fromOracle [
    "Indestructible Squire Test", "{1}{W}", "Creature — Human Soldier", "1/1",
    "Indestructible"
  ]

private def flFirstStrike11 : CardDef :=
  fromOracle [
    "First Strike Squire Test", "{W}", "Creature — Human Soldier", "1/1",
    "First strike"
  ]

private def flBushido11 : CardDef :=
  fromOracle [
    "Samurai Squire Flanking Test", "{W}", "Creature — Human Samurai", "1/1",
    "Bushido 1"
  ]

private def flShroudBlocker : CardDef :=
  fromOracle [
    "Shroud Guard Flanking Test", "{1}{U}", "Creature — Illusion", "2/2",
    "Shroud"
  ]

private def flHexproofBlocker : CardDef :=
  fromOracle [
    "Hexproof Guard Flanking Test", "{1}{G}", "Creature — Elf", "2/2",
    "Hexproof"
  ]

private def flProtWhiteBlocker : CardDef :=
  fromOracle [
    "Whiteward Guard Flanking Test", "{1}{B}", "Creature — Human Knight", "2/2",
    "Protection from white"
  ]

private def flGlobalLord : CardDef :=
  fromOracle [
    "Outrider Banner Test", "{2}{W}", "Enchantment",
    "Creatures you control have flanking."
  ]

private def flTribalLord : CardDef :=
  fromOracle [
    "Sidewinder Order Test", "{1}{W}", "Enchantment",
    "Knight creatures you control have flanking."
  ]

private def flEquipment : CardDef :=
  fromOracle [
    "Jousting Lance Test", "{2}", "Artifact — Equipment",
    "Equipped creature has flanking.",
    "Equip {1}"
  ]

private def flAura : CardDef :=
  fromOracle [
    "Cavalry Pennant Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has flanking."
  ]

private def flTempGrant : CardDef :=
  fromOracle [
    "Jabari's Surge Test", "{W}", "Instant",
    "Target creature gains flanking until end of turn."
  ]

private def flMassGrant : CardDef :=
  fromOracle [
    "Outrider Charge Test", "{1}{W}", "Instant",
    "Creatures you control gain flanking until end of turn."
  ]

private def flTokenMaker : CardDef :=
  fromOracle [
    "Summon Lancer Test", "{1}{W}", "Sorcery",
    "Create a 2/2 white Knight creature token with flanking."
  ]

private def flMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Outrider Test", "{2}{W}", "Creature — Human Pilot", "2/2",
    "Max speed — Flanking"
  ]

private def flSolvedCase : CardDef :=
  fromOracle [
    "Case of the Outrider Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have flanking."
  ]

private def flInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Outrider Test", "{2}{W}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Harnessed Outrider Test.",
    "∞ — Flanking"
  ]

private def flBackupCard : CardDef :=
  fromOracle [
    "Cavalry Instructor Test", "{3}{W}", "Creature — Human Advisor", "2/2",
    "Backup 1",
    "Flanking"
  ]

private def flPredicateBuff : CardDef :=
  fromOracle [
    "Outrider's Keep Test", "{2}{W}", "Enchantment",
    "Creatures with flanking get +1/+1."
  ]

private def flPredicateDepFlying : CardDef :=
  fromOracle [
    "Pegasus Charge Test", "{2}{W}", "Enchantment",
    "Creatures with flanking have flying."
  ]

private def flWithoutCantBlock : CardDef :=
  fromOracle [
    "Cavalry Gate Test", "{2}{W}", "Enchantment",
    "Creatures without flanking can't block."
  ]

private def flLoseFlanking : CardDef :=
  fromOracle [
    "Unhorsed Test", "{W}", "Instant",
    "Target creature loses flanking until end of turn."
  ]

private def flLoseAllInstant : CardDef :=
  fromOracle [
    "Humble Flanking Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def flCantHaveFlanking : CardDef :=
  fromOracle [
    "Pike Wall Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have flanking."
  ]

private def flClone : CardDef :=
  fromOracle [
    "Cavalry Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Cavalry Clone Test enter as a copy of any creature on the battlefield."
  ]

private def flStifle : CardDef :=
  fromOracle [
    "Stifle Flanking Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def flMurder : CardDef :=
  fromOracle [
    "Murder Flanking Test", "{1}{B}", "Instant",
    "Destroy target creature."
  ]

private def flDestroyPw : CardDef :=
  fromOracle [
    "Downfall Flanking Test", "{1}{B}", "Instant",
    "Destroy target planeswalker."
  ]

private def flBounce : CardDef :=
  fromOracle [
    "Unsummon Flanking Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def flBlink : CardDef :=
  fromOracle [
    "Blink Flanking Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def flPhaseOut : CardDef :=
  fromOracle [
    "Phase Out Flanking Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def flSteal : CardDef :=
  fromOracle [
    "Steal Flanking Test", "{2}{U}", "Instant",
    "Gain control of target creature until end of turn."
  ]

private def flSetBase33 : CardDef :=
  fromOracle [
    "Set Base Flanking Test", "{U}", "Instant",
    "Target creature has base power and toughness 3/3 until end of turn."
  ]

private def flSwitchPT : CardDef :=
  fromOracle [
    "Switch Stats Flanking Test", "{U}", "Instant",
    "Switch target creature's power and toughness until end of turn."
  ]

private def flExtraCombat : CardDef :=
  fromOracle [
    "Relentless Cavalry Test", "{3}{R}", "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def flTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Flanking", "{2}{W}", "Legendary Planeswalker — Tamiyo", "4",
    "+1: You gain 1 life."
  ]

private def flPermanentDoubler : CardDef :=
  fromOracle [
    "Knight Echo Flanking Test", "{3}{W}", "Enchantment",
    "If a triggered ability of a Knight you control triggers, that ability triggers an additional time."
  ]

private def flAttackDoubler : CardDef :=
  fromOracle [
    "Isshin Echo Flanking Test", "{2}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def flEtbDoubler : CardDef :=
  fromOracle [
    "Panharmonicon Flanking Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def flCombatDamageDoubler : CardDef := {
  name := "Combat Damage Echo Flanking Test"
  types := #[.enchantment]
  staticAbilities := #[
    .ruleModifying none (.trigger (.extraTrigger
      { zones := .battlefield, pred := .controlledBy .you } 1
      (some (.dealtDamage true false))))]
}

-- 1a. Structural AST, `MechanicKeyword.flanking`, `TriggerPattern.becomesBlockedBy`, expansion,
-- `HasTextChange` identity, negative parse guards, explicit wording equivalence, and round-trips
#guard
  let kw := Keyword.flanking
  let tag := KeywordTag.simple (.mechanic .flanking)
  let exp := KeywordAbility.expand kw
  let tc : Array TextChange := #[.replaceCreatureType .knight .goblin, .replaceColorWord .white .green]
  -- Keyword & tag metadata
  MechanicKeyword.flanking.oracleName == "flanking" &&
  MechanicKeyword.ofName? "flanking" == some .flanking &&
  MechanicKeyword.flanking.displayOffset == 29 &&
  SimpleKeyword.ofName? "Flanking" == some (.mechanic .flanking) &&
  SimpleKeyword.ofName? "FLANKING" == some (.mechanic .flanking) &&
  KeywordAbility.ofSimpleName? "flanking" == some kw &&
  KeywordTag.ofOracle? "flanking" == some tag &&
  kw.isCumulative &&
  KeywordAbility.hasFlanking #[kw] &&
  !KeywordAbility.hasFlanking #[Keyword.flying] &&
  kw.matchesTag tag &&
  !kw.matchesTag (.simple .flying) &&
  kw.displayOrder == 64 &&
  kw.displayOrder < (KeywordAbility.ward {}).displayOrder &&
  HasTextChange.applyTextChanges tc kw == kw &&
  -- Exact CR 702.25a expansion
  exp.triggeredAbilities.size == 1 &&
  exp.staticAbilities.isEmpty &&
  exp.activatedAbilities.isEmpty &&
  exp.specialActions.isEmpty &&
  exp.additionalCosts.isEmpty &&
  exp.alternativeCosts.isEmpty &&
  exp.spellInstructions.isEmpty &&
  exp.triggeredAbilities[0]!.word == .whenever &&
  exp.triggeredAbilities[0]!.pattern ==
    .becomesBlockedBy (.sameAs .this)
      (.all #[.hasType .creature, .not (.hasKeyword (.simple (.mechanic .flanking)))]) &&
  exp.triggeredAbilities[0]!.interveningIf?.isNone &&
  exp.triggeredAbilities[0]!.activeZones == #[.battlefield] &&
  exp.triggeredAbilities[0]!.effect.targets.slots.isEmpty &&
  exp.triggeredAbilities[0]!.effect.body ==
    Instruction.pumpFixed .triggerSubject (-1) (-1) &&
  -- Explicit CR 702.25a trigger parses to the exact same `TriggeredAbility` as `Keyword.flanking`!
  flExplicitFlanking.triggeredAbilities == exp.triggeredAbilities &&
  -- Printed keyword arrays
  flCavalry.keywords == #[Keyword.flanking] &&
  flFirstStrikeKnight.keywords == #[Keyword.firstStrike, Keyword.flanking] &&
  flSwiftKnight.keywords == #[Keyword.flying, Keyword.haste, Keyword.flanking] &&
  flDoubleFlanking.keywords == #[Keyword.flanking, Keyword.flanking] &&
  flCavalryMaster.keywords == #[Keyword.flanking] &&
  flCavalryMaster.staticAbilities.size == 1 &&
  -- Negative parse guards: Flanking is parameter-free (CR 702.25a)
  flIsErr (parseOracleCard "Bad Flanking 1\n{1}{W}\nCreature — Knight\n2/2\nFlanking 1") &&
  flIsErr (parseOracleCard "Bad Flanking 2\n{1}{W}\nCreature — Knight\n2/2\nFlanking 2") &&
  flIsErr (parseOracleCard "Bad Flanking Cost\n{1}{W}\nCreature — Knight\n2/2\nFlanking {1}") &&
  flIsErr (parseOracleCard "Bad Flanking Dash\n{1}{W}\nCreature — Knight\n2/2\nFlanking—{W}") &&
  -- Full-card `renderFullOracle` -> `parseOracleCard` structural `BEq CardDef` round-trips
  #[flCavalry, flFirstStrikeKnight, flSwiftKnight, flTrampleKnight, flDoubleStrikeKnight,
    flLifelinkKnight, flMenaceKnight, flZeroPowerKnight, flDoubleFlanking, flExplicitFlanking,
    flCavalryMaster, flMyriadFlanker, flSneakFlanker, flVehicleFlanker, flMorphFlanker,
    flGlobalLord, flTribalLord, flEquipment, flAura, flTempGrant, flMassGrant, flTokenMaker,
    flMaxSpeedCard, flSolvedCase, flInfinityCard, flBackupCard, flPredicateBuff,
    flPredicateDepFlying, flWithoutCantBlock, flLoseFlanking, flCantHaveFlanking].all flRoundtripOk

/-! ### 2. Core CR 702.25a Declare-Blockers Trigger Semantics & CR 509.3d Per-Blocker Firing -/

-- 2a. Basic trigger, stack priority window, pre-combat-damage -1/-1, CR 704.5f 0-toughness SBA
-- kill (incl. Indestructible CR 702.12b & First strike CR 702.7), CR 509.1h blocked permanence,
-- Trample CR 702.19b, and explicit CR 702.25a trigger parity
#guard
  -- (i) 2/2 with Flanking blocked by 2/2 without Flanking:
  -- stays 2/2 on stack in Declare Blockers, drops to 1/1 upon resolution before Combat Damage,
  -- dies in combat while attacker survives with 1 damage marked!
  let g0 := addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let cavId := (namedPermanent g0 "Benalish Cavalry Test").id
  let bearId := (namedPermanent g0 "Vanilla Bear Flanking Test").id
  let gStack := flDeclareBlockersToStack (flAttackIntoBlockers g0 #[cavId]) #[(bearId, cavId)]
  let gRes := Idle.settle gStack 20
  let gPost := skipTo gRes .postcombatMain 40
  let basicOk :=
    gStack.step == .declareBlockers &&
    gStack.stack.size == 1 &&
    gStack.power (gStack.object! bearId) == 2 &&
    gStack.toughness (gStack.object! bearId) == 2 &&
    gRes.power (gRes.object! bearId) == 1 &&
    gRes.toughness (gRes.object! bearId) == 1 &&
    gRes.power (gRes.object! cavId) == 2 &&
    gRes.toughness (gRes.object! cavId) == 2 &&
    onBattlefield gPost "Benalish Cavalry Test" &&
    !onBattlefield gPost "Vanilla Bear Flanking Test" &&
    (gPost.object! cavId).status.damage == 1 &&
    (gPost.player ⟨1⟩).life == 20
  -- (ii) Explicit CR 702.25a wording creature behaves identically!
  let gExp0 := addPermanent (addPermanent flMain flExplicitFlanking ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let expId := (namedPermanent gExp0 "Explicit Flanker Test").id
  let expBear := (namedPermanent gExp0 "Vanilla Bear Flanking Test").id
  let gExpRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gExp0 #[expId]) #[(expBear, expId)]) 20
  let explicitOk :=
    gExpRes.power (gExpRes.object! expBear) == 1 &&
    gExpRes.toughness (gExpRes.object! expBear) == 1
  -- (iii) 2/2 Flanking blocked by 1/1 without Flanking -> 1/1 becomes 0/0 and dies to CR 704.5f SBA
  -- in Declare Blockers! Attacker stays blocked (CR 509.1h): deals 0 to defending player and takes 0!
  let g11 := addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flVanilla11 ⟨1⟩ ⟨1⟩
  let cav11 := (namedPermanent g11 "Benalish Cavalry Test").id
  let sol11 := (namedPermanent g11 "Vanilla Soldier Flanking Test").id
  let g11Res := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers g11 #[cav11]) #[(sol11, cav11)]) 20
  let g11Post := skipTo g11Res .postcombatMain 40
  let kill11Ok :=
    g11Res.step == .declareBlockers &&
    !onBattlefield g11Res "Vanilla Soldier Flanking Test" &&
    (g11Res.object! cav11).status.blocked &&
    onBattlefield g11Post "Benalish Cavalry Test" &&
    (g11Post.object! cav11).status.damage == 0 &&
    (g11Post.player ⟨1⟩).life == 20
  -- (iv) 1/1 Indestructible blocker STILL dies to 0-toughness SBA (CR 704.5f / 702.12b)!
  let gInd := addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flIndestructible11 ⟨1⟩ ⟨1⟩
  let cavInd := (namedPermanent gInd "Benalish Cavalry Test").id
  let ind11 := (namedPermanent gInd "Indestructible Squire Test").id
  let gIndRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gInd #[cavInd]) #[(ind11, cavInd)]) 20
  let indestructible11Ok := !onBattlefield gIndRes "Indestructible Squire Test"
  -- (v) 1/1 First strike blocker dies in Declare Blockers BEFORE first-strike damage step (CR 702.7)!
  let gFs := addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flFirstStrike11 ⟨1⟩ ⟨1⟩
  let cavFs := (namedPermanent gFs "Benalish Cavalry Test").id
  let fs11 := (namedPermanent gFs "First Strike Squire Test").id
  let gFsPost := skipTo (Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gFs #[cavFs]) #[(fs11, cavFs)]) 20) .postcombatMain 40
  let firstStrike11Ok :=
    !onBattlefield gFsPost "First Strike Squire Test" &&
    (gFsPost.object! cavFs).status.damage == 0
  -- (vi) 2/2 Trample + Flanking blocked by 1/1 without Flanking: 1/1 dies in Declare Blockers,
  -- so ALL 2 trample damage hits defending player (CR 702.19b)!
  let gTr := addPermanent (addPermanent flMain flTrampleKnight ⟨0⟩ ⟨0⟩) flVanilla11 ⟨1⟩ ⟨1⟩
  let trId := (namedPermanent gTr "Trampling Lancer Test").id
  let trBlk := (namedPermanent gTr "Vanilla Soldier Flanking Test").id
  let gTrPost := skipTo (Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gTr #[trId]) #[(trBlk, trId)]) 20) .postcombatMain 40
  let trampleOk :=
    !onBattlefield gTrPost "Vanilla Soldier Flanking Test" &&
    (gTrPost.player ⟨1⟩).life == 18 &&
    (gTrPost.object! trId).status.damage == 0
  basicOk && explicitOk && kill11Ok && indestructible11Ok && firstStrike11Ok && trampleOk

-- 2b. Flanking-vs-flanking, CR 509.3d per-blocker multi-block & mixed blockers, and non-trigger guards
#guard
  -- (i) Flanking attacker blocked by Flanking blocker -> ZERO triggers; both stay 2/2 and trade!
  let gFvF := addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flCavalry ⟨1⟩ ⟨1⟩
  let fAtk := (gFvF.battlefield.find? fun o => gFvF.name o == "Benalish Cavalry Test" && gFvF.controlledBy o ⟨0⟩).get!.id
  let fBlk := (gFvF.battlefield.find? fun o => gFvF.name o == "Benalish Cavalry Test" && gFvF.controlledBy o ⟨1⟩).get!.id
  let gFvFStack := flDeclareBlockersToStack (flAttackIntoBlockers gFvF #[fAtk]) #[(fBlk, fAtk)]
  let gFvFPost := skipTo gFvFStack .postcombatMain 40
  let flankingVsFlankingOk :=
    gFvFStack.stack.isEmpty &&
    gFvFStack.power (gFvFStack.object! fBlk) == 2 &&
    !onBattlefield gFvFPost "Benalish Cavalry Test"
  -- (ii) Double-flanking attacker blocked by single-flanking blocker -> STILL ZERO triggers!
  let g2v1 := addPermanent (addPermanent flMain flDoubleFlanking ⟨0⟩ ⟨0⟩) flCavalry ⟨1⟩ ⟨1⟩
  let dAtk := (namedPermanent g2v1 "Twin Flanker Test").id
  let sBlk := (namedPermanent g2v1 "Benalish Cavalry Test").id
  let doubleVsSingleOk := (flDeclareBlockersToStack (flAttackIntoBlockers g2v1 #[dAtk]) #[(sBlk, dAtk)]).stack.isEmpty
  -- (iii) CR 509.3d: Blocked by TWO non-flanking creatures (2/2 and 3/3) -> TWO separate triggers!
  -- Each blocker receives -1/-1 independently (2/2 -> 1/1 and 3/3 -> 2/2)!
  let gMulti := addPermanent (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) flVanilla33 ⟨1⟩ ⟨1⟩
  let mAtk := (namedPermanent gMulti "Benalish Cavalry Test").id
  let mB1 := (namedPermanent gMulti "Vanilla Bear Flanking Test").id
  let mB2 := (namedPermanent gMulti "Vanilla Centaur Flanking Test").id
  let gMultiStack := flDeclareBlockersToStack (flAttackIntoBlockers gMulti #[mAtk]) #[(mB1, mAtk), (mB2, mAtk)]
  let gMultiRes := Idle.settle gMultiStack 30
  let multiNonFlankingOk :=
    gMultiStack.stack.size == 2 &&
    gMultiRes.power (gMultiRes.object! mB1) == 1 && gMultiRes.toughness (gMultiRes.object! mB1) == 1 &&
    gMultiRes.power (gMultiRes.object! mB2) == 2 && gMultiRes.toughness (gMultiRes.object! mB2) == 2
  -- (iv) Mixed blockers: ONE with Flanking (2/2) + ONE without Flanking (2/2) -> ONE trigger ONLY
  -- for the non-flanking blocker (becomes 1/1; flanking blocker stays 2/2)!
  let gMix := addPermanent (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flCavalry ⟨1⟩ ⟨1⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let mixAtk := (gMix.battlefield.find? fun o => gMix.name o == "Benalish Cavalry Test" && gMix.controlledBy o ⟨0⟩).get!.id
  let mixFlk := (gMix.battlefield.find? fun o => gMix.name o == "Benalish Cavalry Test" && gMix.controlledBy o ⟨1⟩).get!.id
  let mixVan := (namedPermanent gMix "Vanilla Bear Flanking Test").id
  let gMixStack := flDeclareBlockersToStack (flAttackIntoBlockers gMix #[mixAtk]) #[(mixFlk, mixAtk), (mixVan, mixAtk)]
  let gMixRes := Idle.settle gMixStack 20
  let mixedBlockersOk :=
    gMixStack.stack.size == 1 &&
    gMixRes.power (gMixRes.object! mixFlk) == 2 && gMixRes.toughness (gMixRes.object! mixFlk) == 2 &&
    gMixRes.power (gMixRes.object! mixVan) == 1 && gMixRes.toughness (gMixRes.object! mixVan) == 1
  -- (v) Non-trigger guards:
  let gGuard0 := addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let cavGuard := (namedPermanent gGuard0 "Benalish Cavalry Test").id
  -- (v-a) Unblocked Flanking attacker -> 0 triggers
  let gUnblk := flDeclareBlockersToStack (flAttackIntoBlockers gGuard0 #[cavGuard]) #[]
  -- (v-b) Flanking creature BLOCKING a non-flanking attacker -> 0 triggers (attacker stays 2/2)
  let gBlkRole0 := addPermanent (addPermanent flMain flVanilla22 ⟨0⟩ ⟨0⟩) flCavalry ⟨1⟩ ⟨1⟩
  let brAtk := (namedPermanent gBlkRole0 "Vanilla Bear Flanking Test").id
  let brBlk := (namedPermanent gBlkRole0 "Benalish Cavalry Test").id
  let gBlkRoleStack := flDeclareBlockersToStack (flAttackIntoBlockers gBlkRole0 #[brAtk]) #[(brBlk, brAtk)]
  -- (v-c) Sneak entering attacking AFTER blockers are declared (CR 508.4 / 702.190) -> 0 triggers
  let gSnk0 := addToHand (flEveryColor (addPermanent flMain flVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) flSneakFlanker ⟨0⟩
  let snkAtk := (namedPermanent gSnk0 "Vanilla Bear Flanking Test").id
  let snkCard := (handCardNamed gSnk0 ⟨0⟩ "Shadow Cavalry Test").id
  let gSnkAfterBlk := flEveryColor (mustApply (flAttackIntoBlockers gSnk0 #[snkAtk]) ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 4
  let gSnkCast := Idle.settle (mustApply (mustApply gSnkAfterBlk ⟨0⟩ (.castWithSneak snkCard snkAtk)) ⟨0⟩ .pay) 30
  let sneakNoTrigOk :=
    onBattlefield gSnkCast "Shadow Cavalry Test" && gSnkCast.stack.isEmpty
  -- (v-d) CR 509.3d last sentence: becoming blocked by an effect rather than a creature
  -- (`becameBlocked` with empty blockers `#[]`) does NOT trigger Flanking!
  let gEffBlk0 := flAttackIntoBlockers gGuard0 #[cavGuard]
  let gEffBlk1 := gEffBlk0.withBatch none fun g =>
    g.record (GameEvent.becameBlocked g.turnNumber { (g.snapshot (g.object! cavGuard)) with blocked := true } #[])
  let effectBlockedNoTrigOk := gEffBlk1.waitingTriggers.isEmpty && gEffBlk1.stack.isEmpty
  -- (v-e) Non-battlefield zones (CR 113.6): Flanking card in hand/graveyard/exile does not trigger
  let gNonBf := addToHand (addPermanent (addPermanent flMain flVanilla22 ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) flCavalry ⟨0⟩
  let nbAtk := (gNonBf.battlefield.find? fun o => gNonBf.controlledBy o ⟨0⟩).get!.id
  let nbBlk := (gNonBf.battlefield.find? fun o => gNonBf.controlledBy o ⟨1⟩).get!.id
  let nonBfOk := (flDeclareBlockersToStack (flAttackIntoBlockers gNonBf #[nbAtk]) #[(nbBlk, nbAtk)]).stack.isEmpty
  flankingVsFlankingOk && doubleVsSingleOk && multiNonFlankingOk && mixedBlockersOk &&
    gUnblk.stack.isEmpty && gBlkRoleStack.stack.isEmpty &&
    gBlkRoleStack.power (gBlkRoleStack.object! brAtk) == 2 &&
    sneakNoTrigOk && effectBlockedNoTrigOk && nonBfOk

-- 2c. No intervening-if (CR 603.4), non-targeting through Shroud/Hexproof/Protection
-- (CR 115.10a / 702.11b / 702.16b,e / 702.18a), and APNAP ordering with Bushido 1
-- (CR 603.3b / 101.4 / 702.45a)
#guard
  -- (i) CR 603.4 no intervening-if: non-flanking 2/2 blocks Flanking attacker -> trigger on stack ->
  -- defender grants Flanking to the blocker in response -> Flanking STILL resolves (-1/-1 -> 1/1)!
  let gResp0 := addToHand (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) flTempGrant ⟨1⟩
  let rAtk := (namedPermanent gResp0 "Benalish Cavalry Test").id
  let rBlk := (namedPermanent gResp0 "Vanilla Bear Flanking Test").id
  let rGrant := (handCardNamed gResp0 ⟨1⟩ "Jabari's Surge Test").id
  let gRespStack := flEveryColor (flDeclareBlockersToStack (flAttackIntoBlockers gResp0 #[rAtk]) #[(rBlk, rAtk)]) ⟨1⟩ 4
  -- Active player ⟨0⟩ passes priority so defending player ⟨1⟩ can respond!
  let gRespP1 := mustApply gRespStack ⟨0⟩ .pass
  let gRespAfter := Idle.settle
    (mustApply (mustApply (mustApply gRespP1 ⟨1⟩ (.cast rGrant)) ⟨1⟩ (.target (.permanent rBlk))) ⟨1⟩ .pay) 30
  let noInterveningIfOk :=
    gRespAfter.hasSimpleKeyword (gRespAfter.object! rBlk) (.mechanic .flanking) &&
    gRespAfter.power (gRespAfter.object! rBlk) == 1 &&
    gRespAfter.toughness (gRespAfter.object! rBlk) == 1
  -- (ii) Flanking 2/2 blocks Flanking attacker -> 0 triggers -> attacker strips Flanking from blocker
  -- in Declare Blockers priority -> does NOT retroactively trigger Flanking (blocker stays 2/2)!
  let gRetro0 := addToHand (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flCavalry ⟨1⟩ ⟨1⟩) flLoseFlanking ⟨0⟩
  let rtAtk := (gRetro0.battlefield.find? fun o => gRetro0.name o == "Benalish Cavalry Test" && gRetro0.controlledBy o ⟨0⟩).get!.id
  let rtBlk := (gRetro0.battlefield.find? fun o => gRetro0.name o == "Benalish Cavalry Test" && gRetro0.controlledBy o ⟨1⟩).get!.id
  let rtLose := (handCardNamed gRetro0 ⟨0⟩ "Unhorsed Test").id
  let gRetroBlk := flEveryColor (flDeclareBlockersToStack (flAttackIntoBlockers gRetro0 #[rtAtk]) #[(rtBlk, rtAtk)]) ⟨0⟩ 4
  let gRetroAfter := Idle.settle
    (mustApply (mustApply (mustApply gRetroBlk ⟨0⟩ (.cast rtLose)) ⟨0⟩ (.target (.permanent rtBlk))) ⟨0⟩ .pay) 30
  let noRetroOk :=
    gRetroBlk.stack.isEmpty &&
    !gRetroAfter.hasSimpleKeyword (gRetroAfter.object! rtBlk) (.mechanic .flanking) &&
    gRetroAfter.power (gRetroAfter.object! rtBlk) == 2 &&
    gRetroAfter.toughness (gRetroAfter.object! rtBlk) == 2
  -- (iii) Non-targeting (CR 115.10a): works through Shroud (702.18a), Hexproof (702.11b),
  -- and Protection from white (702.16b,e — -1/-1 is not DEBT)!
  let gProt0 := addPermanent (addPermanent (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩)
    flShroudBlocker ⟨1⟩ ⟨1⟩) flHexproofBlocker ⟨1⟩ ⟨1⟩) flProtWhiteBlocker ⟨1⟩ ⟨1⟩
  let pAtk := (namedPermanent gProt0 "Benalish Cavalry Test").id
  let pShr := (namedPermanent gProt0 "Shroud Guard Flanking Test").id
  let pHex := (namedPermanent gProt0 "Hexproof Guard Flanking Test").id
  let pPrW := (namedPermanent gProt0 "Whiteward Guard Flanking Test").id
  let gProtRes := Idle.settle
    (flDeclareBlockersToStack (flAttackIntoBlockers gProt0 #[pAtk]) #[(pShr, pAtk), (pHex, pAtk), (pPrW, pAtk)]) 40
  let nonTargetingOk :=
    gProtRes.power (gProtRes.object! pShr) == 1 && gProtRes.toughness (gProtRes.object! pShr) == 1 &&
    gProtRes.power (gProtRes.object! pHex) == 1 && gProtRes.toughness (gProtRes.object! pHex) == 1 &&
    gProtRes.power (gProtRes.object! pPrW) == 1 && gProtRes.toughness (gProtRes.object! pPrW) == 1
  -- (iv) APNAP ordering with Bushido 1 (CR 603.3b / 101.4 / 702.45a):
  -- Defending 1/1 Samurai with Bushido 1 blocks Active 2/2 with Flanking ->
  -- AP's Flanking goes on bottom, NAP's Bushido 1 goes on top -> Bushido resolves first (2/2),
  -- then Flanking resolves (1/1) -> Samurai SURVIVES Declare Blockers as 1/1!
  let gApnap0 := addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flBushido11 ⟨1⟩ ⟨1⟩
  let apAtk := (namedPermanent gApnap0 "Benalish Cavalry Test").id
  let apSam := (namedPermanent gApnap0 "Samurai Squire Flanking Test").id
  let gApnapStack := flDeclareBlockersToStack (flAttackIntoBlockers gApnap0 #[apAtk]) #[(apSam, apAtk)]
  let gApnapRes := Idle.settle gApnapStack 30
  let apnapBushidoOk :=
    gApnapStack.stack.size == 2 &&
    onBattlefield gApnapRes "Samurai Squire Flanking Test" &&
    gApnapRes.power (gApnapRes.object! apSam) == 1 &&
    gApnapRes.toughness (gApnapRes.object! apSam) == 1
  noInterveningIfOk && noRetroOk && nonTargetingOk && apnapBushidoOk

-- 2d. Combat paths: Myriad (CR 702.116), planeswalker attacks incl. CR 506.4c destruction,
-- crewed Vehicles (CR 702.122), Menace (CR 702.111), First strike, Double strike, Lifelink,
-- and 0-power flanking attacker
#guard
  -- (i) Myriad entering attacking before Declare Blockers in 3-player FFA -> token copy's
  -- Flanking triggers when blocked by a non-flanking creature!
  let gMyr0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := gMyr0.activePlayer
  let opps3 := gMyr0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let gMyr1 := addPermanent (addPermanent gMyr0 flMyriadFlanker ap3 ap3) flVanilla22 opp3B opp3B
  let myrOrig := (namedPermanent gMyr1 "Legion Cavalry Test").id
  let myrBlkB := (namedPermanent gMyr1 "Vanilla Bear Flanking Test").id
  let gMyrAtk := skipToPending gMyr1 .declareAttackers 40
  let gMyrDecl := mustApply gMyrAtk ap3 (.declareAttackers #[myrOrig] (defender := some opp3A))
  -- Resolve Myriad trigger (accepting token creation via `Idle.settle`) to reach Declare Blockers!
  let gMyrBlkStep := skipToPending (Idle.settle gMyrDecl 40) .declareBlockers 40
  let myrTok? := gMyrBlkStep.battlefield.find? fun o =>
    gMyrBlkStep.name o == "Legion Cavalry Test" && o.id != myrOrig
  let myriadOk :=
    match myrTok? with
    | none => false
    | some tok =>
      -- Advance through opp3A declaring no blockers to opp3B declaring myrBlkB blocking tok
      let gMyrB :=
        if gMyrBlkStep.currentBlockersPlayer == opp3B then gMyrBlkStep
        else mustApply gMyrBlkStep gMyrBlkStep.currentBlockersPlayer (.declareBlockers #[])
      let gMyrRes := Idle.settle (flDeclareBlockersToStack gMyrB #[(myrBlkB, tok.id)]) 30
      gMyrRes.power (gMyrRes.object! myrBlkB) == 1 &&
      gMyrRes.toughness (gMyrRes.object! myrBlkB) == 1
  -- (ii) Planeswalker attack + CR 506.4c planeswalker destruction while Flanking is on stack:
  let gPw0 := addToHand (addPermanent (addPermanent (FraRulingTests.enterPermanent flMain flTestPlaneswalker ⟨1⟩)
    flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) flDestroyPw ⟨0⟩
  let pwAtk := (namedPermanent gPw0 "Benalish Cavalry Test").id
  let pwId := (namedPermanent gPw0 "Test Walker Flanking").id
  let pwBlk := (namedPermanent gPw0 "Vanilla Bear Flanking Test").id
  let pwKill := (handCardNamed gPw0 ⟨0⟩ "Downfall Flanking Test").id
  let gPwStack := flEveryColor (flDeclareBlockersToStack (flAttackIntoBlockers gPw0 #[pwAtk] (pwId? := some pwId)) #[(pwBlk, pwAtk)]) ⟨0⟩ 4
  let gPwAfter := Idle.settle
    (mustApply (mustApply (mustApply gPwStack ⟨0⟩ (.cast pwKill)) ⟨0⟩ (.target (.permanent pwId))) ⟨0⟩ .pay) 30
  let planeswalkerOk :=
    !onBattlefield gPwAfter "Test Walker Flanking" &&
    gPwAfter.power (gPwAfter.object! pwBlk) == 1 &&
    gPwAfter.toughness (gPwAfter.object! pwBlk) == 1
  -- (iii) Crewed Vehicle with Flanking triggers when blocked!
  let gVh0 := addPermanent (addPermanent (addPermanent flMain flVehicleFlanker ⟨0⟩ ⟨0⟩)
    flVanilla11 ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let vhId := (namedPermanent gVh0 "Flanking Chariot Test").id
  let vhPilot := (namedPermanent gVh0 "Vanilla Soldier Flanking Test").id
  let vhBlk := (namedPermanent gVh0 "Vanilla Bear Flanking Test").id
  let gVhCrew := Idle.settle (mustApply (mustApply gVh0 ⟨0⟩ (.activate vhId 0)) ⟨0⟩ (.choosePermanents #[vhPilot])) 20
  let gVhRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gVhCrew #[vhId]) #[(vhBlk, vhId)]) 20
  let vehicleOk :=
    gVhRes.power (gVhRes.object! vhBlk) == 1 && gVhRes.toughness (gVhRes.object! vhBlk) == 1
  -- (iv) Menace + Flanking blocked by two 1/1s -> BOTH die before combat damage!
  let gMen0 := addPermanent (addPermanent (addPermanent flMain flMenaceKnight ⟨0⟩ ⟨0⟩)
    flVanilla11 ⟨1⟩ ⟨1⟩) flFirstStrike11 ⟨1⟩ ⟨1⟩
  let menAtk := (namedPermanent gMen0 "Dread Lancer Test").id
  let menB1 := (namedPermanent gMen0 "Vanilla Soldier Flanking Test").id
  let menB2 := (namedPermanent gMen0 "First Strike Squire Test").id
  let gMenRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gMen0 #[menAtk]) #[(menB1, menAtk), (menB2, menAtk)]) 30
  let menaceOk :=
    !onBattlefield gMenRes "Vanilla Soldier Flanking Test" &&
    !onBattlefield gMenRes "First Strike Squire Test"
  -- (v) First strike, Double strike, Lifelink, and 0-power flanking attackers!
  let gFs0 := addPermanent (addPermanent flMain flFirstStrikeKnight ⟨0⟩ ⟨0⟩) flVanilla33 ⟨1⟩ ⟨1⟩
  let fsAtk := (namedPermanent gFs0 "Knight of Sursi Test").id
  let fsBlk := (namedPermanent gFs0 "Vanilla Centaur Flanking Test").id
  -- 3/3 becomes 2/2 -> 2/2 First strike kills it in first strike step taking 0 damage!
  let gFsPost := skipTo (Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gFs0 #[fsAtk]) #[(fsBlk, fsAtk)]) 20) .postcombatMain 40
  let gDs0 := addPermanent (addPermanent flMain flDoubleStrikeKnight ⟨0⟩ ⟨0⟩) flVanilla33 ⟨1⟩ ⟨1⟩
  let dsAtk := (namedPermanent gDs0 "Twinblade Lancer Test").id
  let dsBlk := (namedPermanent gDs0 "Vanilla Centaur Flanking Test").id
  let gDsPost := skipTo (Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gDs0 #[dsAtk]) #[(dsBlk, dsAtk)]) 20) .postcombatMain 40
  let gLl0 := addPermanent (addPermanent flMain flLifelinkKnight ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let llAtk := (namedPermanent gLl0 "Vampiric Lancer Test").id
  let llBlk := (namedPermanent gLl0 "Vanilla Bear Flanking Test").id
  let gLlPost := skipTo (Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gLl0 #[llAtk]) #[(llBlk, llAtk)]) 20) .postcombatMain 40
  let gZp0 := addPermanent (addPermanent flMain flZeroPowerKnight ⟨0⟩ ⟨0⟩) flVanilla11 ⟨1⟩ ⟨1⟩
  let zpAtk := (namedPermanent gZp0 "Shieldbearer Lancer Test").id
  let zpBlk := (namedPermanent gZp0 "Vanilla Soldier Flanking Test").id
  let gZpRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gZp0 #[zpAtk]) #[(zpBlk, zpAtk)]) 20
  let combatKeywordsOk :=
    onBattlefield gFsPost "Knight of Sursi Test" && (gFsPost.object! fsAtk).status.damage == 0 &&
    !onBattlefield gFsPost "Vanilla Centaur Flanking Test" &&
    onBattlefield gDsPost "Twinblade Lancer Test" && (gDsPost.object! dsAtk).status.damage == 0 &&
    !onBattlefield gDsPost "Vanilla Centaur Flanking Test" &&
    onBattlefield gLlPost "Vampiric Lancer Test" && (gLlPost.player ⟨0⟩).life == 22 &&
    !onBattlefield gZpRes "Vanilla Soldier Flanking Test"
  myriadOk && planeswalkerOk && vehicleOk && menaceOk && combatKeywordsOk

/-! ### 3. Mid-Stack Attacker & Blocker Edge Cases, Cleanup Expiry & Multiple Combats -/

-- 3a. Mid-stack attacker state changes (CR 113.7a ability loss, destroy, bounce, blink CR 400.7,
-- phasing out CR 702.26b, removal from combat CR 506.4, control change): trigger already on stack
-- ALWAYS still resolves and gives the blocking creature -1/-1 until end of turn!
#guard
  let g0 := addToHand (addToHand (addToHand (addToHand (addToHand (addToHand
    (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩)
    flLoseAllInstant ⟨0⟩) flMurder ⟨0⟩) flBounce ⟨0⟩) flBlink ⟨0⟩) flPhaseOut ⟨0⟩) flSteal ⟨1⟩
  let atkId := (namedPermanent g0 "Benalish Cavalry Test").id
  let blkId := (namedPermanent g0 "Vanilla Bear Flanking Test").id
  let gStack := flEveryColor (flEveryColor (flDeclareBlockersToStack (flAttackIntoBlockers g0 #[atkId]) #[(blkId, atkId)]) ⟨0⟩ 6) ⟨1⟩ 6
  let spLose := (handCardNamed gStack ⟨0⟩ "Humble Flanking Test").id
  let spKill := (handCardNamed gStack ⟨0⟩ "Murder Flanking Test").id
  let spBnc := (handCardNamed gStack ⟨0⟩ "Unsummon Flanking Test").id
  let spBlk := (handCardNamed gStack ⟨0⟩ "Blink Flanking Test").id
  let spPho := (handCardNamed gStack ⟨0⟩ "Phase Out Flanking Test").id
  let spStl := (handCardNamed gStack ⟨1⟩ "Steal Flanking Test").id
  let gLose := Idle.settle (mustApply (mustApply (mustApply gStack ⟨0⟩ (.cast spLose)) ⟨0⟩ (.target (.permanent atkId))) ⟨0⟩ .pay) 30
  let gKill := Idle.settle (mustApply (mustApply (mustApply gStack ⟨0⟩ (.cast spKill)) ⟨0⟩ (.target (.permanent atkId))) ⟨0⟩ .pay) 30
  let gBnc := Idle.settle (mustApply (mustApply (mustApply gStack ⟨0⟩ (.cast spBnc)) ⟨0⟩ (.target (.permanent atkId))) ⟨0⟩ .pay) 30
  let gBlk := Idle.settle (mustApply (mustApply (mustApply gStack ⟨0⟩ (.cast spBlk)) ⟨0⟩ (.target (.permanent atkId))) ⟨0⟩ .pay) 30
  let gPho := Idle.settle (mustApply (mustApply (mustApply gStack ⟨0⟩ (.cast spPho)) ⟨0⟩ (.target (.permanent atkId))) ⟨0⟩ .pay) 30
  let gRfc := Idle.settle (gStack.removeFromCombat (gStack.object! atkId)) 30
  let gStlP1 := mustApply gStack ⟨0⟩ .pass
  let gStl := Idle.settle (mustApply (mustApply (mustApply gStlP1 ⟨1⟩ (.cast spStl)) ⟨1⟩ (.target (.permanent atkId))) ⟨1⟩ .pay) 30
  gLose.power (gLose.object! blkId) == 1 && gLose.toughness (gLose.object! blkId) == 1 &&
  !onBattlefield gKill "Benalish Cavalry Test" && gKill.power (gKill.object! blkId) == 1 &&
  !onBattlefield gBnc "Benalish Cavalry Test" && gBnc.power (gBnc.object! blkId) == 1 &&
  gBlk.power (gBlk.object! blkId) == 1 &&
  (gPho.object! atkId).status.phasedOut && gPho.power (gPho.object! blkId) == 1 &&
  gRfc.power (gRfc.object! blkId) == 1 &&
  gStl.controlledBy (gStl.object! atkId) ⟨1⟩ && gStl.power (gStl.object! blkId) == 1

-- 3b. Mid-stack blocker state changes (CR 506.4 remove from combat still gets -1/-1;
-- destroy, bounce, blink CR 400.7, phasing out CR 702.26b resolve cleanly with no effect),
-- CR 514.2 cleanup expiry, and multiple combat phases stacking -1/-1 twice
#guard
  -- (i) Blocker mid-stack changes:
  let g0 := addToHand (addToHand (addToHand (addToHand
    (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flVanilla33 ⟨1⟩ ⟨1⟩)
    flMurder ⟨0⟩) flBounce ⟨0⟩) flPhaseOut ⟨0⟩) flBlink ⟨1⟩
  let atkId := (namedPermanent g0 "Benalish Cavalry Test").id
  let blkId := (namedPermanent g0 "Vanilla Centaur Flanking Test").id
  let gStack := flEveryColor (flEveryColor (flDeclareBlockersToStack (flAttackIntoBlockers g0 #[atkId]) #[(blkId, atkId)]) ⟨0⟩ 6) ⟨1⟩ 6
  let spKill := (handCardNamed gStack ⟨0⟩ "Murder Flanking Test").id
  let spBnc := (handCardNamed gStack ⟨0⟩ "Unsummon Flanking Test").id
  let spPho := (handCardNamed gStack ⟨0⟩ "Phase Out Flanking Test").id
  let spBlk := (handCardNamed gStack ⟨1⟩ "Blink Flanking Test").id
  -- Blocker removed from combat while staying on battlefield -> STILL gets -1/-1 (2/2)!
  let gRfc := Idle.settle (gStack.removeFromCombat (gStack.object! blkId)) 30
  let gKill := Idle.settle (mustApply (mustApply (mustApply gStack ⟨0⟩ (.cast spKill)) ⟨0⟩ (.target (.permanent blkId))) ⟨0⟩ .pay) 30
  let gBnc := Idle.settle (mustApply (mustApply (mustApply gStack ⟨0⟩ (.cast spBnc)) ⟨0⟩ (.target (.permanent blkId))) ⟨0⟩ .pay) 30
  let gPho := Idle.settle (mustApply (mustApply (mustApply gStack ⟨0⟩ (.cast spPho)) ⟨0⟩ (.target (.permanent blkId))) ⟨0⟩ .pay) 30
  let gBlkP1 := mustApply gStack ⟨0⟩ .pass
  let gBlk := Idle.settle (mustApply (mustApply (mustApply gBlkP1 ⟨1⟩ (.cast spBlk)) ⟨1⟩ (.target (.permanent blkId))) ⟨1⟩ .pay) 30
  let blinkedNew := namedPermanent gBlk "Vanilla Centaur Flanking Test"
  let blockerEdgeOk :=
    gRfc.power (gRfc.object! blkId) == 2 && gRfc.toughness (gRfc.object! blkId) == 2 &&
    !onBattlefield gKill "Vanilla Centaur Flanking Test" && gKill.stack.isEmpty &&
    !onBattlefield gBnc "Vanilla Centaur Flanking Test" && gBnc.stack.isEmpty &&
    (gPho.object! blkId).status.phasedOut && gPho.stack.isEmpty &&
    blinkedNew.id != blkId &&
    gBlk.power blinkedNew == 3 && gBlk.toughness blinkedNew == 3
  -- (ii) CR 514.2 cleanup expiry: surviving 3/3 blocker stays 2/2 in Postcombat Main,
  -- then reverts to 3/3 on the next turn after Cleanup!
  let gDur0 := addPermanent (addPermanent flMain flZeroPowerKnight ⟨0⟩ ⟨0⟩) flVanilla33 ⟨1⟩ ⟨1⟩
  let durAtk := (namedPermanent gDur0 "Shieldbearer Lancer Test").id
  let durBlk := (namedPermanent gDur0 "Vanilla Centaur Flanking Test").id
  let gDurPost := skipTo (Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gDur0 #[durAtk]) #[(durBlk, durAtk)]) 20) .postcombatMain 40
  let gDurNext := flNextMainOf gDurPost ⟨1⟩
  let cleanupExpiryOk :=
    gDurPost.power (gDurPost.object! durBlk) == 2 && gDurPost.toughness (gDurPost.object! durBlk) == 2 &&
    gDurNext.power (gDurNext.object! durBlk) == 3 && gDurNext.toughness (gDurNext.object! durBlk) == 3
  -- (iii) Extra combat phase: blocking a 0/3 Flanking creature in combat 1 (-1/-1 -> 2/2)
  -- and again in combat 2 (-1/-1 -> 1/1) stacks to -2/-2 until end of turn!
  let gEc0 := addToHand (flEveryColor (addPermanent (addPermanent flMain flZeroPowerKnight ⟨0⟩ ⟨0⟩) flVanilla33 ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) flExtraCombat ⟨0⟩
  let ecAtk := (namedPermanent gEc0 "Shieldbearer Lancer Test").id
  let ecBlk := (namedPermanent gEc0 "Vanilla Centaur Flanking Test").id
  let ecSpell := (handCardNamed gEc0 ⟨0⟩ "Relentless Cavalry Test").id
  let gEcPost1 := skipTo (Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gEc0 #[ecAtk]) #[(ecBlk, ecAtk)]) 20) .postcombatMain 40
  let gEcCast := Idle.settle (mustApply (mustApply (flEveryColor gEcPost1 ⟨0⟩ 6) ⟨0⟩ (.cast ecSpell)) ⟨0⟩ .pay) 30
  let gEcRes2 := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gEcCast #[ecAtk]) #[(ecBlk, ecAtk)]) 30
  let extraCombatOk :=
    gEcPost1.power (gEcPost1.object! ecBlk) == 2 && gEcPost1.toughness (gEcPost1.object! ecBlk) == 2 &&
    gEcRes2.power (gEcRes2.object! ecBlk) == 1 && gEcRes2.toughness (gEcRes2.object! ecBlk) == 1
  blockerEdgeOk && cleanupExpiryOk && extraCombatOk

/-! ### 4. CR 702.25b Cumulative Multiple Instances -/

-- 4a. Printed duplicates, multi-flanking × multi-blockers (4 triggers), *Cavalry Master* & dual
-- *Cavalry Master*s, *Stifle*, printed + tribal lord + Equipment (3 instances), and double-cast
-- temporary grant with CR 514.2 cleanup expiry
#guard
  -- (i) Printed duplicate `Flanking, flanking` blocked by 2/2 -> 2 triggers -> 0/0 -> dies in Declare Blockers!
  let gDup0 := addPermanent (addPermanent flMain flDoubleFlanking ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let dupAtk := (namedPermanent gDup0 "Twin Flanker Test").id
  let dupBlk := (namedPermanent gDup0 "Vanilla Bear Flanking Test").id
  let gDupStack := flDeclareBlockersToStack (flAttackIntoBlockers gDup0 #[dupAtk]) #[(dupBlk, dupAtk)]
  let gDupRes := Idle.settle gDupStack 30
  let dupOk :=
    gDupStack.stack.size == 2 &&
    !onBattlefield gDupRes "Vanilla Bear Flanking Test"
  -- (ii) 2x Flanking attacker blocked by TWO 3/3s without Flanking -> 4 triggers (2 on each) -> both become 1/1!
  let g2x2 := addPermanent (addPermanent (addPermanent flMain flDoubleFlanking ⟨0⟩ ⟨0⟩) flVanilla33 ⟨1⟩ ⟨1⟩) flVanilla33B ⟨1⟩ ⟨1⟩
  let a22 := (namedPermanent g2x2 "Twin Flanker Test").id
  let b22a := (namedPermanent g2x2 "Vanilla Centaur Flanking Test").id
  let b22b := (namedPermanent g2x2 "Vanilla Centaur B Flanking Test").id
  let g2x2Stack := flDeclareBlockersToStack (flAttackIntoBlockers g2x2 #[a22]) #[(b22a, a22), (b22b, a22)]
  let g2x2Res := Idle.settle g2x2Stack 40
  let twoByTwoOk :=
    g2x2Stack.stack.size == 4 &&
    g2x2Res.power (g2x2Res.object! b22a) == 1 && g2x2Res.toughness (g2x2Res.object! b22a) == 1 &&
    g2x2Res.power (g2x2Res.object! b22b) == 1 && g2x2Res.toughness (g2x2Res.object! b22b) == 1
  -- (iii) *Cavalry Master* ("Other creatures you control with flanking have flanking."):
  -- *Benalish Cavalry* gets 2 instances (-2/-2 -> kills 2/2); *Cavalry Master* itself stays at 1 instance (-1/-1)!
  let gCm0 := addPermanent (addPermanent (addPermanent (addPermanent flMain flCavalryMaster ⟨0⟩ ⟨0⟩)
    flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) flVanilla33 ⟨1⟩ ⟨1⟩
  let cmId := (namedPermanent gCm0 "Cavalry Master Test").id
  let cavCm := (namedPermanent gCm0 "Benalish Cavalry Test").id
  let cmB22 := (namedPermanent gCm0 "Vanilla Bear Flanking Test").id
  let cmB33 := (namedPermanent gCm0 "Vanilla Centaur Flanking Test").id
  let gCmRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gCm0 #[cavCm, cmId])
    #[(cmB22, cavCm), (cmB33, cmId)]) 40
  let cavalryMasterOk :=
    KeywordAbility.countSimple (gCm0.currentKeywords (gCm0.object! cavCm)) (.mechanic .flanking) == 2 &&
    KeywordAbility.countSimple (gCm0.currentKeywords (gCm0.object! cmId)) (.mechanic .flanking) == 1 &&
    !onBattlefield gCmRes "Vanilla Bear Flanking Test" &&
    gCmRes.power (gCmRes.object! cmB33) == 2 && gCmRes.toughness (gCmRes.object! cmB33) == 2
  -- (iv) Dual *Cavalry Master*s + *Benalish Cavalry* -> 3 instances on Cavalry -> kills 3/3 in Declare Blockers!
  let gCm2 := addPermanent (addPermanent (addPermanent (addPermanent flMain flCavalryMaster ⟨0⟩ ⟨0⟩)
    flCavalryMaster ⟨0⟩ ⟨0⟩) flCavalry ⟨0⟩ ⟨0⟩) flVanilla33 ⟨1⟩ ⟨1⟩
  let cavCm2 := (namedPermanent gCm2 "Benalish Cavalry Test").id
  let cm2B33 := (namedPermanent gCm2 "Vanilla Centaur Flanking Test").id
  let gCm2Res := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gCm2 #[cavCm2]) #[(cm2B33, cavCm2)]) 40
  let dualCavalryMasterOk :=
    KeywordAbility.countSimple (gCm2.currentKeywords (gCm2.object! cavCm2)) (.mechanic .flanking) == 3 &&
    !onBattlefield gCm2Res "Vanilla Centaur Flanking Test"
  -- (v) *Stifle* counters one of two Flanking triggers while the second resolves -> 2/2 survives as 1/1!
  let gStf0 := addToHand (flEveryColor (addPermanent (addPermanent flMain flDoubleFlanking ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) ⟨1⟩ 4) flStifle ⟨1⟩
  let stfAtk := (namedPermanent gStf0 "Twin Flanker Test").id
  let stfBlk := (namedPermanent gStf0 "Vanilla Bear Flanking Test").id
  let stfCard := (handCardNamed gStf0 ⟨1⟩ "Stifle Flanking Test").id
  let gStfStack := flEveryColor (flDeclareBlockersToStack (flAttackIntoBlockers gStf0 #[stfAtk]) #[(stfBlk, stfAtk)]) ⟨1⟩ 4
  let topTrigId := gStfStack.stack.back!.objectId
  let gStfP1 := mustApply gStfStack ⟨0⟩ .pass
  let gStfRes := Idle.settle
    (mustApply (mustApply (mustApply gStfP1 ⟨1⟩ (.cast stfCard)) ⟨1⟩ (.target (.card topTrigId))) ⟨1⟩ .pay) 30
  let stifleOk :=
    onBattlefield gStfRes "Vanilla Bear Flanking Test" &&
    gStfRes.power (gStfRes.object! stfBlk) == 1 && gStfRes.toughness (gStfRes.object! stfBlk) == 1
  -- (vi) Printed + tribal lord + Equipment = 3 instances (-3/-3 kills 3/3 in Declare Blockers)!
  let gSt3 := flEveryColor (addPermanent (addPermanent (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩)
    flTribalLord ⟨0⟩ ⟨0⟩) flEquipment ⟨0⟩ ⟨0⟩) flVanilla33 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let st3Cav := (namedPermanent gSt3 "Benalish Cavalry Test").id
  let st3Eq := (namedPermanent gSt3 "Jousting Lance Test").id
  let st3B33 := (namedPermanent gSt3 "Vanilla Centaur Flanking Test").id
  let gSt3Eq := Idle.settle (mustApply (mustApply (mustApply gSt3 ⟨0⟩ (.activate st3Eq 0)) ⟨0⟩ (.target (.permanent st3Cav))) ⟨0⟩ .pay) 20
  let gSt3Res := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gSt3Eq #[st3Cav]) #[(st3B33, st3Cav)]) 40
  let stackThreeOk :=
    KeywordAbility.countSimple (gSt3Eq.currentKeywords (gSt3Eq.object! st3Cav)) (.mechanic .flanking) == 3 &&
    !onBattlefield gSt3Res "Vanilla Centaur Flanking Test"
  -- (vii) Double-cast temporary grant (*Jabari's Surge* twice on vanilla 2/2) -> 2 instances (-2/-2 kills 2/2),
  -- then both expire at CR 514.2 cleanup!
  let gTmp0 := addToHand (addToHand (flEveryColor (addPermanent (addPermanent flMain flVanilla22 ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) ⟨0⟩ 6)
    flTempGrant ⟨0⟩) flTempGrant ⟨0⟩
  let tmpAtk := (gTmp0.battlefield.find? fun o => gTmp0.controlledBy o ⟨0⟩).get!.id
  let tmpBlk := (gTmp0.battlefield.find? fun o => gTmp0.controlledBy o ⟨1⟩).get!.id
  let tg1 := (handCardNamed gTmp0 ⟨0⟩ "Jabari's Surge Test").id
  let gTmp1 := Idle.settle (mustApply (mustApply (mustApply gTmp0 ⟨0⟩ (.cast tg1)) ⟨0⟩ (.target (.permanent tmpAtk))) ⟨0⟩ .pay) 20
  let tg2 := (handCardNamed gTmp1 ⟨0⟩ "Jabari's Surge Test").id
  let gTmp2 := Idle.settle (mustApply (mustApply (mustApply gTmp1 ⟨0⟩ (.cast tg2)) ⟨0⟩ (.target (.permanent tmpAtk))) ⟨0⟩ .pay) 20
  let gTmpRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gTmp2 #[tmpAtk]) #[(tmpBlk, tmpAtk)]) 30
  let gTmpNext := flNextMainOf gTmpRes ⟨1⟩
  let doubleTempOk :=
    KeywordAbility.countSimple (gTmp2.currentKeywords (gTmp2.object! tmpAtk)) (.mechanic .flanking) == 2 &&
    gTmpRes.battlefield.any (·.id == tmpAtk) &&
    !gTmpRes.battlefield.any (·.id == tmpBlk) &&
    KeywordAbility.countSimple (gTmpNext.currentKeywords (gTmpNext.object! tmpAtk)) (.mechanic .flanking) == 0
  dupOk && twoByTwoOk && cavalryMasterOk && dualCavalryMasterOk && stifleOk && stackThreeOk && doubleTempOk

/-! ### 5. CR 613 Layers 1a/3/6/7b–7d, Morph, CR 603.2d Doubling, FFA, 2HG & Determinism -/

-- 5a. Layer 1a copies (CR 707.2), Layer 3 text-change immunity (CR 612.2), and Layer 7b/7c/7d
-- (`setBasePT` CR 613.4b & `switchPT` CR 613.4d with Layer 7c Flanking CR 613.4c)
#guard
  -- (i) Clone enters as a copy of *Benalish Cavalry* -> copies Flanking and triggers when blocked!
  let gCl0 := addToHand (flEveryColor (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) flClone ⟨0⟩
  let clSrc := (namedPermanent gCl0 "Benalish Cavalry Test").id
  let clCard := (handCardNamed gCl0 ⟨0⟩ "Cavalry Clone Test").id
  let gClCast := mustApply (mustApply (mustApply (mustApply gCl0 ⟨0⟩ (.cast clCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gClDone : Game :=
    match gClCast.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some clSrc) with
      | some cid => Idle.settle (mustApply gClCast p (.chooseReplacement cid)) 20
      | none => Idle.settle gClCast 20
    | _ => Idle.settle gClCast 20
  let clObj? := gClDone.battlefield.find? fun o => gClDone.name o == "Benalish Cavalry Test" && o.id != clSrc
  let cloneOk :=
    match clObj? with
    | none => false
    | some clObj =>
      let gClNext := flNextMainOf gClDone ⟨0⟩
      let clBlk := (namedPermanent gClNext "Vanilla Bear Flanking Test").id
      let gClRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gClNext #[clObj.id]) #[(clBlk, clObj.id)]) 20
      gClDone.hasSimpleKeyword clObj (.mechanic .flanking) &&
      gClRes.power (gClRes.object! clBlk) == 1 && gClRes.toughness (gClRes.object! clBlk) == 1
  -- (ii) Layer 3 text-change immunity (CR 612.2): replacing `white -> green` and `Knight -> Goblin`
  -- leaves Flanking untouched and functioning!
  let gTc0 := addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let tcAtk := (namedPermanent gTc0 "Benalish Cavalry Test").id
  let tcBlk := (namedPermanent gTc0 "Vanilla Bear Flanking Test").id
  let gTc1 := gTc0.createEffect (.layered (.objects #[tcAtk]) (.text (.replaceColorWord .white .green)) .indefinite)
  let gTc2 := gTc1.createEffect (.layered (.objects #[tcAtk]) (.text (.replaceCreatureType .knight .goblin)) .indefinite)
  let gTcRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gTc2 #[tcAtk]) #[(tcBlk, tcAtk)]) 20
  let textChangeOk :=
    gTc2.hasSimpleKeyword (gTc2.object! tcAtk) (.mechanic .flanking) &&
    gTcRes.power (gTcRes.object! tcBlk) == 1 && gTcRes.toughness (gTcRes.object! tcBlk) == 1
  -- (iii) Layer 7b `setBasePT` (CR 613.4b) + Layer 7c Flanking (CR 613.4c):
  -- 2/2 blocker gets Flanking (-1/-1 -> 1/1), then `setBasePT 3/3` sets Layer 7b base to 3/3,
  -- so Layer 7c -1/-1 applies AFTER 7b -> final P/T is 2/2!
  let g7b0 := addToHand (flEveryColor (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) flSetBase33 ⟨0⟩
  let a7b := (namedPermanent g7b0 "Benalish Cavalry Test").id
  let b7b := (namedPermanent g7b0 "Vanilla Bear Flanking Test").id
  let sp7b := (handCardNamed g7b0 ⟨0⟩ "Set Base Flanking Test").id
  let g7bFlk := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers g7b0 #[a7b]) #[(b7b, a7b)]) 20
  let g7bDone := Idle.settle (mustApply (mustApply (mustApply (flEveryColor g7bFlk ⟨0⟩ 4) ⟨0⟩ (.cast sp7b)) ⟨0⟩ (.target (.permanent b7b))) ⟨0⟩ .pay) 20
  let layer7bOk :=
    g7bDone.power (g7bDone.object! b7b) == 2 && g7bDone.toughness (g7bDone.object! b7b) == 2
  -- (iv) Layer 7c Flanking (CR 613.4c) + Layer 7d `switchPT` (CR 613.4d):
  -- 1/4 blocker gets Flanking (-1/-1 -> 0/3 in Layer 7c), then `switchPT` switches in Layer 7d -> 3/0 -> dies to CR 704.5f SBA!
  let g7d0 := addToHand (flEveryColor (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flVanilla14 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) flSwitchPT ⟨0⟩
  let a7d := (namedPermanent g7d0 "Benalish Cavalry Test").id
  let b7d := (namedPermanent g7d0 "Shield Guard Flanking Test").id
  let sp7d := (handCardNamed g7d0 ⟨0⟩ "Switch Stats Flanking Test").id
  let g7dFlk := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers g7d0 #[a7d]) #[(b7d, a7d)]) 20
  let g7dDone := Idle.settle (mustApply (mustApply (mustApply (flEveryColor g7dFlk ⟨0⟩ 4) ⟨0⟩ (.cast sp7d)) ⟨0⟩ (.target (.permanent b7d))) ⟨0⟩ .pay) 20
  let layer7dOk :=
    g7dFlk.power (g7dFlk.object! b7d) == 0 && g7dFlk.toughness (g7dFlk.object! b7d) == 3 &&
    !onBattlefield g7dDone "Shield Guard Flanking Test"
  cloneOk && textChangeOk && layer7bOk && layer7dOk

-- 5b. Layer 6 grants (global lord, Aura, Emblem, token, `Max speed —` incl. CR 702.178b
-- non-battlefield guard, `Solved —`, `∞ —`, Backup CR 702.165) on BOTH attackers and blockers
#guard
  -- (i) Global & tribal lords on attacker -> triggers; global lord on blocker -> prevents Flanking!
  let gGlAtk0 := addPermanent (addPermanent (addPermanent flMain flGlobalLord ⟨0⟩ ⟨0⟩) flVanilla22 ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let glA := (gGlAtk0.battlefield.find? fun o => gGlAtk0.name o == "Vanilla Bear Flanking Test" && gGlAtk0.controlledBy o ⟨0⟩).get!.id
  let glB := (gGlAtk0.battlefield.find? fun o => gGlAtk0.name o == "Vanilla Bear Flanking Test" && gGlAtk0.controlledBy o ⟨1⟩).get!.id
  let gGlAtkRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gGlAtk0 #[glA]) #[(glB, glA)]) 20
  let gGlBlk0 := addPermanent (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flGlobalLord ⟨1⟩ ⟨1⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let glBA := (namedPermanent gGlBlk0 "Benalish Cavalry Test").id
  let glBB := (namedPermanent gGlBlk0 "Vanilla Bear Flanking Test").id
  let gGlBlkStack := flDeclareBlockersToStack (flAttackIntoBlockers gGlBlk0 #[glBA]) #[(glBB, glBA)]
  -- Tribal lord grants Flanking to Knights only, not Bears:
  let gTrL0 := addPermanent (addPermanent (addPermanent (addPermanent flMain flTribalLord ⟨0⟩ ⟨0⟩)
    flVanillaKnight ⟨0⟩ ⟨0⟩) flVanilla22 ⟨0⟩ ⟨0⟩) flVanilla33 ⟨1⟩ ⟨1⟩
  let trKn := (namedPermanent gTrL0 "Squire Knight Flanking Test").id
  let trBr := (namedPermanent gTrL0 "Vanilla Bear Flanking Test").id
  let trBlk := (namedPermanent gTrL0 "Vanilla Centaur Flanking Test").id
  let gTrKnRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gTrL0 #[trKn]) #[(trBlk, trKn)]) 20
  let gTrBrStack := flDeclareBlockersToStack (flAttackIntoBlockers gTrL0 #[trBr]) #[(trBlk, trBr)]
  let globalLordOk :=
    gGlAtkRes.power (gGlAtkRes.object! glB) == 1 &&
    gGlBlkStack.stack.isEmpty &&
    gGlBlkStack.power (gGlBlkStack.object! glBB) == 2 &&
    gTrKnRes.power (gTrKnRes.object! trBlk) == 2 &&
    gTrBrStack.stack.isEmpty
  -- (ii) Aura grant & command-zone Emblem grant:
  let gAu0 := addToHand (flEveryColor (addPermanent (addPermanent flMain flVanilla22 ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) flAura ⟨0⟩
  let auA := (gAu0.battlefield.find? fun o => gAu0.controlledBy o ⟨0⟩).get!.id
  let auB := (gAu0.battlefield.find? fun o => gAu0.controlledBy o ⟨1⟩).get!.id
  let auCard := (handCardNamed gAu0 ⟨0⟩ "Cavalry Pennant Test").id
  let gAu1 := Idle.settle (mustApply (mustApply (mustApply gAu0 ⟨0⟩ (.cast auCard)) ⟨0⟩ (.target (.permanent auA))) ⟨0⟩ .pay) 20
  let gAuRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gAu1 #[auA]) #[(auB, auA)]) 20
  let embSpec : EmblemSpec := {
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] }
        (.grantKeywords #[Keyword.flanking])]
  }
  let gEm1 := (addPermanent (addPermanent flMain flVanilla22 ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩).applyAbilityEffect ⟨0⟩
    { body := .create (.emblem .you embSpec) } #[] none
  let emA := (gEm1.battlefield.find? fun o => gEm1.controlledBy o ⟨0⟩).get!.id
  let emB := (gEm1.battlefield.find? fun o => gEm1.controlledBy o ⟨1⟩).get!.id
  let gEmRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gEm1 #[emA]) #[(emB, emA)]) 20
  let auraEmblemOk :=
    gAuRes.power (gAuRes.object! auB) == 1 &&
    gEmRes.power (gEmRes.object! emB) == 1
  -- (iii) Token created with Flanking:
  let gTk0 := addToHand (flEveryColor (addPermanent flMain flVanilla22 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) flTokenMaker ⟨0⟩
  let tkSpell := (handCardNamed gTk0 ⟨0⟩ "Summon Lancer Test").id
  let gTk1 := Idle.settle (mustApply (mustApply gTk0 ⟨0⟩ (.cast tkSpell)) ⟨0⟩ .pay) 20
  let gTkNext := flNextMainOf gTk1 ⟨0⟩
  let tkA := (gTkNext.battlefield.find? (·.printed.isToken)).get!.id
  let tkB := (namedPermanent gTkNext "Vanilla Bear Flanking Test").id
  let gTkRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gTkNext #[tkA]) #[(tkB, tkA)]) 20
  let tokenOk :=
    gTk1.hasSimpleKeyword (gTk1.object! tkA) (.mechanic .flanking) &&
    gTkRes.power (gTkRes.object! tkB) == 1
  -- (iv) `Max speed — Flanking` (incl. CR 702.178b non-battlefield guard):
  let gMs0 := addToHand (addPermanent (addPermanent flMain flMaxSpeedCard ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) flMaxSpeedCard ⟨0⟩
  let msBf := (namedPermanent gMs0 "Speed Outrider Test").id
  let msHand := (handCardNamed gMs0 ⟨0⟩ "Speed Outrider Test").id
  let msBlk := (namedPermanent gMs0 "Vanilla Bear Flanking Test").id
  let gMsAt3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMsAt4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let gMsNoTrig := flDeclareBlockersToStack (flAttackIntoBlockers gMsAt3 #[msBf]) #[(msBlk, msBf)]
  let gMsYesRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gMsAt4 #[msBf]) #[(msBlk, msBf)]) 20
  let maxSpeedOk :=
    !gMsAt3.hasSimpleKeyword (gMsAt3.object! msBf) (.mechanic .flanking) &&
    gMsNoTrig.stack.isEmpty &&
    gMsAt4.hasSimpleKeyword (gMsAt4.object! msBf) (.mechanic .flanking) &&
    !gMsAt4.hasSimpleKeyword (gMsAt4.object! msHand) (.mechanic .flanking) &&
    gMsYesRes.power (gMsYesRes.object! msBlk) == 1
  -- (v) `Solved —` Case & `∞ —` Harnessed & Backup (CR 702.165):
  let gSlv0 := addPermanent (addPermanent (addPermanent flMain flSolvedCase ⟨0⟩ ⟨0⟩) flVanilla22 ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let slvCase := (namedPermanent gSlv0 "Case of the Outrider Test").id
  let slvA := (gSlv0.battlefield.find? fun o => gSlv0.name o == "Vanilla Bear Flanking Test" && gSlv0.controlledBy o ⟨0⟩).get!.id
  let slvB := (gSlv0.battlefield.find? fun o => gSlv0.name o == "Vanilla Bear Flanking Test" && gSlv0.controlledBy o ⟨1⟩).get!.id
  let gSlv1 := gSlv0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some slvCase)
  let gSlvRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gSlv1 #[slvA]) #[(slvB, slvA)]) 20
  let gInf0 := flEveryColor (addPermanent (addPermanent flMain flInfinityCard ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let infId := (namedPermanent gInf0 "Harnessed Outrider Test").id
  let infBlk := (namedPermanent gInf0 "Vanilla Bear Flanking Test").id
  let gInf1 := Idle.settle (mustApply (mustApply gInf0 ⟨0⟩ (.activate infId 0)) ⟨0⟩ .pay) 20
  let gInfRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gInf1 #[infId]) #[(infBlk, infId)]) 20
  let gBk0 := addToHand (flEveryColor (addPermanent (addPermanent flMain flVanilla22 ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) flBackupCard ⟨0⟩
  let bkA := (gBk0.battlefield.find? fun o => gBk0.controlledBy o ⟨0⟩).get!.id
  let bkB := (gBk0.battlefield.find? fun o => gBk0.controlledBy o ⟨1⟩).get!.id
  let bkCard := (handCardNamed gBk0 ⟨0⟩ "Cavalry Instructor Test").id
  let gBkEtb := mustApply (mustApply (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBk1 :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkA))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gBk1 #[bkA]) #[(bkB, bkA)]) 20
  let mechanicsOk :=
    !gSlv0.hasSimpleKeyword (gSlv0.object! slvA) (.mechanic .flanking) &&
    gSlvRes.power (gSlvRes.object! slvB) == 1 &&
    !gInf0.hasSimpleKeyword (gInf0.object! infId) (.mechanic .flanking) &&
    gInfRes.power (gInfRes.object! infBlk) == 1 &&
    gBk1.hasSimpleKeyword (gBk1.object! bkA) (.mechanic .flanking) &&
    gBkRes.power (gBkRes.object! bkB) == 1
  globalLordOk && auraEmblemOk && tokenOk && maxSpeedOk && mechanicsOk

-- 5c. Layer 6 removals (`loseKeywords`, `loseAllAbilities`) on attackers & blockers,
-- CR 613.7a–b timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies
-- (*Jabari's Surge* + *Cavalry Master* and *Pegasus Charge*), and `"with"`/`"without flanking"` predicates
#guard
  -- (i) Selective `loseKeywords` & `loseAllAbilities` on attacker -> no trigger;
  -- on blocker -> blocker loses Flanking so attacker's Flanking DOES trigger!
  let gRm0 := addToHand (addToHand (flEveryColor (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flCavalry ⟨1⟩ ⟨1⟩) ⟨0⟩ 6)
    flLoseFlanking ⟨0⟩) flLoseAllInstant ⟨0⟩
  let rmAtk := (gRm0.battlefield.find? fun o => gRm0.controlledBy o ⟨0⟩).get!.id
  let rmBlk := (gRm0.battlefield.find? fun o => gRm0.controlledBy o ⟨1⟩).get!.id
  let spLoseFlk := (handCardNamed gRm0 ⟨0⟩ "Unhorsed Test").id
  let spLoseAll := (handCardNamed gRm0 ⟨0⟩ "Humble Flanking Test").id
  -- Strip Flanking from attacker -> does not trigger even vs non-flanking blocker!
  let gRmAtk0 := addToHand (flEveryColor (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) flLoseFlanking ⟨0⟩
  let raA := (namedPermanent gRmAtk0 "Benalish Cavalry Test").id
  let raB := (namedPermanent gRmAtk0 "Vanilla Bear Flanking Test").id
  let raSp := (handCardNamed gRmAtk0 ⟨0⟩ "Unhorsed Test").id
  let gRaStripped := Idle.settle (mustApply (mustApply (mustApply gRmAtk0 ⟨0⟩ (.cast raSp)) ⟨0⟩ (.target (.permanent raA))) ⟨0⟩ .pay) 20
  let gRaStack := flDeclareBlockersToStack (flAttackIntoBlockers gRaStripped #[raA]) #[(raB, raA)]
  -- Strip Flanking from flanking blocker -> attacker's Flanking NOW triggers (-1/-1)!
  let gRbStripped := Idle.settle (mustApply (mustApply (mustApply gRm0 ⟨0⟩ (.cast spLoseFlk)) ⟨0⟩ (.target (.permanent rmBlk))) ⟨0⟩ .pay) 20
  let gRbRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gRbStripped #[rmAtk]) #[(rmBlk, rmAtk)]) 20
  -- Strip all abilities from flanking blocker -> attacker's Flanking NOW triggers (-1/-1)!
  let gRbAll := Idle.settle (mustApply (mustApply (mustApply gRm0 ⟨0⟩ (.cast spLoseAll)) ⟨0⟩ (.target (.permanent rmBlk))) ⟨0⟩ .pay) 20
  let gRbAllRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gRbAll #[rmAtk]) #[(rmBlk, rmAtk)]) 20
  let removalsOk :=
    gRaStack.stack.isEmpty &&
    gRbRes.power (gRbRes.object! rmBlk) == 1 &&
    gRbAllRes.power (gRbAllRes.object! rmBlk) == 1
  -- (ii) CR 613.7a static timestamps (Humility + Outrider Banner in both entry orders) &
  -- CR 613.7b resolving-effect timestamps (grant-then-lose vs. lose-then-grant):
  let flHumility : CardDef := fromOracle [
    "Humility Flanking Test", "{2}{W}{W}", "Enchantment",
    "Creatures lose all abilities."
  ]
  let gStTsA := addPermanent (addPermanent (addPermanent (addPermanent flMain flVanilla22 ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) flHumility ⟨1⟩ ⟨1⟩) flGlobalLord ⟨0⟩ ⟨0⟩
  let stTsAtkA := (gStTsA.battlefield.find? fun o => gStTsA.name o == "Vanilla Bear Flanking Test" && gStTsA.controlledBy o ⟨0⟩).get!.id
  let stTsBlkA := (gStTsA.battlefield.find? fun o => gStTsA.name o == "Vanilla Bear Flanking Test" && gStTsA.controlledBy o ⟨1⟩).get!.id
  let gStTsB := addPermanent (addPermanent (addPermanent (addPermanent flMain flVanilla22 ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) flGlobalLord ⟨0⟩ ⟨0⟩) flHumility ⟨1⟩ ⟨1⟩
  let stTsAtkB := (gStTsB.battlefield.find? fun o => gStTsB.name o == "Vanilla Bear Flanking Test" && gStTsB.controlledBy o ⟨0⟩).get!.id
  let stTsBlkB := (gStTsB.battlefield.find? fun o => gStTsB.name o == "Vanilla Bear Flanking Test" && gStTsB.controlledBy o ⟨1⟩).get!.id
  let gTs0 := addToHand (addToHand (flEveryColor (addPermanent flMain flVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 6)
    flTempGrant ⟨0⟩) flLoseFlanking ⟨0⟩
  let tsBear := (namedPermanent gTs0 "Vanilla Bear Flanking Test").id
  let tsGr := (handCardNamed gTs0 ⟨0⟩ "Jabari's Surge Test").id
  let tsLs := (handCardNamed gTs0 ⟨0⟩ "Unhorsed Test").id
  let gGrThenLs := Idle.settle (mustApply (mustApply (mustApply
    (Idle.settle (mustApply (mustApply (mustApply gTs0 ⟨0⟩ (.cast tsGr)) ⟨0⟩ (.target (.permanent tsBear))) ⟨0⟩ .pay) 20)
    ⟨0⟩ (.cast tsLs)) ⟨0⟩ (.target (.permanent tsBear))) ⟨0⟩ .pay) 20
  let gLsThenGr := Idle.settle (mustApply (mustApply (mustApply
    (Idle.settle (mustApply (mustApply (mustApply gTs0 ⟨0⟩ (.cast tsLs)) ⟨0⟩ (.target (.permanent tsBear))) ⟨0⟩ .pay) 20)
    ⟨0⟩ (.cast tsGr)) ⟨0⟩ (.target (.permanent tsBear))) ⟨0⟩ .pay) 20
  let timestampsOk :=
    (Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gStTsA #[stTsAtkA]) #[(stTsBlkA, stTsAtkA)]) 20).power
      ((Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gStTsA #[stTsAtkA]) #[(stTsBlkA, stTsAtkA)]) 20).object! stTsBlkA) == 1 &&
    (flDeclareBlockersToStack (flAttackIntoBlockers gStTsB #[stTsAtkB]) #[(stTsBlkB, stTsAtkB)]).stack.isEmpty &&
    !gGrThenLs.hasSimpleKeyword (gGrThenLs.object! tsBear) (.mechanic .flanking) &&
    gLsThenGr.hasSimpleKeyword (gLsThenGr.object! tsBear) (.mechanic .flanking)
  -- (iii) CR 101.2 `cantHaveKeywords`: *Pike Wall* prevents opponent's Flanking (even with later grant)!
  let gCh0 := addToHand (flEveryColor (addPermanent (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩)
    flCantHaveFlanking ⟨1⟩ ⟨1⟩) flVanilla22 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) flTempGrant ⟨0⟩
  let chA := (namedPermanent gCh0 "Benalish Cavalry Test").id
  let chB := (namedPermanent gCh0 "Vanilla Bear Flanking Test").id
  let chSp := (handCardNamed gCh0 ⟨0⟩ "Jabari's Surge Test").id
  let gChGranted := Idle.settle (mustApply (mustApply (mustApply gCh0 ⟨0⟩ (.cast chSp)) ⟨0⟩ (.target (.permanent chA))) ⟨0⟩ .pay) 20
  let cantHaveOk :=
    !gCh0.hasSimpleKeyword (gCh0.object! chA) (.mechanic .flanking) &&
    !gChGranted.hasSimpleKeyword (gChGranted.object! chA) (.mechanic .flanking) &&
    (flDeclareBlockersToStack (flAttackIntoBlockers gChGranted #[chA]) #[(chB, chA)]).stack.isEmpty
  -- (iv) CR 613.8 Layer 6 dependency: *Cavalry Master* & *Pegasus Charge* on battlefield FIRST
  -- (earlier timestamp), THEN *Jabari's Surge* grants Flanking to a vanilla Bear (later timestamp) ->
  -- both keyword-dependent statics depend on the grant, so the Bear gets 2 instances of Flanking
  -- AND Flying! (A 2/2 Reach blocker blocks the Flying Bear and dies to 2x Flanking in Declare Blockers!)
  let gDep0 := addToHand (flEveryColor (addPermanent (addPermanent (addPermanent (addPermanent flMain flCavalryMaster ⟨0⟩ ⟨0⟩)
    flPredicateDepFlying ⟨0⟩ ⟨0⟩) flVanilla22 ⟨0⟩ ⟨0⟩) flReach22 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) flTempGrant ⟨0⟩
  let depA := (namedPermanent gDep0 "Vanilla Bear Flanking Test").id
  let depB := (namedPermanent gDep0 "Reach Guard Flanking Test").id
  let depSp := (handCardNamed gDep0 ⟨0⟩ "Jabari's Surge Test").id
  let gDep1 := Idle.settle (mustApply (mustApply (mustApply gDep0 ⟨0⟩ (.cast depSp)) ⟨0⟩ (.target (.permanent depA))) ⟨0⟩ .pay) 20
  let depOk :=
    !gDep0.hasSimpleKeyword (gDep0.object! depA) .flying &&
    KeywordAbility.countSimple (gDep1.currentKeywords (gDep1.object! depA)) (.mechanic .flanking) == 2 &&
    gDep1.hasSimpleKeyword (gDep1.object! depA) .flying &&
    !onBattlefield (Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gDep1 #[depA]) #[(depB, depA)]) 30) "Reach Guard Flanking Test"
  -- (v) `"with flanking"` / `"without flanking"` predicates (battlefield & graveyard):
  let gPr0 := addToGraveyard (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent flMain
    flPredicateBuff ⟨0⟩ ⟨0⟩) flWithoutCantBlock ⟨0⟩ ⟨0⟩) flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) flCavalry ⟨1⟩ ⟨1⟩) flCavalry ⟨0⟩
  let prAtk := (gPr0.battlefield.find? fun o => gPr0.name o == "Benalish Cavalry Test" && gPr0.controlledBy o ⟨0⟩).get!.id
  let prVan := (namedPermanent gPr0 "Vanilla Bear Flanking Test").id
  let prBlk := (gPr0.battlefield.find? fun o => gPr0.name o == "Benalish Cavalry Test" && gPr0.controlledBy o ⟨1⟩).get!.id
  let gPrBlk := flAttackIntoBlockers gPr0 #[prAtk]
  let gyFlankingMatches :=
    EvalExpr.evalObjects gPr0 { controller := ⟨0⟩ }
      (.inZones .yourGraveyard (.all #[.hasType .creature, .hasKeyword (.simple (.mechanic .flanking))]))
  let predOk :=
    gPr0.power (gPr0.object! prAtk) == 3 && gPr0.toughness (gPr0.object! prAtk) == 3 &&
    gPr0.power (gPr0.object! prVan) == 2 &&
    !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prAtk) &&
    gPrBlk.canBlock (gPrBlk.object! prBlk) (gPrBlk.object! prAtk) &&
    flIsErr (gPrBlk.declareBlockers ⟨1⟩ #[(prVan, prAtk)]) &&
    flIsOk (gPrBlk.declareBlockers ⟨1⟩ #[(prBlk, prAtk)]) &&
    gyFlankingMatches.size == 1
  removalsOk && timestampsOk && cantHaveOk && depOk && predOk

-- 5d. Face-down Morph masking (CR 708.2 / 708.2a / 708.8) on BOTH attackers and blockers
#guard
  -- (i) Face-down Morph attacker with printed Flanking: hidden -> 0 triggers when blocked;
  -- turning face up AFTER blocked does NOT retroactively trigger; turning face up BEFORE
  -- Declare Blockers DOES trigger; Layer 6 grant while face down triggers!
  let gFa0 := flEveryColor (addPermanent (addPermanent flMain flMorphFlanker ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let maId := (namedPermanent gFa0 "Masked Cavalry Test").id
  let maBlk := (namedPermanent gFa0 "Vanilla Bear Flanking Test").id
  let gFa := setFaceDown gFa0 maId true
  let gFaStack := flDeclareBlockersToStack (flAttackIntoBlockers gFa #[maId]) #[(maBlk, maId)]
  let gFaTurnAfter := Idle.settle (mustApply (mustApply (flEveryColor gFaStack ⟨0⟩ 6) ⟨0⟩ (.activate maId 0)) ⟨0⟩ .pay) 20
  let gFaBeforeBlk := flAttackIntoBlockers gFa #[maId]
  -- Turn face up in Declare Attackers priority (before Declare Blockers)!
  let gFaAtkStep := mustApply (skipToPending gFa .declareAttackers 40) ⟨0⟩ (.declareAttackers #[maId] (defender := some ⟨1⟩))
  let gFaTurnBefore := Idle.settle (mustApply (mustApply (flEveryColor gFaAtkStep ⟨0⟩ 6) ⟨0⟩ (.activate maId 0)) ⟨0⟩ .pay) 20
  let gFaBeforeRes := Idle.settle (flDeclareBlockersToStack (skipToPending gFaTurnBefore .declareBlockers 40) #[(maBlk, maId)]) 20
  let gFaGrant := gFa.createEffect (.layered (.objects #[maId]) (.abilities { keywords := #[Keyword.flanking] } .none) .untilEndOfTurn)
  let gFaGrantRes := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gFaGrant #[maId]) #[(maBlk, maId)]) 20
  let faceDownAttackerOk :=
    gFaStack.stack.isEmpty &&
    !(gFaTurnAfter.object! maId).status.faceDown &&
    gFaTurnAfter.stack.isEmpty &&
    gFaTurnAfter.power (gFaTurnAfter.object! maBlk) == 2 &&
    !(gFaBeforeRes.object! maId).status.faceDown &&
    gFaBeforeRes.power (gFaBeforeRes.object! maBlk) == 1 &&
    (gFaGrantRes.object! maId).status.faceDown &&
    gFaGrantRes.power (gFaGrantRes.object! maBlk) == 1 &&
    gFaBeforeBlk.step == .declareBlockers
  -- (ii) Face-down Morph BLOCKER with printed Flanking: masked while face down -> counts as
  -- WITHOUT Flanking -> attacker's Flanking DOES trigger! Turning blocker face up in response
  -- (CR 116.2b) does NOT stop the Flanking trigger already on stack (no intervening-if, CR 603.4)!
  let gFb0 := flEveryColor (addPermanent (addPermanent flMain flCavalry ⟨0⟩ ⟨0⟩) flMorphFlanker ⟨1⟩ ⟨1⟩) ⟨1⟩ 6
  let fbAtk := (namedPermanent gFb0 "Benalish Cavalry Test").id
  let mbId := (namedPermanent gFb0 "Masked Cavalry Test").id
  let gFb := setFaceDown gFb0 mbId true
  let gFbStack := flEveryColor (flDeclareBlockersToStack (flAttackIntoBlockers gFb #[fbAtk]) #[(mbId, fbAtk)]) ⟨1⟩ 6
  let gFbP1 := mustApply gFbStack ⟨0⟩ .pass
  let gFbTurnResp := Idle.settle (mustApply (mustApply gFbP1 ⟨1⟩ (.activate mbId 0)) ⟨1⟩ .pay) 30
  let faceDownBlockerOk :=
    gFbStack.stack.size == 1 &&
    !(gFbTurnResp.object! mbId).status.faceDown &&
    gFbTurnResp.hasSimpleKeyword (gFbTurnResp.object! mbId) (.mechanic .flanking) &&
    gFbTurnResp.power (gFbTurnResp.object! mbId) == 1 &&
    gFbTurnResp.toughness (gFbTurnResp.object! mbId) == 1
  faceDownAttackerOk && faceDownBlockerOk

-- 5e. CR 603.2d trigger doubling (permanent doubler vs. attack-trigger/ETB/combat-damage
-- non-doublers per CR 509.3d), 3-player FFA (incl. CR 800.4a defending- & attacking-player
-- departure), Two-Headed Giant joint blocking (CR 810.7 / 805.10d), and `replayEvents` determinism
#guard
  -- (i) Permanent doubler doubles Flanking (-2/-2 kills 2/2); attack-trigger (*Isshin*), ETB
  -- (*Panharmonicon*), and combat-damage doublers do NOT double Flanking!
  let gPd0 := addPermanent (addPermanent (addPermanent flMain flPermanentDoubler ⟨0⟩ ⟨0⟩) flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let pdA := (namedPermanent gPd0 "Benalish Cavalry Test").id
  let pdB := (namedPermanent gPd0 "Vanilla Bear Flanking Test").id
  let gPdStack := flDeclareBlockersToStack (flAttackIntoBlockers gPd0 #[pdA]) #[(pdB, pdA)]
  let gPdRes := Idle.settle gPdStack 30
  let gAd0 := addPermanent (addPermanent (addPermanent flMain flAttackDoubler ⟨0⟩ ⟨0⟩) flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let adA := (namedPermanent gAd0 "Benalish Cavalry Test").id
  let adB := (namedPermanent gAd0 "Vanilla Bear Flanking Test").id
  let gEtb0 := addPermanent (addPermanent (addPermanent flMain flEtbDoubler ⟨0⟩ ⟨0⟩) flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let etbA := (namedPermanent gEtb0 "Benalish Cavalry Test").id
  let etbB := (namedPermanent gEtb0 "Vanilla Bear Flanking Test").id
  let gCd0 := addPermanent (addPermanent (addPermanent flMain flCombatDamageDoubler ⟨0⟩ ⟨0⟩) flCavalry ⟨0⟩ ⟨0⟩) flVanilla22 ⟨1⟩ ⟨1⟩
  let cdA := (namedPermanent gCd0 "Benalish Cavalry Test").id
  let cdB := (namedPermanent gCd0 "Vanilla Bear Flanking Test").id
  let doublersOk :=
    gPdStack.stack.size == 2 && !onBattlefield gPdRes "Vanilla Bear Flanking Test" &&
    (flDeclareBlockersToStack (flAttackIntoBlockers gAd0 #[adA]) #[(adB, adA)]).stack.size == 1 &&
    (flDeclareBlockersToStack (flAttackIntoBlockers gEtb0 #[etbA]) #[(etbB, etbA)]).stack.size == 1 &&
    (flDeclareBlockersToStack (flAttackIntoBlockers gCd0 #[cdA]) #[(cdB, cdA)]).stack.size == 1
  -- (ii) 3-player FFA multiplayer (incl. CR 800.4a defending- & attacking-player departure):
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let g3p1 := addPermanent (addPermanent (addPermanent g3p0 flCavalry ap3 ap3) flVanilla22 opp3A opp3A) flVanilla33 opp3B opp3B
  let a3 := (namedPermanent g3p1 "Benalish Cavalry Test").id
  let b3A := (namedPermanent g3p1 "Vanilla Bear Flanking Test").id
  let b3B := (namedPermanent g3p1 "Vanilla Centaur Flanking Test").id
  let g3pStack := flDeclareBlockersToStack (flAttackIntoBlockers g3p1 #[a3] (defender := opp3A)) #[(b3A, a3)]
  -- Normal resolution: opp3A's blocker becomes 1/1; opp3B's idle creature stays 3/3!
  let g3pRes := Idle.settle g3pStack 30
  -- CR 800.4a defending player departs while Flanking is on stack -> trigger resolves cleanly!
  let g3pDefDep := Idle.settle (mustApply g3pStack opp3A .concede) 30
  -- CR 800.4a attacking player departs while Flanking is on stack -> trigger leaves stack; blocker stays 2/2!
  let g3pAtkDep := Idle.settle (mustApply g3pStack ap3 .concede) 30
  let ffaOk :=
    g3pRes.power (g3pRes.object! b3A) == 1 && g3pRes.power (g3pRes.object! b3B) == 3 &&
    !g3pDefDep.stillInGame opp3A && g3pDefDep.stack.isEmpty &&
    !g3pAtkDep.stillInGame ap3 && g3pAtkDep.stack.isEmpty &&
    g3pAtkDep.power (g3pAtkDep.object! b3A) == 2
  -- (iii) Two-Headed Giant joint blocking (CR 810.7 / 805.10d):
  -- Defending teammates control a non-flanking Bear (oppB) and a Flanking Cavalry (oppA);
  -- both jointly block ap's Flanking Cavalry -> triggers ONCE only for oppB's Bear!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let oppTeam := g2h0.livingPlayers.filter fun pl => pl.id != p0 && !g2h0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g2h1 := addPermanent (addPermanent (addPermanent g2h0 flCavalry p0 p0) flCavalry oppA oppA) flVanilla22 oppB oppB
  let a2h := (g2h1.battlefield.find? fun o => g2h1.name o == "Benalish Cavalry Test" && g2h1.controlledBy o p0).get!.id
  let b2hFlk := (g2h1.battlefield.find? fun o => g2h1.name o == "Benalish Cavalry Test" && g2h1.controlledBy o oppA).get!.id
  let b2hVan := (namedPermanent g2h1 "Vanilla Bear Flanking Test").id
  let g2hStack := flDeclareBlockersToStack (flAttackIntoBlockers g2h1 #[a2h] (defender := oppA)) #[(b2hFlk, a2h), (b2hVan, a2h)]
  let g2hRes := Idle.settle g2hStack 30
  let twoHgOk :=
    g2hStack.stack.size == 1 &&
    g2hRes.power (g2hRes.object! b2hFlk) == 2 && g2hRes.toughness (g2hRes.object! b2hFlk) == 2 &&
    g2hRes.power (g2hRes.object! b2hVan) == 1 && g2hRes.toughness (g2hRes.object! b2hVan) == 1
  -- (iv) `Game.replayEvents` determinism on a multi-trigger Flanking combat sequence
  let gRep0 := addPermanent (addPermanent (addPermanent flMain flDoubleFlanking ⟨0⟩ ⟨0⟩) flVanilla33 ⟨1⟩ ⟨1⟩) flVanilla33B ⟨1⟩ ⟨1⟩
  let rAtk := (namedPermanent gRep0 "Twin Flanker Test").id
  let rB1 := (namedPermanent gRep0 "Vanilla Centaur Flanking Test").id
  let rB2 := (namedPermanent gRep0 "Vanilla Centaur B Flanking Test").id
  let gRepEnd := Idle.settle (flDeclareBlockersToStack (flAttackIntoBlockers gRep0 #[rAtk]) #[(rB1, rAtk), (rB2, rAtk)]) 40
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    replayed.power (replayed.object! rB1) == 1 &&
    replayed.power (replayed.object! rB2) == 1
  doublersOk && ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Flanking
end

/-! ## Consolidated from `UmbraArmor.lean` -/

section
/-!
# Umbra Armor (CR 702.89)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.89 (`702.89a`, `702.89b`):
- Parser, AST, `MechanicKeyword.umbraArmor`, `Keyword.umbraArmor`, `KeywordTag`,
  `KeywordAbility.isCumulative`, `KeywordAbility.hasUmbraArmor`, `KeywordAbility.expand`,
  `StaticReplacementSpec.umbraArmor`, `KeywordAbility.displayOrder`, `HasTextChange`
  identity (CR 612.1 / 612.2 / 207.2a / 702.1), CR 122.1b non-keyword-counter guard,
  negative parse guards (including legacy printed `"totem armor"` vs. canonical Oracle
  `"umbra armor"` per CR 702.89b), explicit CR 702.89a static wording equivalence
  (`"If enchanted permanent would be destroyed, instead remove all damage marked on it and
  destroy this Aura."`), and `renderFullOracle` structural `BEq CardDef` round-trips
  across verbatim Gatherer Oracle fixtures (*Hyena Umbra*, *Spider Umbra*, *Boar Umbra*,
  *Eel Umbra*, *Bear Umbra*, *Snake Umbra*, *Mammoth Umbra*, *Drake Umbra*, *Eland Umbra*,
  *Crab Umbra*, *Felidar Umbra*, *Dog Umbra*, *Umbra Mystic*), reminder-text, inline,
  duplicate, non-creature Enchant Artifact/Land/Permanent Auras, transforming DFCs, Morph,
  static/Emblem/temporary/mechanic-label (`Max speed —`, `Solved —`, `∞ —`) grants,
  keyword-predicate (`with` / `without umbra armor`), `loseKeywords`, and `cantHaveKeywords`
  Oracle forms
- CR 702.89a core destruction replacement semantics:
  - Single-target destroy spell (*Murder*) saves enchanted creature, clears all marked
    damage, and destroys the Aura (`wasPermanentDestroyed` false on host, true on Aura)
  - Lethal noncombat damage SBA (CR 704.5g), lethal combat damage SBA (CR 704.5g),
    First strike combat step clearing before regular damage, and Deathtouch SBA
    (CR 704.5h)
  - `"Can't be regenerated"` (*Wrath of God*): Umbra armor is not regeneration and still
    saves the enchanted creature
  - Post-Umbra 0-toughness SBA (CR 704.5f): creature whose toughness drops to 0 after
    losing the Umbra Aura's toughness bonus dies in SBA Pass 2 (even with a second Umbra Aura)
  - Explicit CR 702.89a static wording equivalence, mandatory non-optional application,
    non-creature enchanted permanents (Artifact / Land / Planeswalker), Flash response
    (*Eel Umbra*), *Felidar Umbra* moving host via `{1}{W}`, *Bear Umbra* attack trigger,
    *Dog Umbra* conditional Umbra armor & mid-game control theft, and *Umbra Mystic*
    Layer-6 Aura grants
- Non-destruction boundaries (CR 702.89a):
  - Exile, sacrifice, bounce, 0-toughness (CR 704.5f), and Legend rule (CR 704.5j) are
    NOT destruction and bypass Umbra armor
  - Destroying the Aura is NOT a sacrifice (no sacrifice triggers, unaffected by
    `cantSacrifice`), fires enchantment-dies triggers without firing creature-dies triggers
    for the saved host, and honors exile-instead-of-dying replacements (*Rest in Peace*,
    finality counters) while still saving the enchanted permanent
- Indestructible, simultaneous destruction (*Planar Cleansing*), nested Umbra Auras, and
  CR 616.1 non-commuting replacement choices:
  - Indestructible enchanted permanent (CR 702.12b / 614.1): Umbra armor does NOT apply
    and the Aura stays attached
  - Indestructible Umbra Aura: removes marked damage and attempts to destroy the Aura
    (failing because indestructible), saving BOTH permanent and Aura
  - Simultaneous destruction (*Planar Cleansing* destroying both permanent and Aura in
    either ID order): saves permanent and destroys Aura ONCE—if the Aura has a shield
    counter or regeneration shield, it consumes only ONE shield/regeneration!
  - *Wrath of God* (`cantBeRegenerated = true` on creatures only) with a regenerated Aura
    and simultaneous *Wrath of God* destroying *Umbra Mystic* + enchanted creature
  - Nested Umbra Aura (`Enchant permanent` + Umbra armor enchanting *Hyena Umbra*
    enchanting a creature): outer Aura saves *Hyena Umbra* which saves the creature
  - CR 616.1 interactive choices: multiple Umbra Auras (including opponent-controlled Aura
    where the enchanted permanent's controller chooses), Umbra armor + Regeneration shield
    (and automatic Umbra under `cantBeRegenerated`), Umbra armor + Shield counter (including
    under Deathtouch SBA)
- Layers 1a/3/4/6, non-Aura Equipment guard, Morph (CR 708), transforming DFCs (CR 712),
  Phasing (CR 702.26b), non-battlefield zone scope (CR 113.6 / 702.178b), 3-player FFA
  (incl. CR 800.4a departure), Two-Headed Giant per-head control isolation (CR 810.5),
  and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.UmbraArmor
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def uaMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def uaEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def uaRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def uaIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def uaPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def uaCastToBf (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g0 := uaPassTo g p
  let g1 := addToHand (uaEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle (mustApply (mustApply g1 p (.cast cid)) p .pay) 60

private def uaCastTargetPerm (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := uaPassTo g p
  let g1 := addToHand (uaEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle
    (mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.permanent target))) p .pay) 60

private def uaCastTargetPermToPrompt (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := uaPassTo g p
  let g1 := addToHand (uaEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.permanent target))) p .pay
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over || (g.stack.isEmpty && g.pending == .none) then g
      else
        match g.pending with
        | .chooseReplacement .. => g
        | .none => go (mustApply g g.priority .pass) n
        | _ => go (applyIdle g) n
  go g2 40

private def uaCastToPrompt (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g0 := uaPassTo g p
  let g1 := addToHand (uaEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply (mustApply g1 p (.cast cid)) p .pay
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over || (g.stack.isEmpty && g.pending == .none) then g
      else
        match g.pending with
        | .chooseReplacement .. => g
        | .none => go (mustApply g g.priority .pass) n
        | _ => go (applyIdle g) n
  go g2 40

private def uaPickRepl (pred : ReplacementId → Bool) (g : Game) : Game :=
  match g.pending with
  | .chooseReplacement p choices =>
    match choices.find? pred with
    | some rid => Idle.settle (mustApply g p (.chooseReplacement rid)) 60
    | none => g
  | _ => g

private def uaAdvanceToMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "uaAdvanceToMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def uaAttackAndBlock (g : Game) (attackers : Array ObjectId)
    (blocks : Array (ObjectId × ObjectId)) (defender : PlayerId := ⟨1⟩) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let g2 := mustApply g1 p (.declareAttackers attackers (defender := some defender))
  let g3 := skipToPending (Idle.settle g2 20) .declareBlockers 40
  let bp := g3.currentBlockersPlayer
  let g4 := mustApply g3 bp (.declareBlockers blocks)
  skipTo g4 .postcombatMain 120

private def uaAttackAndBlockToPrompt (g : Game) (attackers : Array ObjectId)
    (blocks : Array (ObjectId × ObjectId)) (defender : PlayerId := ⟨1⟩) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let g2 := mustApply g1 p (.declareAttackers attackers (defender := some defender))
  let g3 := skipToPending (Idle.settle g2 20) .declareBlockers 40
  let bp := g3.currentBlockersPlayer
  let g4 := mustApply g3 bp (.declareBlockers blocks)
  let rec go (cur : Game) : Nat → Game
    | 0 => cur
    | n + 1 =>
      if cur.over || cur.step == .postcombatMain then cur
      else match cur.pending with
        | .chooseReplacement .. => cur
        | .none => go (mustApply cur cur.priority .pass) n
        | _ => go (applyIdle cur) n
  go g4 60

private def uaBfHas (g : Game) (name : String) : Bool :=
  g.battlefield.any (fun o => o.isOnBattlefield && o.name == name)

private def uaGyHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

private def uaExileHas (g : Game) (name : String) : Bool :=
  (g.zoneObjects .exile).any (·.name == name)

private def uaHandHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.hand) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

/-! ### 1. Parser, Structural AST, Explicit CR 702.89a Equivalence & Canonical `ToOracle` Round-Trip -/

-- Official Gatherer Oracle fixtures (Rise of the Eldrazi, Planechase, Modern Horizons 3)
private def uaHyenaUmbra : CardDef :=
  fromOracle [
    "Hyena Umbra", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has first strike.",
    "Umbra armor"
  ]

private def uaSpiderUmbra : CardDef :=
  fromOracle [
    "Spider Umbra", "{G}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has reach.",
    "Umbra armor"
  ]

private def uaBoarUmbra : CardDef :=
  fromOracle [
    "Boar Umbra", "{2}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +3/+3.",
    "Umbra armor"
  ]

private def uaEelUmbra : CardDef :=
  fromOracle [
    "Eel Umbra", "{1}{U}", "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "Enchanted creature gets +1/+1.",
    "Umbra armor"
  ]

private def uaBearUmbra : CardDef :=
  fromOracle [
    "Bear Umbra", "{2}{G}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and has \"Whenever this creature attacks, untap all lands you control.\"",
    "Umbra armor"
  ]

private def uaSnakeUmbra : CardDef :=
  fromOracle [
    "Snake Umbra", "{2}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has \"Whenever this creature deals damage to an opponent, you may draw a card.\"",
    "Umbra armor"
  ]

private def uaMammothUmbra : CardDef :=
  fromOracle [
    "Mammoth Umbra", "{4}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +3/+3 and has vigilance.",
    "Umbra armor"
  ]

private def uaDrakeUmbra : CardDef :=
  fromOracle [
    "Drake Umbra", "{4}{U}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +3/+3 and has flying.",
    "Umbra armor"
  ]

private def uaElandUmbra : CardDef :=
  fromOracle [
    "Eland Umbra", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +0/+4.",
    "Umbra armor"
  ]

private def uaCrabUmbra : CardDef :=
  fromOracle [
    "Crab Umbra", "{U}", "Enchantment — Aura",
    "Enchant creature",
    "{2}{U}: Untap enchanted creature.",
    "Umbra armor"
  ]

private def uaFelidarUmbra : CardDef :=
  fromOracle [
    "Felidar Umbra", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has lifelink.",
    "{1}{W}: Attach this Aura to target creature you control.",
    "Umbra armor"
  ]

private def uaDogUmbra : CardDef :=
  fromOracle [
    "Dog Umbra", "{1}{W}", "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "As long as another player controls enchanted creature, it can't attack or block. Otherwise, this Aura has umbra armor."
  ]

private def uaUmbraMystic : CardDef :=
  fromOracle [
    "Umbra Mystic", "{2}{W}", "Creature — Human Wizard", "2/2",
    "Auras attached to permanents you control have umbra armor."
  ]

-- Synthetic test fixtures for edge cases and explicit CR 702.89a wording
private def uaHyenaReminder : CardDef :=
  fromOracle [
    "Hyena Umbra Rem Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has first strike.",
    "Umbra armor (If enchanted creature would be destroyed, instead remove all damage marked on it and destroy this Aura.)"
  ]

private def uaExplicitStatic : CardDef :=
  fromOracle [
    "Explicit Umbra Aura Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "If enchanted permanent would be destroyed, instead remove all damage marked on it and destroy this Aura."
  ]

private def uaInlineKeywords : CardDef :=
  fromOracle [
    "Inline Flash Umbra Test", "{1}{U}", "Enchantment — Aura",
    "Flash, umbra armor",
    "Enchant creature"
  ]

private def uaDuplicateUmbra : CardDef :=
  fromOracle [
    "Duplicate Umbra Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Umbra armor, umbra armor"
  ]

private def uaMaskPermanent : CardDef :=
  fromOracle [
    "Mask Umbra Test", "{1}{W}", "Enchantment — Aura",
    "Enchant permanent",
    "Umbra armor"
  ]

private def uaArtifactUmbra : CardDef :=
  fromOracle [
    "Artifact Umbra Test", "{W}", "Enchantment — Aura",
    "Enchant artifact",
    "Umbra armor"
  ]

private def uaLandUmbra : CardDef :=
  fromOracle [
    "Land Umbra Test", "{G}", "Enchantment — Aura",
    "Enchant land",
    "Umbra armor"
  ]

private def uaPlainAura : CardDef :=
  fromOracle [
    "Plain Blessing Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def uaPlainPermAura : CardDef :=
  fromOracle [
    "Plain Ward Test", "{W}", "Enchantment — Aura",
    "Enchant permanent"
  ]

private def uaIndestructibleUmbra : CardDef :=
  fromOracle [
    "Indestructible Umbra Test", "{2}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Indestructible",
    "Umbra armor"
  ]

private def uaVanillaBear : CardDef :=
  fromOracle ["Vanilla Bear Ua Test", "{1}{G}", "Creature — Bear", "2/2"]

private def uaVanillaHillGiant : CardDef :=
  fromOracle ["Hill Giant Ua Test", "{3}{R}", "Creature — Giant", "3/3"]

private def uaOneOne : CardDef :=
  fromOracle ["Tiny Squire Ua Test", "{W}", "Creature — Human", "1/1"]

private def uaIndestructibleBear : CardDef :=
  fromOracle [
    "Iron Bear Ua Test", "{2}{W}", "Creature — Bear", "2/2",
    "Indestructible"
  ]

private def uaDeathtouchSpider : CardDef :=
  fromOracle [
    "Venom Spider Ua Test", "{1}{B}", "Creature — Spider", "1/1",
    "Deathtouch"
  ]

private def uaFirstStrikeKnight : CardDef :=
  fromOracle [
    "Swift Knight Ua Test", "{1}{W}", "Creature — Human Knight", "3/2",
    "First strike"
  ]

private def uaLegendHero : CardDef :=
  fromOracle ["Gideon Clone Ua Test", "{2}{W}", "Legendary Creature — Human", "2/2"]

private def uaTestArtifact : CardDef :=
  fromOracle ["Relic Box Ua Test", "{2}", "Artifact"]

private def uaTestLand : CardDef :=
  fromOracle ["Test Plains Ua", "", "Basic Land — Plains"]

private def uaTestPw : CardDef :=
  fromOracle ["Test Walker Ua", "{3}{W}", "Planeswalker — Gideon", "Loyalty: 4"]

private def uaMurder : CardDef :=
  fromOracle ["Murder Ua Test", "{1}{B}{B}", "Instant", "Destroy target creature."]

private def uaDestroyPerm : CardDef :=
  fromOracle ["Vindicate Ua Test", "{1}{W}{B}", "Sorcery", "Destroy target permanent."]

private def uaNaturalize : CardDef :=
  fromOracle ["Naturalize Ua Test", "{1}{G}", "Instant", "Destroy target artifact or enchantment."]

private def uaBolt3 : CardDef :=
  fromOracle ["Bolt Ua Test", "{R}", "Instant", "This spell deals 3 damage to target creature."]

private def uaShock2 : CardDef :=
  fromOracle ["Shock Ua Test", "{R}", "Instant", "This spell deals 2 damage to target creature."]

private def uaPing1 : CardDef :=
  fromOracle ["Ping Ua Test", "{R}", "Instant", "This spell deals 1 damage to target creature."]

private def uaWrath : CardDef :=
  fromOracle [
    "Wrath Ua Test", "{2}{W}{W}", "Sorcery",
    "Destroy all creatures. They can't be regenerated."
  ]

private def uaPlanarCleansing : CardDef :=
  fromOracle [
    "Planar Cleansing Ua Test", "{3}{W}{W}{W}", "Sorcery",
    "Destroy all nonland permanents."
  ]

private def uaExileCreature : CardDef :=
  fromOracle ["Exile Beam Ua Test", "{W}", "Instant", "Exile target creature."]

private def uaBounceCreature : CardDef :=
  fromOracle ["Unsummon Ua Test", "{U}", "Instant", "Return target creature to its owner's hand."]

private def uaShrink4 : CardDef :=
  fromOracle [
    "Shrink Ua Test", "{1}{B}", "Instant",
    "Target creature gets -4/-4 until end of turn."
  ]

private def uaSacEdict : CardDef :=
  fromOracle [
    "Edict Ua Test", "{1}{B}", "Instant",
    "Target player sacrifices a creature."
  ]

private def uaRegenerateTarget : CardDef :=
  fromOracle [
    "Regen Spell Ua Test", "{G}", "Instant",
    "Regenerate target permanent."
  ]

private def uaControlMagic : CardDef :=
  fromOracle [
    "Control Magic Ua Test", "{2}{U}{U}", "Instant",
    "Gain control of target creature."
  ]

private def uaSacWatcher : CardDef :=
  fromOracle [
    "Sac Watcher Ua Test", "{1}{B}", "Creature — Devil", "1/1",
    "Whenever a player sacrifices a permanent, you gain 1 life."
  ]

private def uaCantSacStatic : CardDef :=
  fromOracle [
    "Sac Lock Ua Test", "{2}{W}", "Enchantment",
    "Permanents you control can't be sacrificed."
  ]

private def uaEnchDiesWatcher : CardDef :=
  fromOracle [
    "Ench Watcher Ua Test", "{1}{W}", "Creature — Spirit", "1/1",
    "Whenever an enchantment is put into a graveyard from the battlefield, you gain 1 life."
  ]

private def uaCreatureDiesWatcher : CardDef :=
  fromOracle [
    "Creature Watcher Ua Test", "{1}{B}", "Creature — Vampire", "1/1",
    "Whenever a creature dies, you gain 1 life."
  ]

private def uaRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace Ua Test", "{1}{W}", "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def uaEquipSword : CardDef :=
  fromOracle [
    "Plain Sword Ua Test", "{1}", "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def uaAllPermsUmbra : CardDef :=
  fromOracle [
    "Global Umbra Grant Ua Test", "{2}{W}", "Enchantment",
    "Permanents you control have umbra armor."
  ]

private def uaGrantTempUmbra : CardDef :=
  fromOracle [
    "Temp Umbra Ua Test", "{W}", "Instant",
    "Target Aura gains umbra armor until end of turn."
  ]

private def uaLoseAllEnchantments : CardDef :=
  fromOracle [
    "Blank Enchantments Ua Test", "{2}{U}", "Enchantment",
    "Auras lose all abilities."
  ]

private def uaLoseUmbraAura : CardDef :=
  fromOracle [
    "Strip Umbra Ua Test", "{1}{W}", "Enchantment",
    "Auras lose umbra armor."
  ]

private def uaCantHaveUmbra : CardDef :=
  fromOracle [
    "Forbid Umbra Ua Test", "{2}{W}", "Enchantment",
    "Auras can't have umbra armor."
  ]

private def uaUmbraPredWatcher : CardDef :=
  fromOracle [
    "Umbra Lord Ua Test", "{2}{W}", "Enchantment",
    "Creatures you control get +1/+1 as long as you control an Aura with umbra armor."
  ]

private def uaDepUmbraLifelink : CardDef :=
  fromOracle [
    "Umbra Lifelink Dep Ua Test", "{2}{W}", "Enchantment",
    "Auras with umbra armor have lifelink."
  ]

private def uaEmblemMaker : CardDef :=
  fromOracle [
    "Umbra Emblem Maker Ua Test", "{2}{W}", "Sorcery",
    "You get an emblem with \"Auras you control have umbra armor.\""
  ]

private def uaMaxSpeedAura : CardDef :=
  fromOracle [
    "Max Speed Umbra Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Max speed — This Aura has umbra armor."
  ]

private def uaSolvedCase : CardDef :=
  fromOracle [
    "Case of the Umbra Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Auras you control have umbra armor."
  ]

private def uaInfinityAura : CardDef :=
  fromOracle [
    "Infinity Umbra Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "∞ — This Aura has umbra armor."
  ]

private def uaPhaseOut : CardDef :=
  fromOracle ["Phase Out Ua Test", "{U}", "Instant", "Target permanent phases out."]

private def uaMorphUmbra : CardDef :=
  fromOracle [
    "Morph Umbra Creature Test", "{2}{W}", "Creature — Spirit", "2/2",
    "Umbra armor",
    "Morph {W}"
  ]

private def uaDfcAura : CardDef :=
  let front := fromOracle [
    "Dormant Mantle Ua Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "{0}: Transform this Aura."
  ]
  let back := fromOracle [
    "Awakened Mantle Ua Test", "", "Enchantment — Aura",
    "Enchant creature",
    "Umbra armor"
  ]
  { front with otherFace := some back }

private def uaCopyAura : CardDef :=
  fromOracle [
    "Copy Umbra Test", "{1}{U}", "Sorcery",
    "Create a token that's a copy of target Aura."
  ]

#guard
  -- Verify all 13 verbatim Gatherer fixtures + synthetic fixtures parse cleanly and round-trip!
  let gathererCards : List CardDef := [
    uaHyenaUmbra, uaSpiderUmbra, uaBoarUmbra, uaEelUmbra, uaBearUmbra, uaSnakeUmbra,
    uaMammothUmbra, uaDrakeUmbra, uaElandUmbra, uaCrabUmbra, uaFelidarUmbra,
    uaDogUmbra, uaUmbraMystic
  ]
  let syntheticCards : List CardDef := [
    uaHyenaReminder, uaExplicitStatic, uaInlineKeywords, uaDuplicateUmbra,
    uaMaskPermanent, uaArtifactUmbra, uaLandUmbra, uaIndestructibleUmbra,
    uaAllPermsUmbra, uaGrantTempUmbra, uaLoseUmbraAura, uaCantHaveUmbra,
    uaUmbraPredWatcher, uaDepUmbraLifelink, uaEmblemMaker, uaMaxSpeedAura,
    uaSolvedCase, uaInfinityAura, uaMorphUmbra
  ]
  let allRoundtrip := (gathererCards ++ syntheticCards).all uaRoundtripOk
  -- AST & keyword properties
  let astOk :=
    MechanicKeyword.umbraArmor.oracleName == "umbra armor" &&
    MechanicKeyword.ofName? "umbra armor" == some .umbraArmor &&
    !Keyword.umbraArmor.isCumulative &&
    KeywordAbility.hasUmbraArmor uaHyenaUmbra.keywords &&
    KeywordAbility.hasUmbraArmor uaHyenaReminder.keywords &&
    KeywordAbility.hasUmbraArmor uaInlineKeywords.keywords &&
    KeywordAbility.countSimple (KeywordAbility.merge #[] uaDuplicateUmbra.keywords) (.mechanic .umbraArmor) == 1 &&
    Keyword.umbraArmor.matchesTag (.simple (.mechanic .umbraArmor)) &&
    KeywordAbility.expand Keyword.umbraArmor ==
      { staticAbilities := #[.replacement none .umbraArmor] } &&
    uaExplicitStatic.staticAbilities.contains (.replacement none .umbraArmor) &&
    -- CR 612.2 text-change identity
    HasTextChange.applyTextChanges #[.replaceColorWord .white .green, .replaceCreatureType .bear .elf] Keyword.umbraArmor == Keyword.umbraArmor &&
    HasTextChange.applyTextChanges #[.replaceColorWord .white .green] StaticReplacementSpec.umbraArmor == StaticReplacementSpec.umbraArmor &&
    -- CR 122.1b: no umbra armor keyword counter
    CounterKind.all.all (fun k => k.grantedKeyword? != some Keyword.umbraArmor) &&
    -- Negative parse guards (including CR 702.89b legacy "totem armor" not accepted as keyword)
    SimpleKeyword.ofName? "umbra" == none &&
    SimpleKeyword.ofName? "armor" == none &&
    SimpleKeyword.ofName? "totem armor" == none &&
    SimpleKeyword.ofName? "umbra armor 2" == none &&
    uaIsErr (parseOracleCard "Bad Umbra\n{W}\nEnchantment — Aura\nEnchant creature\nUmbra armor 2")
  allRoundtrip && astOk

/-! ### 2. CR 702.89a Core Destruction Replacement Semantics -/

#guard
  -- (a) Single-target Murder saves creature, clears pre-existing marked damage, destroys Aura
  let g0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Vanilla Bear Ua Test").id
  let g1 := uaCastTargetPerm g0 ⟨0⟩ uaHyenaUmbra bearId
  let auraId := (namedPermanent g1 "Hyena Umbra").id
  -- Mark 2 nonlethal damage on 3/3 Bear (2/2 + 1/+1 from Hyena Umbra)
  let g2 := uaCastTargetPerm g1 ⟨1⟩ uaShock2 bearId
  let g3 := uaCastTargetPerm g2 ⟨1⟩ uaMurder bearId
  let murderOk :=
    (g2.object! bearId).status.damage == 2 &&
    (g3.object! bearId).isOnBattlefield &&
    (g3.object! bearId).status.damage == 0 &&
    !uaBfHas g3 "Hyena Umbra" &&
    uaGyHas g3 ⟨0⟩ "Hyena Umbra" &&
    !g3.wasPermanentDestroyed bearId &&
    g3.wasPermanentDestroyed auraId &&
    !(g3.object! bearId).status.tapped
  -- (b) Lethal noncombat damage SBA (CR 704.5g): 3 damage to 3/3 Bear+Hyena Umbra saves Bear at 0 damage
  let gBolt := uaCastTargetPerm g1 ⟨1⟩ uaBolt3 bearId
  let boltSbaOk :=
    (gBolt.object! bearId).isOnBattlefield &&
    (gBolt.object! bearId).status.damage == 0 &&
    gBolt.toughness (gBolt.object! bearId) == 2 &&
    !uaBfHas gBolt "Hyena Umbra" &&
    uaGyHas gBolt ⟨0⟩ "Hyena Umbra"
  -- (c) Lethal combat damage SBA (CR 704.5g): 3/3 Bear+Spider Umbra attacks into 3/3 Hill Giant
  let gCs0 := addPermanent (addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩) uaVanillaHillGiant ⟨1⟩ ⟨1⟩
  let csBearId := (namedPermanent gCs0 "Vanilla Bear Ua Test").id
  let csGiantId := (namedPermanent gCs0 "Hill Giant Ua Test").id
  let gCs1 := uaCastTargetPerm gCs0 ⟨0⟩ uaSpiderUmbra csBearId
  let gCs2 := uaAttackAndBlock gCs1 #[csBearId] #[(csGiantId, csBearId)]
  let combatSbaOk :=
    (gCs2.object! csBearId).isOnBattlefield &&
    (gCs2.object! csBearId).status.damage == 0 &&
    !uaBfHas gCs2 "Spider Umbra" &&
    !uaBfHas gCs2 "Hill Giant Ua Test"
  -- (d) First strike combat damage: 2/2 Bear + Eel Umbra (3/3) blocked by 3/2 First strike Knight
  -- Eel Umbra saves Bear in first strike step and clears all 3 damage before regular combat damage!
  let gFs0 := addPermanent (addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩) uaFirstStrikeKnight ⟨1⟩ ⟨1⟩
  let fsBearId := (namedPermanent gFs0 "Vanilla Bear Ua Test").id
  let fsKnightId := (namedPermanent gFs0 "Swift Knight Ua Test").id
  let gFs1 := uaCastTargetPerm gFs0 ⟨0⟩ uaEelUmbra fsBearId
  let gFs2 := uaAttackAndBlock gFs1 #[fsBearId] #[(fsKnightId, fsBearId)]
  let firstStrikeOk :=
    (gFs2.object! fsBearId).isOnBattlefield &&
    (gFs2.object! fsBearId).status.damage == 0 &&
    !uaBfHas gFs2 "Eel Umbra" &&
    !uaBfHas gFs2 "Swift Knight Ua Test" -- 2/2 Bear still deals 2 in regular combat damage step, killing 3/2 Knight!
  -- (e) Deathtouch SBA (CR 704.5h): 1/1 Deathtouch Spider blocks 3/3 Bear+Spider Umbra
  let gDt0 := addPermanent (addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩) uaDeathtouchSpider ⟨1⟩ ⟨1⟩
  let dtBearId := (namedPermanent gDt0 "Vanilla Bear Ua Test").id
  let dtSpidId := (namedPermanent gDt0 "Venom Spider Ua Test").id
  let gDt1 := uaCastTargetPerm gDt0 ⟨0⟩ uaSpiderUmbra dtBearId
  let gDt2 := uaAttackAndBlock gDt1 #[dtBearId] #[(dtSpidId, dtBearId)]
  let deathtouchOk :=
    (gDt2.object! dtBearId).isOnBattlefield &&
    (gDt2.object! dtBearId).status.damage == 0 &&
    !uaBfHas gDt2 "Spider Umbra" &&
    !uaBfHas gDt2 "Venom Spider Ua Test"
  -- (f) Wrath of God ("They can't be regenerated"): Umbra armor is NOT regeneration, still saves Bear!
  let gWrath := uaCastToBf g1 ⟨0⟩ uaWrath
  let wrathOk :=
    (gWrath.object! bearId).isOnBattlefield &&
    !uaBfHas gWrath "Hyena Umbra" &&
    uaGyHas gWrath ⟨0⟩ "Hyena Umbra"
  -- (g) Post-Umbra 0-toughness SBA (CR 704.5f): 1/1 Squire + Hyena Umbra (2/2) gets -1/-1 counter (1/1)
  -- -> takes 1 damage -> Pass 1 saves & destroys Hyena Umbra -> now 0/0 -> Pass 2 dies to CR 704.5f!
  let gZ0Base := addPermanent uaMain uaOneOne ⟨0⟩ ⟨0⟩
  let gZ0' := uaCastTargetPerm gZ0Base ⟨0⟩ uaHyenaUmbra
    (namedPermanent gZ0Base "Tiny Squire Ua Test").id
  let sqId' := (namedPermanent gZ0' "Tiny Squire Ua Test").id
  let gZ1' := gZ0'.recordPutCounters sqId' .minusOneMinusOne 1 (byPlayer := some ⟨1⟩)
  let gZ2 := uaCastTargetPerm gZ1' ⟨1⟩ uaPing1 sqId'
  let postZeroToughOk :=
    !uaBfHas gZ2 "Tiny Squire Ua Test" &&
    !uaBfHas gZ2 "Hyena Umbra" &&
    uaGyHas gZ2 ⟨0⟩ "Tiny Squire Ua Test" &&
    uaGyHas gZ2 ⟨0⟩ "Hyena Umbra"
  -- (h) Explicit CR 702.89a static wording behaves identically to Hyena Umbra
  let gExp0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let expBearId := (namedPermanent gExp0 "Vanilla Bear Ua Test").id
  let gExp1 := uaCastTargetPerm gExp0 ⟨0⟩ uaExplicitStatic expBearId
  let gExp2 := uaCastTargetPerm gExp1 ⟨1⟩ uaMurder expBearId
  let explicitOk :=
    (gExp2.object! expBearId).isOnBattlefield &&
    !uaBfHas gExp2 "Explicit Umbra Aura Test" &&
    uaGyHas gExp2 ⟨0⟩ "Explicit Umbra Aura Test"
  murderOk && boltSbaOk && combatSbaOk && firstStrikeOk && deathtouchOk &&
    wrathOk && postZeroToughOk && explicitOk

#guard
  -- Non-creature enchanted permanents (Artifact, Land, Planeswalker), Flash Eel Umbra,
  -- Felidar Umbra re-attachment, Dog Umbra conditional Umbra armor, and Umbra Mystic!
  -- (a) Enchanted Artifact saved from Naturalize
  let gArt0 := addPermanent uaMain uaTestArtifact ⟨0⟩ ⟨0⟩
  let artId := (namedPermanent gArt0 "Relic Box Ua Test").id
  let gArt1 := uaCastTargetPerm gArt0 ⟨0⟩ uaArtifactUmbra artId
  let gArt2 := uaCastTargetPerm gArt1 ⟨1⟩ uaNaturalize artId
  let artOk := (gArt2.object! artId).isOnBattlefield && !uaBfHas gArt2 "Artifact Umbra Test"
  -- (b) Enchanted Land saved from Vindicate
  let gLand0 := addPermanent uaMain uaTestLand ⟨0⟩ ⟨0⟩
  let landId := (namedPermanent gLand0 "Test Plains Ua").id
  let gLand1 := uaCastTargetPerm gLand0 ⟨0⟩ uaLandUmbra landId
  let gLand2 := uaCastTargetPerm gLand1 ⟨0⟩ uaDestroyPerm landId
  let landOk := (gLand2.object! landId).isOnBattlefield && !uaBfHas gLand2 "Land Umbra Test"
  -- (c) Enchanted Planeswalker saved from Vindicate via Enchant permanent Mask Umbra
  let gPw0 := uaCastToBf uaMain ⟨0⟩ uaTestPw
  let pwId := (namedPermanent gPw0 "Test Walker Ua").id
  let gPw1 := uaCastTargetPerm gPw0 ⟨0⟩ uaMaskPermanent pwId
  let gPw2 := uaCastTargetPerm gPw1 ⟨0⟩ uaDestroyPerm pwId
  let pwOk := (gPw2.object! pwId).isOnBattlefield && !uaBfHas gPw2 "Mask Umbra Test"
  -- (d) Flash Eel Umbra cast in response to Murder saves Bear!
  let gFl0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let flBearId := (namedPermanent gFl0 "Vanilla Bear Ua Test").id
  let gFl1 := addToHand (addToHand (uaEveryColor (uaEveryColor gFl0 ⟨0⟩ 10) ⟨1⟩ 10) uaEelUmbra ⟨0⟩) uaMurder ⟨1⟩
  let gFl2 := mustApply gFl1 ⟨0⟩ .pass -- pass priority to P1 so P1 can cast Murder
  let murderCid := (handCardNamed gFl2 ⟨1⟩ "Murder Ua Test").id
  let gFl3 := mustApply (mustApply (mustApply gFl2 ⟨1⟩ (.cast murderCid)) ⟨1⟩ (.target (.permanent flBearId))) ⟨1⟩ .pay
  let gFl4 := mustApply gFl3 ⟨1⟩ .pass -- priority to P0 with Murder on stack
  let eelCid := (handCardNamed gFl4 ⟨0⟩ "Eel Umbra").id
  let gFl5 := Idle.settle (mustApply (mustApply (mustApply gFl4 ⟨0⟩ (.cast eelCid)) ⟨0⟩ (.target (.permanent flBearId))) ⟨0⟩ .pay) 60
  let flashOk := (gFl5.object! flBearId).isOnBattlefield && !uaBfHas gFl5 "Eel Umbra"
  -- (e) Felidar Umbra moves from Bear to Hill Giant via `{1}{W}: Attach...`
  let gFel0 := addPermanent (addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩) uaVanillaHillGiant ⟨0⟩ ⟨0⟩
  let fBearId := (namedPermanent gFel0 "Vanilla Bear Ua Test").id
  let fGiantId := (namedPermanent gFel0 "Hill Giant Ua Test").id
  let gFel1 := uaCastTargetPerm gFel0 ⟨0⟩ uaFelidarUmbra fBearId
  let felId := (namedPermanent gFel1 "Felidar Umbra").id
  let gFel2 := Idle.settle
    (mustApply (mustApply (mustApply (uaEveryColor gFel1 ⟨0⟩ 10) ⟨0⟩ (.activate felId 0)) ⟨0⟩ (.target (.permanent fGiantId))) ⟨0⟩ .pay) 60
  -- Old host (Bear) is now destroyed; new host (Hill Giant) is saved!
  let gFel3 := uaCastTargetPerm gFel2 ⟨1⟩ uaMurder fBearId
  let gFel4 := uaCastTargetPerm gFel3 ⟨1⟩ uaMurder fGiantId
  let felidarOk :=
    !uaBfHas gFel3 "Vanilla Bear Ua Test" &&
    uaBfHas gFel3 "Felidar Umbra" &&
    (gFel4.object! fGiantId).isOnBattlefield &&
    !uaBfHas gFel4 "Felidar Umbra"
  -- (f) Dog Umbra conditional Umbra armor + Control Magic control flip!
  let gDog0 := addPermanent (addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩) uaVanillaHillGiant ⟨1⟩ ⟨1⟩
  let dOwnBear := (namedPermanent gDog0 "Vanilla Bear Ua Test").id
  let dOppGiant := (namedPermanent gDog0 "Hill Giant Ua Test").id
  -- Dog Umbra on own Bear: can attack, has umbra armor, saves Bear from Murder!
  let gDogOwn := uaCastTargetPerm gDog0 ⟨0⟩ uaDogUmbra dOwnBear
  let dogOwnId := (namedPermanent gDogOwn "Dog Umbra").id
  let gDogOwnMurder := uaCastTargetPerm gDogOwn ⟨1⟩ uaMurder dOwnBear
  -- Dog Umbra on opponent's Hill Giant: can't attack or block, does NOT have umbra armor, Giant dies to Murder!
  let gDogOpp := uaCastTargetPerm gDog0 ⟨0⟩ uaDogUmbra dOppGiant
  let dogOppId := (namedPermanent gDogOpp "Dog Umbra").id
  let gDogOppMurder := uaCastTargetPerm gDogOpp ⟨0⟩ uaMurder dOppGiant
  -- Opponent steals own Bear with Control Magic -> Dog Umbra loses umbra armor and locks down Bear!
  let gDogStolen := uaCastTargetPerm (uaAdvanceToMainOf gDogOwn ⟨1⟩) ⟨1⟩ uaControlMagic dOwnBear
  let gDogStolenMurder := uaCastTargetPerm gDogStolen ⟨0⟩ uaMurder dOwnBear
  let dogOk :=
    gDogOwn.hasUmbraArmor (gDogOwn.object! dogOwnId) &&
    gDogOwn.canAttack (gDogOwn.object! dOwnBear) &&
    (gDogOwnMurder.object! dOwnBear).isOnBattlefield &&
    !uaBfHas gDogOwnMurder "Dog Umbra" &&
    !gDogOpp.hasUmbraArmor (gDogOpp.object! dogOppId) &&
    !gDogOpp.canAttack (gDogOpp.object! dOppGiant) &&
    !gDogOpp.canBlock (gDogOpp.object! dOppGiant) (gDogOpp.object! dOwnBear) &&
    !uaBfHas gDogOppMurder "Hill Giant Ua Test" &&
    !gDogStolen.hasUmbraArmor (gDogStolen.object! dogOwnId) &&
    !gDogStolen.canAttack (gDogStolen.object! dOwnBear) &&
    !uaBfHas gDogStolenMurder "Vanilla Bear Ua Test"
  -- (g) Umbra Mystic grants Umbra armor to plain Auras on permanents you control, NOT opponent's permanents!
  let gUm0 := addPermanent (addPermanent (addPermanent uaMain uaUmbraMystic ⟨0⟩ ⟨0⟩) uaVanillaBear ⟨0⟩ ⟨0⟩) uaVanillaHillGiant ⟨1⟩ ⟨1⟩
  let umBear := (namedPermanent gUm0 "Vanilla Bear Ua Test").id
  let umGiant := (namedPermanent gUm0 "Hill Giant Ua Test").id
  let gUm1 := uaCastTargetPerm (uaAdvanceToMainOf (uaCastTargetPerm gUm0 ⟨0⟩ uaPlainAura umBear) ⟨1⟩) ⟨1⟩ uaPlainAura umGiant
  let ownAuraId := (gUm1.battlefield.find? (fun o => o.name == "Plain Blessing Test" && o.attachedTo == some umBear)).get!.id
  let oppAuraId := (gUm1.battlefield.find? (fun o => o.name == "Plain Blessing Test" && o.attachedTo == some umGiant)).get!.id
  let gUmMurderOwn := uaCastTargetPerm gUm1 ⟨1⟩ uaMurder umBear
  let gUmMurderOpp := uaCastTargetPerm gUm1 ⟨0⟩ uaMurder umGiant
  let mysticOk :=
    gUm1.hasUmbraArmor (gUm1.object! ownAuraId) &&
    !gUm1.hasUmbraArmor (gUm1.object! oppAuraId) &&
    (gUmMurderOwn.object! umBear).isOnBattlefield &&
    !(gUmMurderOwn.findObject? ownAuraId).any (·.isOnBattlefield) &&
    !uaBfHas gUmMurderOpp "Hill Giant Ua Test"
  artOk && landOk && pwOk && flashOk && felidarOk && dogOk && mysticOk

/-! ### 3. Non-Destruction Boundaries, Sacrifice Distinction & Replacement Interactions -/

#guard
  let g0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Vanilla Bear Ua Test").id
  let g1 := uaCastTargetPerm g0 ⟨0⟩ uaHyenaUmbra bearId
  -- (a) Exile bypasses Umbra armor
  let gExile := uaCastTargetPerm g1 ⟨1⟩ uaExileCreature bearId
  let exileOk := uaExileHas gExile "Vanilla Bear Ua Test" && uaGyHas gExile ⟨0⟩ "Hyena Umbra"
  -- (b) Bounce bypasses Umbra armor
  let gBounce := uaCastTargetPerm g1 ⟨1⟩ uaBounceCreature bearId
  let bounceOk := uaHandHas gBounce ⟨0⟩ "Vanilla Bear Ua Test" && uaGyHas gBounce ⟨0⟩ "Hyena Umbra"
  -- (c) 0-toughness (-4/-4 on 3/3 -> -1/-1, CR 704.5f) bypasses Umbra armor
  let gShrink := uaCastTargetPerm g1 ⟨1⟩ uaShrink4 bearId
  let shrinkOk := !uaBfHas gShrink "Vanilla Bear Ua Test" && uaGyHas gShrink ⟨0⟩ "Vanilla Bear Ua Test" && uaGyHas gShrink ⟨0⟩ "Hyena Umbra"
  -- (d) Sacrifice bypasses Umbra armor
  let gSac0 := addToHand (uaEveryColor g1 ⟨1⟩ 10) uaSacEdict ⟨1⟩
  let gSac1 := mustApply gSac0 ⟨0⟩ .pass
  let sacCid := (handCardNamed gSac1 ⟨1⟩ "Edict Ua Test").id
  let gSac2 := Idle.settle (mustApply (mustApply (mustApply gSac1 ⟨1⟩ (.cast sacCid)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 60
  let sacOk := !uaBfHas gSac2 "Vanilla Bear Ua Test" && uaGyHas gSac2 ⟨0⟩ "Hyena Umbra"
  -- (e) Legend rule (CR 704.5j) is NOT destruction -> Umbra armor does NOT save the unkept legendary creature!
  let gLeg0 := addPermanent uaMain uaLegendHero ⟨0⟩ ⟨0⟩
  let leg1Id := (namedPermanent gLeg0 "Gideon Clone Ua Test").id
  let gLeg1 := uaCastTargetPerm gLeg0 ⟨0⟩ uaHyenaUmbra leg1Id
  let gLeg2 := uaCastToBf gLeg1 ⟨0⟩ uaLegendHero
  -- Keep the NEW unenchanted Gideon Clone so the Hyena-Umbra-enchanted one is put into graveyard by Legend rule!
  let newLegId := (gLeg2.battlefield.find? (fun o => o.name == "Gideon Clone Ua Test" && o.id != leg1Id)).get!.id
  let gLeg3 := match gLeg2.pending with
    | .chooseLegend p _ _ => Idle.settle (mustApply gLeg2 p (.keepLegend newLegId)) 60
    | _ => gLeg2
  let legendOk :=
    !(gLeg3.findObject? leg1Id).any (·.isOnBattlefield) &&
    (gLeg3.object! newLegId).isOnBattlefield &&
    !uaBfHas gLeg3 "Hyena Umbra"
  -- (f) Umbra armor destroys Aura (NOT sacrifice!):
  -- - Does NOT trigger Sac Watcher; DOES work despite `Permanents you control can't be sacrificed`
  -- - Fires Enchantment-dies watcher (+1 life), does NOT fire Creature-dies watcher!
  let gTr0 := addPermanent (addPermanent (addPermanent (addPermanent g1 uaSacWatcher ⟨0⟩ ⟨0⟩) uaCantSacStatic ⟨0⟩ ⟨0⟩) uaEnchDiesWatcher ⟨0⟩ ⟨0⟩) uaCreatureDiesWatcher ⟨1⟩ ⟨1⟩
  let gTr1 := uaCastTargetPerm gTr0 ⟨1⟩ uaMurder bearId
  let triggerOk :=
    (gTr1.object! bearId).isOnBattlefield &&
    !uaBfHas gTr1 "Hyena Umbra" &&
    (gTr1.player ⟨0⟩).life == 21 && -- +1 from EnchDiesWatcher, +0 from SacWatcher!
    (gTr1.player ⟨1⟩).life == 20    -- +0 from CreatureDiesWatcher!
  -- (g) Rest in Peace exiles the destroyed Umbra Aura instead of putting it in graveyard while STILL saving Bear!
  let gRip0 := addPermanent g1 uaRestInPeace ⟨1⟩ ⟨1⟩
  let gRip1 := uaCastTargetPerm gRip0 ⟨1⟩ uaMurder bearId
  let ripOk :=
    (gRip1.object! bearId).isOnBattlefield &&
    !uaBfHas gRip1 "Hyena Umbra" &&
    uaExileHas gRip1 "Hyena Umbra"
  exileOk && bounceOk && shrinkOk && sacOk && legendOk && triggerOk && ripOk

/-! ### 4. Indestructible, Simultaneous Destruction (*Planar Cleansing*), Nested Auras & CR 616.1 Choices -/

#guard
  -- (a) Indestructible enchanted creature (CR 702.12b / 614.1): Umbra armor does NOT apply; Aura stays!
  let gInd0 := addPermanent uaMain uaIndestructibleBear ⟨0⟩ ⟨0⟩
  let indBearId := (namedPermanent gInd0 "Iron Bear Ua Test").id
  let gInd1 := uaCastTargetPerm gInd0 ⟨0⟩ uaHyenaUmbra indBearId
  let gInd2 := uaCastTargetPerm gInd1 ⟨1⟩ uaMurder indBearId
  let gInd3 := uaCastToBf gInd1 ⟨0⟩ uaWrath
  let indHostOk :=
    (gInd2.object! indBearId).isOnBattlefield &&
    uaBfHas gInd2 "Hyena Umbra" &&
    (gInd3.object! indBearId).isOnBattlefield &&
    uaBfHas gInd3 "Hyena Umbra"
  -- (b) Indestructible Umbra Aura: removes marked damage on Bear, fails to destroy Aura, BOTH survive!
  let gIa0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let iaBearId := (namedPermanent gIa0 "Vanilla Bear Ua Test").id
  let gIa1 := uaCastTargetPerm gIa0 ⟨0⟩ uaIndestructibleUmbra iaBearId
  let gIa2 := uaCastTargetPerm gIa1 ⟨1⟩ uaPing1 iaBearId -- mark 1 damage
  let gIa3 := uaCastTargetPerm gIa2 ⟨1⟩ uaMurder iaBearId
  let indAuraOk :=
    (gIa2.object! iaBearId).status.damage == 1 &&
    (gIa3.object! iaBearId).isOnBattlefield &&
    (gIa3.object! iaBearId).status.damage == 0 &&
    uaBfHas gIa3 "Indestructible Umbra Test"
  -- (c) Simultaneous destruction (*Planar Cleansing*) saves creature in BOTH ID orders
  let gPc0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let pcBearId := (namedPermanent gPc0 "Vanilla Bear Ua Test").id
  let gPc1 := uaCastTargetPerm gPc0 ⟨0⟩ uaHyenaUmbra pcBearId
  let pcAuraId := (namedPermanent gPc1 "Hyena Umbra").id
  let gPc2 := uaCastToBf gPc1 ⟨0⟩ uaPlanarCleansing
  -- Also directly test reversed ID order #[pcAuraId, pcBearId] in destroyPermanentsLoop!
  let gPcRev := Idle.settle (gPc1.destroyPermanentsLoop #[pcAuraId, pcBearId]) 40
  let planarOk :=
    (gPc2.object! pcBearId).isOnBattlefield &&
    !uaBfHas gPc2 "Hyena Umbra" &&
    (gPcRev.object! pcBearId).isOnBattlefield &&
    !uaBfHas gPcRev "Hyena Umbra"
  -- (d) Planar Cleansing when Aura has 1 shield counter: Aura is destroyed ONLY ONCE (Official Gatherer ruling)!
  -- Bear survives AND Aura survives with 0 shield counters!
  let gPcs0 := gPc1.recordPutCounters pcAuraId .shield 1 (byPlayer := some ⟨0⟩)
  let gPcs1 := uaCastToBf gPcs0 ⟨0⟩ uaPlanarCleansing
  let gPcsRev := Idle.settle (gPcs0.destroyPermanentsLoop #[pcAuraId, pcBearId]) 40
  let planarShieldOk :=
    (gPcs1.object! pcBearId).isOnBattlefield &&
    (gPcs1.object! pcAuraId).isOnBattlefield &&
    (gPcs1.object! pcAuraId).status.shield == 0 &&
    (gPcsRev.object! pcBearId).isOnBattlefield &&
    (gPcsRev.object! pcAuraId).isOnBattlefield &&
    (gPcsRev.object! pcAuraId).status.shield == 0
  -- (e) Wrath of God ("Destroy all creatures. They can't be regenerated.") when Aura has a regeneration shield:
  -- Aura is NOT a creature, so Umbra armor's destruction of the Aura CAN be regenerated -> BOTH survive!
  let gWrReg0 := uaCastTargetPerm gPc1 ⟨0⟩ uaRegenerateTarget pcAuraId
  let gWrReg1 := uaCastToBf gWrReg0 ⟨0⟩ uaWrath
  let wrathRegenAuraOk :=
    (gWrReg1.object! pcBearId).isOnBattlefield &&
    (gWrReg1.object! pcAuraId).isOnBattlefield &&
    (gWrReg1.object! pcAuraId).status.tapped &&
    (gWrReg1.object! pcAuraId).status.regenerationShields == 0
  -- (f) Simultaneous Wrath of God destroying BOTH Umbra Mystic AND a creature enchanted by a plain Aura:
  -- Pre-batch snapshot sees Umbra Mystic granting Umbra armor, so Plain Aura saves Bear while Mystic dies!
  let gWm0 := addPermanent (addPermanent uaMain uaUmbraMystic ⟨0⟩ ⟨0⟩) uaVanillaBear ⟨0⟩ ⟨0⟩
  let wmBearId := (namedPermanent gWm0 "Vanilla Bear Ua Test").id
  let gWm1 := uaCastTargetPerm gWm0 ⟨0⟩ uaPlainAura wmBearId
  let gWm2 := uaCastToBf gWm1 ⟨0⟩ uaWrath
  let wrathMysticOk :=
    (gWm2.object! wmBearId).isOnBattlefield &&
    !uaBfHas gWm2 "Plain Blessing Test" &&
    !uaBfHas gWm2 "Umbra Mystic"
  -- (g) Nested Umbra Auras: Mask Umbra enchants Hyena Umbra which enchants Bear -> Murder on Bear
  -- triggers Hyena Umbra -> Mask Umbra saves Hyena Umbra -> Mask dies, BOTH Bear and Hyena Umbra survive!
  let gNest0 := uaCastTargetPerm gPc1 ⟨0⟩ uaMaskPermanent pcAuraId
  let gNest1 := uaCastTargetPerm gNest0 ⟨1⟩ uaMurder pcBearId
  let nestedOk :=
    (gNest1.object! pcBearId).isOnBattlefield &&
    (gNest1.object! pcAuraId).isOnBattlefield &&
    !uaBfHas gNest1 "Mask Umbra Test"
  indHostOk && indAuraOk && planarOk && planarShieldOk && wrathRegenAuraOk &&
    wrathMysticOk && nestedOk

#guard
  -- CR 616.1 non-commuting interactive replacement choices:
  -- (a) Two Umbra Auras on same creature (Hyena Umbra controlled by P0 + Spider Umbra controlled by P1 on P0's Bear):
  -- Enchanted permanent's controller (P0!) chooses which Aura is destroyed; the other Aura stays!
  let g2a0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g2a0 "Vanilla Bear Ua Test").id
  let g2a1 := uaCastTargetPerm (uaAdvanceToMainOf (uaCastTargetPerm g2a0 ⟨0⟩ uaHyenaUmbra bId) ⟨1⟩) ⟨1⟩ uaSpiderUmbra bId
  let hId := (namedPermanent g2a1 "Hyena Umbra").id
  let sId := (namedPermanent g2a1 "Spider Umbra").id
  let g2aPrompt := uaCastTargetPermToPrompt g2a1 ⟨1⟩ uaMurder bId
  let gPickHyena := uaPickRepl (fun r => r.kind == .umbraArmorDestroy && r.object == some hId) g2aPrompt
  let gPickSpider := uaPickRepl (fun r => r.kind == .umbraArmorDestroy && r.object == some sId) g2aPrompt
  let dualAuraOk :=
    (match g2aPrompt.pending with
     | .chooseReplacement chooser cs =>
       chooser == ⟨0⟩ && cs.size == 2 &&
       cs.any (fun r => r.kind == .umbraArmorDestroy && r.object == some hId) &&
       cs.any (fun r => r.kind == .umbraArmorDestroy && r.object == some sId)
     | _ => false) &&
    (gPickHyena.object! bId).isOnBattlefield &&
    !uaBfHas gPickHyena "Hyena Umbra" &&
    uaBfHas gPickHyena "Spider Umbra" &&
    (gPickSpider.object! bId).isOnBattlefield &&
    uaBfHas gPickSpider "Hyena Umbra" &&
    !uaBfHas gPickSpider "Spider Umbra"
  -- (b) Umbra armor + Regeneration shield on same creature:
  -- Under Murder -> CR 616.1 prompt (Umbra keeps regen shield & untapped; Regen keeps Aura & taps)
  -- Under Wrath of God (`cantBeRegenerated = true`) -> NO prompt, Umbra applies automatically!
  let gReg0 := uaCastTargetPerm (uaCastTargetPerm g2a0 ⟨0⟩ uaHyenaUmbra bId) ⟨0⟩ uaRegenerateTarget bId
  let gRegPrompt := uaCastTargetPermToPrompt gReg0 ⟨1⟩ uaMurder bId
  let gRegPickUmbra := uaPickRepl (fun r => r.kind == .umbraArmorDestroy) gRegPrompt
  let gRegPickRegen := uaPickRepl (fun r => r.kind == .regenerateDestroy) gRegPrompt
  let gRegWrath := uaCastToPrompt gReg0 ⟨0⟩ uaWrath
  let umbraRegenOk :=
    (match gRegPrompt.pending with
     | .chooseReplacement chooser cs =>
       chooser == ⟨0⟩ &&
       cs.any (fun r => r.kind == .umbraArmorDestroy) &&
       cs.any (fun r => r.kind == .regenerateDestroy)
     | _ => false) &&
    (gRegPickUmbra.object! bId).isOnBattlefield &&
    !(gRegPickUmbra.object! bId).status.tapped &&
    (gRegPickUmbra.object! bId).status.regenerationShields == 1 &&
    !uaBfHas gRegPickUmbra "Hyena Umbra" &&
    (gRegPickRegen.object! bId).isOnBattlefield &&
    (gRegPickRegen.object! bId).status.tapped &&
    (gRegPickRegen.object! bId).status.regenerationShields == 0 &&
    uaBfHas gRegPickRegen "Hyena Umbra" &&
    gRegWrath.pending == .none &&
    (gRegWrath.object! bId).isOnBattlefield &&
    !uaBfHas gRegWrath "Hyena Umbra"
  -- (c) Umbra armor + Shield counter on same creature with pre-marked 1 damage under Murder (CR 122.1c + CR 616.1):
  let gShM0 := uaCastTargetPerm g2a0 ⟨0⟩ uaHyenaUmbra bId
  let gShM1 := (uaCastTargetPerm gShM0 ⟨1⟩ uaPing1 bId).recordPutCounters bId .shield 1 (byPlayer := some ⟨0⟩)
  let gShPrompt := uaCastTargetPermToPrompt gShM1 ⟨1⟩ uaMurder bId
  let gShPickUmbra := uaPickRepl (fun r => r.kind == .umbraArmorDestroy) gShPrompt
  let gShPickShield := uaPickRepl (fun r => r.kind == .shieldCounterDestroy) gShPrompt
  let umbraShieldOk :=
    (match gShPrompt.pending with
     | .chooseReplacement chooser cs =>
       chooser == ⟨0⟩ &&
       cs.any (fun r => r.kind == .umbraArmorDestroy) &&
       cs.any (fun r => r.kind == .shieldCounterDestroy)
     | _ => false) &&
    -- Choosing Umbra clears the 1 marked damage, destroys Aura, keeps shield counter!
    (gShPickUmbra.object! bId).isOnBattlefield &&
    (gShPickUmbra.object! bId).status.damage == 0 &&
    (gShPickUmbra.object! bId).status.shield == 1 &&
    !uaBfHas gShPickUmbra "Hyena Umbra" &&
    -- Choosing Shield counter removes shield counter, keeps Aura, leaves 1 marked damage!
    (gShPickShield.object! bId).isOnBattlefield &&
    (gShPickShield.object! bId).status.damage == 1 &&
    (gShPickShield.object! bId).status.shield == 0 &&
    uaBfHas gShPickShield "Hyena Umbra"
  dualAuraOk && umbraRegenOk && umbraShieldOk

/-! ### 5. Layers 1a/3/4/6, Non-Aura Guard, Morph, DFCs, Phasing, 3P FFA, 2HG & `replayEvents` Determinism -/

#guard
  -- (a) Layer 1a token copy of Hyena Umbra inherits Umbra armor; Layer 3 color text-change immunity
  let g0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Vanilla Bear Ua Test").id
  let g1 := uaCastTargetPerm g0 ⟨0⟩ uaHyenaUmbra bearId
  let hyenaId := (namedPermanent g1 "Hyena Umbra").id
  let gCopy := uaCastTargetPerm g1 ⟨0⟩ uaCopyAura hyenaId
  let copyAuras := gCopy.battlefield.filter (fun o => o.name == "Hyena Umbra")
  let gTc := g1.createEffect (.layered (.objects #[hyenaId]) (.text (.replaceColorWord .white .green)) .untilEndOfTurn)
    |>.createEffect (.layered (.objects #[hyenaId]) (.text (.replaceCreatureType .bear .elf)) .untilEndOfTurn)
  let gTcMurder := uaCastTargetPerm gTc ⟨1⟩ uaMurder bearId
  let layer13Ok :=
    copyAuras.size == 2 &&
    copyAuras.all (fun a => gCopy.hasUmbraArmor a) &&
    gTc.hasUmbraArmor (gTc.object! hyenaId) &&
    (gTcMurder.object! bearId).isOnBattlefield &&
    !uaBfHas gTcMurder "Hyena Umbra"
  -- (b) Layer 4 non-Aura guard: Equipment attached to a creature granted Umbra armor does NOT save it!
  let gEq0 := addPermanent (addPermanent (addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩) uaEquipSword ⟨0⟩ ⟨0⟩) uaAllPermsUmbra ⟨0⟩ ⟨0⟩
  let eqBearId := (namedPermanent gEq0 "Vanilla Bear Ua Test").id
  let eqId := (namedPermanent gEq0 "Plain Sword Ua Test").id
  let gEq1 := Idle.settle
    (mustApply (mustApply (mustApply (uaEveryColor gEq0 ⟨0⟩ 10) ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent eqBearId))) ⟨0⟩ .pay) 60
  let gEq2 := uaCastTargetPerm gEq1 ⟨1⟩ uaMurder eqBearId
  let nonAuraGuardOk :=
    gEq1.hasUmbraArmor (gEq1.object! eqId) &&
    (gEq1.object! eqId).attachedTo == some eqBearId &&
    !uaBfHas gEq2 "Vanilla Bear Ua Test" &&
    (gEq2.object! eqId).isOnBattlefield
  -- (c) Layer 6 removals (`loseAllAbilities`, `loseKeywords`, `cantHaveKeywords`), temporary grants
  -- + cleanup expiry (CR 514.2), Emblem, `Max speed —` (CR 702.178b), `Solved —`, `∞ —`,
  -- CR 613.8 dependencies, and `"with umbra armor"` predicates
  let gLoseAll := uaCastTargetPerm (addPermanent g1 uaLoseAllEnchantments ⟨1⟩ ⟨1⟩) ⟨1⟩ uaMurder bearId
  let gLoseKw := uaCastTargetPerm (addPermanent g1 uaLoseUmbraAura ⟨1⟩ ⟨1⟩) ⟨1⟩ uaMurder bearId
  let gCant := uaCastTargetPerm (addPermanent g1 uaCantHaveUmbra ⟨1⟩ ⟨1⟩) ⟨1⟩ uaMurder bearId
  -- Temporary grant saves this turn, expires at cleanup!
  let gTmp0 := uaCastTargetPerm g0 ⟨0⟩ uaPlainAura bearId
  let tmpAuraId := (namedPermanent gTmp0 "Plain Blessing Test").id
  let gTmp1 := uaCastTargetPerm gTmp0 ⟨0⟩ uaGrantTempUmbra tmpAuraId
  let gTmpSave := uaCastTargetPerm gTmp1 ⟨1⟩ uaMurder bearId
  let gTmpNext := uaAdvanceToMainOf gTmp1 ⟨1⟩
  let gTmpExpired := uaCastTargetPerm gTmpNext ⟨1⟩ uaMurder bearId
  -- Emblem grant
  let gEmb0 := uaCastToBf gTmp0 ⟨0⟩ uaEmblemMaker
  let gEmb1 := uaCastTargetPerm gEmb0 ⟨1⟩ uaMurder bearId
  -- Max speed — (CR 702.178b: off-battlefield hand card does NOT have Umbra armor even at speed 4!)
  let gMs0 := addToHand (addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩) uaMaxSpeedAura ⟨0⟩
  let msHandId := (handCardNamed gMs0 ⟨0⟩ "Max Speed Umbra Test").id
  let gMsSpd4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let msBearId := (namedPermanent gMsSpd4 "Vanilla Bear Ua Test").id
  let gMsBf := uaCastTargetPerm gMsSpd4 ⟨0⟩ uaMaxSpeedAura msBearId
  let msAuraId := (namedPermanent gMsBf "Max Speed Umbra Test").id
  let gMsBf0 := uaCastTargetPerm g0 ⟨0⟩ uaMaxSpeedAura bearId -- speed 0 -> no umbra armor
  let gMsBf0Murder := uaCastTargetPerm gMsBf0 ⟨1⟩ uaMurder bearId
  let gMsBf4Murder := uaCastTargetPerm gMsBf ⟨1⟩ uaMurder msBearId
  -- Solved — Case
  let gCase0 := addPermanent gTmp0 uaSolvedCase ⟨0⟩ ⟨0⟩
  let gCaseSolved := uaAdvanceToMainOf gCase0 ⟨1⟩ -- end step solves Case since P0 controls Bear!
  -- ∞ — Infinity (Harnessed)
  let gInf0 := uaCastTargetPerm g0 ⟨0⟩ uaInfinityAura bearId
  let infId := (namedPermanent gInf0 "Infinity Umbra Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  -- CR 613.8 dependency (`Auras with umbra armor have lifelink.` + `Umbra Mystic` in both timestamp orders!)
  let gDepA := addPermanent (addPermanent gTmp0 uaDepUmbraLifelink ⟨0⟩ ⟨0⟩) uaUmbraMystic ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent gTmp0 uaUmbraMystic ⟨0⟩ ⟨0⟩) uaDepUmbraLifelink ⟨0⟩ ⟨0⟩
  -- Predicate (`Creatures you control get +1/+1 as long as you control an Aura with umbra armor.`)
  let gPred0 := addPermanent gTmp0 uaUmbraPredWatcher ⟨0⟩ ⟨0⟩
  let gPred1 := addPermanent g1 uaUmbraPredWatcher ⟨0⟩ ⟨0⟩
  let layer6Ok :=
    !uaBfHas gLoseAll "Vanilla Bear Ua Test" &&
    !uaBfHas gLoseKw "Vanilla Bear Ua Test" &&
    !uaBfHas gCant "Vanilla Bear Ua Test" &&
    gTmp1.hasUmbraArmor (gTmp1.object! tmpAuraId) &&
    (gTmpSave.object! bearId).isOnBattlefield &&
    !gTmpNext.hasUmbraArmor (gTmpNext.object! tmpAuraId) &&
    !uaBfHas gTmpExpired "Vanilla Bear Ua Test" &&
    (gEmb1.object! bearId).isOnBattlefield &&
    !gMsSpd4.hasUmbraArmor (gMsSpd4.object! msHandId) &&
    gMsBf.hasUmbraArmor (gMsBf.object! msAuraId) &&
    !uaBfHas gMsBf0Murder "Vanilla Bear Ua Test" &&
    (gMsBf4Murder.object! msBearId).isOnBattlefield &&
    !gCase0.hasUmbraArmor (gCase0.object! tmpAuraId) &&
    gCaseSolved.hasUmbraArmor (gCaseSolved.object! tmpAuraId) &&
    !gInf0.hasUmbraArmor (gInf0.object! infId) &&
    gInf1.hasUmbraArmor (gInf1.object! infId) &&
    gDepA.hasLifelink (gDepA.object! tmpAuraId) &&
    gDepB.hasLifelink (gDepB.object! tmpAuraId) &&
    gPred0.power (gPred0.object! bearId) == 3 && -- 2/2 + 1/1 plain aura only
    gPred1.power (gPred1.object! bearId) == 4    -- 2/2 + 1/1 Hyena + 1/1 Umbra Lord
  -- (d) Morph masking (CR 708.2a), Transforming DFC Aura (CR 712.15), and Phasing (CR 702.26b)
  let gM0 := addToHand (uaEveryColor uaMain ⟨0⟩ 10) uaMorphUmbra ⟨0⟩
  let mCid := (handCardNamed gM0 ⟨0⟩ "Morph Umbra Creature Test").id
  let gM1 := Idle.settle
    (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let mPerm := (gM1.permanentsOf ⟨0⟩).find? (·.status.faceDown) |>.get!
  let gMUp := Idle.settle (mustApply (mustApply (uaEveryColor gM1 ⟨0⟩ 5) ⟨0⟩ (.activate mPerm.id 0)) ⟨0⟩ .pay) 40
  -- DFC Aura: front has no Umbra armor; after transforming to back face, it has Umbra armor and saves Bear!
  let gDfc0 := uaCastTargetPerm g0 ⟨0⟩ uaDfcAura bearId
  let dfcAuraId := (namedPermanent gDfc0 "Dormant Mantle Ua Test").id
  let gDfcFrontMurder := uaCastTargetPerm gDfc0 ⟨1⟩ uaMurder bearId
  let gDfcBack := Idle.settle (mustApply gDfc0 ⟨0⟩ (.activate dfcAuraId 0)) 40
  let gDfcBackMurder := uaCastTargetPerm gDfcBack ⟨1⟩ uaMurder bearId
  -- Phasing (CR 702.26b): phased-out Hyena Umbra cannot save phased-in Bear!
  let gPh0 := uaCastTargetPerm g1 ⟨0⟩ uaPhaseOut hyenaId
  let gPhMurder := uaCastTargetPerm gPh0 ⟨1⟩ uaMurder bearId
  let morphDfcPhaseOk :=
    !gM1.hasUmbraArmor mPerm &&
    gMUp.hasUmbraArmor (gMUp.object! mPerm.id) &&
    !uaBfHas gDfcFrontMurder "Vanilla Bear Ua Test" &&
    gDfcBack.hasUmbraArmor (gDfcBack.object! dfcAuraId) &&
    (gDfcBackMurder.object! bearId).isOnBattlefield &&
    !(gDfcBackMurder.findObject? dfcAuraId).any (·.isOnBattlefield) &&
    !uaBfHas gPhMurder "Vanilla Bear Ua Test"
  -- (e) 3-player FFA: P0 enchants P1's Bear with Hyena Umbra, P2 enchants P1's Bear with Spider Umbra:
  -- P1 (affected creature's controller) chooses! When P0 leaves (CR 800.4a), Hyena Umbra leaves too!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p0_3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents p0_3
  let p1_3 := opps3[0]!.id
  let p2_3 := opps3[1]!.id
  let g3p1 := addPermanent g3p0 uaVanillaBear p1_3 p1_3
  let b3Id := (namedPermanent g3p1 "Vanilla Bear Ua Test").id
  let g3p2 := uaCastTargetPerm g3p1 p0_3 uaHyenaUmbra b3Id
  let g3p3 := uaCastTargetPerm (uaAdvanceToMainOf g3p2 p2_3) p2_3 uaSpiderUmbra b3Id
  let g3pPrompt := uaCastTargetPermToPrompt g3p3 p2_3 uaMurder b3Id
  let g3pDep := mustApply g3p2 p0_3 .concede
  let g3pDepMurder := uaCastTargetPerm (uaAdvanceToMainOf g3pDep p2_3) p2_3 uaMurder b3Id
  let ffaOk :=
    (match g3pPrompt.pending with
     | .chooseReplacement chooser cs => chooser == p1_3 && cs.size == 2
     | _ => false) &&
    !uaBfHas g3pDep "Hyena Umbra" &&
    !uaBfHas g3pDepMurder "Vanilla Bear Ua Test"
  -- (f) Two-Headed Giant (CR 810.5):
  -- Umbra Mystic only grants Umbra armor to Auras on permanents YOU control (not teammate's permanents!),
  -- and Dog Umbra on a teammate's creature sees "another player" (locks down, no Umbra armor)!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.players.find? (fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id)).get!.id
  let g2h1 := addPermanent (addPermanent (addPermanent g2h0 uaUmbraMystic p0 p0) uaVanillaBear p0 p0) uaVanillaHillGiant mate mate
  let thgOwnBear := (namedPermanent g2h1 "Vanilla Bear Ua Test").id
  let thgMateGiant := (namedPermanent g2h1 "Hill Giant Ua Test").id
  let g2h2 := uaCastTargetPerm (uaCastTargetPerm g2h1 p0 uaPlainAura thgOwnBear) p0 uaPlainAura thgMateGiant
  let thgOwnAura := (g2h2.battlefield.find? (fun o => o.name == "Plain Blessing Test" && o.attachedTo == some thgOwnBear)).get!.id
  let thgMateAura := (g2h2.battlefield.find? (fun o => o.name == "Plain Blessing Test" && o.attachedTo == some thgMateGiant)).get!.id
  let g2hDog := uaCastTargetPerm g2h1 p0 uaDogUmbra thgMateGiant
  let thgDogId := (namedPermanent g2hDog "Dog Umbra").id
  let twoHgOk :=
    g2h2.hasUmbraArmor (g2h2.object! thgOwnAura) &&
    !g2h2.hasUmbraArmor (g2h2.object! thgMateAura) &&
    !g2hDog.hasUmbraArmor (g2hDog.object! thgDogId) &&
    !g2hDog.canAttack (g2hDog.object! thgMateGiant)
  -- (g) Deterministic `Game.replayEvents` replay across Umbra armor + CR 616.1 choice!
  let gRp0 := uaCastTargetPerm (uaCastTargetPerm g0 ⟨0⟩ uaHyenaUmbra bearId) ⟨0⟩ uaSpiderUmbra bearId
  let rpHId := (namedPermanent gRp0 "Hyena Umbra").id
  let gRpPrompt := uaCastTargetPermToPrompt gRp0 ⟨1⟩ uaMurder bearId
  let gRpEnd := uaPickRepl (fun r => r.kind == .umbraArmorDestroy && r.object == some rpHId) gRpPrompt
  let replayed := gRp0.replayEvents (gRpEnd.events.extract gRp0.events.size gRpEnd.events.size)
  let replayOk :=
    (replayed.object! bearId).isOnBattlefield &&
    !uaBfHas replayed "Hyena Umbra" &&
    uaBfHas replayed "Spider Umbra" &&
    replayed.events.size == gRpEnd.events.size
  layer13Ok && nonAuraGuardOk && layer6Ok && morphDfcPhaseOk && ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests.UmbraArmor
end

/-! ## Consolidated from `Transfigure.lean` -/

section
/-!
# Transfigure (CR 702.71)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.71 (`702.71a`):
- Parser, AST, `ParamKeywordTag.transfigure`, `ActivationMechanicTag.transfigure`,
  `KeywordAbility.transfigure`, `KeywordAbility.transfigureCosts`, `KeywordAbility.hasTransfigure`,
  `KeywordAbility.isCumulative`, `KeywordAbility.matchesTag`, `KeywordAbility.displayOrder`,
  `KeywordAbility.expand`, `ActivatedAbility.transfigureAbility`, `ActivatedAbility.isTransfigure`,
  `ActivatedAbility.isManaAbility = false`, `HasTextChange` (mana-symbol immunity vs.
  color-word and creature-type transformation inside non-mana costs), negative invalid parse
  guards, and `renderFullOracle` structural `BEq CardDef` round-trips across official Gatherer
  *Fleshwrither* (with reminder text), `Transfigure {0}`, `Transfigure {X}{B}`, hybrid/Phyrexian
  `Transfigure {B/G}{B/P}`, non-mana Transfigure costs (`Transfigure—Pay 2 life.`,
  `Transfigure—Discard a card.`, `Transfigure—{1}, Discard a card.`, `Transfigure—{T}.`,
  `Transfigure—Sacrifice a Goblin.`, `Transfigure—Mill two cards.`), dual distinct Transfigure
  costs, static/Equipment/Aura/Emblem/temporary/token/mechanic-label (`Max speed —`, `Solved —`,
  `∞ —`)/Backup grants, keyword-predicate (`with` / `without transfigure`), `loseKeywords`, and
  `cantHaveKeywords` Oracle forms
- CR 702.71a / 307.5 / 602 / 605.1a core gameplay: summoning sickness does NOT block Transfigure
  on entry turn (no `{T}` cost); activating pays `[cost]` and sacrifices this permanent immediately
  as a cost before priority passes (triggering dies/sacrifice watchers before resolution); stack
  priority window & *Stifle* countering the ability while keeping the permanent sacrificed;
  library search matches ONLY creature cards with the exact same mana value (incl. artifact
  creatures, enchantment creatures, `{X}` creature cards with `X = 0` off-stack per CR 202.3e,
  Adventure creature cards per CR 716.4, and front-face creature DFCs per CR 712.8a while excluding
  other mana values, noncreature cards, lands, and back-face-only creature DFCs); put directly onto
  the battlefield (NOT cast — no cast triggers, while ETB triggers and ETB replacements apply);
  library shuffle (CR 701.24e) including fail-to-find (CR 701.23b), no legal matches, and 0-card
  empty library; sorcery-speed timing (precombat & postcombat main phases with empty stack only);
  non-battlefield zone exclusion (hand/graveyard/exile); `Transfigure {0}`, `Transfigure {X}{B}`,
  and hybrid/Phyrexian costs
- LKI mana value (CR 608.2h / 202.3 / 700.7 / 707.2 / 708.2a / 712.6d / 713.5c): stolen permanent
  (owner's graveyard CR 400.3, controller's library & battlefield control), *Rest in Peace* exile
  replacement, Layer 1a copies (*Clone* & copy-of-2-MV-creature), token copies & 0-MV tokens,
  noncreature permanents (Artifact MV 3 & Land MV 0), face-down Morph permanent (masked MV 0),
  transformed DFC (front-face MV 3 vs. back-face copy MV 0), melded permanent (*Ragnarok, Divine
  Deliverance* MV 7 & CR 713.8 dual-card graveyard return vs. melded copy MV 0), `{X}`-cost
  permanent on battlefield (`X = 0`), and copying Transfigure on the stack (both copies use the
  sacrificed permanent's battlefield LKI mana value)
- Non-mana Transfigure costs, CR 118.3 / 107.6 fail-closed conflict guards (duplicate self-sacrifice,
  sacrifice + exile-self, sacrifice + return-self, untapped `{Q}` vs. tapped `{Q}` paying `{Q}`
  before self-sacrifice per CR 601.2h, conflicting hand discard, and `cantSacrificeObject`),
  CR 602.2 / 734.1 proposal reversal, *Opposition Agent*, *Pithing Needle*,
  Split Second, activated-ability cost reductions (*Training Grounds*), multiple distinct instances
  (CR 113.2c), and tapping self for mana at CR 601.2g before sacrificing self at CR 601.2h
- CR 613 Layers 1a, 3, and 6 & face-down masking (CR 708.2a / 708.8): Layer 3 text changes,
  Layer 6 grants (static, Equipment, Aura, Emblem, temporary, token, `Max speed —` incl. CR 702.178b
  non-battlefield guard, `Solved —`, `∞ —`, Backup, and `copyActivatedFrom` *Necrotic Ooze* using
  Ooze's own MV), Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a
  timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies, `"with"`/`"without transfigure"`
  predicates, `"no abilities"` exclusion, and Morph face-down masking
- 3-player FFA multiplayer (incl. CR 800.4a controller departure), Two-Headed Giant per-head
  control, mana, & library isolation (CR 810.5), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Transfigure
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def tfMain : Game :=
  emptyLibrary (emptyLibrary (emptyHand (emptyHand (skipTo miniAfterDraw .precombatMain 40) ⟨0⟩) ⟨1⟩) ⟨0⟩) ⟨1⟩

private def tfEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def tfRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Advance from `g` to a target `Step` during `p`'s turn with `p` holding priority. -/
private def tfAdvanceToStep (g : Game) (p : PlayerId) (targetStep : Step) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.step == targetStep && g.activePlayer == p && g.priority == p && g.pending == .none then g
      else go (applyIdle g) n
  go g 80

/-- Advance from `g` to `p`'s next precombat main phase. -/
private def tfNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      let g' := applyIdle g
      if g'.step == .precombatMain && g'.activePlayer == p && g'.priority == p && g'.pending == .none then
        g'
      else go g' n
  go g 80

/-- Find the first Transfigure activated-ability index on `o` in `g`. -/
private def tfTransfigureIdx? (g : Game) (o : GameObject) : Option Nat :=
  (g.activatedAbilitiesOf o).findIdx? (·.isTransfigure)

/-- Place a permanent on the battlefield with summoning sickness explicitly configured. -/
private def tfAddPerm (g : Game) (c : CardDef) (ctrl : PlayerId) (sick : Bool := false) :
    Game × ObjectId :=
  let g1 := insertObject g c ctrl .battlefield (some ctrl) { summoningSick := sick }
  (g1, g1.battlefield.back!.id)

/-- Activate the `abIdx`-th ability of `oid` for `p`, paying its mana cost (if prompted),
returning the game state with Transfigure on the stack (before resolution). -/
private def tfActivateManaOnlyToStack (g : Game) (p : PlayerId) (oid : ObjectId) (abIdx : Nat) : Game :=
  let g1 := mustApply g p (.activate oid abIdx)
  match g1.pending with
  | .activateManaAbilities _ => mustApply g1 p .pay
  | _ => g1

/-- Extract candidate object IDs from a `Pending.resolutionChoice _ (.chooseObjects spec)`. -/
private def tfSearchCandidates (g : Game) : Array ObjectId :=
  match g.pending with
  | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
  | _ => #[]

/-- Names of the candidate objects offered by the active library-search prompt. -/
private def tfSearchCandidateNames (g : Game) : Array String :=
  (tfSearchCandidates g).filterMap fun cid => (g.findObject? cid).map g.name

/-- Choose the first library-search candidate named `targetName` (or fail if absent) and settle. -/
private def tfPickSearchByName (g : Game) (p : PlayerId) (targetName : String) : Game :=
  match (tfSearchCandidates g).find? (fun cid => (g.findObject? cid).any (fun o => g.name o == targetName)) with
  | some cid => Idle.settle (mustApply g p (.choosePermanents #[cid])) 30
  | none => g

/-- Choose the first library-search candidate named `targetName` and resolve only any resulting
pending shuffle, leaving remaining stack items intact. -/
private def tfPickSearchStep (g : Game) (p : PlayerId) (targetName : String) : Game :=
  match (tfSearchCandidates g).find? (fun cid => (g.findObject? cid).any (fun o => g.name o == targetName)) with
  | some cid =>
    let g1 := mustApply g p (.choosePermanents #[cid])
    match g1.pending with
    | .resolveRandom _ => applyIdle g1
    | _ => g1
  | none => g

/-- Count `PlayerEvent.shuffled` events for `p` starting at index `sinceIdx`. -/
private def tfShuffleCountSince (g : Game) (p : PlayerId) (sinceIdx : Nat) : Nat :=
  (g.events.extract sinceIdx g.events.size).foldl (fun acc e =>
    match e.change with
    | .rules (.player (.shuffled q _)) => if q == p then acc + 1 else acc
    | _ => acc) 0

/-- True when a card named `name` is in `p`'s graveyard. -/
private def tfInGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.name == name

/-- True when a card named `name` is in exile. -/
private def tfInExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.name == name

/-- Current life total of player `p`. -/
private def tfLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

/-- Pass priority around the table until the stack is empty or a pending choice pauses resolution. -/
private def tfPassToSearch (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.pending != .none || g.stack.isEmpty then g
    else tfPassToSearch (mustApply g g.priority .pass) n

/-- Local copy of *Opposition Agent* (official Gatherer text) for CR 701.23 search-control tests. -/
private def tfOppositionAgent : CardDef :=
  fromOracle [
    "Opposition Agent",
    "{2}{B}",
    "Creature — Human Rogue",
    "3/2",
    "Flash",
    "You control your opponents while they're searching their libraries.",
    "While an opponent is searching their library, they exile each card they find. You may play those cards for as long as they remain exiled, and you may spend mana as though it were mana of any color to cast them."
  ]

/-! ### Test Card Fixtures -/

/-- Official Gatherer Oracle text for *Fleshwrither* (Future Sight). -/
private def tfFleshwrither : CardDef :=
  fromOracle [
    "Fleshwrither", "{2}{B}{B}", "Creature — Horror", "3/3",
    "Transfigure {1}{B}{B} ({1}{B}{B}, Sacrifice this creature: Search your library for a creature card with the same mana value as this creature, put that card onto the battlefield, then shuffle. Transfigure only as a sorcery.)"
  ]

private def tfCost0 : CardDef :=
  fromOracle [
    "Free Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure {0}"
  ]

private def tfCostXB : CardDef :=
  fromOracle [
    "Variable Transfigure Test", "{2}{B}", "Creature — Horror", "2/2",
    "Transfigure {X}{B}"
  ]

private def tfHybridPhyrexian : CardDef :=
  fromOracle [
    "Phyrexian Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure {B/G}{B/P}"
  ]

private def tfDualDistinct : CardDef :=
  fromOracle [
    "Dual Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure {1}{B}{B}",
    "Transfigure {2}{G}"
  ]

private def tfPayLife : CardDef :=
  fromOracle [
    "Blood Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—Pay 2 life."
  ]

private def tfDiscard : CardDef :=
  fromOracle [
    "Mind Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—Discard a card."
  ]

private def tfManaDiscard : CardDef :=
  fromOracle [
    "Mana Discard Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—{1}, Discard a card."
  ]

private def tfDiscardWhite : CardDef :=
  fromOracle [
    "White Discard Transfigure Test", "{1}{W}", "Creature — Horror", "2/2",
    "Transfigure—Discard a white card."
  ]

private def tfTapSelf : CardDef :=
  fromOracle [
    "Tap Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—{T}."
  ]

private def tfTapSelfHaste : CardDef :=
  fromOracle [
    "Haste Tap Transfigure Test", "{1}{R}", "Creature — Horror", "2/2",
    "Haste",
    "Transfigure—{T}."
  ]

private def tfSacGoblin : CardDef :=
  fromOracle [
    "Goblin Transfigure Test", "{1}{R}", "Creature — Goblin", "2/2",
    "Transfigure—Sacrifice a Goblin."
  ]

private def tfMillTwo : CardDef :=
  fromOracle [
    "Mill Transfigure Test", "{1}{U}", "Creature — Horror", "2/2",
    "Transfigure—Mill two cards."
  ]

private def tfDoubleSacSelf : CardDef :=
  fromOracle [
    "Double Sac Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—Sacrifice this permanent."
  ]

private def tfExileSelf : CardDef :=
  fromOracle [
    "Exile Self Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—Exile this permanent."
  ]

private def tfReturnSelf : CardDef :=
  fromOracle [
    "Bounce Self Transfigure Test", "{1}{U}", "Creature — Horror", "2/2",
    "Transfigure—Return this permanent to its owner's hand."
  ]

private def tfUntapQ : CardDef :=
  fromOracle [
    "Untap Cost Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—{Q}."
  ]

private def tfDiscardSelfConflict : CardDef :=
  fromOracle [
    "Discard Self Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—Discard this card."
  ]

-- Library search target cards across mana values and card types
private def tfCreatureMv0 : CardDef :=
  fromOracle ["Ornithopter Transfigure Test", "{0}", "Artifact Creature — Thopter", "0/2", "Flying"]

private def tfCreatureMv2 : CardDef :=
  fromOracle ["Bear Transfigure Test", "{1}{G}", "Creature — Bear", "2/2"]

private def tfCreatureMv3 : CardDef :=
  fromOracle ["Courser Transfigure Test", "{2}{G}", "Creature — Centaur", "3/3"]

private def tfCreatureMv4A : CardDef :=
  fromOracle ["Goliath Transfigure Test", "{2}{G}{G}", "Creature — Beast", "4/4"]

private def tfCreatureMv4B : CardDef :=
  fromOracle [
    "Etb Beast Transfigure Test", "{3}{G}", "Creature — Beast", "3/3",
    "When this creature enters, you gain 3 life."
  ]

private def tfCreatureMv4Tapped : CardDef :=
  fromOracle [
    "Tapped Beast Transfigure Test", "{3}{B}", "Creature — Beast", "4/4",
    "This creature enters tapped."
  ]

private def tfArtifactCreatureMv4 : CardDef :=
  fromOracle ["Golem Transfigure Test", "{4}", "Artifact Creature — Golem", "3/4"]

private def tfEnchantmentCreatureMv4 : CardDef :=
  fromOracle ["Nymph Transfigure Test", "{2}{W}{W}", "Enchantment Creature — Nymph", "3/3"]

private def tfXCreatureMv4 : CardDef :=
  fromOracle ["Hydra Transfigure Test", "{X}{2}{G}{G}", "Creature — Hydra", "1/1"]

private def tfXCreatureMv2 : CardDef :=
  fromOracle [
    "X-Bear Transfigure Test", "{X}{G}{G}", "Creature — Hydra", "2/2",
    "Transfigure {1}"
  ]

private def tfAdventureCreatureMv4 : CardDef :=
  fromOracle [
    "Questing Giant Transfigure Test", "{3}{R}", "Creature — Giant", "4/3",
    "//ADV//",
    "Small Spark Transfigure Test", "{R}", "Instant — Adventure",
    "You gain 1 life."
  ]

private def tfDfcFrontCreatureMv4 : CardDef :=
  fromOracle [
    "Front Horror Transfigure Test", "{2}{B}{B}", "Creature — Horror", "3/3",
    "//",
    "Back Relic Transfigure Test", "Artifact",
    "Color indicator: Black"
  ]

private def tfDfcFrontNoncreatureBackCreature : CardDef :=
  fromOracle [
    "Front Relic Transfigure Test", "{2}{B}{B}", "Artifact",
    "//",
    "Back Horror Transfigure Test", "Creature — Horror", "4/4",
    "Color indicator: Black"
  ]

private def tfDfcFrontMv3BackTransfigure : CardDef :=
  fromOracle [
    "Mortal Vessel Transfigure Test", "{2}{B}", "Creature — Human", "2/2",
    "//",
    "Awakened Vessel Transfigure Test", "Creature — Horror", "4/4",
    "Color indicator: Black",
    "Transfigure {1}"
  ]

private def tfCreatureMv5 : CardDef :=
  fromOracle ["Giant Transfigure Test", "{4}{G}", "Creature — Giant", "5/5"]

private def tfCreatureMv7 : CardDef :=
  fromOracle ["Titan Transfigure Test", "{5}{G}{G}", "Creature — Giant", "7/7"]

private def tfSorceryMv4 : CardDef :=
  fromOracle ["Sorcery Mv4 Transfigure Test", "{3}{B}", "Sorcery", "You gain 1 life."]

private def tfArtifactMv4 : CardDef :=
  fromOracle ["Relic Mv4 Transfigure Test", "{4}", "Artifact"]

private def tfNoncreatureArtifactMv3 : CardDef :=
  fromOracle ["Relic Mv3 Transfigure Test", "{3}", "Artifact", "Transfigure {1}"]

private def tfLandWithTransfigure : CardDef :=
  fromOracle ["Shifting Grounds Transfigure Test", "Land", "Transfigure {1}"]

private def tfVanillaGoblin : CardDef :=
  fromOracle ["Goblin Grunt Transfigure Test", "{R}", "Creature — Goblin", "1/1"]

private def tfVanillaElf : CardDef :=
  fromOracle ["Elf Scout Transfigure Test", "{G}", "Creature — Elf", "1/1"]

private def tfWhiteCard : CardDef :=
  fromOracle ["White Squire Transfigure Test", "{W}", "Creature — Human", "1/1"]

private def tfBlueCard : CardDef :=
  fromOracle ["Blue Squire Transfigure Test", "{U}", "Creature — Human", "1/1"]

-- Watchers, disruptors, and Layer 6 fixtures
private def tfCastCreatureWatcher : CardDef :=
  fromOracle [
    "Cast Watcher Transfigure Test", "{1}{G}", "Enchantment",
    "Whenever you cast a creature spell, you gain 2 life."
  ]

private def tfDiesSacWatcher : CardDef :=
  fromOracle [
    "Sac Dies Watcher Transfigure Test", "{1}{B}", "Enchantment",
    "Whenever a creature you control dies, you gain 1 life."
  ]

private def tfStifle : CardDef :=
  fromOracle [
    "Stifle Transfigure Test", "{U}", "Instant",
    "Counter target activated or triggered ability."
  ]

private def tfSplitSecondSpell : CardDef :=
  fromOracle [
    "Sudden Pause Transfigure Test", "{U}", "Instant",
    "Split second",
    "You gain 1 life."
  ]

private def tfCopyAbilityEngine : CardDef :=
  fromOracle [
    "Copy Engine Transfigure Test", "{2}", "Artifact",
    "{1}, {T}: Copy target activated or triggered ability you control from a creature source. You may choose new targets for the copy."
  ]

private def tfRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace Transfigure Test", "{1}{W}", "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def tfCantSacCreatures : CardDef :=
  fromOracle [
    "Sanctuary Seal Transfigure Test", "{2}{W}", "Enchantment",
    "You can't sacrifice creatures."
  ]

private def tfPithingNeedle : CardDef :=
  fromOracle [
    "Pithing Needle Transfigure Test", "{1}", "Artifact",
    "As Pithing Needle Transfigure Test enters, choose a nonland card name.",
    "Activated abilities of sources with the chosen name can't be activated unless they're mana abilities."
  ]

private def tfTrainingGrounds : CardDef :=
  fromOracle [
    "Training Grounds Transfigure Test", "{U}", "Enchantment",
    "Activated abilities of creatures you control cost {2} less to activate. This effect can't reduce the mana in that cost to less than one mana."
  ]

private def tfManaGrantEnchant : CardDef :=
  fromOracle [
    "Cryptolith Transfigure Test", "{1}{G}", "Enchantment",
    "Creatures you control have \"{T}: Add {B}.\""
  ]

private def tfStaticGrant : CardDef :=
  fromOracle [
    "Transfigure Banner Test", "{2}{B}", "Enchantment",
    "Creatures you control have transfigure {1}{B}{B}."
  ]

private def tfStaticGrantCheap : CardDef :=
  fromOracle [
    "Cheap Transfigure Banner Test", "{1}{B}", "Enchantment",
    "Creatures you control have transfigure {1}."
  ]

private def tfStaticNonManaGrant : CardDef :=
  fromOracle [
    "Blood Banner Transfigure Test", "{2}{B}", "Enchantment",
    "Creatures you control have \"Transfigure—Pay 2 life.\""
  ]

private def tfEquipGrant : CardDef :=
  fromOracle [
    "Transfigure Blade Test", "{2}", "Artifact — Equipment",
    "Equipped creature has transfigure {1}{B}.",
    "Equip {1}"
  ]

private def tfAuraGrant : CardDef :=
  fromOracle [
    "Transfigure Blessing Test", "{1}{B}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has transfigure {1}."
  ]

private def tfTempGrantSpell : CardDef :=
  fromOracle [
    "Instant Transfigure Test", "{B}", "Instant",
    "Target creature gains transfigure {1} until end of turn."
  ]

private def tfTempNonManaGrantSpell : CardDef :=
  fromOracle [
    "Temp Discard Transfigure Test", "{U}", "Instant",
    "Target creature gains \"Transfigure—{1}, Discard a card.\" until end of turn."
  ]

private def tfTokenCreator : CardDef :=
  fromOracle [
    "Transfigure Summoner Test", "{2}{B}", "Sorcery",
    "Create a 2/2 black Horror creature token with transfigure {1}."
  ]

private def tfMaxSpeedCreature : CardDef :=
  fromOracle [
    "Speed Transfigure Test", "{2}{B}", "Creature — Human Pilot", "2/2",
    "Max speed — Transfigure {1}"
  ]

private def tfSolvedCase : CardDef :=
  fromOracle [
    "Case of the Flesh Transfigure Test", "{1}{B}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Creatures you control have transfigure {1}."
  ]

private def tfInfinityCreature : CardDef :=
  fromOracle [
    "Harnessed Transfigure Test", "{2}{B}", "Creature — Horror", "2/2",
    "∞ — Transfigure {1}"
  ]

private def tfBackupCreature : CardDef :=
  fromOracle [
    "Transfigure Mentor Test", "{2}{B}", "Creature — Horror", "1/1",
    "Backup 1",
    "Transfigure {1}"
  ]

private def tfMorphTransfigure : CardDef :=
  fromOracle [
    "Masked Transfigure Test", "{4}{B}", "Creature — Horror", "3/3",
    "Transfigure {1}",
    "Morph {1}"
  ]

private def tfNecroticOozeMv3 : CardDef :=
  fromOracle [
    "Ooze Mv3 Transfigure Test", "{1}{B}{B}", "Creature — Ooze", "3/3",
    "This creature has all activated abilities of all creature cards in your graveyard."
  ]

private def tfClone : CardDef :=
  fromOracle [
    "Clone Transfigure Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def tfStaticLoseTransfigure1BB : CardDef :=
  fromOracle [
    "Dampen Transfigure Test", "{1}{U}", "Enchantment",
    "Creatures lose transfigure {1}{B}{B}."
  ]

private def tfLoseTransfigureSpell : CardDef :=
  fromOracle [
    "Strip Transfigure Test", "{U}", "Instant",
    "Target creature loses transfigure {1}{B}{B} until end of turn."
  ]

private def tfStaticLoseAll : CardDef :=
  fromOracle [
    "Humility Field Transfigure Test", "{3}{W}", "Enchantment",
    "Creatures lose all abilities."
  ]

private def tfCantHaveTransfigure1BB : CardDef :=
  fromOracle [
    "Forbid Transfigure Test", "{1}{W}", "Enchantment",
    "Creatures your opponents control can't have transfigure {1}{B}{B}."
  ]

private def tfPredDepVigilance : CardDef :=
  fromOracle [
    "Transfigure Vigilance Test", "{2}{W}", "Enchantment",
    "Creatures you control with transfigure have vigilance."
  ]

private def tfPredBuff : CardDef :=
  fromOracle [
    "Transfigure Anthem Test", "{2}{B}", "Enchantment",
    "Creatures with transfigure get +1/+1."
  ]

private def tfWithoutCantBlock : CardDef :=
  fromOracle [
    "Transfigure Gate Test", "{2}{W}", "Enchantment",
    "Creatures without transfigure can't block."
  ]

private def tfPetroglyphs : CardDef :=
  fromOracle [
    "Petroglyphs Transfigure Test", "{2}{G}{G}", "Enchantment",
    "Creatures with no abilities get +2/+2."
  ]

/-! ### 1. AST, Parser, `ToOracle` Round-Trip, & `HasTextChange` -/

#guard
  let mc1BB : ManaCost := { symbols := #[.generic 1, .colored .black, .colored .black] }
  let kw1BB : KeywordAbility := Keyword.transfigure (CostSpec.ofMana mc1BB)
  let exp1BB := KeywordAbility.expand kw1BB
  let ab1BB := ActivatedAbility.transfigureAbility (CostSpec.ofMana mc1BB)
  -- AST, expansion, tags, displayOrder, and CR 122.1b non-counter checks
  ParamKeywordTag.ofOracle? "transfigure" == some .transfigure &&
  ParamKeywordTag.transfigure.oracleName == "transfigure" &&
  kw1BB.matchesTag (.param .transfigure) &&
  !kw1BB.isCumulative &&
  kw1BB.displayOrder == 161 &&
  KeywordAbility.hasTransfigure #[kw1BB] &&
  KeywordAbility.transfigureCosts #[kw1BB] == #[CostSpec.ofMana mc1BB] &&
  exp1BB.activatedAbilities == #[ab1BB] &&
  exp1BB.triggeredAbilities.isEmpty &&
  exp1BB.staticAbilities.isEmpty &&
  exp1BB.specialActions.isEmpty &&
  exp1BB.additionalCosts.isEmpty &&
  exp1BB.alternativeCosts.isEmpty &&
  exp1BB.spellInstructions.isEmpty &&
  ab1BB.isTransfigure &&
  ab1BB.isSorcerySpeed &&
  ab1BB.activeZones == #[.battlefield] &&
  !ab1BB.isManaAbility &&
  !ab1BB.isModal &&
  ab1BB.cost.sacrificeSource &&
  -- Layer 3 `HasTextChange`: mana symbols immune; color words & subtypes inside non-mana costs change
  HasTextChange.applyTextChanges #[.replaceColorWord .black .green] kw1BB == kw1BB &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .goblin .elf] kw1BB == kw1BB &&
  (match tfDiscardWhite.keywords[0]? with
   | some kwW =>
     let changed := HasTextChange.applyTextChanges #[.replaceColorWord .white .blue] kwW
     changed != kwW &&
     KeywordAbility.toOracleStr { capitalize := true } changed == "Transfigure—Discard a blue card."
   | none => false) &&
  (match tfSacGoblin.keywords[0]? with
   | some kwG =>
     let changed := HasTextChange.applyTextChanges #[.replaceCreatureType .goblin .elf] kwG
     changed != kwG &&
     KeywordAbility.toOracleStr { capitalize := true } changed == "Transfigure—Sacrifice an Elf."
   | none => false) &&
  -- Negative invalid parse guards
  Parser.parseKeywordAbility "Transfigure" == none &&
  Parser.parseKeywordAbility "Transfigure 2" == none &&
  Parser.parseKeywordAbility "Transfigure banana" == none &&
  Parser.parseKeywordAbility "Transfigure—" == none &&
  -- Structural `BEq CardDef` round-trips across all Transfigure forms
  [tfFleshwrither, tfCost0, tfCostXB, tfHybridPhyrexian, tfDualDistinct,
   tfPayLife, tfDiscard, tfManaDiscard, tfDiscardWhite, tfTapSelf, tfTapSelfHaste,
   tfSacGoblin, tfMillTwo, tfDoubleSacSelf, tfExileSelf, tfReturnSelf, tfUntapQ,
   tfDiscardSelfConflict, tfNoncreatureArtifactMv3, tfLandWithTransfigure,
   tfStaticGrant, tfStaticNonManaGrant, tfEquipGrant, tfAuraGrant,
   tfTempGrantSpell, tfTempNonManaGrantSpell, tfTokenCreator,
   tfMaxSpeedCreature, tfSolvedCase, tfInfinityCreature, tfBackupCreature,
   tfMorphTransfigure, tfNecroticOozeMv3, tfStaticLoseTransfigure1BB,
   tfLoseTransfigureSpell, tfCantHaveTransfigure1BB, tfPredDepVigilance,
   tfPredBuff, tfWithoutCantBlock].all tfRoundtripOk &&
  tfFleshwrither.renderFullOracle.contains "Transfigure {1}{B}{B}" &&
  tfPayLife.renderFullOracle.contains "Transfigure—Pay 2 life." &&
  tfStaticNonManaGrant.renderFullOracle.contains "Creatures you control have \"Transfigure—Pay 2 life.\"" &&
  tfTempNonManaGrantSpell.renderFullOracle.contains "Target creature gains \"Transfigure—{1}, Discard a card.\" until end of turn." &&
  tfLoseTransfigureSpell.renderFullOracle.contains "Target creature loses transfigure {1}{B}{B} until end of turn." &&
  tfCantHaveTransfigure1BB.renderFullOracle.contains "Creatures your opponents control can't have transfigure {1}{B}{B}."

/-! ### 2. Core CR 702.71a Gameplay: Sacrifice Cost, Summoning Sickness Independence, Exact-MV Creature Search, Put vs. Cast, Fail-to-Find, Shuffle, Timing, & `{0}`/`{X}`/Hybrid/Phyrexian -/

#guard
  -- (i) Summoning sickness does NOT block Transfigure (no `{T}` cost!); immediate sacrifice as a cost
  -- fires dies trigger before priority passes; stack priority window allows *Stifle*!
  let g0 :=
    addToLibraryTop
      (addToLibraryTop
        (addToLibraryTop
          (addToLibraryTop
            (addToLibraryTop
              (addToLibraryTop
                (addToLibraryTop
                  (addToLibraryTop
                    (addToLibraryTop
                      (addToLibraryTop
                        (addPermanent (addPermanent (tfEveryColor tfMain ⟨0⟩ 6)
                          tfCastCreatureWatcher ⟨0⟩ ⟨0⟩) tfDiesSacWatcher ⟨0⟩ ⟨0⟩)
                        tfCreatureMv3 ⟨0⟩)
                      tfCreatureMv5 ⟨0⟩)
                    tfSorceryMv4 ⟨0⟩)
                  tfArtifactMv4 ⟨0⟩)
                forest ⟨0⟩)
              tfDfcFrontNoncreatureBackCreature ⟨0⟩)
            tfCreatureMv4A ⟨0⟩)
          tfArtifactCreatureMv4 ⟨0⟩)
        tfEnchantmentCreatureMv4 ⟨0⟩)
      tfXCreatureMv4 ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 tfAdventureCreatureMv4 ⟨0⟩) tfDfcFrontCreatureMv4 ⟨0⟩
  let (g1, fwId) := tfAddPerm g0 tfFleshwrither ⟨0⟩ (sick := true)
  let fwIdx := (tfTransfigureIdx? g1 (g1.object! fwId)).get!
  let gStack := tfActivateManaOnlyToStack g1 ⟨0⟩ fwId fwIdx
  -- Immediate sacrifice paid before resolution: Fleshwrither is in graveyard, dies trigger queued on stack!
  let costPaidBeforeResolutionOk :=
    !onBattlefield gStack "Fleshwrither" &&
    tfInGraveyard gStack ⟨0⟩ "Fleshwrither" &&
    gStack.stack.size == 2 -- Transfigure + dies watcher trigger
  -- Stifle counters Transfigure: Fleshwrither stays sacrificed, no search happens!
  let (gClean0, fwCleanId) := tfAddPerm (addToLibraryTop (tfEveryColor (tfEveryColor tfMain ⟨0⟩ 6) ⟨1⟩ 4)
    tfCreatureMv4A ⟨0⟩) tfFleshwrither ⟨0⟩ (sick := true)
  let cleanIdx := (tfTransfigureIdx? gClean0 (gClean0.object! fwCleanId)).get!
  let gCleanStack := tfActivateManaOnlyToStack gClean0 ⟨0⟩ fwCleanId cleanIdx
  let gStifle0 := mustApply (addToHand gCleanStack tfStifle ⟨1⟩) ⟨0⟩ .pass
  let stifleId := (handCardNamed gStifle0 ⟨1⟩ "Stifle Transfigure Test").id
  let abStackId := gStifle0.stack.back!.objectId
  let shufBeforeStifle := gStifle0.events.size
  let gStifleDone := Idle.settle (mustApply (proposeTargeted gStifle0 ⟨1⟩ stifleId (.card abStackId)) ⟨1⟩ .pay) 20
  let stifleOk :=
    !onBattlefield gStifleDone "Fleshwrither" &&
    tfInGraveyard gStifleDone ⟨0⟩ "Fleshwrither" &&
    !onBattlefield gStifleDone "Goliath Transfigure Test" &&
    tfShuffleCountSince gStifleDone ⟨0⟩ shufBeforeStifle == 0
  -- Resolve stack in gStack: dies trigger resolves (+1 life -> 21), then Transfigure pauses on library search!
  let gSearch := passBoth (passBoth gStack)
  let candNames := tfSearchCandidateNames gSearch
  let exactMvCreatureFilterOk :=
    candNames.size == 6 &&
    candNames.contains "Goliath Transfigure Test" &&
    candNames.contains "Golem Transfigure Test" &&
    candNames.contains "Nymph Transfigure Test" &&
    candNames.contains "Hydra Transfigure Test" &&
    candNames.contains "Questing Giant Transfigure Test" &&
    candNames.contains "Front Horror Transfigure Test" &&
    !candNames.contains "Courser Transfigure Test" &&
    !candNames.contains "Giant Transfigure Test" &&
    !candNames.contains "Sorcery Mv4 Transfigure Test" &&
    !candNames.contains "Relic Mv4 Transfigure Test" &&
    !candNames.contains "Forest" &&
    !candNames.contains "Front Relic Transfigure Test"
  -- Pick Goliath: enters battlefield directly (NOT cast -> Cast Watcher does NOT trigger; life stays 21) & shuffles!
  let evBeforePick := gSearch.events.size
  let gPicked := tfPickSearchByName gSearch ⟨0⟩ "Goliath Transfigure Test"
  let putNotCastAndShuffledOk :=
    onBattlefield gPicked "Goliath Transfigure Test" &&
    gPicked.controlledBy (namedPermanent gPicked "Goliath Transfigure Test") ⟨0⟩ &&
    tfLife gPicked ⟨0⟩ == 21 && -- only +1 from dies watcher; +0 from cast watcher!
    tfShuffleCountSince gPicked ⟨0⟩ evBeforePick == 1
  -- Fail-to-find (CR 701.23b): decline/choose empty -> no creature enters, library STILL shuffles!
  let gDeclined := Idle.settle (mustApply gSearch ⟨0⟩ (.choosePermanents #[])) 20
  let failToFindOk :=
    !onBattlefield gDeclined "Goliath Transfigure Test" &&
    tfShuffleCountSince gDeclined ⟨0⟩ evBeforePick == 1
  -- (ii) ETB triggers & ETB replacements apply on creatures put onto the battlefield by Transfigure!
  let (gEtb0, fwEtbId) := tfAddPerm
    (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4B ⟨0⟩) tfCreatureMv4Tapped ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let fwEtbIdx := (tfTransfigureIdx? gEtb0 (gEtb0.object! fwEtbId)).get!
  let gEtbSearch := passBoth (tfActivateManaOnlyToStack gEtb0 ⟨0⟩ fwEtbId fwEtbIdx)
  let gEtbTrig := tfPickSearchByName gEtbSearch ⟨0⟩ "Etb Beast Transfigure Test"
  let gEtbTap := tfPickSearchByName gEtbSearch ⟨0⟩ "Tapped Beast Transfigure Test"
  let etbEffectsOk :=
    onBattlefield gEtbTrig "Etb Beast Transfigure Test" &&
    tfLife gEtbTrig ⟨0⟩ == 23 &&
    onBattlefield gEtbTap "Tapped Beast Transfigure Test" &&
    (namedPermanent gEtbTap "Tapped Beast Transfigure Test").status.tapped
  -- (iii) No matching creature in library & 0-card empty library STILL shuffle (CR 701.24e)!
  let (gNoMatch0, nmId) := tfAddPerm (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv3 ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let nmIdx := (tfTransfigureIdx? gNoMatch0 (gNoMatch0.object! nmId)).get!
  let nmEv := gNoMatch0.events.size
  let gNoMatchDone := Idle.settle (tfActivateManaOnlyToStack gNoMatch0 ⟨0⟩ nmId nmIdx) 20
  let (gEmptyLib0, elId) := tfAddPerm (tfEveryColor tfMain ⟨0⟩ 6) tfFleshwrither ⟨0⟩ (sick := false)
  let elIdx := (tfTransfigureIdx? gEmptyLib0 (gEmptyLib0.object! elId)).get!
  let elEv := gEmptyLib0.events.size
  let gEmptyLibDone := Idle.settle (tfActivateManaOnlyToStack gEmptyLib0 ⟨0⟩ elId elIdx) 20
  let noMatchAndEmptyOk :=
    !onBattlefield gNoMatchDone "Courser Transfigure Test" &&
    tfShuffleCountSince gNoMatchDone ⟨0⟩ nmEv == 1 &&
    !onBattlefield gEmptyLibDone "Fleshwrither" &&
    tfShuffleCountSince gEmptyLibDone ⟨0⟩ elEv == 1
  -- (iv) Sorcery-speed timing (CR 307.5) & non-battlefield zone exclusion (CR 702.71a / 113.6)
  let (gTime0, tId) := tfAddPerm (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4A ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let tIdx := (tfTransfigureIdx? gTime0 (gTime0.object! tId)).get!
  let gCombat := tfEveryColor (tfAdvanceToStep gTime0 ⟨0⟩ .beginningOfCombat) ⟨0⟩ 6
  let gPostMain := tfEveryColor (tfAdvanceToStep gTime0 ⟨0⟩ .postcombatMain) ⟨0⟩ 6
  let gEnd := tfEveryColor (tfAdvanceToStep gTime0 ⟨0⟩ .end) ⟨0⟩ 6
  let gOppTurn := tfNextMainOf (addToLibraryTop gTime0 forest ⟨1⟩) ⟨1⟩
  let gOppTurnP0 := tfEveryColor (mustApply gOppTurn ⟨1⟩ .pass) ⟨0⟩ 6
  let gNonEmptyStack := mustApply (addToHand (tfEveryColor gTime0 ⟨0⟩ 6) tfTempGrantSpell ⟨0⟩) ⟨0⟩
    (.cast (handCardNamed (addToHand (tfEveryColor gTime0 ⟨0⟩ 6) tfTempGrantSpell ⟨0⟩) ⟨0⟩ "Instant Transfigure Test").id)
  let gNonEmptyPaid := mustApply (mustApply gNonEmptyStack ⟨0⟩ (.target (.permanent tId))) ⟨0⟩ .pay
  let gPostRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gPostMain ⟨0⟩ tId tIdx)) ⟨0⟩ "Goliath Transfigure Test"
  let gHandCard := addToHand (tfEveryColor tfMain ⟨0⟩ 6) tfFleshwrither ⟨0⟩
  let handFw := handCardNamed gHandCard ⟨0⟩ "Fleshwrither"
  let gGyCard := addToGraveyard (tfEveryColor tfMain ⟨0⟩ 6) tfFleshwrither ⟨0⟩
  let gyFw := namedGraveyardCard gGyCard ⟨0⟩ "Fleshwrither"
  let (gExCard, exFw) := (tfEveryColor tfMain ⟨0⟩ 6).allocObject tfFleshwrither ⟨0⟩ .exile
  let timingAndZoneOk :=
    !(gCombat.activateAbility ⟨0⟩ tId tIdx).isOk &&
    !(gEnd.activateAbility ⟨0⟩ tId tIdx).isOk &&
    !(gOppTurnP0.activateAbility ⟨0⟩ tId tIdx).isOk &&
    !(gNonEmptyPaid.activateAbility ⟨0⟩ tId tIdx).isOk &&
    onBattlefield gPostRes "Goliath Transfigure Test" &&
    !(gHandCard.activateAbility ⟨0⟩ handFw.id 0).isOk &&
    !(gGyCard.activateAbility ⟨0⟩ gyFw.id 0).isOk &&
    !(gExCard.activateAbility ⟨0⟩ exFw.id 0).isOk
  -- (v) `Transfigure {0}`, `Transfigure {X}{B}` (searches by permanent's MV 3, NOT chosen X = 2!),
  -- and hybrid/Phyrexian `Transfigure {B/G}{B/P}` (paid with green + 2 life)
  let (gZ0, zId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfCost0 ⟨0⟩ (sick := true)
  let zIdx := (tfTransfigureIdx? gZ0 (gZ0.object! zId)).get!
  let gZRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gZ0 ⟨0⟩ zId zIdx)) ⟨0⟩ "Bear Transfigure Test"
  let (gX0, xId) := tfAddPerm
    (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv2 ⟨0⟩) tfCreatureMv3 ⟨0⟩)
    tfCostXB ⟨0⟩ (sick := false)
  let xIdx := (tfTransfigureIdx? gX0 (gX0.object! xId)).get!
  let gX1 := mustApply gX0 ⟨0⟩ (.activate xId xIdx)
  let gX2 := mustApply gX1 ⟨0⟩ (.chooseX 2)
  let gX3 := mustApply gX2 ⟨0⟩ .pay
  let gXSearch := passBoth gX3
  let xCands := tfSearchCandidateNames gXSearch
  let gXRes := tfPickSearchByName gXSearch ⟨0⟩ "Courser Transfigure Test"
  let (gHy0, hyId) := tfAddPerm
    (addToLibraryTop (withGreenMana tfMain ⟨0⟩ 1) tfCreatureMv2 ⟨0⟩)
    tfHybridPhyrexian ⟨0⟩ (sick := false)
  let hyIdx := (tfTransfigureIdx? gHy0 (gHy0.object! hyId)).get!
  let gHy1 := mustApply gHy0 ⟨0⟩ (.activate hyId hyIdx)
  let gHy2 :=
    match gHy1.pending with
    | .resolutionChoice p (.chooseBool ..) => mustApply gHy1 p .accept -- pay 2 life for {B/P}
    | _ => gHy1
  let gHy3 :=
    match gHy2.pending with
    | .activateManaAbilities _ => mustApply gHy2 ⟨0⟩ .pay
    | _ => gHy2
  let gHyRes := tfPickSearchByName (passBoth gHy3) ⟨0⟩ "Bear Transfigure Test"
  let costVariantsOk :=
    onBattlefield gZRes "Bear Transfigure Test" &&
    xCands == #["Courser Transfigure Test"] &&
    onBattlefield gXRes "Courser Transfigure Test" &&
    onBattlefield gHyRes "Bear Transfigure Test" &&
    tfLife gHyRes ⟨0⟩ == 18
  costPaidBeforeResolutionOk && stifleOk && exactMvCreatureFilterOk &&
    putNotCastAndShuffledOk && failToFindOk && etbEffectsOk &&
    noMatchAndEmptyOk && timingAndZoneOk && costVariantsOk

/-! ### 3. LKI Mana Value Edge Cases (CR 608.2h / 202.3 / 400.3 / 700.7 / 707.2 / 708.2a / 712.6d / 713.5c) -/

#guard
  -- (i) Stolen Fleshwrither: owner is P0, controller is P1 -> goes to P0's graveyard (CR 400.3),
  -- P1 searches P1's library and puts the MV-4 creature onto the battlefield under P1's control!
  let gStBase := tfNextMainOf (addToLibraryTop tfMain forest ⟨1⟩) ⟨1⟩
  let gSt0 := addToLibraryTop (addToLibraryTop gStBase tfCreatureMv4A ⟨0⟩) tfCreatureMv4B ⟨1⟩
  let gSt1 := tfEveryColor (insertObject gSt0 tfFleshwrither ⟨0⟩ .battlefield (some ⟨1⟩)) ⟨1⟩ 6
  let stolenId := gSt1.battlefield.back!.id
  let stolenIdx := (tfTransfigureIdx? gSt1 (gSt1.object! stolenId)).get!
  let gStSearch := passBoth (tfActivateManaOnlyToStack gSt1 ⟨1⟩ stolenId stolenIdx)
  let gStRes := tfPickSearchByName gStSearch ⟨1⟩ "Etb Beast Transfigure Test"
  let stolenOk :=
    tfInGraveyard gStRes ⟨0⟩ "Fleshwrither" &&
    !tfInGraveyard gStRes ⟨1⟩ "Fleshwrither" &&
    onBattlefield gStRes "Etb Beast Transfigure Test" &&
    gStRes.controlledBy (namedPermanent gStRes "Etb Beast Transfigure Test") ⟨1⟩ &&
    !onBattlefield gStRes "Goliath Transfigure Test"
  -- (ii) *Rest in Peace*: sacrificed Fleshwrither is exiled instead of going to graveyard;
  -- Transfigure STILL resolves using battlefield LKI MV = 4!
  let (gRip0, ripFwId) := tfAddPerm
    (addPermanent (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4A ⟨0⟩) tfRestInPeace ⟨0⟩ ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let ripIdx := (tfTransfigureIdx? gRip0 (gRip0.object! ripFwId)).get!
  let gRipRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gRip0 ⟨0⟩ ripFwId ripIdx)) ⟨0⟩
    "Goliath Transfigure Test"
  let ripOk :=
    tfInExile gRipRes "Fleshwrither" &&
    !tfInGraveyard gRipRes ⟨0⟩ "Fleshwrither" &&
    onBattlefield gRipRes "Goliath Transfigure Test"
  -- (iii) Layer 1a Copies:
  -- (a) *Clone* copying Fleshwrither -> LKI MV 4!
  -- (b) Fleshwrither becoming a copy of Bear (MV 2) while granted `Transfigure {1}` -> LKI MV 2!
  let (gCl0, origFwId) := tfAddPerm
    (addToHand (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 10) tfCreatureMv4A ⟨0⟩) tfClone ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let cloneCardId := (handCardNamed gCl0 ⟨0⟩ "Clone Transfigure Test").id
  let gCl1 := passBoth (mustApply (mustApply gCl0 ⟨0⟩ (.cast cloneCardId)) ⟨0⟩ .pay)
  let gCl2 :=
    match gCl1.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origFwId) with
      | some cid => Idle.settle (mustApply gCl1 p (.chooseReplacement cid)) 20
      | none => Idle.settle gCl1 20
    | _ => Idle.settle gCl1 20
  let clonePermId := (gCl2.battlefield.find? (fun o => o.id != origFwId && gCl2.name o == "Fleshwrither")).get!.id
  let clIdx := (tfTransfigureIdx? gCl2 (gCl2.object! clonePermId)).get!
  let gClRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gCl2 ⟨0⟩ clonePermId clIdx)) ⟨0⟩
    "Goliath Transfigure Test"
  let (gCopy2_0, fw2Id) := tfAddPerm
    (addPermanent (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4A ⟨0⟩) tfCreatureMv2 ⟨0⟩)
      tfStaticGrantCheap ⟨0⟩ ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let gCopy2_1 := gCopy2_0.createEffect (.layered (.objects #[fw2Id]) (.copy tfCreatureMv2) .indefinite)
  let c2Idx := (tfTransfigureIdx? gCopy2_1 (gCopy2_1.object! fw2Id)).get!
  let gCopy2Search := passBoth (tfActivateManaOnlyToStack gCopy2_1 ⟨0⟩ fw2Id c2Idx)
  let gCopy2Res := tfPickSearchByName gCopy2Search ⟨0⟩ "Bear Transfigure Test"
  let copyLkiOk :=
    onBattlefield gClRes "Goliath Transfigure Test" &&
    tfSearchCandidateNames gCopy2Search == #["Bear Transfigure Test"] &&
    onBattlefield gCopy2Res "Bear Transfigure Test"
  -- (iv) Token copy of Fleshwrither (LKI MV 4 even after ceasing to exist) & 0-MV token (LKI MV 0)!
  let gTokCp0 := addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4A ⟨0⟩
  let (gTokCp1, tokFw) := gTokCp0.allocObject { tfFleshwrither with isToken := true } ⟨0⟩ .battlefield (some ⟨0⟩)
  let tokFwIdx := (tfTransfigureIdx? gTokCp1 tokFw).get!
  let gTokCpRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gTokCp1 ⟨0⟩ tokFw.id tokFwIdx)) ⟨0⟩
    "Goliath Transfigure Test"
  let gTok0 := addToLibraryTop (addToHand (tfEveryColor tfMain ⟨0⟩ 6) tfTokenCreator ⟨0⟩) tfCreatureMv0 ⟨0⟩
  let tokSpellId := (handCardNamed gTok0 ⟨0⟩ "Transfigure Summoner Test").id
  let gTok1 := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast tokSpellId)) ⟨0⟩ .pay) 20
  let tok0Perm := (gTok1.battlefield.find? (fun o => o.printed.isToken && gTok1.controlledBy o ⟨0⟩)).get!
  let tok0Idx := (tfTransfigureIdx? gTok1 tok0Perm).get!
  let gTok0Res := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gTok1 ⟨0⟩ tok0Perm.id tok0Idx)) ⟨0⟩
    "Ornithopter Transfigure Test"
  let tokensLkiOk :=
    onBattlefield gTokCpRes "Goliath Transfigure Test" &&
    !tfInGraveyard gTokCpRes ⟨0⟩ "Fleshwrither" &&
    onBattlefield gTok0Res "Ornithopter Transfigure Test"
  -- (v) Noncreature permanents (CR 700.7): Artifact MV 3 & Land MV 0!
  let (gArt0, artId) := tfAddPerm (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 4) tfCreatureMv3 ⟨0⟩)
    tfNoncreatureArtifactMv3 ⟨0⟩ (sick := true)
  let artIdx := (tfTransfigureIdx? gArt0 (gArt0.object! artId)).get!
  let gArtRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gArt0 ⟨0⟩ artId artIdx)) ⟨0⟩
    "Courser Transfigure Test"
  let (gLand0, landId) := tfAddPerm (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 4) tfCreatureMv0 ⟨0⟩)
    tfLandWithTransfigure ⟨0⟩ (sick := true)
  let landIdx := (tfTransfigureIdx? gLand0 (gLand0.object! landId)).get!
  let gLandRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gLand0 ⟨0⟩ landId landIdx)) ⟨0⟩
    "Ornithopter Transfigure Test"
  let noncreatureOk :=
    onBattlefield gArtRes "Courser Transfigure Test" &&
    onBattlefield gLandRes "Ornithopter Transfigure Test"
  stolenOk && ripOk && copyLkiOk && tokensLkiOk && noncreatureOk

-- 3b. Face-down Morph (MV 0), transformed DFC (front MV 3 vs. back copy MV 0)
#guard
  -- (vi) Face-down Morph permanent (CR 708.2a): printed MV 5, masked MV 0 -> external grant finds MV 0!
  let gFd0 := addPermanent
    (addToHand (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 8) tfCreatureMv5 ⟨0⟩) tfCreatureMv0 ⟨0⟩)
      tfMorphTransfigure ⟨0⟩)
    tfStaticGrantCheap ⟨0⟩ ⟨0⟩
  let mCardId := (handCardNamed gFd0 ⟨0⟩ "Masked Transfigure Test").id
  let gFd1 := Idle.settle
    (mustApply (mustApply (mustApply gFd0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 20
  let fdPerm := (gFd1.battlefield.find? (fun o => o.status.faceDown && gFd1.controlledBy o ⟨0⟩)).get!
  let fdIdx := (tfTransfigureIdx? gFd1 fdPerm).get!
  let gFdSearch := passBoth (tfActivateManaOnlyToStack gFd1 ⟨0⟩ fdPerm.id fdIdx)
  let gFdRes := tfPickSearchByName gFdSearch ⟨0⟩ "Ornithopter Transfigure Test"
  let faceDownMv0Ok :=
    tfSearchCandidateNames gFdSearch == #["Ornithopter Transfigure Test"] &&
    onBattlefield gFdRes "Ornithopter Transfigure Test"
  -- (vii) Transformed DFC (CR 202.3b / 712.6d): front MV 3, back has Transfigure -> LKI MV 3!
  -- Copy of a DFC back face -> LKI MV 0!
  let (gDfc0, dfcId) := tfAddPerm
    (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv0 ⟨0⟩) tfCreatureMv3 ⟨0⟩)
    tfDfcFrontMv3BackTransfigure ⟨0⟩ (sick := false)
  let gDfc1 := gDfc0.transformPermanent ⟨0⟩ (some dfcId)
  let dfcIdx := (tfTransfigureIdx? gDfc1 (gDfc1.object! dfcId)).get!
  let gDfcSearch := passBoth (tfActivateManaOnlyToStack gDfc1 ⟨0⟩ dfcId dfcIdx)
  let gDfcRes := tfPickSearchByName gDfcSearch ⟨0⟩ "Courser Transfigure Test"
  let backFaceDef := tfDfcFrontMv3BackTransfigure.otherFace.get!
  let gDfcCopy0 := addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv3 ⟨0⟩) tfCreatureMv0 ⟨0⟩
  let (gDfcCopy1, dcObj) := gDfcCopy0.allocObject tfCreatureMv2 ⟨0⟩ .battlefield (some ⟨0⟩)
  let gDfcCopy2 := gDfcCopy1.createEffect (.layered (.objects #[dcObj.id]) (.copy backFaceDef) .indefinite)
  let dcIdx := (tfTransfigureIdx? gDfcCopy2 (gDfcCopy2.object! dcObj.id)).get!
  let gDfcCopySearch := passBoth (tfActivateManaOnlyToStack gDfcCopy2 ⟨0⟩ dcObj.id dcIdx)
  let gDfcCopyRes := tfPickSearchByName gDfcCopySearch ⟨0⟩ "Ornithopter Transfigure Test"
  let dfcLkiOk :=
    tfSearchCandidateNames gDfcSearch == #["Courser Transfigure Test"] &&
    onBattlefield gDfcRes "Courser Transfigure Test" &&
    tfSearchCandidateNames gDfcCopySearch == #["Ornithopter Transfigure Test"] &&
    onBattlefield gDfcCopyRes "Ornithopter Transfigure Test"
  faceDownMv0Ok && dfcLkiOk

-- 3c. Melded permanent (CR 713.5c / 713.8: Ragnarok MV 7 vs. copy MV 0) & `{X}` permanent (CR 202.3e)
#guard
  -- (viii) Melded permanent (CR 713.5c / 202.3c / 713.8): Ragnarok (Fang MV 3 + Vanille MV 4 = MV 7)
  -- granted Transfigure -> LKI MV 7 finds MV-7 creature & puts both melded cards in graveyard!
  -- Copy of Ragnarok -> LKI MV 0!
  let gMeldUp := emptyHand (emptyHand (tfAdvanceToStep miniAfterDraw ⟨0⟩ .upkeep) ⟨0⟩) ⟨1⟩
  let gMeld0 := addPermanent (addPermanent gMeldUp vanilleCheerfulLCie ⟨0⟩ ⟨0⟩) fangFearlessLCie ⟨0⟩ ⟨0⟩
  let gMeld1 := skipTo gMeld0 .precombatMain 40
  let gMeld2 := tfEveryColor (passBoth gMeld1) ⟨0⟩ 10
  let gMeld3 :=
    addPermanent
      (addToLibraryTop (addToLibraryTop (emptyLibrary (tfEveryColor (Idle.settle (mustApply gMeld2 ⟨0⟩ .accept) 40) ⟨0⟩ 10) ⟨0⟩) tfCreatureMv0 ⟨0⟩) tfCreatureMv7 ⟨0⟩)
      tfStaticGrantCheap ⟨0⟩ ⟨0⟩
  let ragObj := namedPermanent gMeld3 "Ragnarok, Divine Deliverance"
  let ragIdx := (tfTransfigureIdx? gMeld3 ragObj).get!
  let gMeldSearch := passBoth (tfActivateManaOnlyToStack gMeld3 ⟨0⟩ ragObj.id ragIdx)
  let gMeldRes := tfPickSearchByName gMeldSearch ⟨0⟩ "Titan Transfigure Test"
  -- Copy of Ragnarok (non-token legendary base so Ragnarok's dies trigger has no nonlegendary GY target) -> LKI MV 0!
  let (gMeldCp1, ragCpObj) := gMeld3.allocObject { tfCreatureMv2 with supertypes := #[.legendary] } ⟨0⟩ .battlefield (some ⟨0⟩)
  let gMeldCp2 := gMeldCp1.createEffect (.layered (.objects #[ragCpObj.id]) (.copy (gMeldCp1.copiableValues ragObj)) .indefinite)
  let ragCpIdx := (tfTransfigureIdx? gMeldCp2 (gMeldCp2.object! ragCpObj.id)).get!
  let gMeldCpSearch := passBoth (tfActivateManaOnlyToStack gMeldCp2 ⟨0⟩ ragCpObj.id ragCpIdx)
  let gMeldCpRes := tfPickSearchByName gMeldCpSearch ⟨0⟩ "Ornithopter Transfigure Test"
  tfSearchCandidateNames gMeldSearch == #["Titan Transfigure Test"] &&
  onBattlefield gMeldRes "Titan Transfigure Test" &&
  tfInGraveyard gMeldRes ⟨0⟩ "Fang, Fearless l'Cie" &&
  tfInGraveyard gMeldRes ⟨0⟩ "Vanille, Cheerful l'Cie" &&
  tfSearchCandidateNames gMeldCpSearch == #["Ornithopter Transfigure Test"] &&
  onBattlefield gMeldCpRes "Ornithopter Transfigure Test"

#guard
  -- (ix) Permanent with `{X}` in mana cost cast with `X = 3` (`{X}{G}{G}`): on battlefield MV = 2 (CR 202.3e)!
  let gXPerm0 := addToHand
    (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 10) tfCreatureMv5 ⟨0⟩) tfCreatureMv2 ⟨0⟩)
    tfXCreatureMv2 ⟨0⟩
  let xpCardId := (handCardNamed gXPerm0 ⟨0⟩ "X-Bear Transfigure Test").id
  let gXPerm1 := Idle.settle
    (mustApply (mustApply (mustApply gXPerm0 ⟨0⟩ (.cast xpCardId)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay) 20
  let xpPerm := namedPermanent gXPerm1 "X-Bear Transfigure Test"
  let xpIdx := (tfTransfigureIdx? gXPerm1 xpPerm).get!
  let gXPermSearch := passBoth (tfActivateManaOnlyToStack gXPerm1 ⟨0⟩ xpPerm.id xpIdx)
  let gXPermRes := tfPickSearchByName gXPermSearch ⟨0⟩ "Bear Transfigure Test"
  tfSearchCandidateNames gXPermSearch == #["Bear Transfigure Test"] &&
  onBattlefield gXPermRes "Bear Transfigure Test"

-- 3d. Copying Transfigure on the stack -> BOTH copies resolve with LKI MV 4!
#guard
  -- (x) Copying Transfigure on the stack -> BOTH copies resolve with LKI MV 4!
  let (gCpAb0, cpFwId) := tfAddPerm
    (addPermanent
      (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 10) tfCreatureMv4A ⟨0⟩) tfArtifactCreatureMv4 ⟨0⟩)
      tfCopyAbilityEngine ⟨0⟩ ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let cpFwIdx := (tfTransfigureIdx? gCpAb0 (gCpAb0.object! cpFwId)).get!
  let gCpAb1 := tfActivateManaOnlyToStack gCpAb0 ⟨0⟩ cpFwId cpFwIdx
  let engId := (namedPermanent gCpAb1 "Copy Engine Transfigure Test").id
  let origAbId := gCpAb1.stack.back!.objectId
  let gCpAb2 := mustApply (mustApply (mustApply gCpAb1 ⟨0⟩ (.activate engId 0)) ⟨0⟩ (.target (.card origAbId))) ⟨0⟩ .pay
  let gCpAb3 := passBoth gCpAb2 -- Copy Engine resolves, pushing copy of Transfigure
  let gCpAbSearch1 := passBoth gCpAb3 -- copy resolves -> search #1
  let gCpAbSearch2 := passBoth (tfPickSearchStep gCpAbSearch1 ⟨0⟩ "Goliath Transfigure Test") -- original resolves -> search #2
  let gCpAbDone := tfPickSearchByName gCpAbSearch2 ⟨0⟩ "Golem Transfigure Test"
  let copyStackAbilityOk :=
    onBattlefield gCpAbDone "Goliath Transfigure Test" &&
    onBattlefield gCpAbDone "Golem Transfigure Test"
  copyStackAbilityOk

-- 3e. Off-stack split-card LKI mana value (CR 709.4b / 202.3d): snapshot + `lkiEventObjectAsGameObject`
-- + `objectManaValue` stay at the sum of both halves (`2 + 2 = 4`, never double-counted to `6`) when
-- evaluated by `discardedCard` triggers (e.g. discarding a split card to pay `Transfigure—Discard a card.`).
#guard
  let splitCard : CardDef :=
    fromOracle [
      "Left Half Transfigure Test", "{1}{U}", "Instant",
      "You gain 1 life.",
      "//SPLIT//",
      "Right Half Transfigure Test", "{1}{R}", "Instant",
      "You gain 1 life."
    ]
  let watchMv4 : CardDef := {
    name := "Discard MV4 Watcher Transfigure Test"
    manaCost := ManaCost.ofGenericAndColor 1 .black
    types := #[.enchantment]
    triggeredAbilities := #[{
      word := .whenever
      pattern := .discard .you (.stat .manaValue .eq (.const 4))
      effect := { body := .life (.gain .you (.const 3)) }
    }]
  }
  let watchMv6 : CardDef := {
    name := "Discard MV6 Watcher Transfigure Test"
    manaCost := ManaCost.ofGenericAndColor 1 .black
    types := #[.enchantment]
    triggeredAbilities := #[{
      word := .whenever
      pattern := .discard .you (.stat .manaValue .eq (.const 6))
      effect := { body := .life (.gain .you (.const 5)) }
    }]
  }
  let gSp0 := addToHand
    (addPermanent (addPermanent (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) watchMv4 ⟨0⟩ ⟨0⟩) watchMv6 ⟨0⟩ ⟨0⟩)
    splitCard ⟨0⟩
  let splitObj := handCardNamed gSp0 ⟨0⟩ "Left Half Transfigure Test"
  let watchObj := namedPermanent gSp0 "Discard MV4 Watcher Transfigure Test"
  let eo := gSp0.snapshot splitObj
  let lkiObj := Game.lkiEventObjectAsGameObject eo
  let lkiDirectOk :=
    gSp0.objectManaValue splitObj == 4 &&
    eo.manaValue == 4 &&
    gSp0.objectManaValue lkiObj == 4 &&
    (gSp0.snapshot lkiObj).manaValue == 4 &&
    gSp0.evalStaticPredFull watchObj ⟨0⟩ lkiObj (.stat .manaValue .eq (.const 4)) &&
    !gSp0.evalStaticPredFull watchObj ⟨0⟩ lkiObj (.stat .manaValue .eq (.const 6))
  let (gSp1, discId) := tfAddPerm gSp0 tfDiscard ⟨0⟩ (sick := false)
  let discIdx := (tfTransfigureIdx? gSp1 (gSp1.object! discId)).get!
  let gSpAct := mustApply (mustApply gSp1 ⟨0⟩ (.activate discId discIdx)) ⟨0⟩ (.choosePermanents #[splitObj.id])
  -- Trigger for MV 4 is on top of Transfigure; resolving it gains 3 life (20 -> 23), NOT +5 (MV 6)!
  let gSpSearch := passBoth (passBoth gSpAct)
  let gSpDone := tfPickSearchByName gSpSearch ⟨0⟩ "Bear Transfigure Test"
  lkiDirectOk &&
  gSpAct.stack.size == 2 &&
  tfLife gSpDone ⟨0⟩ == 23 &&
  onBattlefield gSpDone "Bear Transfigure Test"

/-! ### 4. Non-Mana Costs, CR 118.3 Guards, Proposal Reversal, Disruptors, Cost Reductions, & CR 601.2g Self-Mana -/

#guard
  -- (i) Pay life (`Transfigure—Pay 2 life.`) & insufficient life rejection
  let (gLife0, lifeId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfPayLife ⟨0⟩ (sick := true)
  let lifeIdx := (tfTransfigureIdx? gLife0 (gLife0.object! lifeId)).get!
  let gLifeRes := tfPickSearchByName (passBoth (mustApply gLife0 ⟨0⟩ (.activate lifeId lifeIdx))) ⟨0⟩
    "Bear Transfigure Test"
  let gLowLife := gLife0.setLifeTotal ⟨0⟩ 1
  let payLifeOk :=
    tfLife gLifeRes ⟨0⟩ == 18 &&
    onBattlefield gLifeRes "Bear Transfigure Test" &&
    !(gLowLife.activateAbility ⟨0⟩ lifeId lifeIdx).isOk
  -- (ii) Discard (`Transfigure—Discard a card.`) & empty hand rejection
  let (gDisc0, discId) := tfAddPerm
    (addToHand (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfWhiteCard ⟨0⟩)
    tfDiscard ⟨0⟩ (sick := false)
  let discIdx := (tfTransfigureIdx? gDisc0 (gDisc0.object! discId)).get!
  let discCardId := (handCardNamed gDisc0 ⟨0⟩ "White Squire Transfigure Test").id
  let gDisc1 := mustApply (mustApply gDisc0 ⟨0⟩ (.activate discId discIdx)) ⟨0⟩ (.choosePermanents #[discCardId])
  let gDiscRes := tfPickSearchByName (passBoth gDisc1) ⟨0⟩ "Bear Transfigure Test"
  let (gDiscEmpty, deId) := tfAddPerm tfMain tfDiscard ⟨0⟩ (sick := false)
  let discardCostOk :=
    tfInGraveyard gDiscRes ⟨0⟩ "White Squire Transfigure Test" &&
    onBattlefield gDiscRes "Bear Transfigure Test" &&
    !(gDiscEmpty.activateAbility ⟨0⟩ deId (tfTransfigureIdx? gDiscEmpty (gDiscEmpty.object! deId)).get!).isOk
  -- (iii) `{T}` (`Transfigure—{T}.`): summoning sickness & already-tapped reject; dry untapped & Haste succeed!
  let (gTapSick, tsId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfTapSelf ⟨0⟩ (sick := true)
  let (gTapDry, tdId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfTapSelf ⟨0⟩ (sick := false)
  let gTapAlready := gTapDry.becomeTapped (gTapDry.object! tdId)
  let (gTapHaste, thId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfTapSelfHaste ⟨0⟩ (sick := true)
  let tdIdx := (tfTransfigureIdx? gTapDry (gTapDry.object! tdId)).get!
  let thIdx := (tfTransfigureIdx? gTapHaste (gTapHaste.object! thId)).get!
  let gTapDryRes := tfPickSearchByName (passBoth (mustApply gTapDry ⟨0⟩ (.activate tdId tdIdx))) ⟨0⟩ "Bear Transfigure Test"
  let gTapHasteRes := tfPickSearchByName (passBoth (mustApply gTapHaste ⟨0⟩ (.activate thId thIdx))) ⟨0⟩ "Bear Transfigure Test"
  let tapCostOk :=
    !(gTapSick.activateAbility ⟨0⟩ tsId (tfTransfigureIdx? gTapSick (gTapSick.object! tsId)).get!).isOk &&
    !(gTapAlready.activateAbility ⟨0⟩ tdId tdIdx).isOk &&
    onBattlefield gTapDryRes "Bear Transfigure Test" &&
    onBattlefield gTapHasteRes "Bear Transfigure Test"
  -- (iv) Sacrifice another Goblin (`Transfigure—Sacrifice a Goblin.`): CR 118.3 prevents sacrificing
  -- self as both "a Goblin" and "this permanent"; succeeds with a second Goblin!
  let (gGobSolo, gsId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfSacGoblin ⟨0⟩ (sick := false)
  let gsIdx := (tfTransfigureIdx? gGobSolo (gGobSolo.object! gsId)).get!
  let (gGobPair, g2Id) := tfAddPerm gGobSolo tfVanillaGoblin ⟨0⟩ (sick := false)
  let gGobAct := mustApply (mustApply gGobPair ⟨0⟩ (.activate gsId gsIdx)) ⟨0⟩ (.choosePermanents #[g2Id])
  let gGobRes := tfPickSearchByName (passBoth gGobAct) ⟨0⟩ "Bear Transfigure Test"
  let sacOtherOk :=
    !(gGobSolo.activateAbility ⟨0⟩ gsId gsIdx).isOk &&
    tfInGraveyard gGobRes ⟨0⟩ "Goblin Grunt Transfigure Test" &&
    tfInGraveyard gGobRes ⟨0⟩ "Goblin Transfigure Test" &&
    onBattlefield gGobRes "Bear Transfigure Test"
  -- (v) Mill cost (`Transfigure—Mill two cards.`, CR 701.17b)
  let (gMillSmall, msId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfMillTwo ⟨0⟩ (sick := false)
  let msIdx := (tfTransfigureIdx? gMillSmall (gMillSmall.object! msId)).get!
  let gMillOk0 := addToLibraryTop (addToLibraryTop gMillSmall forest ⟨0⟩) mountain ⟨0⟩
  let gMillRes := tfPickSearchByName (passBoth (mustApply gMillOk0 ⟨0⟩ (.activate msId msIdx))) ⟨0⟩
    "Bear Transfigure Test"
  let millCostOk :=
    !(gMillSmall.activateAbility ⟨0⟩ msId msIdx).isOk &&
    tfInGraveyard gMillRes ⟨0⟩ "Mountain" &&
    tfInGraveyard gMillRes ⟨0⟩ "Forest" &&
    onBattlefield gMillRes "Bear Transfigure Test"
  -- (vi) CR 118.3 fail-closed conflict guards & `cantSacrificeObject`
  let (gDupSac, dsId) := tfAddPerm tfMain tfDoubleSacSelf ⟨0⟩ (sick := false)
  let (gExSelf, esId) := tfAddPerm tfMain tfExileSelf ⟨0⟩ (sick := false)
  let (gRetSelf, rsId) := tfAddPerm tfMain tfReturnSelf ⟨0⟩ (sick := false)
  let (gUntQ, uqId) := tfAddPerm tfMain tfUntapQ ⟨0⟩ (sick := false)
  let gUntQTapped0 := insertObject (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfUntapQ ⟨0⟩ .battlefield (some ⟨0⟩)
    { summoningSick := false, tapped := true }
  let uqTapId := gUntQTapped0.battlefield.back!.id
  let uqTapIdx := (tfTransfigureIdx? gUntQTapped0 (gUntQTapped0.object! uqTapId)).get!
  let gUntQTappedRes := tfPickSearchByName (passBoth (mustApply gUntQTapped0 ⟨0⟩ (.activate uqTapId uqTapIdx)))
    ⟨0⟩ "Bear Transfigure Test"
  let (gDiscSelf, dscId) := tfAddPerm tfMain tfDiscardSelfConflict ⟨0⟩ (sick := false)
  let (gCantSac, csId) := tfAddPerm (addPermanent (tfEveryColor tfMain ⟨0⟩ 6) tfCantSacCreatures ⟨0⟩ ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let failClosedOk :=
    !(gDupSac.activateAbility ⟨0⟩ dsId (tfTransfigureIdx? gDupSac (gDupSac.object! dsId)).get!).isOk &&
    !(gExSelf.activateAbility ⟨0⟩ esId (tfTransfigureIdx? gExSelf (gExSelf.object! esId)).get!).isOk &&
    !(gRetSelf.activateAbility ⟨0⟩ rsId (tfTransfigureIdx? gRetSelf (gRetSelf.object! rsId)).get!).isOk &&
    !(gUntQ.activateAbility ⟨0⟩ uqId (tfTransfigureIdx? gUntQ (gUntQ.object! uqId)).get!).isOk &&
    tfInGraveyard gUntQTappedRes ⟨0⟩ "Untap Cost Transfigure Test" &&
    onBattlefield gUntQTappedRes "Bear Transfigure Test" &&
    !(gDiscSelf.activateAbility ⟨0⟩ dscId (tfTransfigureIdx? gDiscSelf (gDiscSelf.object! dscId)).get!).isOk &&
    !(gCantSac.activateAbility ⟨0⟩ csId (tfTransfigureIdx? gCantSac (gCantSac.object! csId)).get!).isOk
  -- (vii) CR 602.2 / 734.1 proposal reversal: unpayable mana payment reverses cleanly, keeping Fleshwrither unsacrificed!
  let (gRev0, revId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv4A ⟨0⟩) tfFleshwrither ⟨0⟩ (sick := false)
  let revIdx := (tfTransfigureIdx? gRev0 (gRev0.object! revId)).get!
  let gRev1 := mustApply gRev0 ⟨0⟩ (.activate revId revIdx)
  let gRevCancelled := mustApply gRev1 ⟨0⟩ .pay
  let reversalOk :=
    gRevCancelled.pending == .none &&
    gRevCancelled.stack.isEmpty &&
    onBattlefield gRevCancelled "Fleshwrither" &&
    !tfInGraveyard gRevCancelled ⟨0⟩ "Fleshwrither"
  -- (viii) *Opposition Agent* (CR 701.23 / ruling 140–142): opponent controls search, exiles found MV-4 creature!
  let (gOpp0, oppFwId) := tfAddPerm
    (addPermanent (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4A ⟨0⟩) tfOppositionAgent ⟨1⟩ ⟨1⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let oppFwIdx := (tfTransfigureIdx? gOpp0 (gOpp0.object! oppFwId)).get!
  let oppEv := gOpp0.events.size
  let gOppSearch := passBoth (tfActivateManaOnlyToStack gOpp0 ⟨0⟩ oppFwId oppFwIdx)
  let oppChooserIsP1 :=
    match gOppSearch.pending with
    | .resolutionChoice p (.chooseObjects ..) => p == ⟨1⟩
    | _ => false
  let gOppDone := tfPickSearchByName gOppSearch ⟨1⟩ "Goliath Transfigure Test"
  let oppAgentOk :=
    oppChooserIsP1 &&
    !onBattlefield gOppDone "Goliath Transfigure Test" &&
    tfInExile gOppDone "Goliath Transfigure Test" &&
    tfShuffleCountSince gOppDone ⟨0⟩ oppEv == 1
  -- (ix) *Pithing Needle*, Split Second, *Training Grounds*, dual distinct Transfigure, & CR 601.2g self-mana!
  let (gPn0, pnId) := tfAddPerm (tfEveryColor tfMain ⟨0⟩ 6) tfPithingNeedle ⟨1⟩
  let (gPn1, pnFwId) := tfAddPerm gPn0 tfFleshwrither ⟨0⟩
  let pnFwIdx := (tfTransfigureIdx? gPn1 (gPn1.object! pnFwId)).get!
  let gPnBlocked := gPn1.change (.object pnId (.chosenName (some "Fleshwrither")))
  let gPnOther := gPn1.change (.object pnId (.chosenName (some "Bear Transfigure Test")))
  let gSs0 := addToHand (tfEveryColor gPn1 ⟨0⟩ 6) tfSplitSecondSpell ⟨0⟩
  let ssId := (handCardNamed gSs0 ⟨0⟩ "Sudden Pause Transfigure Test").id
  let gSsStack := mustApply (mustApply gSs0 ⟨0⟩ (.cast ssId)) ⟨0⟩ .pay
  let (gTg0, tgFwId) := tfAddPerm
    (addPermanent (addToLibraryTop (withBlackMana tfMain ⟨0⟩ 2) tfCreatureMv4A ⟨0⟩) tfTrainingGrounds ⟨0⟩ ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let tgIdx := (tfTransfigureIdx? gTg0 (gTg0.object! tgFwId)).get!
  let gTgRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gTg0 ⟨0⟩ tgFwId tgIdx)) ⟨0⟩
    "Goliath Transfigure Test"
  let (gDual0, dualId) := tfAddPerm (addToLibraryTop (withGreenMana tfMain ⟨0⟩ 3) tfCreatureMv2 ⟨0⟩)
    tfDualDistinct ⟨0⟩ (sick := false)
  let dualAbs := gDual0.activatedAbilitiesOf (gDual0.object! dualId)
  let gDualRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gDual0 ⟨0⟩ dualId 1)) ⟨0⟩
    "Bear Transfigure Test"
  -- CR 601.2g self-mana: tap dry Fleshwrither for `{B}` during activation, then sacrifice it for Transfigure!
  let (gSelfM0, smFwId) := tfAddPerm
    (addPermanent (addToLibraryTop (withBlackMana tfMain ⟨0⟩ 2) tfCreatureMv4A ⟨0⟩) tfManaGrantEnchant ⟨0⟩ ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let smTfIdx := (tfTransfigureIdx? gSelfM0 (gSelfM0.object! smFwId)).get!
  let gSelfM1 := mustApply gSelfM0 ⟨0⟩ (.activate smFwId smTfIdx)
  let gSelfM2 := mustApply gSelfM1 ⟨0⟩ (.tapForMana smFwId (.colored .black))
  let gSelfM3 := mustApply gSelfM2 ⟨0⟩ .pay
  let gSelfMRes := tfPickSearchByName (passBoth gSelfM3) ⟨0⟩ "Goliath Transfigure Test"
  let locksAndCostReductionsOk :=
    !(gPnBlocked.activateAbility ⟨0⟩ pnFwId pnFwIdx).isOk &&
    (gPnOther.activateAbility ⟨0⟩ pnFwId pnFwIdx).isOk &&
    !(gSsStack.activateAbility ⟨0⟩ pnFwId pnFwIdx).isOk &&
    onBattlefield gTgRes "Goliath Transfigure Test" &&
    dualAbs.size == 2 &&
    onBattlefield gDualRes "Bear Transfigure Test" &&
    onBattlefield gSelfMRes "Goliath Transfigure Test"
  payLifeOk && discardCostOk && tapCostOk && sacOtherOk && millCostOk &&
    failClosedOk && reversalOk && oppAgentOk && locksAndCostReductionsOk

/-! ### 5. CR 613 Layers 1a, 3, and 6 & Face-Down Masking (CR 708.2a / 708.8) -/

-- 5a. Layer 3 text changes (CR 612.2: color-word & subtype changes inside non-mana Transfigure costs)
#guard
  let (gTcW0, tcWId) := tfAddPerm
    (addToHand (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfBlueCard ⟨0⟩)
    tfDiscardWhite ⟨0⟩ (sick := false)
  let tcWIdx := (tfTransfigureIdx? gTcW0 (gTcW0.object! tcWId)).get!
  let gTcW1 := gTcW0.createEffect (.layered (.objects #[tcWId]) (.text (.replaceColorWord .white .blue)) .indefinite)
  let blueId := (handCardNamed gTcW1 ⟨0⟩ "Blue Squire Transfigure Test").id
  let gTcWAct := mustApply (mustApply gTcW1 ⟨0⟩ (.activate tcWId tcWIdx)) ⟨0⟩ (.choosePermanents #[blueId])
  let gTcWRes := tfPickSearchByName (passBoth gTcWAct) ⟨0⟩ "Bear Transfigure Test"
  let (gTcG0, tcGId) := tfAddPerm
    (addPermanent (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfVanillaElf ⟨0⟩ ⟨0⟩)
    tfSacGoblin ⟨0⟩ (sick := false)
  let tcGIdx := (tfTransfigureIdx? gTcG0 (gTcG0.object! tcGId)).get!
  let gTcG1 := gTcG0.createEffect (.layered (.objects #[tcGId]) (.text (.replaceCreatureType .goblin .elf)) .indefinite)
  let elfId := (namedPermanent gTcG1 "Elf Scout Transfigure Test").id
  let gTcGAct := mustApply (mustApply gTcG1 ⟨0⟩ (.activate tcGId tcGIdx)) ⟨0⟩ (.choosePermanents #[elfId])
  let gTcGRes := tfPickSearchByName (passBoth gTcGAct) ⟨0⟩ "Bear Transfigure Test"
  !(gTcW0.activateAbility ⟨0⟩ tcWId tcWIdx).isOk &&
  onBattlefield gTcWRes "Bear Transfigure Test" &&
  !(gTcG0.activateAbility ⟨0⟩ tcGId tcGIdx).isOk &&
  onBattlefield gTcGRes "Bear Transfigure Test"

-- 5b. Layer 6 grants: static, Emblem, Equipment, Aura, temporary, `Max speed —` (incl. CR 702.178b
-- non-battlefield guard), `Solved —`, `∞ —`, Backup, and `copyActivatedFrom` (*Necrotic Ooze* MV 3)!
#guard
  let gLib2 := addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 8) tfCreatureMv2 ⟨0⟩
  -- (i) Static grant + Emblem grant
  let (gSt0, bearId) := tfAddPerm (addPermanent gLib2 tfStaticGrant ⟨0⟩ ⟨0⟩) tfCreatureMv2 ⟨0⟩ (sick := false)
  let stIdx := (tfTransfigureIdx? gSt0 (gSt0.object! bearId)).get!
  let gStRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gSt0 ⟨0⟩ bearId stIdx)) ⟨0⟩ "Bear Transfigure Test"
  let emblemDef : CardDef := { name := "Transfigure Emblem", types := #[], staticAbilities := tfStaticGrant.staticAbilities }
  let (gEmb0, embBearId) := tfAddPerm (gLib2.createCommandObject ⟨0⟩ emblemDef) tfCreatureMv2 ⟨0⟩ (sick := false)
  let embIdx := (tfTransfigureIdx? gEmb0 (gEmb0.object! embBearId)).get!
  let gEmbRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gEmb0 ⟨0⟩ embBearId embIdx)) ⟨0⟩ "Bear Transfigure Test"
  let staticAndEmblemOk :=
    onBattlefield gStRes "Bear Transfigure Test" &&
    onBattlefield gEmbRes "Bear Transfigure Test"
  -- (ii) Equipment, Aura, and Temporary grant
  let (gEq0, eqBearId) := tfAddPerm gLib2 tfCreatureMv2 ⟨0⟩ (sick := false)
  let (gEq1, _) := gEq0.allocObject tfEquipGrant ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some eqBearId)
  let eqIdx := (tfTransfigureIdx? gEq1 (gEq1.object! eqBearId)).get!
  let gEqRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gEq1 ⟨0⟩ eqBearId eqIdx)) ⟨0⟩ "Bear Transfigure Test"
  let (gAu0, auBearId) := tfAddPerm gLib2 tfCreatureMv2 ⟨0⟩ (sick := false)
  let gAu1 := addAttachedAura gAu0 tfAuraGrant (gAu0.object! auBearId) ⟨0⟩ ⟨0⟩
  let auIdx := (tfTransfigureIdx? gAu1 (gAu1.object! auBearId)).get!
  let gAuRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gAu1 ⟨0⟩ auBearId auIdx)) ⟨0⟩ "Bear Transfigure Test"
  let (gTmp0, tmpBearId) := tfAddPerm (addToHand gLib2 tfTempGrantSpell ⟨0⟩) tfCreatureMv2 ⟨0⟩ (sick := false)
  let tmpCardId := (handCardNamed gTmp0 ⟨0⟩ "Instant Transfigure Test").id
  let gTmp1 := Idle.settle (mustApply (proposeTargeted gTmp0 ⟨0⟩ tmpCardId (.permanent tmpBearId)) ⟨0⟩ .pay) 20
  let tmpIdx := (tfTransfigureIdx? gTmp1 (gTmp1.object! tmpBearId)).get!
  let gTmpRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gTmp1 ⟨0⟩ tmpBearId tmpIdx)) ⟨0⟩ "Bear Transfigure Test"
  let equipAuraTempOk :=
    onBattlefield gEqRes "Bear Transfigure Test" &&
    onBattlefield gAuRes "Bear Transfigure Test" &&
    onBattlefield gTmpRes "Bear Transfigure Test"
  -- (iii) `Max speed — Transfigure {1}` (inactive at speed 3, active at speed 4, NOT granted off battlefield per CR 702.178b!)
  let gSp3 := addToLibraryTop (tfEveryColor (tfMain.record (GameEvent.speedSet tfMain.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))) ⟨0⟩ 4) tfCreatureMv3 ⟨0⟩
  let gSp4 := addToLibraryTop (tfEveryColor (tfMain.record (GameEvent.speedSet tfMain.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))) ⟨0⟩ 4) tfCreatureMv3 ⟨0⟩
  let (gMs3, ms3Id) := tfAddPerm gSp3 tfMaxSpeedCreature ⟨0⟩ (sick := false)
  let (gMs4, ms4Id) := tfAddPerm gSp4 tfMaxSpeedCreature ⟨0⟩ (sick := false)
  let gMsHand := addToHand gSp4 tfMaxSpeedCreature ⟨0⟩
  let gMsGy := addToGraveyard gSp4 tfMaxSpeedCreature ⟨0⟩
  let maxSpeedOk :=
    (tfTransfigureIdx? gMs3 (gMs3.object! ms3Id)).isNone &&
    !gMsHand.hasTransfigure (handCardNamed gMsHand ⟨0⟩ "Speed Transfigure Test") &&
    !gMsGy.hasTransfigure (namedGraveyardCard gMsGy ⟨0⟩ "Speed Transfigure Test") &&
    match tfTransfigureIdx? gMs4 (gMs4.object! ms4Id) with
    | some msIdx =>
      let gMsRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gMs4 ⟨0⟩ ms4Id msIdx)) ⟨0⟩ "Courser Transfigure Test"
      onBattlefield gMsRes "Courser Transfigure Test"
    | none => false
  -- (iv) `Solved —`, `∞ —`, and `Backup 1`
  let (gSol0, solBearId) := tfAddPerm (addPermanent gLib2 tfSolvedCase ⟨0⟩ ⟨0⟩) tfCreatureMv2 ⟨0⟩ (sick := false)
  let solCaseId := (namedPermanent gSol0 "Case of the Flesh Transfigure Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCaseId)
  let solvedOk :=
    (tfTransfigureIdx? gSol0 (gSol0.object! solBearId)).isNone &&
    match tfTransfigureIdx? gSol1 (gSol1.object! solBearId) with
    | some sIdx =>
      onBattlefield (tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gSol1 ⟨0⟩ solBearId sIdx)) ⟨0⟩ "Bear Transfigure Test")
        "Bear Transfigure Test"
    | none => false
  let (gInf0, infId) := tfAddPerm (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 4) tfCreatureMv3 ⟨0⟩)
    tfInfinityCreature ⟨0⟩ (sick := false)
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (tfTransfigureIdx? gInf0 (gInf0.object! infId)).isNone &&
    match tfTransfigureIdx? gInf1 (gInf1.object! infId) with
    | some iIdx =>
      onBattlefield (tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gInf1 ⟨0⟩ infId iIdx)) ⟨0⟩ "Courser Transfigure Test")
        "Courser Transfigure Test"
    | none => false
  let (gBk0, bkBearId) := tfAddPerm (addToHand gLib2 tfBackupCreature ⟨0⟩) tfCreatureMv2 ⟨0⟩ (sick := false)
  let bkCardId := (handCardNamed gBk0 ⟨0⟩ "Transfigure Mentor Test").id
  let gBkEtb := passBoth (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay)
  let gBkTarget :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBearId))) 20
    | _ => Idle.settle gBkEtb 20
  let backupOk :=
    match tfTransfigureIdx? gBkTarget (gBkTarget.object! bkBearId) with
    | some bIdx =>
      onBattlefield (tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gBkTarget ⟨0⟩ bkBearId bIdx)) ⟨0⟩ "Bear Transfigure Test")
        "Bear Transfigure Test"
    | none => false
  -- (v) `copyActivatedFrom` (*Necrotic Ooze* MV 3 copying Fleshwrither MV 4 from graveyard):
  -- searches for MV 3 (Ooze's own mana value!), NOT MV 4!
  let (gOoze0, oozeId) := tfAddPerm
    (addToGraveyard (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4A ⟨0⟩) tfCreatureMv3 ⟨0⟩)
      tfFleshwrither ⟨0⟩)
    tfNecroticOozeMv3 ⟨0⟩ (sick := false)
  let oozeOk :=
    match tfTransfigureIdx? gOoze0 (gOoze0.object! oozeId) with
    | some oIdx =>
      let gOozeSearch := passBoth (tfActivateManaOnlyToStack gOoze0 ⟨0⟩ oozeId oIdx)
      tfSearchCandidateNames gOozeSearch == #["Courser Transfigure Test"] &&
      onBattlefield (tfPickSearchByName gOozeSearch ⟨0⟩ "Courser Transfigure Test") "Courser Transfigure Test"
    | none => false
  staticAndEmblemOk && equipAuraTempOk && maxSpeedOk && solvedOk && infinityOk && backupOk && oozeOk

-- 5c. Layer 6 removals, CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies,
-- `"with"`/`"without transfigure"` predicates, `"no abilities"` exclusion, & Morph face-down masking!
#guard
  -- (i) `loseAllAbilities`, wildcard `loseKeywords #[.transfigure CostSpec.empty]`, & selective `loseKeywords`
  let (gAll0, allId) := tfAddPerm (addPermanent tfMain tfStaticLoseAll ⟨0⟩ ⟨0⟩) tfFleshwrither ⟨0⟩
  let (gWild0, wildId) := tfAddPerm tfMain tfDualDistinct ⟨0⟩
  let gWild1 := gWild0.createEffect (.layered (.objects #[wildId]) (.abilities {} (.loseKeywords #[.transfigure CostSpec.empty])) .indefinite)
  let (gSel0, selId) := tfAddPerm (addPermanent (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv2 ⟨0⟩)
    tfStaticLoseTransfigure1BB ⟨0⟩ ⟨0⟩) tfDualDistinct ⟨0⟩
  let selAbs := gSel0.activatedAbilitiesOf (gSel0.object! selId)
  let removalsOk :=
    !gAll0.hasTransfigure (gAll0.object! allId) &&
    (gAll0.activatedAbilitiesOf (gAll0.object! allId)).isEmpty &&
    !gWild1.hasTransfigure (gWild1.object! wildId) &&
    (gWild1.activatedAbilitiesOf (gWild1.object! wildId)).isEmpty &&
    gSel0.hasTransfigure (gSel0.object! selId) &&
    gSel0.transfigureCosts (gSel0.object! selId) == #[CostSpec.ofMana (ManaCost.ofGenericAndColor 2 .green)] &&
    selAbs.size == 1 &&
    onBattlefield (tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gSel0 ⟨0⟩ selId 0)) ⟨0⟩ "Bear Transfigure Test")
      "Bear Transfigure Test"
  -- (ii) CR 613.7a timestamps
  let (gTsA, tsAId) := tfAddPerm (addPermanent (addPermanent tfMain tfStaticLoseTransfigure1BB ⟨0⟩ ⟨0⟩) tfStaticGrant ⟨0⟩ ⟨0⟩)
    tfCreatureMv2 ⟨0⟩
  let (gTsB, tsBId) := tfAddPerm (addPermanent (addPermanent tfMain tfStaticGrant ⟨0⟩ ⟨0⟩) tfStaticLoseTransfigure1BB ⟨0⟩ ⟨0⟩)
    tfCreatureMv2 ⟨0⟩
  let timestampsOk :=
    gTsA.hasTransfigure (gTsA.object! tsAId) &&
    !gTsB.hasTransfigure (gTsB.object! tsBId)
  -- (iii) CR 101.2 `cantHaveKeywords`
  let (gCh0, chId) := tfAddPerm (addPermanent (addPermanent tfMain tfCantHaveTransfigure1BB ⟨1⟩ ⟨1⟩) tfStaticGrant ⟨0⟩ ⟨0⟩)
    tfDualDistinct ⟨0⟩
  let chAbs := gCh0.activatedAbilitiesOf (gCh0.object! chId)
  let cantHaveOk :=
    chAbs.size == 1 &&
    chAbs[0]!.cost.manaCost == ManaCost.ofGenericAndColor 2 .green
  -- (iv) CR 613.8 Layer 6 dependency
  let (gDepA, depAId) := tfAddPerm (addPermanent (addPermanent tfMain tfPredDepVigilance ⟨0⟩ ⟨0⟩) tfStaticGrant ⟨0⟩ ⟨0⟩)
    tfCreatureMv2 ⟨0⟩
  let (gDepB, depBId) := tfAddPerm (addPermanent (addPermanent tfMain tfStaticGrant ⟨0⟩ ⟨0⟩) tfPredDepVigilance ⟨0⟩ ⟨0⟩)
    tfCreatureMv2 ⟨0⟩
  let depOk :=
    gDepA.hasVigilance (gDepA.object! depAId) &&
    gDepB.hasVigilance (gDepB.object! depBId)
  -- (v) `with` / `without transfigure` predicates, `Strip Transfigure Test`, & `"no abilities"` exclusion!
  let gPred0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (tfEveryColor tfMain ⟨0⟩ 6)
    tfPredBuff ⟨0⟩ ⟨0⟩) tfWithoutCantBlock ⟨0⟩ ⟨0⟩) tfPetroglyphs ⟨0⟩ ⟨0⟩)
    tfFleshwrither ⟨1⟩ ⟨1⟩) tfCreatureMv2 ⟨1⟩ ⟨1⟩
  let predFw := namedPermanent gPred0 "Fleshwrither"
  let predBear := namedPermanent gPred0 "Bear Transfigure Test"
  let predBeforeOk :=
    gPred0.power predFw == 4 && -- 3 + 1 from Transfigure Anthem, NOT +2 from Petroglyphs!
    gPred0.power predBear == 4 && -- 2 + 2 from Petroglyphs (no abilities)
    gPred0.mayDeclareAsBlocker predFw &&
    !gPred0.mayDeclareAsBlocker predBear
  let gPredHand := addToHand gPred0 tfLoseTransfigureSpell ⟨0⟩
  let stripId := (handCardNamed gPredHand ⟨0⟩ "Strip Transfigure Test").id
  let gPredAfter := Idle.settle (mustApply (proposeTargeted gPredHand ⟨0⟩ stripId (.permanent predFw.id)) ⟨0⟩ .pay) 20
  let predAfterOk :=
    gPredAfter.power (gPredAfter.object! predFw.id) == 5 && -- lost Transfigure -> now has no abilities -> 3 + 2!
    !gPredAfter.mayDeclareAsBlocker (gPredAfter.object! predFw.id)
  -- (vi) Morph face-down masking (CR 708.2a / 708.8): no printed Transfigure while face down;
  -- turning face up restores Transfigure {1} with MV 5!
  let gM0 := addToHand (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 8) tfCreatureMv5 ⟨0⟩) tfMorphTransfigure ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Masked Transfigure Test").id
  let gMRes := Idle.settle
    (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 20
  let mPerm := gMRes.battlefield.find? (fun o => o.status.faceDown && gMRes.controlledBy o ⟨0⟩)
  let morphOk :=
    match mPerm with
    | some mp =>
      !gMRes.hasTransfigure mp &&
      (tfTransfigureIdx? gMRes mp).isNone &&
      (let gTurnUp := Idle.settle (mustApply (mustApply gMRes ⟨0⟩ (.activate mp.id 0)) ⟨0⟩ .pay) 20
       let upObj := gTurnUp.object! mp.id
       !upObj.status.faceDown &&
       gTurnUp.hasTransfigure upObj &&
       match tfTransfigureIdx? gTurnUp upObj with
       | some mIdx =>
         onBattlefield
           (tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gTurnUp ⟨0⟩ mp.id mIdx)) ⟨0⟩ "Giant Transfigure Test")
           "Giant Transfigure Test"
       | none => false)
    | none => false
  removalsOk && timestampsOk && cantHaveOk && depOk && predBeforeOk && predAfterOk && morphOk

/-! ### 6. Multiplayer (3-Player FFA & Two-Headed Giant) & `Game.replayEvents` Determinism -/

#guard
  -- (i) 3-player FFA: active player activates Transfigure -> both opponents get priority;
  -- resolving puts MV-4 creature onto battlefield; conceding mid-stack removes ability cleanly (CR 800.4a)!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let (g3p1, fw3Id) := tfAddPerm
    (addToLibraryTop (emptyLibrary (tfEveryColor g3p0 ap3 6) ap3) tfCreatureMv4A ap3)
    tfFleshwrither ap3 (sick := false)
  let idx3 := (tfTransfigureIdx? g3p1 (g3p1.object! fw3Id)).get!
  let g3pStack := tfActivateManaOnlyToStack g3p1 ap3 fw3Id idx3
  let g3pSearch := tfPassToSearch g3pStack 6
  let g3pDone := tfPickSearchByName g3pSearch ap3 "Goliath Transfigure Test"
  let g3pConcede := Idle.settle (mustApply g3pStack ap3 .concede) 20
  let threePlayerOk :=
    g3pStack.stack.size == 1 &&
    onBattlefield g3pDone "Goliath Transfigure Test" &&
    !g3pConcede.over &&
    !g3pConcede.stillInGame ap3 &&
    g3pConcede.stack.isEmpty
  -- (ii) Two-Headed Giant (CR 810.5): per-head control, mana, & library isolation!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let opp := (g2h0.livingOpponents p0)[0]!.id
  let g2hLibs :=
    addToLibraryTop (addToLibraryTop (emptyLibrary (emptyLibrary g2h0 p0) mate) tfCreatureMv4A p0)
      tfCreatureMv4B mate
  let (g2h1, p0FwId) := tfAddPerm (tfEveryColor g2hLibs p0 6) tfFleshwrither p0 (sick := false)
  let (g2h2, oppFwId) := tfAddPerm (tfEveryColor g2h1 opp 6) tfFleshwrither opp (sick := false)
  let p0Idx := (tfTransfigureIdx? g2h2 (g2h2.object! p0FwId)).get!
  let oppIdx := (tfTransfigureIdx? g2h2 (g2h2.object! oppFwId)).get!
  let g2hMatePrio := mustApply g2h2 p0 .pass
  let g2hStack := tfActivateManaOnlyToStack g2h2 p0 p0FwId p0Idx
  let g2hSearch := tfPassToSearch g2hStack 8
  let g2hRes := tfPickSearchByName g2hSearch p0 "Goliath Transfigure Test"
  let twoHgOk :=
    !(g2hMatePrio.activateAbility mate p0FwId p0Idx).isOk &&
    !(g2h2.activateAbility opp oppFwId oppIdx).isOk &&
    tfSearchCandidateNames g2hSearch == #["Goliath Transfigure Test"] &&
    onBattlefield g2hRes "Goliath Transfigure Test" &&
    !onBattlefield g2hRes "Etb Beast Transfigure Test"
  -- (iii) `Game.replayEvents` determinism across full Transfigure activation + search + ETB + shuffle!
  let (gRep0, repFwId) := tfAddPerm
    (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4B ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := true)
  let repIdx := (tfTransfigureIdx? gRep0 (gRep0.object! repFwId)).get!
  let gRepSearch := passBoth (tfActivateManaOnlyToStack gRep0 ⟨0⟩ repFwId repIdx)
  let gRepEnd := tfPickSearchByName gRepSearch ⟨0⟩ "Etb Beast Transfigure Test"
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    !onBattlefield replayed "Fleshwrither" &&
    tfInGraveyard replayed ⟨0⟩ "Fleshwrither" &&
    onBattlefield replayed "Etb Beast Transfigure Test" &&
    tfLife replayed ⟨0⟩ == 23
  threePlayerOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Transfigure
end

/-! ## Consolidated from `Afterlife.lean` -/

section
/-!
# Afterlife (CR 702.135)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.135 (`702.135a–b`):
- Parser, AST, `CountedKeyword.afterlife`, `KeywordAbility.expand`, `isCumulative`,
  `HasTextChange` identity, negative bare/invalid parse guards, and `renderFullOracle`
  structural `BEq CardDef` round-trips across standalone, inline, duplicate, static/temporary
  grant, Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup,
  keyword-predicate, `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.135a core death-trigger semantics across destroy, lethal damage, 0-toughness SBA,
  and sacrifice; exact Spirit token characteristics (`1/1`, white and black multicolored,
  Creature — Spirit, Flying, mana value 0, untapped, summoning sick); and `Afterlife 0`
  (still triggers onto the stack, creates 0 tokens, fires no token-entry triggers or
  token-creation replacements)
- Noncreature permanents with Afterlife, token permanents with Afterlife (CR 704.5d / 603.6c),
  stolen permanents controlled by an opponent (CR 400.3 / 603.3a / 603.10a — controller at
  death creates the tokens, not owner), non-graveyard leaves (exile/bounce/tuck), graveyard
  replacements (finality counter / Rest in Peace), non-battlefield graveyard moves (discard /
  mill / countered spell), phasing out (CR 702.26d), face-down permanents (CR 708.2a), and
  multiplayer departure (CR 800.4a/d)
- CR 702.135b cumulative multiple instances (printed duplicate `Afterlife 1` + `Afterlife 1`,
  mixed `Afterlife 1` + `Afterlife 2`, printed + static/temporary grants, double-cast
  *Afterlife Insurance* with CR 611.2c locking and cleanup expiry, Stifle countering one
  instance while the other resolves, and batch token-entry watcher count: once for
  `Afterlife 2` vs. twice for `Afterlife 1` + `Afterlife 1`)
- Layer 1a copies, Layer 3 text-change immunity (CR 612.2), Layer 6 grants (Equipment, Aura,
  Emblem, `Max speed —`, `Solved —`, `∞ —`, Backup), Layer 6 removals (`loseAllAbilities`,
  selective `loseKeywords`), CR 613.7a timestamp ordering, CR 101.2 `cantHaveKeywords`,
  and CR 613.8 Layer 6 dependencies (`"Creatures with afterlife have lifelink"`)
- CR 603.2d death-trigger doubling (*Teysa Karlov* doubles creature Afterlife, does not
  double noncreature artifact Afterlife), CR 616.1 token-creation replacements (doubler and
  interactive non-commuting `Pending.chooseReplacement`), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Afterlife
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def afMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def afEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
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

private def afNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "afNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def afRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- All live Spirit creature tokens on the battlefield controlled by `p`. -/
private def spiritTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .spirit

/-- All live Food tokens on the battlefield controlled by `p`. -/
private def foodTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .food

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def stackWaitingTriggers (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack _ => go (applyIdle g) n
      | _ => g
  go g 16

/-- Put `oid` into its owner's graveyard from the battlefield inside a closed batch,
running SBAs and putting triggers on the stack without resolving them. -/
private def killToGraveyard (g : Game) (oid : ObjectId) : Game :=
  let g1 := g.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    g.destroyPermanent (g.object! oid) (cause := some (.oneShotEffect none none (some ⟨0⟩)))
  g1.receivePriority g1.activePlayer

/-- Sacrifice `oid` inside a closed batch and put triggers on the stack without resolving. -/
private def sacPermanent (g : Game) (oid : ObjectId) (actor : PlayerId := ⟨0⟩) : Game :=
  let g1 := g.applyAbilityEffect actor { body := Instruction.sacrifice .this } #[] (some oid)
  g1.receivePriority g1.activePlayer

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.135a–b) -/

private def afOligarch : CardDef :=
  fromOracle [
    "Imperious Oligarch Test", "{W}{B}", "Creature — Human Cleric", "2/1",
    "Vigilance",
    "Afterlife 1 (When this creature dies, create a 1/1 white and black Spirit creature token with flying.)"
  ]

private def afMinistrant : CardDef :=
  fromOracle [
    "Ministrant of Obligation Test", "{2}{W}", "Creature — Human Cleric", "2/1",
    "Afterlife 2 (When this creature dies, create two 1/1 white and black Spirit creature tokens with flying.)"
  ]

private def afSeraph : CardDef :=
  fromOracle [
    "Seraph of the Scales Test", "{2}{W}{B}", "Creature — Angel", "4/3",
    "Flying",
    "Afterlife 2",
    "{W}: Seraph of the Scales Test gains vigilance until end of turn.",
    "{B}: Seraph of the Scales Test gains deathtouch until end of turn."
  ]

private def afEnforcer : CardDef :=
  fromOracle [
    "Orzhov Enforcer Test", "{1}{B}", "Creature — Human Rogue", "1/2",
    "Deathtouch",
    "Afterlife 1"
  ]

private def afZero : CardDef :=
  fromOracle [
    "Hollow Spirit Test", "{1}{W}", "Creature — Human", "1/1",
    "Afterlife 0"
  ]

private def afInline : CardDef :=
  fromOracle [
    "Inline Afterlife Test", "{2}{W}{B}", "Creature — Angel", "2/2",
    "Flying, afterlife 2"
  ]

private def afDoubleSame : CardDef :=
  fromOracle [
    "Double Afterlife One Test", "{2}{W}{B}", "Creature — Cleric", "2/2",
    "Afterlife 1",
    "Afterlife 1"
  ]

private def afDoubleMixed : CardDef :=
  fromOracle [
    "Mixed Afterlife Test", "{3}{W}{B}", "Creature — Cleric", "2/2",
    "Afterlife 1",
    "Afterlife 2"
  ]

private def afNoncreatureArtifact : CardDef :=
  fromOracle [
    "Orzhov Relic Test", "{2}", "Artifact",
    "Afterlife 2"
  ]

private def afInsurance : CardDef :=
  fromOracle [
    "Afterlife Insurance Test", "{1}{W/B}", "Instant",
    "Creatures you control gain afterlife 1 until end of turn. (When a creature with afterlife 1 dies, create a 1/1 white and black Spirit creature token with flying.)",
    "Draw a card."
  ]

private def afStaticLord : CardDef :=
  fromOracle [
    "Syndicate Basilica Test", "{2}{W}{B}", "Enchantment",
    "Creatures you control have afterlife 1."
  ]

private def afEquipment : CardDef :=
  fromOracle [
    "Orzhov Signet Blade Test", "{2}", "Artifact — Equipment",
    "Equipped creature has afterlife 1.",
    "Equip {1}"
  ]

private def afAura : CardDef :=
  fromOracle [
    "Spirit Mantle Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has afterlife 2."
  ]

private def afTokenMaker : CardDef :=
  fromOracle [
    "Grave Herald Test", "{2}{B}", "Sorcery",
    "Create a 2/2 black Zombie creature token with afterlife 1."
  ]

private def afMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Ghost Test", "{2}{W}", "Creature — Pilot", "2/2",
    "Max speed — Afterlife 2"
  ]

private def afSolvedCase : CardDef :=
  fromOracle [
    "Case of the Ghostly Debt Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Afterlife 1"
  ]

private def afInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Spirit Test", "{2}{W}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Harnessed Spirit Test.",
    "∞ — Afterlife 2"
  ]

private def afBackupCard : CardDef :=
  fromOracle [
    "Orzhov Mentor Test", "{3}{W}", "Creature — Human Cleric", "2/2",
    "Backup 1",
    "Afterlife 2"
  ]

private def afPredicateBuff : CardDef :=
  fromOracle [
    "Afterlife Banner Test", "{2}{W}", "Enchantment",
    "Creatures with afterlife get +1/+1."
  ]

private def afPredicateDepLifelink : CardDef :=
  fromOracle [
    "Afterlife Chapel Test", "{2}{W}", "Enchantment",
    "Creatures with afterlife have lifelink."
  ]

private def afWithoutCantBlock : CardDef :=
  fromOracle [
    "Ghostly Barrier Test", "{2}{B}", "Enchantment",
    "Creatures without afterlife can't block."
  ]

private def afLoseAfterlife2 : CardDef :=
  fromOracle [
    "Nullify Afterlife Test", "{B}", "Instant",
    "Target creature loses afterlife 2 until end of turn."
  ]

private def afCantHaveAfterlife1 : CardDef :=
  fromOracle [
    "Debt Collector Ward Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have afterlife 1."
  ]

private def afTokenBatchWatcher : CardDef :=
  fromOracle [
    "Batch Token Watcher Test", "{2}{W}", "Enchantment",
    "Whenever one or more tokens you control enter, draw a card."
  ]

private def afAnyTokenWatcher : CardDef :=
  fromOracle [
    "Any Token Watcher Test", "{2}{W}", "Enchantment",
    "Whenever a token you control enters, you gain 1 life."
  ]

private def afTeysa : CardDef :=
  fromOracle [
    "Teysa Test", "{2}{W}{B}", "Legendary Creature — Human Advisor", "2/4",
    "If a creature dying causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def afRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace Test", "{1}{W}", "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def afTokenDoubler : CardDef :=
  fromOracle [
    "Anointed Procession Test", "{3}{W}", "Enchantment",
    "If one or more tokens would be created under your control, twice that many of those tokens are created instead."
  ]

private def afExtraFoodRepl : CardDef :=
  fromOracle [
    "Extra Food Token Test", "{2}{G}", "Enchantment",
    "If you would create one or more tokens, instead create those tokens plus an additional Food token."
  ]

private def afAllToTreasureRepl : CardDef :=
  fromOracle [
    "Gilded Mirror Test", "{3}{R}", "Enchantment",
    "If one or more tokens would be created under your control, that many Treasure tokens are created instead."
  ]

private def afStifle : CardDef :=
  fromOracle [
    "Stifle Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def afCounterspell : CardDef :=
  fromOracle [
    "Counterspell Test", "{U}{U}", "Instant",
    "Counter target spell."
  ]

private def afMurder : CardDef :=
  fromOracle [
    "Murder Test", "{1}{B}{B}", "Instant",
    "Destroy target creature."
  ]

private def afShrink : CardDef :=
  fromOracle [
    "Shrink Test", "{B}", "Instant",
    "Target creature gets -2/-2 until end of turn."
  ]

private def afPing : CardDef :=
  fromOracle [
    "Ping Test", "{R}", "Instant",
    "Ping Test deals 1 damage to target creature."
  ]

private def afVanilla22 : CardDef :=
  fromOracle ["Vanilla Bear Test", "{1}{G}", "Creature — Bear", "2/2"]

private def afFlyer11 : CardDef :=
  fromOracle ["Wind Drake Test", "{1}{U}", "Creature — Bird", "1/1", "Flying"]

private def afClone : CardDef :=
  fromOracle [
    "Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Clone Test enter as a copy of any creature on the battlefield."
  ]

#guard
  -- All card forms parse with no modelling errors and round-trip structurally via `renderFullOracle`.
  afRoundtripOk afOligarch &&
  afRoundtripOk afMinistrant &&
  afRoundtripOk afSeraph &&
  afRoundtripOk afEnforcer &&
  afRoundtripOk afZero &&
  afRoundtripOk afInline &&
  afRoundtripOk afDoubleSame &&
  afRoundtripOk afDoubleMixed &&
  afRoundtripOk afNoncreatureArtifact &&
  afRoundtripOk afInsurance &&
  afRoundtripOk afStaticLord &&
  afRoundtripOk afEquipment &&
  afRoundtripOk afAura &&
  afRoundtripOk afTokenMaker &&
  afRoundtripOk afMaxSpeedCard &&
  afRoundtripOk afSolvedCase &&
  afRoundtripOk afInfinityCard &&
  afRoundtripOk afBackupCard &&
  afRoundtripOk afPredicateBuff &&
  afRoundtripOk afPredicateDepLifelink &&
  afRoundtripOk afWithoutCantBlock &&
  afRoundtripOk afLoseAfterlife2 &&
  afRoundtripOk afCantHaveAfterlife1 &&
  -- Structural AST, cumulative flag, tag matching, expansion, and TextChange identity
  afOligarch.keywords == #[Keyword.vigilance, .counted .afterlife 1] &&
  afDoubleSame.keywords == #[.counted .afterlife 1, .counted .afterlife 1] &&
  afDoubleMixed.keywords == #[.counted .afterlife 1, .counted .afterlife 2] &&
  (KeywordAbility.counted .afterlife 1).isCumulative &&
  (KeywordAbility.counted .afterlife 0).matchesTag (.param (.counted .afterlife)) &&
  (KeywordAbility.counted .afterlife 2).matchesTag (.param (.counted .afterlife)) &&
  KeywordTag.ofOracle? "afterlife" == some (.param (.counted .afterlife)) &&
  (KeywordTag.param (.counted .afterlife)).oracleName == "afterlife" &&
  -- Negative parser checks: bare "Afterlife" or non-digit arguments must NOT parse as Afterlife.
  Parser.parseKeywordAbility "Afterlife" == none &&
  Parser.parseKeywordAbility "Afterlife -1" == none &&
  Parser.parseKeywordAbility "Afterlife foo" == none &&
  Parser.parseKeywordAbility "Afterlife a" == none &&
  Parser.parseKeywordAbility "Afterlife two" == none &&
  -- Exact CR 702.135a expansion
  (let exp := KeywordAbility.expand (.counted .afterlife 2)
   exp.triggeredAbilities.size == 1 &&
   match exp.triggeredAbilities[0]? with
   | some ab =>
     ab.word == .when &&
     ab.pattern == .zoneChange (.sameAs .this) .battlefield .graveyard &&
     ab.pattern.usesLookBack &&
     ab.interveningIf?.isNone &&
     ab.effect.body == .create (.tokens .you (.const 2) TokenSpec.afterlifeSpirit)
   | none => false) &&
  -- Layer 3 HasTextChange identity on `.counted .afterlife N` (CR 612.2)
  HasTextChange.applyTextChanges
    #[.replaceColorWord .white .blue, .replaceCreatureType .spirit .goblin]
    (KeywordAbility.counted .afterlife 2) == .counted .afterlife 2 &&
  -- Canonical rendered Oracle lines for Afterlife forms
  afOligarch.renderFullOracle.contains "Afterlife 1" &&
  (afDoubleSame.renderFullOracle.splitOn "Afterlife 1").length == 3 &&
  afInsurance.renderFullOracle.contains "Creatures you control gain afterlife 1 until end of turn." &&
  afPredicateBuff.renderFullOracle.contains "Creatures with afterlife get +1/+1." &&
  afLoseAfterlife2.renderFullOracle.contains "Target creature loses afterlife 2 until end of turn." &&
  afCantHaveAfterlife1.renderFullOracle.contains "Creatures your opponents control can't have afterlife 1."

/-! ### 2. CR 702.135a: Core Death Paths, Exact Spirit Token Characteristics & `Afterlife 0` -/

#guard
  -- (a) Destroy spell kills Afterlife 2 creature -> creates two 1/1 W/B Spirit tokens with flying
  let g0 := addPermanent (afEveryColor afMain ⟨0⟩ 6) afMinistrant ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 afMurder ⟨0⟩
  let minId := (namedPermanent g0 "Ministrant of Obligation Test").id
  let murId := (handCardNamed g0 ⟨0⟩ "Murder Test").id
  let gCast := mustApply (proposeTargeted g0 ⟨0⟩ murId (.permanent minId)) ⟨0⟩ .pay
  let gAfterMurder := mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let triggerOnStack := gAfterMurder.stack.size == 1 && (spiritTokensOf gAfterMurder ⟨0⟩).isEmpty
  let gDone := Idle.settle gAfterMurder 20
  let spirits := spiritTokensOf gDone ⟨0⟩
  let tokenPropsOk :=
    spirits.size == 2 &&
    spirits.all fun s =>
      s.printed.isToken &&
      s.name == "Spirit" &&
      gDone.nameWithToken s == "Spirit (token)" &&
      gDone.power s == 1 &&
      gDone.toughness s == 1 &&
      gDone.colors s == { white := true, black := true } &&
      (gDone.colors s).isMulticolored &&
      (gDone.colors s).count == 2 &&
      gDone.types s == #[.creature] &&
      gDone.subtypes s == #[.spirit] &&
      gDone.supertypes s == #[] &&
      gDone.hasFlying s &&
      gDone.objectManaValue s == 0 &&
      !s.status.tapped &&
      s.status.summoningSick
  -- Verify created Spirit token actually behaves as a flyer in combat blocking (CR 702.9).
  let gBlk0 := addPermanent (addPermanent gDone afFlyer11 ⟨1⟩ ⟨1⟩) afVanilla22 ⟨1⟩ ⟨1⟩
  let sp0Id := (spiritTokensOf gBlk0 ⟨0⟩)[0]!.id
  let oppFlyerId := (namedPermanent gBlk0 "Wind Drake Test").id
  let oppGroundId := (namedPermanent gBlk0 "Vanilla Bear Test").id
  let gBlkSpAtk := gBlk0.markAttacking sp0Id (some (.player ⟨1⟩))
  let gBlkOppAtk := gBlk0.markAttacking oppFlyerId (some (.player ⟨0⟩))
  let flyingRulesOk :=
    gBlkOppAtk.canBlock (gBlkOppAtk.object! sp0Id) (gBlkOppAtk.object! oppFlyerId) &&
    !gBlkSpAtk.canBlock (gBlkSpAtk.object! oppGroundId) (gBlkSpAtk.object! sp0Id) &&
    gBlkSpAtk.canBlock (gBlkSpAtk.object! oppFlyerId) (gBlkSpAtk.object! sp0Id)
  -- (b) 0-toughness SBA kills Afterlife 1 creature -> creates 1 Spirit token
  let gSba0 := addPermanent (afEveryColor afMain ⟨0⟩ 4) afEnforcer ⟨0⟩ ⟨0⟩
  let gSba0 := addToHand gSba0 afShrink ⟨0⟩
  let enfId := (namedPermanent gSba0 "Orzhov Enforcer Test").id
  let shrId := (handCardNamed gSba0 ⟨0⟩ "Shrink Test").id
  let gSbaDone := Idle.settle (mustApply (proposeTargeted gSba0 ⟨0⟩ shrId (.permanent enfId)) ⟨0⟩ .pay) 20
  let sbaDeathOk := (spiritTokensOf gSbaDone ⟨0⟩).size == 1
  -- (c) Lethal damage kills Afterlife 1 creature -> creates 1 Spirit token
  let gDmg0 := addPermanent (afEveryColor afMain ⟨0⟩ 4) afOligarch ⟨0⟩ ⟨0⟩
  let gDmg0 := addToHand gDmg0 afPing ⟨0⟩
  let oliId := (namedPermanent gDmg0 "Imperious Oligarch Test").id
  let pingId := (handCardNamed gDmg0 ⟨0⟩ "Ping Test").id
  let gDmg1 := Idle.settle (mustApply (proposeTargeted gDmg0 ⟨0⟩ pingId (.permanent oliId)) ⟨0⟩ .pay) 20
  let dmgDeathOk := (spiritTokensOf gDmg1 ⟨0⟩).size == 1
  -- (d) Sacrifice kills Afterlife 1 creature -> creates 1 Spirit token
  let gSac0 := addPermanent afMain afOligarch ⟨0⟩ ⟨0⟩
  let sacId := (namedPermanent gSac0 "Imperious Oligarch Test").id
  let gSacDone := Idle.settle (sacPermanent gSac0 sacId ⟨0⟩) 20
  let sacDeathOk := (spiritTokensOf gSacDone ⟨0⟩).size == 1
  -- (e) Afterlife 0: DOES trigger onto the stack, resolves cleanly creating 0 tokens,
  -- and does NOT trigger token-entry watchers or fire token-creation replacements!
  let gZ0 := addPermanent (addPermanent (addPermanent afMain afZero ⟨0⟩ ⟨0⟩) afAnyTokenWatcher ⟨0⟩ ⟨0⟩)
    afExtraFoodRepl ⟨0⟩ ⟨0⟩
  let zId := (namedPermanent gZ0 "Hollow Spirit Test").id
  let zLife0 := (gZ0.player ⟨0⟩).life
  let gZTrig := killToGraveyard gZ0 zId
  let zeroTriggered := gZTrig.stack.size == 1
  let gZDone := Idle.settle gZTrig 20
  let zeroResolvedOk :=
    (spiritTokensOf gZDone ⟨0⟩).isEmpty &&
    (foodTokensOf gZDone ⟨0⟩).isEmpty &&
    (gZDone.player ⟨0⟩).life == zLife0
  triggerOnStack && tokenPropsOk && flyingRulesOk && sbaDeathOk && dmgDeathOk &&
    sacDeathOk && zeroTriggered && zeroResolvedOk

/-! ### 3. CR 702.135a: Noncreature Permanents, Tokens, Control Theft, Non-Graveyard Moves,
Face-Down, Phasing & Multiplayer Departure -/

#guard
  -- (a) Noncreature artifact permanent with Afterlife 2 put into graveyard -> DOES trigger!
  let gNc0 := addPermanent afMain afNoncreatureArtifact ⟨0⟩ ⟨0⟩
  let ncId := (namedPermanent gNc0 "Orzhov Relic Test").id
  let gNcDone := Idle.settle (killToGraveyard gNc0 ncId) 20
  let noncreatureOk := (spiritTokensOf gNcDone ⟨0⟩).size == 2
  -- (b) Token creature with Afterlife 1 dies -> DOES trigger (CR 704.5d / 603.6c)!
  let gTok0 := addToHand (afEveryColor afMain ⟨0⟩ 6) afTokenMaker ⟨0⟩
  let tmId := (handCardNamed gTok0 ⟨0⟩ "Grave Herald Test").id
  let gTok1 := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast tmId)) ⟨0⟩ .pay) 20
  let zombId := (namedPermanent gTok1 "Zombie").id
  let gTokDone := Idle.settle (killToGraveyard gTok1 zombId) 20
  let tokenDiesOk := (spiritTokensOf gTokDone ⟨0⟩).size == 1
  -- (c) Stolen permanent (owner P0, controlled by P1) dies -> goes to P0's graveyard (CR 400.3),
  -- but P1 controlled it on the battlefield, so P1 (NOT P0!) creates the 2 Spirit tokens!
  let gSt0 := addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩
  let stId := (namedPermanent gSt0 "Ministrant of Obligation Test").id
  let gSt1 := gSt0.createEffect (.layered (.objects #[stId]) (.control ⟨1⟩) .untilEndOfTurn)
  let gStDone := Idle.settle (killToGraveyard gSt1 stId) 20
  let stolenOk :=
    gStDone.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Ministrant of Obligation Test") &&
    (spiritTokensOf gStDone ⟨1⟩).size == 2 &&
    (spiritTokensOf gStDone ⟨0⟩).isEmpty
  -- (d) Non-graveyard leaves: exile, bounce to hand, tuck to library -> do NOT trigger!
  let gEx0 := addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩
  let exId := (namedPermanent gEx0 "Ministrant of Obligation Test").id
  let gEx := Idle.settle (gEx0.withBatchCore (f := fun g => (g.move exId .exile none).1)) 20
  let gBnc := Idle.settle (gEx0.withBatchCore (f := fun g => (g.move exId (.hand ⟨0⟩) none).1)) 20
  let gTuck := Idle.settle (gEx0.withBatchCore (f := fun g => (g.move exId (.library ⟨0⟩) none).1)) 20
  let nonGyLeavesOk :=
    (spiritTokensOf gEx ⟨0⟩).isEmpty &&
    (spiritTokensOf gBnc ⟨0⟩).isEmpty &&
    (spiritTokensOf gTuck ⟨0⟩).isEmpty
  -- (e) Graveyard replacement (Rest in Peace / finality counter) -> exiled instead -> does NOT trigger!
  let gRip0 := addPermanent (addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩) afRestInPeace ⟨1⟩ ⟨1⟩
  let ripMinId := (namedPermanent gRip0 "Ministrant of Obligation Test").id
  let gRipDone := Idle.settle (killToGraveyard gRip0 ripMinId) 20
  let ripNoTrigger :=
    (spiritTokensOf gRipDone ⟨0⟩).isEmpty &&
    (gRipDone.zoneObjects .exile).any (·.name == "Ministrant of Obligation Test")
  let gFin0 := addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩
  let finId := (namedPermanent gFin0 "Ministrant of Obligation Test").id
  let gFin1 := gFin0.recordPutCounters finId .finality 1 (byPlayer := some ⟨0⟩)
  let gFinDone := Idle.settle (killToGraveyard gFin1 finId) 20
  let finalityNoTrigger :=
    (spiritTokensOf gFinDone ⟨0⟩).isEmpty &&
    (gFinDone.zoneObjects .exile).any (·.name == "Ministrant of Obligation Test")
  -- (f) Non-battlefield graveyard moves: discard from hand, mill from library, countered spell -> no trigger!
  let gDisc0 := addToHand afMain afMinistrant ⟨0⟩
  let discId := (handCardNamed gDisc0 ⟨0⟩ "Ministrant of Obligation Test").id
  let gDiscDone := Idle.settle
    (gDisc0.applyAbilityEffect ⟨0⟩ { body := .moveZone (.inZones .yourHand (.sameAs .this)) .graveyard .discard } #[] (some discId)) 20
  let gMill0 := addToLibraryTop afMain afMinistrant ⟨0⟩
  let gMillDone := Idle.settle (gMill0.withBatchCore (f := fun g => g.mill ⟨0⟩ 1)) 20
  let gCtr0 := addToHand (addToHand (afEveryColor (afEveryColor afMain ⟨0⟩ 6) ⟨1⟩ 6) afMinistrant ⟨0⟩)
    afCounterspell ⟨1⟩
  let minCardId := (handCardNamed gCtr0 ⟨0⟩ "Ministrant of Obligation Test").id
  let ctrCardId := (handCardNamed gCtr0 ⟨1⟩ "Counterspell Test").id
  let gOnStack := mustApply (mustApply (mustApply gCtr0 ⟨0⟩ (.cast minCardId)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let minStackId := gOnStack.stack.back!.objectId
  let gCtrDone := Idle.settle (mustApply (proposeTargeted gOnStack ⟨1⟩ ctrCardId (.card minStackId)) ⟨1⟩ .pay) 20
  let nonBfGyOk :=
    (spiritTokensOf gDiscDone ⟨0⟩).isEmpty &&
    (spiritTokensOf gMillDone ⟨0⟩).isEmpty &&
    (spiritTokensOf gCtrDone ⟨0⟩).isEmpty
  -- (g) Phasing out (CR 702.26d) -> does NOT trigger!
  let gPh0 := addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩
  let phId := (namedPermanent gPh0 "Ministrant of Obligation Test").id
  let gPh1 := Idle.settle (gPh0.phaseOut (gPh0.object! phId)) 20
  let phasingNoTrigger := (gPh1.object! phId).status.phasedOut && (spiritTokensOf gPh1 ⟨0⟩).isEmpty
  -- (h) Face-down permanent (CR 708.2a): printed Afterlife suppressed; granted Afterlife still triggers;
  -- turning face up before dying restores printed Afterlife!
  let (gFd0, fdObj) := afMain.allocObject afMinistrant ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { faceDown := true, manifested := true })
  let gFdDies := Idle.settle (killToGraveyard gFd0 fdObj.id) 20
  let fdNoPrinted := (spiritTokensOf gFdDies ⟨0⟩).isEmpty
  let gFdGrant := addPermanent gFd0 afStaticLord ⟨0⟩ ⟨0⟩
  let gFdGrantDies := Idle.settle (killToGraveyard gFdGrant fdObj.id) 20
  let fdGrantedTriggers := (spiritTokensOf gFdGrantDies ⟨0⟩).size == 1
  let gFdUp := gFd0.turnPermanentFaceUp ⟨0⟩ fdObj.id
  let gFdUpDies := Idle.settle (killToGraveyard gFdUp fdObj.id) 20
  let fdFaceUpTriggers := (spiritTokensOf gFdUpDies ⟨0⟩).size == 2
  -- (i) Multiplayer departure (CR 800.4a/d): departed owner's Afterlife permanent leaves the game
  -- without going to graveyard (0 triggers).
  let gMp0 := skipTo miniThreePlayer .precombatMain 60
  let gMp1 := addPermanent gMp0 afMinistrant ⟨2⟩ ⟨2⟩
  let gMp2 := Idle.settle (mustApply gMp1 ⟨2⟩ .concede) 20
  let mpDepartOk :=
    (spiritTokensOf gMp2 ⟨0⟩).isEmpty &&
    (spiritTokensOf gMp2 ⟨1⟩).isEmpty &&
    (spiritTokensOf gMp2 ⟨2⟩).isEmpty
  noncreatureOk && tokenDiesOk && stolenOk && nonGyLeavesOk && ripNoTrigger &&
    finalityNoTrigger && nonBfGyOk && phasingNoTrigger && fdNoPrinted &&
    fdGrantedTriggers && fdFaceUpTriggers && mpDepartOk

/-! ### 4. CR 702.135b: Cumulative Multiple Instances, Batching, Stifle & *Afterlife Insurance* -/

#guard
  -- (a) Single `Afterlife 2` creates 2 tokens in ONE simultaneous batch -> batch watcher draws 1 card.
  let gOne0 := addPermanent (addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩) afTokenBatchWatcher ⟨0⟩ ⟨0⟩
  let oneHand0 := (gOne0.handObjects ⟨0⟩).size
  let oneMinId := (namedPermanent gOne0 "Ministrant of Obligation Test").id
  let gOneTrig := killToGraveyard gOne0 oneMinId
  let singleTriggerCount := gOneTrig.stack.size == 1
  let gOneDone := Idle.settle gOneTrig 30
  let singleBatchOk :=
    (spiritTokensOf gOneDone ⟨0⟩).size == 2 &&
    (gOneDone.handObjects ⟨0⟩).size == oneHand0 + 1
  -- (b) Duplicate printed `Afterlife 1` + `Afterlife 1` puts TWO triggers on the stack ->
  -- resolves separately, so batch token watcher draws TWO cards!
  let gDup0 := addPermanent (addPermanent afMain afDoubleSame ⟨0⟩ ⟨0⟩) afTokenBatchWatcher ⟨0⟩ ⟨0⟩
  let dupHand0 := (gDup0.handObjects ⟨0⟩).size
  let dupId := (namedPermanent gDup0 "Double Afterlife One Test").id
  let gDupTrig := killToGraveyard gDup0 dupId
  let dupTwoTriggers := gDupTrig.stack.size == 2
  let gDupDone := Idle.settle gDupTrig 30
  let dupBatchTwiceOk :=
    (spiritTokensOf gDupDone ⟨0⟩).size == 2 &&
    (gDupDone.handObjects ⟨0⟩).size == dupHand0 + 2
  -- (c) Mixed printed `Afterlife 1` + `Afterlife 2` -> prompts CR 603.3b trigger ordering
  -- (2 distinct triggers) -> 3 Spirit tokens; countering top trigger with Stifle leaves the other!
  let gMix0 := addPermanent (afEveryColor (afEveryColor afMain ⟨0⟩ 6) ⟨1⟩ 6) afDoubleMixed ⟨0⟩ ⟨0⟩
  let gMix0 := addToHand gMix0 afStifle ⟨1⟩
  let mixId := (namedPermanent gMix0 "Mixed Afterlife Test").id
  let stfId := (handCardNamed gMix0 ⟨1⟩ "Stifle Test").id
  let gMixRaw := killToGraveyard gMix0 mixId
  let mixPromptedOrder := gMixRaw.pending == .chooseTriggerToStack ⟨0⟩ && gMixRaw.waitingTriggers.size == 2
  let gMixTrig := stackWaitingTriggers gMixRaw
  let mixTwoTriggers := mixPromptedOrder && gMixTrig.stack.size == 2
  let gMixFull := Idle.settle gMixTrig 30
  let mixThreeSpirits := (spiritTokensOf gMixFull ⟨0⟩).size == 3
  let gMixPass := mustApply gMixTrig ⟨0⟩ .pass
  let topTrigId := gMixPass.stack.back!.objectId
  let gMixStifled := Idle.settle (mustApply (proposeTargeted gMixPass ⟨1⟩ stfId (.card topTrigId)) ⟨1⟩ .pay) 30
  let stifledLeavesOther :=
    (spiritTokensOf gMixStifled ⟨0⟩).size == 1 || (spiritTokensOf gMixStifled ⟨0⟩).size == 2
  -- (d) Printed `Afterlife 1` + static lord `"Creatures you control have afterlife 1"` -> 2 triggers -> 2 Spirits
  let gPlusLord0 := addPermanent (addPermanent afMain afOligarch ⟨0⟩ ⟨0⟩) afStaticLord ⟨0⟩ ⟨0⟩
  let plOliId := (namedPermanent gPlusLord0 "Imperious Oligarch Test").id
  let gPlusLordTrig := killToGraveyard gPlusLord0 plOliId
  let gPlusLordDone := Idle.settle gPlusLordTrig 30
  let printedPlusStaticOk := gPlusLordTrig.stack.size == 2 && (spiritTokensOf gPlusLordDone ⟨0⟩).size == 2
  -- (e) *Afterlife Insurance* cast twice in one turn: grants two cumulative instances of `Afterlife 1`
  -- to existing creatures, does NOT grant to a creature entering afterward (CR 611.2c), and expires
  -- at cleanup (CR 514.2)!
  let gIns0 := addPermanent (afEveryColor afMain ⟨0⟩ 10) afVanilla22 ⟨0⟩ ⟨0⟩
  let gIns0 := addToHand (addToHand gIns0 afInsurance ⟨0⟩) afInsurance ⟨0⟩
  let bearId := (namedPermanent gIns0 "Vanilla Bear Test").id
  let ins1Id := (handCardNamed gIns0 ⟨0⟩ "Afterlife Insurance Test").id
  let gIns1 := Idle.settle (mustApply (mustApply gIns0 ⟨0⟩ (.cast ins1Id)) ⟨0⟩ .pay) 20
  let ins2Id := (handCardNamed gIns1 ⟨0⟩ "Afterlife Insurance Test").id
  let gIns2 := Idle.settle (mustApply (mustApply gIns1 ⟨0⟩ (.cast ins2Id)) ⟨0⟩ .pay) 20
  -- Late-entering creature after both Afterlife Insurances resolved does NOT get Afterlife 1 (CR 611.2c)
  let gInsLate := addPermanent gIns2 afFlyer11 ⟨0⟩ ⟨0⟩
  let lateId := (namedPermanent gInsLate "Wind Drake Test").id
  let gLateDies := Idle.settle (killToGraveyard gInsLate lateId) 20
  let lockedNoLateGrant := (spiritTokensOf gLateDies ⟨0⟩).isEmpty
  -- Existing bear has 2 instances of Afterlife 1 -> dies this turn -> 2 triggers -> 2 Spirits!
  let gBearTrig := killToGraveyard gIns2 bearId
  let gBearDies := Idle.settle gBearTrig 30
  let doubleInsuranceOk := gBearTrig.stack.size == 2 && (spiritTokensOf gBearDies ⟨0⟩).size == 2
  -- Next turn: until-end-of-turn Afterlife Insurance has expired -> 0 Spirits!
  let gNextTurn := afNextMainOf gIns2 ⟨0⟩
  let gBearNextDies := Idle.settle (killToGraveyard gNextTurn bearId) 20
  let expiredNextTurnOk := (spiritTokensOf gBearNextDies ⟨0⟩).isEmpty
  singleTriggerCount && singleBatchOk && dupTwoTriggers && dupBatchTwiceOk &&
    mixTwoTriggers && mixThreeSpirits && stifledLeavesOther && printedPlusStaticOk &&
    lockedNoLateGrant && doubleInsuranceOk && expiredNextTurnOk

/-! ### 5a. Layer 1a Copies & Layer 3 Text-Change Immunity (CR 612.2 / 707.2) -/

#guard
  -- Layer 1a Copy: Clone copying Ministrant (Afterlife 2) gets Afterlife 2 and triggers on death;
  -- Ministrant copied over as Vanilla Bear loses Afterlife 2 and does NOT trigger.
  let gCp0 := addPermanent (addToHand (afEveryColor afMain ⟨0⟩ 6) afClone ⟨0⟩) afMinistrant ⟨0⟩ ⟨0⟩
  let minId := (namedPermanent gCp0 "Ministrant of Obligation Test").id
  let cloneCardId := (handCardNamed gCp0 ⟨0⟩ "Clone Test").id
  let gCpCast := mustApply (mustApply gCp0 ⟨0⟩ (.cast cloneCardId)) ⟨0⟩ .pay
  let gCpPrompt := mustApply (mustApply gCpCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpEntered : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some minId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gCpPrompt 20
    | _ => Idle.settle gCpPrompt 20
  let clonePerm? := gCpEntered.battlefield.find? fun o => o.id != minId && gCpEntered.name o == "Ministrant of Obligation Test"
  let copyGainsOk :=
    match clonePerm? with
    | some cl =>
      let gClDies := Idle.settle (killToGraveyard gCpEntered cl.id) 20
      (spiritTokensOf gClDies ⟨0⟩).size == 2
    | none => false
  let gOver0 := addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩
  let overId := (namedPermanent gOver0 "Ministrant of Obligation Test").id
  let gOver1 := gOver0.createEffect (.layered (.objects #[overId]) (.copy afVanilla22) .untilEndOfTurn)
  let gOverDies := Idle.settle (killToGraveyard gOver1 overId) 20
  let copyOverLosesOk := (spiritTokensOf gOverDies ⟨0⟩).isEmpty
  copyGainsOk && copyOverLosesOk

#guard
  -- Layer 3 Text-Change immunity (CR 612.2): replacing white->blue and Spirit->Goblin on an
  -- Afterlife 1 creature still creates a white and black Spirit token!
  let gTc0 := addPermanent afMain afOligarch ⟨0⟩ ⟨0⟩
  let tcId := (namedPermanent gTc0 "Imperious Oligarch Test").id
  let gTc1 := gTc0.createEffect (.layered (.objects #[tcId]) (.text (.replaceColorWord .white .blue)) .untilEndOfTurn)
  let gTc2 := gTc1.createEffect (.layered (.objects #[tcId]) (.text (.replaceCreatureType .spirit .goblin)) .untilEndOfTurn)
  let gTcDone := Idle.settle (killToGraveyard gTc2 tcId) 20
  let tcSpirits := spiritTokensOf gTcDone ⟨0⟩
  tcSpirits.size == 1 &&
    gTcDone.colors tcSpirits[0]! == { white := true, black := true } &&
    gTcDone.hasSubtype tcSpirits[0]! .spirit &&
    !gTcDone.hasSubtype tcSpirits[0]! .goblin

/-! ### 5b. Layer 6 Grants: Equipment, Aura, Emblem, Mechanic Labels & Backup -/

#guard
  let gEq0 := addPermanent (addPermanent (afEveryColor afMain ⟨0⟩ 4) afVanilla22 ⟨0⟩ ⟨0⟩) afEquipment ⟨0⟩ ⟨0⟩
  let eqBearId := (namedPermanent gEq0 "Vanilla Bear Test").id
  let eqId := (namedPermanent gEq0 "Orzhov Signet Blade Test").id
  let gEq1 := Idle.settle (mustApply (mustApply (mustApply gEq0 ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent eqBearId))) ⟨0⟩ .pay) 20
  let gEqDone := Idle.settle (killToGraveyard gEq1 eqBearId) 20
  let equipGrantOk := (spiritTokensOf gEqDone ⟨0⟩).size == 1
  let gAu0 := addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩
  let auBear := namedPermanent gAu0 "Vanilla Bear Test"
  let gAu1 := addAttachedAura gAu0 afAura auBear ⟨0⟩ ⟨0⟩
  let gAuDone := Idle.settle (killToGraveyard gAu1 auBear.id) 20
  let auraGrantOk := (spiritTokensOf gAuDone ⟨0⟩).size == 2
  let emblemDef : CardDef := {
    name := "Afterlife Emblem"
    types := #[]
    staticAbilities := afStaticLord.staticAbilities
  }
  let gEmb0 := (addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩).createCommandObject ⟨0⟩ emblemDef
  let embBearId := (namedPermanent gEmb0 "Vanilla Bear Test").id
  let gEmbDone := Idle.settle (killToGraveyard gEmb0 embBearId) 20
  let emblemGrantOk := (spiritTokensOf gEmbDone ⟨0⟩).size == 1
  equipGrantOk && auraGrantOk && emblemGrantOk

#guard
  let gMs0 := addPermanent afMain afMaxSpeedCard ⟨0⟩ ⟨0⟩
  let msId := (namedPermanent gMs0 "Speed Ghost Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let maxSpeedOk :=
    (spiritTokensOf (Idle.settle (killToGraveyard gMs3 msId) 20) ⟨0⟩).isEmpty &&
    (spiritTokensOf (Idle.settle (killToGraveyard gMs4 msId) 20) ⟨0⟩).size == 2
  let gSol0 := addPermanent afMain afSolvedCase ⟨0⟩ ⟨0⟩
  let solId := (namedPermanent gSol0 "Case of the Ghostly Debt Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solId)
  let solvedOk :=
    (spiritTokensOf (Idle.settle (killToGraveyard gSol0 solId) 20) ⟨0⟩).isEmpty &&
    (spiritTokensOf (Idle.settle (killToGraveyard gSol1 solId) 20) ⟨0⟩).size == 1
  let gInf0 := addPermanent afMain afInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Spirit Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (spiritTokensOf (Idle.settle (killToGraveyard gInf0 infId) 20) ⟨0⟩).isEmpty &&
    (spiritTokensOf (Idle.settle (killToGraveyard gInf1 infId) 20) ⟨0⟩).size == 2
  maxSpeedOk && solvedOk && infinityOk

#guard
  let gBk0 := addPermanent (addToHand (afEveryColor afMain ⟨0⟩ 6) afBackupCard ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Vanilla Bear Test").id
  let bkCardId := (handCardNamed gBk0 ⟨0⟩ "Orzhov Mentor Test").id
  let gBkCast := mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let gBkEtb := mustApply (mustApply gBkCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p =>
      Idle.settle (mustApply gBkEtb p (.target (.permanent bkBearId))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkDone := Idle.settle (killToGraveyard gBkResolved bkBearId) 20
  (spiritTokensOf gBkDone ⟨0⟩).size == 2

/-! ### 5c. Layer 6 Removals, Timestamps, `cantHaveKeywords`, Dependencies & Predicates -/

#guard
  let gRem0 := addPermanent (afEveryColor afMain ⟨0⟩ 6) afDoubleMixed ⟨0⟩ ⟨0⟩
  let remId := (namedPermanent gRem0 "Mixed Afterlife Test").id
  let gLoseAll := gRem0.createEffect (.layered (.objects #[remId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllOk := (spiritTokensOf (Idle.settle (killToGraveyard gLoseAll remId) 20) ⟨0⟩).isEmpty
  -- Lose only Afterlife 2 -> keeps Afterlife 1!
  let gLose2Hand := addToHand gRem0 afLoseAfterlife2 ⟨0⟩
  let l2Id := (handCardNamed gLose2Hand ⟨0⟩ "Nullify Afterlife Test").id
  let gLose2 := Idle.settle (mustApply (proposeTargeted gLose2Hand ⟨0⟩ l2Id (.permanent remId)) ⟨0⟩ .pay) 20
  let selectiveLoseOk := (spiritTokensOf (Idle.settle (killToGraveyard gLose2 remId) 20) ⟨0⟩).size == 1
  -- Timestamp order: loseAllAbilities THEN grant Afterlife 1 -> triggers 1; grant THEN loseAllAbilities -> 0!
  let gTsA := gLoseAll.createEffect
    (.layered (.objects #[remId]) (.abilities { keywords := #[.counted .afterlife 1] } .none) .untilEndOfTurn)
  let tsLoseThenGrantOk := (spiritTokensOf (Idle.settle (killToGraveyard gTsA remId) 20) ⟨0⟩).size == 1
  let gTsB0 := (addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩)
  let tsBId := (namedPermanent gTsB0 "Vanilla Bear Test").id
  let gTsB1 := gTsB0.createEffect
    (.layered (.objects #[tsBId]) (.abilities { keywords := #[.counted .afterlife 1] } .none) .untilEndOfTurn)
  let gTsB2 := gTsB1.createEffect (.layered (.objects #[tsBId]) (.abilities {} .all) .untilEndOfTurn)
  let tsGrantThenLoseOk := (spiritTokensOf (Idle.settle (killToGraveyard gTsB2 tsBId) 20) ⟨0⟩).isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses opponent's Afterlife 1 (printed & later-granted), keeps Afterlife 2!
  let gCh0 := addPermanent (addPermanent afMain afDoubleMixed ⟨0⟩ ⟨0⟩) afCantHaveAfterlife1 ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Mixed Afterlife Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[.counted .afterlife 1] } .none) .untilEndOfTurn)
  let cantHaveOk := (spiritTokensOf (Idle.settle (killToGraveyard gCh1 chId) 20) ⟨0⟩).size == 2
  loseAllOk && selectiveLoseOk && tsLoseThenGrantOk && tsGrantThenLoseOk && cantHaveOk

#guard
  -- CR 613.8 Layer 6 dependency + Layer 7c predicate buff (`Creatures with afterlife ...`):
  -- regardless of entry order, `Creatures with afterlife have lifelink` sees `Creatures you control have afterlife 1`!
  let gDepA := addPermanent (addPermanent (addPermanent afMain afPredicateDepLifelink ⟨0⟩ ⟨0⟩)
    afStaticLord ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent (addPermanent afMain afStaticLord ⟨0⟩ ⟨0⟩)
    afPredicateDepLifelink ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩
  let depLifelinkOk :=
    gDepA.hasLifelink (namedPermanent gDepA "Vanilla Bear Test") &&
    gDepB.hasLifelink (namedPermanent gDepB "Vanilla Bear Test")
  -- `Creatures with afterlife get +1/+1` buffs both Afterlife 0 and Afterlife 2, not vanilla Bear.
  let gPred := addPermanent (addPermanent (addPermanent (addPermanent afMain afPredicateBuff ⟨0⟩ ⟨0⟩)
    afZero ⟨0⟩ ⟨0⟩) afMinistrant ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩
  let predBuffOk :=
    gPred.power (namedPermanent gPred "Hollow Spirit Test") == 2 &&
    gPred.power (namedPermanent gPred "Ministrant of Obligation Test") == 3 &&
    gPred.power (namedPermanent gPred "Vanilla Bear Test") == 2
  -- `Creatures without afterlife can't block` lets Afterlife 0 block, forbids Vanilla Bear from blocking.
  let gNoBlk := addPermanent (addPermanent (addPermanent afMain afWithoutCantBlock ⟨0⟩ ⟨0⟩)
    afZero ⟨1⟩ ⟨1⟩) afVanilla22 ⟨1⟩ ⟨1⟩
  let withoutPredOk :=
    gNoBlk.mayDeclareAsBlocker (namedPermanent gNoBlk "Hollow Spirit Test") &&
    !gNoBlk.mayDeclareAsBlocker (namedPermanent gNoBlk "Vanilla Bear Test")
  depLifelinkOk && predBuffOk && withoutPredOk

/-! ### 6. CR 603.2d Death-Trigger Doubling, CR 616.1 Token Replacements & Replay Determinism -/

#guard
  -- Teysa Karlov doubles creature Afterlife 2 (2 triggers -> 4 Spirit tokens),
  -- but does NOT double noncreature artifact Afterlife 2 (1 trigger -> 2 Spirit tokens)!
  let gTey0 := addPermanent (addPermanent afMain afTeysa ⟨0⟩ ⟨0⟩) afMinistrant ⟨0⟩ ⟨0⟩
  let teyMinId := (namedPermanent gTey0 "Ministrant of Obligation Test").id
  let gTeyTrig := killToGraveyard gTey0 teyMinId
  let gTeyDone := Idle.settle gTeyTrig 30
  let teysaCreatureOk := gTeyTrig.stack.size == 2 && (spiritTokensOf gTeyDone ⟨0⟩).size == 4
  let gTeyArt0 := addPermanent (addPermanent afMain afTeysa ⟨0⟩ ⟨0⟩) afNoncreatureArtifact ⟨0⟩ ⟨0⟩
  let teyArtId := (namedPermanent gTeyArt0 "Orzhov Relic Test").id
  let gTeyArtTrig := killToGraveyard gTeyArt0 teyArtId
  let gTeyArtDone := Idle.settle gTeyArtTrig 30
  let teysaNoncreatureOk := gTeyArtTrig.stack.size == 1 && (spiritTokensOf gTeyArtDone ⟨0⟩).size == 2
  teysaCreatureOk && teysaNoncreatureOk

#guard
  -- Token doubler (Anointed Procession) doubles Afterlife 2 to 4 Spirit tokens in one batch!
  let gDbl0 := addPermanent (addPermanent (addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩) afTokenDoubler ⟨0⟩ ⟨0⟩)
    afTokenBatchWatcher ⟨0⟩ ⟨0⟩
  let dblHand0 := (gDbl0.handObjects ⟨0⟩).size
  let dblMinId := (namedPermanent gDbl0 "Ministrant of Obligation Test").id
  let gDblDone := Idle.settle (killToGraveyard gDbl0 dblMinId) 30
  (spiritTokensOf gDblDone ⟨0⟩).size == 4 &&
    (gDblDone.handObjects ⟨0⟩).size == dblHand0 + 1

#guard
  -- Non-commuting CR 616.1 interactive token replacement choices with once-per-event
  -- `"plus an additional Food token"` (CR 614.6 / Peregrin Took / Tippy-Toe wording):
  -- (a) Extra Food + replace tokens with Treasure on Afterlife 2:
  --   - Extra Food first: 2 Spirits + 1 Food -> replaced with 3 Treasures, 0 Foods.
  --   - Replace with Treasure first: 2 Treasures -> + 1 Food = 2 Treasures, 1 Food.
  let gRep0 := addPermanent (addPermanent (addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩) afAllToTreasureRepl ⟨0⟩ ⟨0⟩)
    afExtraFoodRepl ⟨0⟩ ⟨0⟩
  let repMinId := (namedPermanent gRep0 "Ministrant of Obligation Test").id
  let gRepTrig := killToGraveyard gRep0 repMinId
  let gRepPaused := mustApply (mustApply gRepTrig ⟨0⟩ .pass) ⟨1⟩ .pass
  let treasureCount (g : Game) : Nat :=
    (g.battlefield.filter fun o => o.printed.isToken && g.controlledBy o ⟨0⟩ && g.hasSubtype o .treasure).size
  let foodVsTreasureOk :=
    match gRepPaused.pending with
    | .chooseReplacement p choices =>
      let replChoice? := choices.find? (fun c : ReplacementId => c.kind == .artifactTokensBecome)
      let extraChoice? := choices.find? (fun c : ReplacementId => c.kind == .foodAlsoCreatesTreasure)
      match extraChoice?, replChoice? with
      | some exId, some trId =>
        let gExFirst := Idle.settle (mustApply gRepPaused p (.chooseReplacement exId)) 30
        let gTrFirst := Idle.settle (mustApply gRepPaused p (.chooseReplacement trId)) 30
        treasureCount gExFirst == 3 && (foodTokensOf gExFirst ⟨0⟩).isEmpty &&
          treasureCount gTrFirst == 2 && (foodTokensOf gTrFirst ⟨0⟩).size == 1
      | _, _ => false
    | _ => false
  -- (b) Extra Food + token doubler (Anointed Procession) on Afterlife 2:
  --   - Extra Food first: (2 Spirits + 1 Food) × 2 = 4 Spirits + 2 Foods.
  --   - Doubler first: (2 Spirits × 2) + 1 Food = 4 Spirits + 1 Food.
  let gDblRep0 := addPermanent (addPermanent (addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩) afTokenDoubler ⟨0⟩ ⟨0⟩)
    afExtraFoodRepl ⟨0⟩ ⟨0⟩
  let dblRepMinId := (namedPermanent gDblRep0 "Ministrant of Obligation Test").id
  let gDblRepTrig := killToGraveyard gDblRep0 dblRepMinId
  let gDblRepPaused := mustApply (mustApply gDblRepTrig ⟨0⟩ .pass) ⟨1⟩ .pass
  let foodVsDoublerOk :=
    match gDblRepPaused.pending with
    | .chooseReplacement p choices =>
      let dblChoice? := choices.find? (fun c : ReplacementId => c.kind == .tokenDoubling)
      let extraChoice? := choices.find? (fun c : ReplacementId => c.kind == .foodAlsoCreatesTreasure)
      match extraChoice?, dblChoice? with
      | some exId, some dbId =>
        let gExFirst := Idle.settle (mustApply gDblRepPaused p (.chooseReplacement exId)) 30
        let gDbFirst := Idle.settle (mustApply gDblRepPaused p (.chooseReplacement dbId)) 30
        (spiritTokensOf gExFirst ⟨0⟩).size == 4 && (foodTokensOf gExFirst ⟨0⟩).size == 2 &&
          (spiritTokensOf gDbFirst ⟨0⟩).size == 4 && (foodTokensOf gDbFirst ⟨0⟩).size == 1
      | _, _ => false
    | _ => false
  -- (c) Single event vs. two separate triggers with once-per-event `"plus an additional Food token"`:
  --   - Afterlife 2 (1 trigger = 1 creation event) -> 2 Spirits + 1 Food.
  --   - Afterlife 1 + Afterlife 1 (2 triggers = 2 creation events) -> 2 Spirits + 2 Foods.
  let gOnce0 := addPermanent (addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩) afExtraFoodRepl ⟨0⟩ ⟨0⟩
  let gOnceDone := Idle.settle (killToGraveyard gOnce0 (namedPermanent gOnce0 "Ministrant of Obligation Test").id) 30
  let gTwice0 := addPermanent (addPermanent afMain afDoubleSame ⟨0⟩ ⟨0⟩) afExtraFoodRepl ⟨0⟩ ⟨0⟩
  let gTwiceDone := Idle.settle (killToGraveyard gTwice0 (namedPermanent gTwice0 "Double Afterlife One Test").id) 30
  let perEventScalingOk :=
    (spiritTokensOf gOnceDone ⟨0⟩).size == 2 && (foodTokensOf gOnceDone ⟨0⟩).size == 1 &&
    (spiritTokensOf gTwiceDone ⟨0⟩).size == 2 && (foodTokensOf gTwiceDone ⟨0⟩).size == 2
  foodVsTreasureOk && foodVsDoublerOk && perEventScalingOk

#guard
  -- (e) Deterministic `Game.replayEvents` replay preserves created Afterlife Spirit tokens!
  let gRp0 := addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩
  let rpId := (namedPermanent gRp0 "Ministrant of Obligation Test").id
  let gRp1 := Idle.settle (killToGraveyard gRp0 rpId) 30
  let replayed := gRp0.replayEvents (gRp1.events.extract gRp0.events.size gRp1.events.size)
  (spiritTokensOf replayed ⟨0⟩).size == 2 &&
    (spiritTokensOf replayed ⟨0⟩).all fun s =>
      replayed.colors s == ({ white := true, black := true } : ColorSet) &&
      replayed.hasFlying s &&
      replayed.power s == 1 &&
      replayed.toughness s == 1

#guard
  -- Simultaneous board wipe across both players (CR 603.3b APNAP order):
  -- P0 (active) controls Afterlife 1 and P1 (nonactive) controls Afterlife 2; both die simultaneously.
  -- P0's trigger goes on the stack bottom, P1's trigger goes on top (resolves first); both players
  -- end up with their respective Spirit tokens!
  let gWipe0 := addPermanent (addPermanent afMain afOligarch ⟨0⟩ ⟨0⟩) afMinistrant ⟨1⟩ ⟨1⟩
  let p0Id := (namedPermanent gWipe0 "Imperious Oligarch Test").id
  let p1Id := (namedPermanent gWipe0 "Ministrant of Obligation Test").id
  let gWipe1 := (gWipe0.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    let g := g.destroyPermanent (g.object! p0Id) (cause := some (.oneShotEffect none none (some ⟨0⟩)))
    g.destroyPermanent (g.object! p1Id) (cause := some (.oneShotEffect none none (some ⟨0⟩)))).receivePriority ⟨0⟩
  let apnapStackOk :=
    gWipe1.stack.size == 2 &&
    gWipe1.stack[0]!.controller == ⟨0⟩ &&
    gWipe1.stack[1]!.controller == ⟨1⟩
  -- Resolve top trigger (P1's Afterlife 2) first: P1 gets 2 Spirits while P0 still has 0
  let gAfterTop := mustApply (mustApply gWipe1 ⟨0⟩ .pass) ⟨1⟩ .pass
  let nonactiveFirstOk :=
    (spiritTokensOf gAfterTop ⟨1⟩).size == 2 &&
    (spiritTokensOf gAfterTop ⟨0⟩).isEmpty &&
    gAfterTop.stack.size == 1
  let gWipeDone := Idle.settle gAfterTop 20
  let bothResolvedOk :=
    (spiritTokensOf gWipeDone ⟨1⟩).size == 2 &&
    (spiritTokensOf gWipeDone ⟨0⟩).size == 1
  apnapStackOk && nonactiveFirstOk && bothResolvedOk

end Mtg.Engine.Tests.Afterlife
end
