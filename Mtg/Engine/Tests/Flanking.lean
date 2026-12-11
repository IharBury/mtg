import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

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

namespace Mtg.Engine.Tests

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

end Mtg.Engine.Tests
