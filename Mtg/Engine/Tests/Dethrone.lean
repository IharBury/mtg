import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Dethrone (CR 702.105)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.105 (`702.105a–b`):
- Parser, AST, `MechanicKeyword.dethrone`, `PlayerPred.mostLife`, `KeywordTag`,
  `KeywordAbility.isCumulative`, `KeywordAbility.hasDethrone`, `KeywordAbility.expand`,
  `KeywordAbility.displayOrder`, `HasTextChange` identity (CR 612.1 / 612.2 / 207.2a / 702.1),
  negative invalid/parameterized parse guards, explicit CR 702.105a trigger wording equivalence,
  and `renderFullOracle` structural `BEq CardDef` round-trips across standalone, inline,
  duplicate, explicit trigger, static global/tribal/temporary/mass grant, Equipment/Aura,
  token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup, keyword-predicate
  (`with` / `without dethrone`), `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.105a core attack-trigger semantics (CR 508.1m / 508.3a):
  - Triggers when attacking a player with strictly the most life OR tied for most life; does NOT
    trigger when the attacked player has less life than another living player (including the
    attacking creature's controller)
  - Uses the stack during Declare Attackers with a priority window before the `+1/+1` counter
    is placed, and resolves before Declare Blockers (affecting Skulk CR 702.118 blocking legality
    and combat damage)
  - Negative life totals (with `cantLoseGame`) compared as signed integers
  - No intervening-if clause (CR 603.4): changing life totals while the trigger is on the stack
    (dropping the attacked player below most life or raising the attacker's controller above them)
    still resolves and places the `+1/+1` counter; raising the attacked player's life after
    attackers are declared does NOT retroactively trigger Dethrone
  - Non-trigger guards: attacking a planeswalker controlled by the player with the most life
    (CR 508.3a / 702.105a), entering tapped and attacking via Myriad (CR 508.4 / 702.116) or
    Sneak (CR 508.4 / 702.190), blocking, idle creatures, and non-battlefield zones (CR 113.6)
  - Non-targeting (CR 115.10a): works through Shroud (CR 702.18a) and Protection (CR 702.16b)
  - Simultaneous attack triggers with Mentor (CR 603.3b / 608.2b / 702.134): stacking Dethrone
    above Mentor fizzles Mentor when Dethrone raises power to match the Mentor; stacking Mentor
    above Dethrone resolves both for two `+1/+1` counters
  - Crewed Vehicle (CR 702.122) retaining its `+1/+1` counter after cleanup (CR 514.2), and
    multiple combat phases in one turn
- Counter rules & mid-stack edge cases:
  - Counter prevention (`cantHaveCountersPutOn`, CR 101.2), CR 616.1 counter replacements
    (*Doubling Season*, *Hardened Scales*, non-commuting interactive ordering `4` vs. `3`),
    CR 122.6 `+1/+1`-counter trigger reaction, and CR 704.5q `+1/+1` / `-1 / -1` counter
    annihilation SBA
  - Mid-stack source changes: CR 113.7a ability loss, CR 506.4 removal from combat, CR 700.7 /
    122.1 becoming noncreature, and mid-stack controller change all still place the `+1/+1`
    counter; destroy, bounce, blink (CR 400.7), and phasing out (CR 702.26b) prevent placement
- CR 702.105b cumulative multiple instances: printed duplicate `Dethrone, dethrone`, dual lords +
  printed + Equipment (4 independent triggers), *Stifle* countering one trigger while the other
  resolves, and double-cast temporary grant with CR 514.2 cleanup expiry
- CR 613 Layers 1a, 3, and 6: clones/copies (CR 707.2), Layer 3 text-change immunity (CR 612.2),
  Layer 6 grants (global & tribal statics, Equipment, Aura, Emblem, tokens, `Max speed —` incl.
  CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup CR 702.165), Layer 6 removals
  (`loseAllAbilities`, selective `loseKeywords`), CR 613.7b timestamps, CR 101.2
  `cantHaveKeywords`, CR 613.8 dependencies, and `"with"`/`"without dethrone"` predicates
  (battlefield & graveyard)
- Face-down Morph masking (CR 708.2 / 708.2a / 708.8): hidden face down, turning face up before
  vs. after Declare Attackers, and Layer 6 grant while face down
- CR 603.2d trigger doubling (permanent & attack-trigger doublers double Dethrone; ETB-only and
  combat-damage-only doublers do not)
- Multiplayer 3-player FFA (distinguishing `mostLife` across all living players from
  `mostLifeAmongOpponents`, tied opponents attacked simultaneously, and CR 800.4a / 104.3a /
  704.5c departed highest-life player exclusion), Two-Headed Giant shared team life totals and
  announced defending-player combat (CR 805.10b via CR 810.7, CR 810.9a), and
  `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def dtMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def dtEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def dtRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def dtCounters (g : Game) (id : ObjectId) (k : CounterKind := .plusOnePlusOne) : Nat :=
  (g.object! id).status.counterCount k

private def dtIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def dtIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- Declare `attackerIds` attacking `defender` (or `pwId?`) and stop immediately in
`Step.declareAttackers` after triggers have been placed on the stack (without resolving them). -/
private def dtDeclareAttackersToStack (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none)
    (each? : Option (Array (Option PlayerId)) := none) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let act : Action :=
    match pwId?, each? with
    | some pwId, _ => .declareAttackers attackerIds (planeswalkers := attackerIds.map (fun _ => some pwId))
    | none, some eachDefs => .declareAttackers attackerIds (each := eachDefs)
    | none, none => .declareAttackers attackerIds (defender := some defender)
  let g2 := mustApply g1 p act
  let rec drainStacking (st : Game) : Nat → Game
    | 0 => st
    | n + 1 =>
      match st.pending with
      | .chooseTriggerToStack _ => drainStacking (applyIdle st) n
      | _ => st
  drainStacking g2 20

/-- Advance through Declare Attackers resolution into Declare Blockers (waiting for blocks). -/
private def dtAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  let gStack := dtDeclareAttackersToStack g attackerIds defender pwId?
  skipToPending (Idle.settle gStack 30) .declareBlockers 40

/-- Pass priority until the stack empties or an interactive `Pending` prompt appears. -/
private def dtResolveToPrompt (g : Game) : Game :=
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
private def dtNextMainOf (g : Game) (p : PlayerId) : Game :=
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

private def dtRaider : CardDef :=
  fromOracle [
    "Throne Raider Test", "{1}{B}", "Creature — Human Rogue", "2/2",
    "Dethrone (Whenever this creature attacks the player with the most life or tied for most life, put a +1/+1 counter on this creature.)"
  ]

private def dtScourge : CardDef :=
  fromOracle [
    "Throne Dragon Test", "{4}{R}{R}", "Creature — Dragon", "5/5",
    "Flying, dethrone"
  ]

private def dtSwiftAssassin : CardDef :=
  fromOracle [
    "Swift Usurper Test", "{2}{B}{R}", "Creature — Human Assassin", "2/2",
    "Flying, haste, dethrone"
  ]

private def dtSkulkDethrone : CardDef :=
  fromOracle [
    "Sneaky Usurper Test", "{1}{U}{B}", "Creature — Human Rogue", "2/2",
    "Skulk, dethrone"
  ]

private def dtDoubleDethrone : CardDef :=
  fromOracle [
    "Twin Usurper Test", "{2}{B}", "Creature — Human Assassin", "2/2",
    "Dethrone, dethrone"
  ]

private def dtExplicitDethrone : CardDef :=
  fromOracle [
    "Explicit Usurper Test", "{1}{B}", "Creature — Human Rogue", "2/2",
    "Whenever this creature attacks the player with the most life or tied for most life, put a +1/+1 counter on this creature."
  ]

private def dtShroudDethrone : CardDef :=
  fromOracle [
    "Veiled Usurper Test", "{2}{U}{B}", "Creature — Human Assassin", "2/2",
    "Shroud, dethrone"
  ]

private def dtProtBlackDethrone : CardDef :=
  fromOracle [
    "Blackward Usurper Test", "{2}{W}{B}", "Creature — Human Knight", "2/2",
    "Protection from black",
    "Dethrone"
  ]

private def dtMyriadDethrone : CardDef :=
  fromOracle [
    "Legion Usurper Test", "{3}{B}", "Creature — Human Soldier", "2/2",
    "Myriad, dethrone"
  ]

private def dtSneakDethrone : CardDef :=
  fromOracle [
    "Shadow Usurper Test", "{3}{B}", "Creature — Human Ninja", "2/2",
    "Sneak {1}{B}",
    "Dethrone"
  ]

private def dtMentorCreature : CardDef :=
  fromOracle [
    "Drillmaster Dethrone Test", "{2}{R}", "Creature — Human Soldier", "3/3",
    "Mentor"
  ]

private def dtVehicleDethrone : CardDef :=
  fromOracle [
    "Regicide Chariot Test", "{3}", "Artifact — Vehicle", "3/3",
    "Dethrone",
    "Crew 1"
  ]

private def dtMorphDethrone : CardDef :=
  fromOracle [
    "Masked Usurper Test", "{2}{B}", "Creature — Human Rogue", "2/2",
    "Dethrone",
    "Morph {1}"
  ]

private def dtVanilla22 : CardDef :=
  fromOracle ["Vanilla Bear Dethrone Test", "{1}{G}", "Creature — Bear", "2/2"]

private def dtVanilla33 : CardDef :=
  fromOracle ["Vanilla Centaur Dethrone Test", "{2}{G}", "Creature — Centaur", "3/3"]

private def dtVanillaVampire : CardDef :=
  fromOracle ["Vampire Squire Dethrone Test", "{1}{B}", "Creature — Vampire", "2/2"]

private def dtMarchesaLord : CardDef :=
  fromOracle [
    "Rose Throne Test", "{2}{U}{B}{R}", "Enchantment",
    "Creatures you control have dethrone."
  ]

private def dtTribalLord : CardDef :=
  fromOracle [
    "Vampire Court Test", "{2}{B}", "Enchantment",
    "Vampire creatures you control have dethrone."
  ]

private def dtEquipment : CardDef :=
  fromOracle [
    "Regicide Blade Test", "{2}", "Artifact — Equipment",
    "Equipped creature has dethrone.",
    "Equip {1}"
  ]

private def dtAura : CardDef :=
  fromOracle [
    "Crown Ambition Test", "{1}{B}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has dethrone."
  ]

private def dtTempGrant : CardDef :=
  fromOracle [
    "Usurper's Surge Test", "{B}", "Instant",
    "Target creature gains dethrone until end of turn."
  ]

private def dtMassGrant : CardDef :=
  fromOracle [
    "Palace Coup Test", "{1}{B}", "Instant",
    "Creatures you control gain dethrone until end of turn."
  ]

private def dtTokenMaker : CardDef :=
  fromOracle [
    "Summon Assassin Test", "{1}{B}", "Sorcery",
    "Create a 1/1 black Assassin creature token with dethrone."
  ]

private def dtMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Usurper Test", "{2}{B}", "Creature — Human Pilot", "2/2",
    "Max speed — Dethrone"
  ]

private def dtSolvedCase : CardDef :=
  fromOracle [
    "Case of the Usurped Crown Test", "{1}{B}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have dethrone."
  ]

private def dtInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Usurper Test", "{2}{B}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Harnessed Usurper Test.",
    "∞ — Dethrone"
  ]

private def dtBackupCard : CardDef :=
  fromOracle [
    "Court Instructor Test", "{3}{B}", "Creature — Human Advisor", "2/2",
    "Backup 1",
    "Dethrone"
  ]

private def dtPredicateBuff : CardDef :=
  fromOracle [
    "Usurper's Hall Test", "{2}{B}", "Enchantment",
    "Creatures with dethrone get +1/+1."
  ]

private def dtPredicateDepFlying : CardDef :=
  fromOracle [
    "Winged Coup Test", "{2}{U}", "Enchantment",
    "Creatures with dethrone have flying."
  ]

private def dtWithoutCantBlock : CardDef :=
  fromOracle [
    "Throne Gate Test", "{2}{B}", "Enchantment",
    "Creatures without dethrone can't block."
  ]

private def dtLoseDethrone : CardDef :=
  fromOracle [
    "Pacify Ambition Test", "{W}", "Instant",
    "Target creature loses dethrone until end of turn."
  ]

private def dtCantHaveDethrone : CardDef :=
  fromOracle [
    "Royal Edict Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have dethrone."
  ]

private def dtClone : CardDef :=
  fromOracle [
    "Usurper Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Usurper Clone Test enter as a copy of any creature on the battlefield."
  ]

private def dtBolt : CardDef :=
  fromOracle [
    "Bolt Dethrone Test", "{R}", "Instant",
    "Bolt Dethrone Test deals 3 damage to any target."
  ]

private def dtHeal : CardDef :=
  fromOracle [
    "Salve Dethrone Test", "{W}", "Instant",
    "Target player gains 5 life."
  ]

private def dtStifle : CardDef :=
  fromOracle [
    "Stifle Dethrone Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def dtMurder : CardDef :=
  fromOracle [
    "Murder Dethrone Test", "{1}{B}", "Instant",
    "Destroy target creature."
  ]

private def dtBounce : CardDef :=
  fromOracle [
    "Unsummon Dethrone Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def dtBlink : CardDef :=
  fromOracle [
    "Blink Dethrone Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def dtPhaseOut : CardDef :=
  fromOracle [
    "Phase Out Dethrone Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def dtSteal : CardDef :=
  fromOracle [
    "Steal Dethrone Test", "{2}{U}", "Instant",
    "Gain control of target creature until end of turn."
  ]

private def dtRemoveFromCombat : CardDef :=
  fromOracle [
    "Recon Dethrone Test", "{W}", "Instant",
    "Remove target attacking creature from combat."
  ]

private def dtExtraCombat : CardDef :=
  fromOracle [
    "Relentless Throne Test", "{3}{R}", "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def dtTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Dethrone", "{2}{W}", "Legendary Planeswalker — Tamiyo", "4",
    "+1: You gain 1 life."
  ]

private def dtPlatinumAngel : CardDef :=
  fromOracle [
    "Platinum Angel Dethrone Test", "{7}", "Artifact Creature — Angel", "4/4",
    "Flying",
    "You can't lose the game and your opponents can't win the game."
  ]

private def dtHardenedScales : CardDef :=
  fromOracle [
    "Hardened Scales Dethrone Test", "{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

private def dtDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Dethrone Test", "{4}{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on it instead."
  ]

private def dtNoCountersAura : CardDef :=
  fromOracle [
    "Solemn Seal Dethrone Test", "{1}{U}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't become untapped and can't have counters put on it."
  ]

private def dtCounterWatcher : CardDef :=
  fromOracle [
    "Counter Scribe Dethrone Test", "{1}{W}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature you control, you gain 1 life."
  ]

private def dtPermanentDoubler : CardDef :=
  fromOracle [
    "Rogue Echo Dethrone Test", "{3}{B}", "Enchantment",
    "If a triggered ability of a Rogue you control triggers, that ability triggers an additional time."
  ]

private def dtAttackDoubler : CardDef :=
  fromOracle [
    "Isshin Echo Dethrone Test", "{2}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def dtEtbDoubler : CardDef :=
  fromOracle [
    "Panharmonicon Dethrone Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def dtCombatDamageDoubler : CardDef := {
  name := "Combat Damage Echo Dethrone Test"
  types := #[.enchantment]
  staticAbilities := #[
    .ruleModifying none (.trigger (.extraTrigger
      { zones := .battlefield, pred := .controlledBy .you } 1
      (some (.dealtDamage true false))))]
}

-- 1a. Structural AST, `MechanicKeyword.dethrone`, `PlayerPred.mostLife`, expansion, TextChange,
-- negative parse guards, and `renderFullOracle` structural `BEq CardDef` round-trips
#guard
  let kw := Keyword.dethrone
  let tag := KeywordTag.simple (.mechanic .dethrone)
  let exp := KeywordAbility.expand kw
  let tc : Array TextChange := #[.replaceCreatureType .rogue .goblin, .replaceColorWord .black .green]
  -- Keyword & tag metadata
  MechanicKeyword.dethrone.oracleName == "dethrone" &&
  MechanicKeyword.ofName? "dethrone" == some .dethrone &&
  SimpleKeyword.ofName? "Dethrone" == some (.mechanic .dethrone) &&
  KeywordAbility.ofSimpleName? "dethrone" == some kw &&
  KeywordTag.ofOracle? "dethrone" == some tag &&
  kw.isCumulative &&
  KeywordAbility.hasDethrone #[kw] &&
  !KeywordAbility.hasDethrone #[Keyword.flying] &&
  kw.matchesTag tag &&
  !kw.matchesTag (.simple .flying) &&
  kw.displayOrder < (KeywordAbility.ward {}).displayOrder &&
  HasTextChange.applyTextChanges tc kw == kw &&
  -- Exact CR 702.105a expansion
  exp.triggeredAbilities.size == 1 &&
  exp.staticAbilities.isEmpty &&
  exp.activatedAbilities.isEmpty &&
  exp.specialActions.isEmpty &&
  exp.additionalCosts.isEmpty &&
  exp.alternativeCosts.isEmpty &&
  exp.spellInstructions.isEmpty &&
  exp.triggeredAbilities[0]!.word == .whenever &&
  exp.triggeredAbilities[0]!.pattern ==
    .attacks (.sameAs .this) (.player { relation := .anyPlayer, pred := .mostLife }) &&
  exp.triggeredAbilities[0]!.interveningIf?.isNone &&
  exp.triggeredAbilities[0]!.activeZones == #[.battlefield] &&
  exp.triggeredAbilities[0]!.effect.targets.slots.isEmpty &&
  exp.triggeredAbilities[0]!.effect.body ==
    .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this) &&
  -- Explicit CR 702.105a trigger parses to the exact same `TriggeredAbility` as `Keyword.dethrone`!
  dtExplicitDethrone.triggeredAbilities == exp.triggeredAbilities &&
  -- Printed keyword arrays
  dtRaider.keywords == #[Keyword.dethrone] &&
  dtScourge.keywords == #[Keyword.flying, Keyword.dethrone] &&
  dtSwiftAssassin.keywords == #[Keyword.flying, Keyword.haste, Keyword.dethrone] &&
  dtDoubleDethrone.keywords == #[Keyword.dethrone, Keyword.dethrone] &&
  -- Negative parse guards: Dethrone is parameter-free (CR 702.105a)
  dtIsErr (parseOracleCard "Bad Dethrone 1\n{1}{B}\nCreature — Rogue\n2/2\nDethrone 1") &&
  dtIsErr (parseOracleCard "Bad Dethrone 2\n{1}{B}\nCreature — Rogue\n2/2\nDethrone 2") &&
  dtIsErr (parseOracleCard "Bad Dethrone Cost\n{1}{B}\nCreature — Rogue\n2/2\nDethrone {1}") &&
  dtIsErr (parseOracleCard "Bad Dethrone Dash\n{1}{B}\nCreature — Rogue\n2/2\nDethrone—{B}") &&
  -- Full-card `renderFullOracle` -> `parseOracleCard` structural `BEq CardDef` round-trips
  #[dtRaider, dtScourge, dtSwiftAssassin, dtSkulkDethrone, dtDoubleDethrone, dtExplicitDethrone,
    dtShroudDethrone, dtProtBlackDethrone, dtMyriadDethrone, dtSneakDethrone, dtVehicleDethrone,
    dtMorphDethrone, dtMarchesaLord, dtTribalLord, dtEquipment, dtAura, dtTempGrant, dtMassGrant,
    dtTokenMaker, dtMaxSpeedCard, dtSolvedCase, dtInfinityCard, dtBackupCard, dtPredicateBuff,
    dtPredicateDepFlying, dtWithoutCantBlock, dtLoseDethrone, dtCantHaveDethrone].all dtRoundtripOk

/-! ### 2. Core CR 702.105a Attack Trigger Semantics & Life-Total Comparisons -/

-- 2a. Strict most life, tied for most life, strictly less life, signed negative life totals,
-- priority window on stack before placement, and pre-blocker P/T update
#guard
  -- (i) Defending player strictly has the most life (P0=15 vs P1=20) -> triggers in Declare Attackers,
  -- stays 2/2 while trigger is on stack, becomes 3/3 before Declare Blockers, deals 3 unblocked combat damage!
  let gStrict0 := (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩).setLifeTotal ⟨0⟩ 15
  let rStrict := (namedPermanent gStrict0 "Throne Raider Test").id
  let gStrictStack := dtDeclareAttackersToStack gStrict0 #[rStrict]
  let gStrictRes := Idle.settle gStrictStack 20
  let gStrictBlk := skipToPending gStrictRes .declareBlockers 40
  let gStrictPost := skipTo (mustApply gStrictBlk ⟨1⟩ (.declareBlockers #[])) .postcombatMain 40
  let strictOk :=
    gStrictStack.step == .declareAttackers &&
    gStrictStack.stack.size == 1 &&
    dtCounters gStrictStack rStrict == 0 &&
    gStrictStack.power (gStrictStack.object! rStrict) == 2 &&
    dtCounters gStrictRes rStrict == 1 &&
    gStrictRes.power (gStrictRes.object! rStrict) == 3 &&
    gStrictRes.toughness (gStrictRes.object! rStrict) == 3 &&
    gStrictBlk.power (gStrictBlk.object! rStrict) == 3 &&
    (gStrictPost.player ⟨1⟩).life == 17
  -- (ii) Tied for most life (P0=20 vs P1=20) -> triggers -> becomes 3/3!
  let gTie0 := addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩
  let rTie := (namedPermanent gTie0 "Throne Raider Test").id
  let gTieStack := dtDeclareAttackersToStack gTie0 #[rTie]
  let gTieRes := Idle.settle gTieStack 20
  let tieOk :=
    gTieStack.stack.size == 1 &&
    dtCounters gTieRes rTie == 1 &&
    gTieRes.power (gTieRes.object! rTie) == 3
  -- (iii) Defending player has strictly less life (P0=21 vs P1=20) -> does NOT trigger!
  let gLess0 := (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩).setLifeTotal ⟨0⟩ 21
  let rLess := (namedPermanent gLess0 "Throne Raider Test").id
  let gLessStack := dtDeclareAttackersToStack gLess0 #[rLess]
  let lessOk :=
    gLessStack.stack.isEmpty &&
    dtCounters gLessStack rLess == 0 &&
    gLessStack.power (gLessStack.object! rLess) == 2
  -- (iv) Signed negative life totals with Platinum Angel (`cantLoseGame`):
  -- (-5 vs -2) triggers; (-3 vs -3) triggers; (-2 vs -5) does NOT trigger!
  let gNegBase := addPermanent (addPermanent (addPermanent dtMain dtPlatinumAngel ⟨0⟩ ⟨0⟩) dtPlatinumAngel ⟨1⟩ ⟨1⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rNeg := (namedPermanent gNegBase "Throne Raider Test").id
  let gNegWin := (gNegBase.setLifeTotal ⟨0⟩ (-5)).setLifeTotal ⟨1⟩ (-2)
  let gNegTie := (gNegBase.setLifeTotal ⟨0⟩ (-3)).setLifeTotal ⟨1⟩ (-3)
  let gNegLose := (gNegBase.setLifeTotal ⟨0⟩ (-2)).setLifeTotal ⟨1⟩ (-5)
  let negOk :=
    (dtDeclareAttackersToStack gNegWin #[rNeg]).stack.size == 1 &&
    dtCounters (Idle.settle (dtDeclareAttackersToStack gNegWin #[rNeg]) 20) rNeg == 1 &&
    (dtDeclareAttackersToStack gNegTie #[rNeg]).stack.size == 1 &&
    dtCounters (Idle.settle (dtDeclareAttackersToStack gNegTie #[rNeg]) 20) rNeg == 1 &&
    (dtDeclareAttackersToStack gNegLose #[rNeg]).stack.isEmpty
  -- (v) Explicit CR 702.105a trigger text matches `Dethrone` on tied/strict/less life!
  let gExp0 := addPermanent dtMain dtExplicitDethrone ⟨0⟩ ⟨0⟩
  let rExp := (namedPermanent gExp0 "Explicit Usurper Test").id
  let explicitOk :=
    dtCounters (Idle.settle (dtDeclareAttackersToStack gExp0 #[rExp]) 20) rExp == 1 &&
    (dtDeclareAttackersToStack (gExp0.setLifeTotal ⟨0⟩ 25) #[rExp]).stack.isEmpty
  strictOk && tieOk && lessOk && negOk && explicitOk

-- 2b. No intervening-if clause (CR 603.4 / 702.105a): life-total changes on the stack do NOT
-- stop resolution, and post-declaration life gain does NOT retroactively trigger Dethrone
#guard
  -- (i) Tied 20/20 -> Dethrone triggers -> P0 Bolts P1 down to 17 (< 20) in response -> Dethrone STILL resolves!
  let gBolt0 := addToHand (dtEveryColor (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) dtBolt ⟨0⟩
  let rBolt := (namedPermanent gBolt0 "Throne Raider Test").id
  let boltId := (handCardNamed gBolt0 ⟨0⟩ "Bolt Dethrone Test").id
  let gBoltStack := dtEveryColor (dtDeclareAttackersToStack gBolt0 #[rBolt]) ⟨0⟩ 4
  let gBoltAfter := Idle.settle (mustApply (mustApply (mustApply gBoltStack ⟨0⟩ (.cast boltId)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let boltWhileOnStackOk :=
    (gBoltAfter.player ⟨1⟩).life == 17 &&
    dtCounters gBoltAfter rBolt == 1
  -- (ii) Tied 20/20 -> Dethrone triggers -> P0 heals self to 25 (> 20) in response -> Dethrone STILL resolves!
  let gHeal0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtHeal ⟨0⟩
  let rHeal := (namedPermanent gHeal0 "Throne Raider Test").id
  let healId := (handCardNamed gHeal0 ⟨0⟩ "Salve Dethrone Test").id
  let gHealStack := dtEveryColor (dtDeclareAttackersToStack gHeal0 #[rHeal]) ⟨0⟩ 4
  let gHealAfter := Idle.settle (mustApply (mustApply (mustApply gHealStack ⟨0⟩ (.cast healId)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 30
  let healWhileOnStackOk :=
    (gHealAfter.player ⟨0⟩).life == 25 &&
    dtCounters gHealAfter rHeal == 1
  -- (iii) P0=23 vs P1=20 -> does NOT trigger -> P0 heals P1 to 25 in Declare Attackers priority ->
  -- does NOT retroactively trigger Dethrone!
  let gRetro0 := (addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtHeal ⟨0⟩).setLifeTotal ⟨0⟩ 23
  let rRetro := (namedPermanent gRetro0 "Throne Raider Test").id
  let retroHeal := (handCardNamed gRetro0 ⟨0⟩ "Salve Dethrone Test").id
  let gRetroDecl := dtEveryColor (dtDeclareAttackersToStack gRetro0 #[rRetro]) ⟨0⟩ 4
  let gRetroAfter := Idle.settle (mustApply (mustApply (mustApply gRetroDecl ⟨0⟩ (.cast retroHeal)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let noRetroOk :=
    gRetroDecl.stack.isEmpty &&
    (gRetroAfter.player ⟨1⟩).life == 25 &&
    dtCounters gRetroAfter rRetro == 0
  boltWhileOnStackOk && healWhileOnStackOk && noRetroOk

-- 2c. Non-trigger guards: planeswalker attack (CR 508.3a / 702.105a), entering attacking via
-- Myriad (CR 508.4 / 702.116) & Sneak (CR 508.4 / 702.190), blocking, idle, and non-battlefield zones (CR 113.6)
#guard
  -- (i) Attacking a planeswalker controlled by the player with the most life (P0=15 vs P1=20) -> NO trigger!
  -- Also test declaring TWO Dethrone creatures simultaneously: one at P1 (triggers) and one at P1's
  -- planeswalker (does NOT trigger)!
  let gPw0 := (addPermanent (FraRulingTests.enterPermanent dtMain dtTestPlaneswalker ⟨1⟩) dtRaider ⟨0⟩ ⟨0⟩).setLifeTotal ⟨0⟩ 15
  let rPw := (namedPermanent gPw0 "Throne Raider Test").id
  let pwId := (namedPermanent gPw0 "Test Walker Dethrone").id
  let gPwStack := dtDeclareAttackersToStack gPw0 #[rPw] (pwId? := some pwId)
  let gPwSplit0 := addPermanent gPw0 dtScourge ⟨0⟩ ⟨0⟩
  let scPw := (namedPermanent gPwSplit0 "Throne Dragon Test").id
  let gPwSplitAtk := mustApply (skipToPending gPwSplit0 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[rPw, scPw] (defender := some ⟨1⟩) (planeswalkers := #[none, some pwId]))
  let gPwSplitRes := Idle.settle gPwSplitAtk 20
  let pwNoTrigOk :=
    gPwStack.stack.isEmpty && dtCounters gPwStack rPw == 0 &&
    dtCounters gPwSplitRes rPw == 1 && dtCounters gPwSplitRes scPw == 0
  -- (ii) Myriad in 3-player FFA: P0=15, P1=20, P2=20. Original `Legion Usurper Test` declared
  -- attacking P1 triggers BOTH Dethrone and Myriad, while the Myriad token entering tapped and
  -- attacking P2 (who also has the most life, 20!) NEVER triggers Dethrone (CR 508.4)!
  let gMyr0 := skipTo miniThreePlayer .precombatMain 40
  let apM := gMyr0.activePlayer
  let oppsM := gMyr0.livingOpponents apM
  let oppM1 := oppsM[0]!.id
  let oppM2 := oppsM[1]!.id
  let gMyr1 := (addPermanent gMyr0 dtMyriadDethrone apM apM).setLifeTotal apM 15
  let myrOrig := (namedPermanent gMyr1 "Legion Usurper Test").id
  let gMyrAtk := dtDeclareAttackersToStack gMyr1 #[myrOrig] (defender := oppM1)
  let gMyrBlk := skipToPending (Idle.settle gMyrAtk 40) .declareBlockers 40
  let myrToks := gMyrBlk.battlefield.filter (fun o => o.printed.isToken && gMyrBlk.name o == "Legion Usurper Test")
  let myriadOk :=
    dtCounters gMyrBlk myrOrig == 1 &&
    myrToks.size == 1 &&
    myrToks.all (fun t => t.status.attacking && t.status.attackingTarget == some (.player oppM2) &&
      dtCounters gMyrBlk t.id == 0)
  -- (iii) Sneak (CR 702.190 / 508.4): returning an unblocked attacker in Declare Blockers to put
  -- `Shadow Usurper Test` onto the battlefield tapped and attacking P1 (20 vs 15) -> NO Dethrone trigger!
  let gSnk0 := (addToHand (dtEveryColor (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) dtSneakDethrone ⟨0⟩).setLifeTotal ⟨0⟩ 15
  let snkBear := (namedPermanent gSnk0 "Vanilla Bear Dethrone Test").id
  let snkCard := (handCardNamed gSnk0 ⟨0⟩ "Shadow Usurper Test").id
  let gSnkUnb := dtEveryColor (mustApply (dtAttackIntoBlockers gSnk0 #[snkBear]) ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 4
  let gSnkRes := Idle.settle (mustApply (mustApply gSnkUnb ⟨0⟩ (.castWithSneak snkCard snkBear)) ⟨0⟩ .pay) 30
  let snkObj? := gSnkRes.battlefield.find? (fun o => gSnkRes.name o == "Shadow Usurper Test")
  let sneakOk :=
    snkObj?.any (fun o => dtCounters gSnkRes o.id == 0)
  -- (iv) Blocking with a Dethrone creature & idle Dethrone creature -> NO trigger!
  let gBlk0 := addPermanent (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩) dtRaider ⟨1⟩ ⟨1⟩
  let blkAtk := (namedPermanent gBlk0 "Vanilla Bear Dethrone Test").id
  let blkDef := (namedPermanent gBlk0 "Throne Raider Test").id
  let gBlkAfter := Idle.settle (mustApply (dtAttackIntoBlockers gBlk0 #[blkAtk]) ⟨1⟩ (.declareBlockers #[(blkDef, blkAtk)])) 20
  let blockingNoTrigOk := dtCounters gBlkAfter blkDef == 0
  let gIdle0 := addPermanent (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let idleAtk := (namedPermanent gIdle0 "Vanilla Bear Dethrone Test").id
  let idleDeth := (namedPermanent gIdle0 "Throne Raider Test").id
  let gIdleStack := dtDeclareAttackersToStack gIdle0 #[idleAtk]
  let idleNoTrigOk := gIdleStack.stack.isEmpty && dtCounters gIdleStack idleDeth == 0
  -- (v) Non-battlefield zones (hand, graveyard, exile): attacking with a Vanilla Bear never triggers
  -- off-battlefield Dethrone cards (CR 113.6)
  let gZone0 := insertObject (insertObject (addToHand (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩)
    dtRaider ⟨0⟩ (.graveyard ⟨0⟩)) dtRaider ⟨0⟩ .exile
  let zAtk := (namedPermanent gZone0 "Vanilla Bear Dethrone Test").id
  let nonBfNoTrigOk := (dtDeclareAttackersToStack gZone0 #[zAtk]).stack.isEmpty
  pwNoTrigOk && myriadOk && sneakOk && blockingNoTrigOk && idleNoTrigOk && nonBfNoTrigOk

-- 2d. Combat timing & interactions: Skulk (CR 702.118), Mentor + Dethrone simultaneous trigger
-- ordering (CR 603.3b / 608.2b / 702.134), non-targeting through Shroud & Protection (CR 115.10a),
-- crewed Vehicle (CR 702.122), and extra combat phases
#guard
  -- (i) Skulk (CR 702.118): 2/2 `Skulk, dethrone` attacks P1 (20 vs 20) -> Dethrone resolves in
  -- Declare Attackers raising power from 2 to 3 -> 3/3 blocker CAN block it!
  -- Contrast: when P0=25 > P1=20, Dethrone does NOT trigger -> stays 2/2 -> 3/3 CANNOT block it!
  let gSk0 := addPermanent (addPermanent dtMain dtSkulkDethrone ⟨0⟩ ⟨0⟩) dtVanilla33 ⟨1⟩ ⟨1⟩
  let skAtk := (namedPermanent gSk0 "Sneaky Usurper Test").id
  let skBlk := (namedPermanent gSk0 "Vanilla Centaur Dethrone Test").id
  let gSkTriggered := dtAttackIntoBlockers gSk0 #[skAtk]
  let gSkNotTrig := dtAttackIntoBlockers (gSk0.setLifeTotal ⟨0⟩ 25) #[skAtk]
  let skulkOk :=
    gSkTriggered.power (gSkTriggered.object! skAtk) == 3 &&
    gSkTriggered.canBlock (gSkTriggered.object! skBlk) (gSkTriggered.object! skAtk) &&
    dtIsOk (gSkTriggered.declareBlockers ⟨1⟩ #[(skBlk, skAtk)]) &&
    gSkNotTrig.power (gSkNotTrig.object! skAtk) == 2 &&
    !gSkNotTrig.canBlock (gSkNotTrig.object! skBlk) (gSkNotTrig.object! skAtk) &&
    dtIsErr (gSkNotTrig.declareBlockers ⟨1⟩ #[(skBlk, skAtk)])
  -- (ii) Mentor + Dethrone simultaneous attack triggers (CR 603.3b / 608.2b / 702.134):
  -- 3/3 Mentor + 2/2 Dethrone both attack P1 (tied 20/20). Both trigger!
  let gMn0 := addPermanent (addPermanent dtMain dtMentorCreature ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let mnId := (namedPermanent gMn0 "Drillmaster Dethrone Test").id
  let dtId := (namedPermanent gMn0 "Throne Raider Test").id
  let gMnDecl := mustApply (skipToPending gMn0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[mnId, dtId] (defender := some ⟨1⟩))
  -- Inspect trigger queue: pick which trigger goes on the stack first (bottom of stack).
  let (dethIdx, mentIdx) : Nat × Nat :=
    match gMnDecl.waitingTriggers.toList.zipIdx.find? (fun (t, _) => t.source.id == dtId),
          gMnDecl.waitingTriggers.toList.zipIdx.find? (fun (t, _) => t.source.id == mnId) with
    | some (_, di), some (_, mi) => (di, mi)
    | _, _ => (0, 1)
  -- Order A: Mentor on bottom (put first), Dethrone on top (resolves FIRST -> 3/3 -> Mentor fizzles -> 1 counter!)
  let gOrdA1 := mustApply gMnDecl ⟨0⟩ (.stackTriggers #[mentIdx, dethIdx])
  let gOrdA2 :=
    match gOrdA1.pending with
    | .chooseTargets p => mustApply gOrdA1 p (.target (.permanent dtId))
    | _ => gOrdA1
  let gOrdARes := Idle.settle gOrdA2 30
  -- Order B: Dethrone on bottom (put first), Mentor on top (resolves FIRST -> 3/3 -> Dethrone resolves -> 2 counters = 4/4!)
  let gOrdB1 := mustApply gMnDecl ⟨0⟩ (.stackTriggers #[dethIdx, mentIdx])
  let gOrdB2 :=
    match gOrdB1.pending with
    | .chooseTargets p => mustApply gOrdB1 p (.target (.permanent dtId))
    | _ => gOrdB1
  let gOrdBRes := Idle.settle gOrdB2 30
  let mentorOrderOk :=
    gMnDecl.waitingTriggers.size == 2 &&
    dtCounters gOrdARes dtId == 1 && gOrdARes.power (gOrdARes.object! dtId) == 3 &&
    dtCounters gOrdBRes dtId == 2 && gOrdBRes.power (gOrdBRes.object! dtId) == 4
  -- (iii) Non-targeting (CR 115.10a): works through Shroud (CR 702.18a) AND Protection from black (CR 702.16b)!
  let gSh0 := addPermanent dtMain dtShroudDethrone ⟨0⟩ ⟨0⟩
  let shId := (namedPermanent gSh0 "Veiled Usurper Test").id
  let gShRes := Idle.settle (dtDeclareAttackersToStack gSh0 #[shId]) 20
  let gPr0 := addPermanent dtMain dtProtBlackDethrone ⟨0⟩ ⟨0⟩
  let prId := (namedPermanent gPr0 "Blackward Usurper Test").id
  let gPrRes := Idle.settle (dtDeclareAttackersToStack gPr0 #[prId]) 20
  let nonTargetOk := dtCounters gShRes shId == 1 && dtCounters gPrRes prId == 1
  -- (iv) Crewed Vehicle with Dethrone triggers and retains its `+1/+1` counter past cleanup (CR 514.2)!
  let gVh0 := addPermanent (addPermanent dtMain dtVehicleDethrone ⟨0⟩ ⟨0⟩) dtVanilla22 ⟨0⟩ ⟨0⟩
  let vhId := (namedPermanent gVh0 "Regicide Chariot Test").id
  let crewId := (namedPermanent gVh0 "Vanilla Bear Dethrone Test").id
  let gVhCrew1 := Idle.settle (mustApply (mustApply gVh0 ⟨0⟩ (.activate vhId 0)) ⟨0⟩ (.choosePermanents #[crewId])) 20
  let gVhRes := Idle.settle (dtDeclareAttackersToStack gVhCrew1 #[vhId]) 20
  let gVhNext := dtNextMainOf gVhRes ⟨1⟩
  let vehicleOk :=
    dtCounters gVhRes vhId == 1 &&
    gVhRes.power (gVhRes.object! vhId) == 4 &&
    !gVhNext.isCreature (gVhNext.object! vhId) &&
    dtCounters gVhNext vhId == 1
  -- (v) Extra combat phases: P0=15 vs P1=20 -> 2/2 Dethrone attacks in Combat 1 -> becomes 3/3,
  -- deals 3 damage (P1=17 still > P0=15!) -> Extra Combat -> attacks in Combat 2 -> becomes 4/4!
  -- Contrast when P0=20 vs P1=20: Combat 1 deals 3 (P1=17 < P0=20) -> Combat 2 does NOT trigger!
  let gEc0 := (addToHand (dtEveryColor (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) dtExtraCombat ⟨0⟩).setLifeTotal ⟨0⟩ 15
  let ecId := (namedPermanent gEc0 "Throne Raider Test").id
  let ecSpell := (handCardNamed gEc0 ⟨0⟩ "Relentless Throne Test").id
  let gEcC1 := skipTo (mustApply (dtAttackIntoBlockers gEc0 #[ecId]) ⟨1⟩ (.declareBlockers #[])) .postcombatMain 40
  let gEcExtra := Idle.settle (mustApply (mustApply (dtEveryColor gEcC1 ⟨0⟩ 6) ⟨0⟩ (.cast ecSpell)) ⟨0⟩ .pay) 30
  let gEcC2 := Idle.settle (dtDeclareAttackersToStack gEcExtra #[ecId]) 30
  let gEcTie0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtExtraCombat ⟨0⟩
  let ecTieId := (namedPermanent gEcTie0 "Throne Raider Test").id
  let ecTieSpell := (handCardNamed gEcTie0 ⟨0⟩ "Relentless Throne Test").id
  let gEcTieC1 := skipTo (mustApply (dtAttackIntoBlockers gEcTie0 #[ecTieId]) ⟨1⟩ (.declareBlockers #[])) .postcombatMain 40
  let gEcTieExtra := Idle.settle (mustApply (mustApply (dtEveryColor gEcTieC1 ⟨0⟩ 6) ⟨0⟩ (.cast ecTieSpell)) ⟨0⟩ .pay) 30
  let gEcTieC2Stack := dtDeclareAttackersToStack gEcTieExtra #[ecTieId]
  let extraCombatOk :=
    (gEcC1.player ⟨1⟩).life == 17 &&
    dtCounters gEcC1 ecId == 1 &&
    dtCounters gEcC2 ecId == 2 &&
    (gEcTieC1.player ⟨1⟩).life == 17 &&
    gEcTieC2Stack.stack.isEmpty &&
    dtCounters gEcTieC2Stack ecTieId == 1
  skulkOk && mentorOrderOk && nonTargetOk && vehicleOk && extraCombatOk

/-! ### 3. Counter Rules & Mid-Stack Edge Cases -/

-- 3a. `cantHaveCountersPutOn` (CR 101.2), CR 616.1 counter replacements (*Doubling Season*,
-- *Hardened Scales*, non-commuting interactive choice `4` vs. `3`), CR 122.6 counter trigger,
-- and CR 704.5q `+1/+1` / `-1/-1` counter annihilation
#guard
  -- (i) `cantHaveCountersPutOn` (CR 101.2): trigger fires and resolves, 0 counters placed
  let gNoC0 := addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩
  let rNoC := (namedPermanent gNoC0 "Throne Raider Test").id
  let gNoC1 := addAttachedAura gNoC0 dtNoCountersAura (gNoC0.object! rNoC) ⟨1⟩ ⟨1⟩
  let gNoCStack := dtDeclareAttackersToStack gNoC1 #[rNoC]
  let gNoCRes := Idle.settle gNoCStack 20
  let cantPutOk := gNoCStack.stack.size == 1 && dtCounters gNoCRes rNoC == 0
  -- (ii) *Doubling Season* doubles 1 -> 2; *Hardened Scales* adds +1 -> 2
  let gDs0 := addPermanent (addPermanent dtMain dtDoublingSeason ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rDs := (namedPermanent gDs0 "Throne Raider Test").id
  let gDsRes := Idle.settle (dtDeclareAttackersToStack gDs0 #[rDs]) 20
  let gHs0 := addPermanent (addPermanent dtMain dtHardenedScales ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rHs := (namedPermanent gHs0 "Throne Raider Test").id
  let gHsRes := Idle.settle (dtDeclareAttackersToStack gHs0 #[rHs]) 20
  let singleReplOk := dtCounters gDsRes rDs == 2 && dtCounters gHsRes rHs == 2
  -- (iii) Non-commuting CR 616.1 choice: *Hardened Scales* + *Doubling Season* -> 4 vs. 3 counters!
  let gBoth0 := addPermanent (addPermanent (addPermanent dtMain dtHardenedScales ⟨0⟩ ⟨0⟩) dtDoublingSeason ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rBoth := (namedPermanent gBoth0 "Throne Raider Test").id
  let gBothPrompt := dtResolveToPrompt (dtDeclareAttackersToStack gBoth0 #[rBoth])
  let bothOrderOk :=
    match gBothPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (·.kind == .extraPlusOneCounter), choices.find? (·.kind == .multiplyCountersPut) with
      | some scId, some dbId =>
        let g4 := Idle.settle (mustApply gBothPrompt p (.chooseReplacement scId)) 20
        let g3 := Idle.settle (mustApply gBothPrompt p (.chooseReplacement dbId)) 20
        dtCounters g4 rBoth == 4 && dtCounters g3 rBoth == 3
      | _, _ => false
    | _ => false
  -- (iv) CR 122.6 counter-placement trigger reacts to Dethrone
  let gCw0 := addPermanent (addPermanent dtMain dtCounterWatcher ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rCw := (namedPermanent gCw0 "Throne Raider Test").id
  let gCwRes := Idle.settle (dtDeclareAttackersToStack gCw0 #[rCw]) 30
  let counterWatcherOk := dtCounters gCwRes rCw == 1 && (gCwRes.player ⟨0⟩).life == 21
  -- (v) CR 704.5q `+1/+1` and `-1/-1` counter annihilation SBA
  let gAnn0 := addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩
  let rAnn := (namedPermanent gAnn0 "Throne Raider Test").id
  let gAnn1 := gAnn0.recordPutCounters rAnn .minusOneMinusOne 1 (byPlayer := some ⟨1⟩)
  let gAnnRes := Idle.settle (dtDeclareAttackersToStack gAnn1 #[rAnn]) 20
  let annihilateOk :=
    dtCounters gAnn1 rAnn .minusOneMinusOne == 1 &&
    dtCounters gAnnRes rAnn .plusOnePlusOne == 0 &&
    dtCounters gAnnRes rAnn .minusOneMinusOne == 0 &&
    gAnnRes.power (gAnnRes.object! rAnn) == 2
  cantPutOk && singleReplOk && bothOrderOk && counterWatcherOk && annihilateOk

-- 3b. Mid-stack source changes: CR 113.7a ability loss, CR 506.4 removal from combat,
-- CR 700.7 / 122.1 becoming noncreature, mid-stack controller change, destroy, bounce,
-- blink (CR 400.7), and phasing out (CR 702.26b)
#guard
  -- (i) CR 113.7a ability loss while trigger is on stack -> STILL places `+1/+1` counter!
  let gLa0 := addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩
  let rLa := (namedPermanent gLa0 "Throne Raider Test").id
  let gLaStack := (dtDeclareAttackersToStack gLa0 #[rLa]).createEffect
    (.layered (.objects #[rLa]) (.abilities {} .all) .untilEndOfTurn)
  let gLaRes := Idle.settle gLaStack 20
  let loseAllMidOk := dtCounters gLaRes rLa == 1
  -- (ii) CR 506.4 removed from combat while trigger is on stack -> STILL places `+1/+1` counter!
  let gRf0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtRemoveFromCombat ⟨0⟩
  let rRf := (namedPermanent gRf0 "Throne Raider Test").id
  let rfSpell := (handCardNamed gRf0 ⟨0⟩ "Recon Dethrone Test").id
  let gRfStack := dtEveryColor (dtDeclareAttackersToStack gRf0 #[rRf]) ⟨0⟩ 4
  let gRfRes := Idle.settle (mustApply (mustApply (mustApply gRfStack ⟨0⟩ (.cast rfSpell)) ⟨0⟩ (.target (.permanent rRf))) ⟨0⟩ .pay) 30
  let removedFromCombatOk :=
    !(gRfRes.object! rRf).status.attacking &&
    dtCounters gRfRes rRf == 1
  -- (iii) CR 700.7 / 122.1 becoming noncreature while trigger is on stack -> STILL places `+1/+1` counter!
  let gNc0 := addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩
  let rNc := (namedPermanent gNc0 "Throne Raider Test").id
  let gNcStack := (dtDeclareAttackersToStack gNc0 #[rNc]).createEffect
    (.layered (.objects #[rNc]) (.types .add #[.artifact] #[] #[] #[.creature] #[] #[] false) .untilEndOfTurn)
  let gNcRes := Idle.settle gNcStack 20
  let becameNoncreatureOk :=
    !gNcRes.isCreature (gNcRes.object! rNc) &&
    dtCounters gNcRes rNc == 1
  -- (iv) Mid-stack controller change -> still same permanent on battlefield -> STILL places `+1/+1` counter!
  let gSt0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtSteal ⟨1⟩
  let rSt := (namedPermanent gSt0 "Throne Raider Test").id
  let stSpell := (handCardNamed gSt0 ⟨1⟩ "Steal Dethrone Test").id
  let gStStack := dtEveryColor (mustApply (dtDeclareAttackersToStack gSt0 #[rSt]) ⟨0⟩ .pass) ⟨1⟩ 4
  let gStRes := Idle.settle (mustApply (mustApply (mustApply gStStack ⟨1⟩ (.cast stSpell)) ⟨1⟩ (.target (.permanent rSt))) ⟨1⟩ .pay) 30
  let stolenMidOk :=
    gStRes.controlledBy (gStRes.object! rSt) ⟨1⟩ &&
    dtCounters gStRes rSt == 1
  -- (v) Destroyed, bounced, blinked (CR 400.7), or phased out (CR 702.26b) mid-stack -> NO counter placed!
  let gDes0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtMurder ⟨0⟩
  let rDes := (namedPermanent gDes0 "Throne Raider Test").id
  let desSp := (handCardNamed gDes0 ⟨0⟩ "Murder Dethrone Test").id
  let gDesRes := Idle.settle (mustApply (mustApply (mustApply (dtEveryColor (dtDeclareAttackersToStack gDes0 #[rDes]) ⟨0⟩ 4) ⟨0⟩ (.cast desSp)) ⟨0⟩ (.target (.permanent rDes))) ⟨0⟩ .pay) 30
  let gBnc0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtBounce ⟨0⟩
  let rBnc := (namedPermanent gBnc0 "Throne Raider Test").id
  let bncSp := (handCardNamed gBnc0 ⟨0⟩ "Unsummon Dethrone Test").id
  let gBncRes := Idle.settle (mustApply (mustApply (mustApply (dtEveryColor (dtDeclareAttackersToStack gBnc0 #[rBnc]) ⟨0⟩ 4) ⟨0⟩ (.cast bncSp)) ⟨0⟩ (.target (.permanent rBnc))) ⟨0⟩ .pay) 30
  let gBlk0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtBlink ⟨0⟩
  let rBlk := (namedPermanent gBlk0 "Throne Raider Test").id
  let blkSp := (handCardNamed gBlk0 ⟨0⟩ "Blink Dethrone Test").id
  let gBlkRes := Idle.settle (mustApply (mustApply (mustApply (dtEveryColor (dtDeclareAttackersToStack gBlk0 #[rBlk]) ⟨0⟩ 4) ⟨0⟩ (.cast blkSp)) ⟨0⟩ (.target (.permanent rBlk))) ⟨0⟩ .pay) 30
  let rBlkNew := (namedPermanent gBlkRes "Throne Raider Test").id
  let gPh0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtPhaseOut ⟨0⟩
  let rPh := (namedPermanent gPh0 "Throne Raider Test").id
  let phSp := (handCardNamed gPh0 ⟨0⟩ "Phase Out Dethrone Test").id
  let gPhRes := Idle.settle (mustApply (mustApply (mustApply (dtEveryColor (dtDeclareAttackersToStack gPh0 #[rPh]) ⟨0⟩ 4) ⟨0⟩ (.cast phSp)) ⟨0⟩ (.target (.permanent rPh))) ⟨0⟩ .pay) 30
  let goneMidOk :=
    !onBattlefield gDesRes "Throne Raider Test" &&
    !onBattlefield gBncRes "Throne Raider Test" &&
    rBlkNew != rBlk && dtCounters gBlkRes rBlkNew == 0 &&
    (gPhRes.object! rPh).status.phasedOut && dtCounters gPhRes rPh == 0
  loseAllMidOk && removedFromCombatOk && becameNoncreatureOk && stolenMidOk && goneMidOk

/-! ### 4. CR 702.105b Cumulative Multiple Instances -/

#guard
  -- (i) Printed duplicate `Dethrone, dethrone` -> 2 separate triggers -> 2 `+1/+1` counters!
  let gDup0 := addPermanent dtMain dtDoubleDethrone ⟨0⟩ ⟨0⟩
  let rDup := (namedPermanent gDup0 "Twin Usurper Test").id
  let gDupStack := dtDeclareAttackersToStack gDup0 #[rDup]
  let gDupRes := Idle.settle gDupStack 20
  let dupOk := gDupStack.stack.size == 2 && dtCounters gDupRes rDup == 2
  -- (ii) *Stifle* countering one of two Dethrone triggers -> 1 `+1/+1` counter!
  let gStif0 := addToHand (addPermanent dtMain dtDoubleDethrone ⟨0⟩ ⟨0⟩) dtStifle ⟨1⟩
  let rStif := (namedPermanent gStif0 "Twin Usurper Test").id
  let stifSp := (handCardNamed gStif0 ⟨1⟩ "Stifle Dethrone Test").id
  let gStifStack := dtEveryColor (mustApply (dtDeclareAttackersToStack gStif0 #[rStif]) ⟨0⟩ .pass) ⟨1⟩ 4
  let topTrigId := gStifStack.stack.back!.objectId
  let gStifRes := Idle.settle (mustApply (mustApply (mustApply gStifStack ⟨1⟩ (.cast stifSp)) ⟨1⟩ (.target (.card topTrigId))) ⟨1⟩ .pay) 30
  let stifleOk := dtCounters gStifRes rStif == 1
  -- (iii) Printed + 2 global lords + Equipment -> 4 independent triggers -> 4 `+1/+1` counters!
  let gQuad0 := dtEveryColor (addPermanent (addPermanent (addPermanent (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtMarchesaLord ⟨0⟩ ⟨0⟩) dtMarchesaLord ⟨0⟩ ⟨0⟩) dtEquipment ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let rQuad := (namedPermanent gQuad0 "Throne Raider Test").id
  let eqQuad := (namedPermanent gQuad0 "Regicide Blade Test").id
  let gQuad1 := Idle.settle (mustApply (mustApply (mustApply gQuad0 ⟨0⟩ (.activate eqQuad 0)) ⟨0⟩ (.target (.permanent rQuad))) ⟨0⟩ .pay) 20
  let gQuadStack := dtDeclareAttackersToStack gQuad1 #[rQuad]
  let gQuadRes := Idle.settle gQuadStack 30
  let quadOk := gQuadStack.stack.size == 4 && dtCounters gQuadRes rQuad == 4
  -- (iv) Double-cast temporary grant -> 2 triggers this turn, then expires cleanly at cleanup (CR 514.2)!
  let gTmp0 := addToHand (addToHand (dtEveryColor (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) dtTempGrant ⟨0⟩) dtTempGrant ⟨0⟩
  let rTmp := (namedPermanent gTmp0 "Vanilla Bear Dethrone Test").id
  let tmpSp1 := (handCardNamed gTmp0 ⟨0⟩ "Usurper's Surge Test").id
  let gTmp1 := Idle.settle (mustApply (mustApply (mustApply gTmp0 ⟨0⟩ (.cast tmpSp1)) ⟨0⟩ (.target (.permanent rTmp))) ⟨0⟩ .pay) 20
  let tmpSp2 := (handCardNamed gTmp1 ⟨0⟩ "Usurper's Surge Test").id
  let gTmp2 := Idle.settle (mustApply (mustApply (mustApply gTmp1 ⟨0⟩ (.cast tmpSp2)) ⟨0⟩ (.target (.permanent rTmp))) ⟨0⟩ .pay) 20
  let gTmpStack := dtDeclareAttackersToStack gTmp2 #[rTmp]
  let gTmpRes := Idle.settle gTmpStack 20
  let gTmpNext := (dtNextMainOf gTmpRes ⟨0⟩).setLifeTotal ⟨1⟩ 30
  let gTmpNextStack := dtDeclareAttackersToStack gTmpNext #[rTmp]
  let tempGrantOk :=
    gTmpStack.stack.size == 2 &&
    dtCounters gTmpRes rTmp == 2 &&
    !(gTmpNext.effectiveKeywords (gTmpNext.object! rTmp)).contains Keyword.dethrone &&
    gTmpNextStack.stack.isEmpty
  dupOk && stifleOk && quadOk && tempGrantOk

/-! ### 5. Layers 1a / 3 / 6, Face-Down Morph, Trigger Doubling, 3-Player FFA, 2HG & Replay -/

-- 5a. Layer 1a copies (CR 707.2) & Layer 3 text-change immunity (CR 612.2)
#guard
  -- Clone entering as a copy of `Throne Raider Test` copies Dethrone and triggers on attack
  let gCl0 := addToHand (dtEveryColor (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) dtClone ⟨0⟩
  let origId := (namedPermanent gCl0 "Throne Raider Test").id
  let clCard := (handCardNamed gCl0 ⟨0⟩ "Usurper Clone Test").id
  let gClCast := mustApply (mustApply (mustApply (mustApply gCl0 ⟨0⟩ (.cast clCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gClEntered : Game :=
    match gClCast.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origId) with
      | some cid => Idle.settle (mustApply gClCast p (.chooseReplacement cid)) 20
      | none => Idle.settle gClCast 20
    | _ => Idle.settle gClCast 20
  let clPerm := (gClEntered.battlefield.find? (fun o => o.id != origId && gClEntered.name o == "Throne Raider Test")).get!.id
  let gClReady := dtNextMainOf gClEntered ⟨0⟩
  let gClRes := Idle.settle (dtDeclareAttackersToStack gClReady #[clPerm]) 20
  let cloneOk :=
    (gClReady.effectiveKeywords (gClReady.object! clPerm)).contains Keyword.dethrone &&
    dtCounters gClRes clPerm == 1
  -- Layer 3 text-change effect (`Rogue -> Goblin`, `black -> green`) leaves Dethrone intact
  let gTcBase := addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩
  let rTc := (namedPermanent gTcBase "Throne Raider Test").id
  let gTc0 := (gTcBase.createEffect (.layered (.objects #[rTc]) (.text (.replaceCreatureType .rogue .goblin)) .untilEndOfTurn)).createEffect
    (.layered (.objects #[rTc]) (.text (.replaceColorWord .black .green)) .untilEndOfTurn)
  let gTcRes := Idle.settle (dtDeclareAttackersToStack gTc0 #[rTc]) 20
  let textChangeOk :=
    (gTc0.effectiveKeywords (gTc0.object! rTc)).contains Keyword.dethrone &&
    dtCounters gTcRes rTc == 1
  cloneOk && textChangeOk

-- 5b. Layer 6 grants: tribal lord, Aura, Emblem, token, `Max speed —` (incl. CR 702.178b
-- non-battlefield guard), `Solved —`, `∞ —`, and Backup (CR 702.165)
#guard
  -- Tribal lord: Vampire gets Dethrone, Bear does not
  let gTr0 := addPermanent (addPermanent (addPermanent dtMain dtTribalLord ⟨0⟩ ⟨0⟩) dtVanillaVampire ⟨0⟩ ⟨0⟩) dtVanilla22 ⟨0⟩ ⟨0⟩
  let trVamp := (namedPermanent gTr0 "Vampire Squire Dethrone Test").id
  let trBear := (namedPermanent gTr0 "Vanilla Bear Dethrone Test").id
  let gTrRes := Idle.settle (dtDeclareAttackersToStack gTr0 #[trVamp, trBear]) 20
  let tribalOk := dtCounters gTrRes trVamp == 1 && dtCounters gTrRes trBear == 0
  -- Aura grant
  let gAu0 := addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩
  let auBear := (namedPermanent gAu0 "Vanilla Bear Dethrone Test").id
  let gAu1 := addAttachedAura gAu0 dtAura (gAu0.object! auBear) ⟨0⟩ ⟨0⟩
  let auraOk := dtCounters (Idle.settle (dtDeclareAttackersToStack gAu1 #[auBear]) 20) auBear == 1
  -- Command-zone Emblem granting Dethrone
  let embSpec : EmblemSpec := {
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] }
        (.grantKeywords #[Keyword.dethrone])]
  }
  let gEmb0 := (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩).applyAbilityEffect ⟨0⟩
    { body := .create (.emblem .you embSpec) } #[] none
  let embBear := (namedPermanent gEmb0 "Vanilla Bear Dethrone Test").id
  let emblemOk := dtCounters (Idle.settle (dtDeclareAttackersToStack gEmb0 #[embBear]) 20) embBear == 1
  -- Token with Dethrone
  let gTok0 := addToHand (dtEveryColor dtMain ⟨0⟩ 4) dtTokenMaker ⟨0⟩
  let tokSp := (handCardNamed gTok0 ⟨0⟩ "Summon Assassin Test").id
  let gTok1 := dtNextMainOf (Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast tokSp)) ⟨0⟩ .pay) 20) ⟨0⟩
  let tokId := (gTok1.battlefield.find? (·.printed.isToken)).get!.id
  let tokenOk := dtCounters (Idle.settle (dtDeclareAttackersToStack gTok1 #[tokId]) 20) tokId == 1
  -- `Max speed — Dethrone` (active at speed 4 on battlefield; inactive at speed 3 and in hand per CR 702.178b!)
  let gMs0 := addToHand (addPermanent dtMain dtMaxSpeedCard ⟨0⟩ ⟨0⟩) dtMaxSpeedCard ⟨0⟩
  let msBf := (namedPermanent gMs0 "Speed Usurper Test").id
  let msHand := (handCardNamed gMs0 ⟨0⟩ "Speed Usurper Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let maxSpeedOk :=
    (dtDeclareAttackersToStack gMs3 #[msBf]).stack.isEmpty &&
    !(gMs4.effectiveKeywords (gMs4.object! msHand)).contains Keyword.dethrone &&
    dtCounters (Idle.settle (dtDeclareAttackersToStack gMs4 #[msBf]) 20) msBf == 1
  -- `Solved — Creatures you control have dethrone.`
  let gSol0 := addPermanent (addPermanent dtMain dtSolvedCase ⟨0⟩ ⟨0⟩) dtVanilla22 ⟨0⟩ ⟨0⟩
  let solCase := (namedPermanent gSol0 "Case of the Usurped Crown Test").id
  let solBear := (namedPermanent gSol0 "Vanilla Bear Dethrone Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCase)
  let solvedOk :=
    (dtDeclareAttackersToStack gSol0 #[solBear]).stack.isEmpty &&
    dtCounters (Idle.settle (dtDeclareAttackersToStack gSol1 #[solBear]) 20) solBear == 1
  -- `∞ — Dethrone` (unharnessed vs harnessed)
  let gInf0 := addPermanent dtMain dtInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Usurper Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (dtDeclareAttackersToStack gInf0 #[infId]).stack.isEmpty &&
    dtCounters (Idle.settle (dtDeclareAttackersToStack gInf1 #[infId]) 20) infId == 1
  -- Backup 1 + Dethrone transfers Dethrone onto another creature until EOT (CR 702.165)!
  let gBk0 := addPermanent (addToHand (dtEveryColor dtMain ⟨0⟩ 6) dtBackupCard ⟨0⟩) dtVanilla22 ⟨0⟩ ⟨0⟩
  let bkBear := (namedPermanent gBk0 "Vanilla Bear Dethrone Test").id
  let bkCard := (handCardNamed gBk0 ⟨0⟩ "Court Instructor Test").id
  let gBkEtb := mustApply (mustApply (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBear))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkAfter := Idle.settle (dtDeclareAttackersToStack gBkResolved #[bkBear]) 20
  let backupOk :=
    dtCounters gBkResolved bkBear == 1 &&
    dtCounters gBkAfter bkBear == 2
  tribalOk && auraOk && emblemOk && tokenOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 5c. Layer 6 removals, CR 613.7b timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies,
-- and keyword predicates (`with` / `without dethrone`, battlefield & graveyard)
#guard
  -- Selective `loseKeywords` removes Dethrone while preserving Flying on `Flying, dethrone`
  let gRem0 := addToHand (dtEveryColor (addPermanent dtMain dtScourge ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) dtLoseDethrone ⟨0⟩
  let remId := (namedPermanent gRem0 "Throne Dragon Test").id
  let remSp := (handCardNamed gRem0 ⟨0⟩ "Pacify Ambition Test").id
  let gRem1 := Idle.settle (mustApply (mustApply (mustApply gRem0 ⟨0⟩ (.cast remSp)) ⟨0⟩ (.target (.permanent remId))) ⟨0⟩ .pay) 20
  let selectiveLoseOk :=
    gRem1.hasFlying (gRem1.object! remId) &&
    !(gRem1.effectiveKeywords (gRem1.object! remId)).contains Keyword.dethrone &&
    (dtDeclareAttackersToStack gRem1 #[remId]).stack.isEmpty
  -- `loseAllAbilities` before Declare Attackers prevents Dethrone from triggering
  let gLa0 := addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩
  let laId := (namedPermanent gLa0 "Throne Raider Test").id
  let gLa1 := gLa0.createEffect (.layered (.objects #[laId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllBeforeOk := (dtDeclareAttackersToStack gLa1 #[laId]).stack.isEmpty
  -- CR 613.7a static timestamps & CR 613.7b resolving-effect timestamps:
  -- Static: Humility ("Creatures lose all abilities.") + Marchesa lord ("Creatures you control have dethrone.")
  -- in both battlefield-entry orders; resolving: loseAll then grant -> triggers, grant then loseAll -> does NOT trigger
  let dtHumility : CardDef := fromOracle [
    "Humility Dethrone Test", "{2}{W}{W}", "Enchantment",
    "Creatures lose all abilities."
  ]
  let gStTsA := addPermanent (addPermanent (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩) dtHumility ⟨1⟩ ⟨1⟩) dtMarchesaLord ⟨0⟩ ⟨0⟩
  let stTsBearA := (namedPermanent gStTsA "Vanilla Bear Dethrone Test").id
  let gStTsB := addPermanent (addPermanent (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩) dtMarchesaLord ⟨0⟩ ⟨0⟩) dtHumility ⟨1⟩ ⟨1⟩
  let stTsBearB := (namedPermanent gStTsB "Vanilla Bear Dethrone Test").id
  let gTs0 := addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩
  let tsId := (namedPermanent gTs0 "Vanilla Bear Dethrone Test").id
  let gTsA := (gTs0.createEffect (.layered (.objects #[tsId]) (.abilities {} .all) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsId]) (.abilities { keywords := #[Keyword.dethrone] } .none) .untilEndOfTurn)
  let gTsB := (gTs0.createEffect
    (.layered (.objects #[tsId]) (.abilities { keywords := #[Keyword.dethrone] } .none) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsId]) (.abilities {} .all) .untilEndOfTurn)
  let timestampsOk :=
    dtCounters (Idle.settle (dtDeclareAttackersToStack gStTsA #[stTsBearA]) 20) stTsBearA == 1 &&
    (dtDeclareAttackersToStack gStTsB #[stTsBearB]).stack.isEmpty &&
    dtCounters (Idle.settle (dtDeclareAttackersToStack gTsA #[tsId]) 20) tsId == 1 &&
    (dtDeclareAttackersToStack gTsB #[tsId]).stack.isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses both printed AND later-granted Dethrone!
  let gCh0 := addPermanent (addPermanent dtMain dtDoubleDethrone ⟨0⟩ ⟨0⟩) dtCantHaveDethrone ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Twin Usurper Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[Keyword.dethrone] } .none) .untilEndOfTurn)
  let cantHaveOk :=
    !(gCh1.effectiveKeywords (gCh1.object! chId)).contains Keyword.dethrone &&
    (dtDeclareAttackersToStack gCh1 #[chId]).stack.isEmpty
  -- CR 613.8 Layer 6 dependency: `"Creatures with dethrone have flying."` +
  -- `"Creatures you control have dethrone."` in BOTH timestamp orders!
  let gDep1 := addPermanent (addPermanent (addPermanent dtMain dtPredicateDepFlying ⟨0⟩ ⟨0⟩) dtVanilla22 ⟨0⟩ ⟨0⟩) dtMarchesaLord ⟨0⟩ ⟨0⟩
  let depBear1 := (namedPermanent gDep1 "Vanilla Bear Dethrone Test").id
  let gDep2 := addPermanent (addPermanent (addPermanent dtMain dtMarchesaLord ⟨0⟩ ⟨0⟩) dtVanilla22 ⟨0⟩ ⟨0⟩) dtPredicateDepFlying ⟨0⟩ ⟨0⟩
  let depBear2 := (namedPermanent gDep2 "Vanilla Bear Dethrone Test").id
  let depOk := gDep1.hasFlying (gDep1.object! depBear1) && gDep2.hasFlying (gDep2.object! depBear2)
  -- Keyword predicates: `"Creatures with dethrone get +1/+1"`, `"Creatures without dethrone can't block"`,
  -- and graveyard creature-with-dethrone query!
  let gPr0 := insertObject
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent dtMain dtPredicateBuff ⟨0⟩ ⟨0⟩) dtWithoutCantBlock ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩) dtVanilla22 ⟨1⟩ ⟨1⟩) dtRaider ⟨1⟩ ⟨1⟩)
    dtScourge ⟨0⟩ (.graveyard ⟨0⟩)
  let prAtk := (gPr0.battlefield.find? fun o => gPr0.name o == "Throne Raider Test" && gPr0.controlledBy o ⟨0⟩).get!.id
  let prVan := (namedPermanent gPr0 "Vanilla Bear Dethrone Test").id
  let prBlk := (gPr0.battlefield.find? fun o => gPr0.name o == "Throne Raider Test" && gPr0.controlledBy o ⟨1⟩).get!.id
  let gPrBlk := dtAttackIntoBlockers gPr0 #[prAtk]
  let gyDethroneMatches :=
    EvalExpr.evalObjects gPr0 { controller := ⟨0⟩ }
      (.inZones .yourGraveyard (.all #[.hasType .creature, .hasKeyword (.simple (.mechanic .dethrone))]))
  let predOk :=
    gPr0.power (gPr0.object! prAtk) == 3 && gPr0.toughness (gPr0.object! prAtk) == 3 &&
    gPr0.power (gPr0.object! prVan) == 2 &&
    !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prAtk) &&
    gPrBlk.canBlock (gPrBlk.object! prBlk) (gPrBlk.object! prAtk) &&
    dtIsErr (gPrBlk.declareBlockers ⟨1⟩ #[(prVan, prAtk)]) &&
    dtIsOk (gPrBlk.declareBlockers ⟨1⟩ #[(prBlk, prAtk)]) &&
    gyDethroneMatches.size == 1
  selectiveLoseOk && loseAllBeforeOk && timestampsOk && cantHaveOk && depOk && predOk

-- 5d. Face-down Morph masking (CR 708.2 / 708.2a / 708.8): hidden while face down,
-- turning face up after Declare Attackers does NOT retroactively trigger, turning face up before
-- Declare Attackers DOES trigger, and Layer 6 grant works while face down
#guard
  let gFd0 := dtEveryColor (addPermanent dtMain dtMorphDethrone ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let mId := (namedPermanent gFd0 "Masked Usurper Test").id
  let gFd := setFaceDown gFd0 mId true
  -- (i) Face down when declared as attacker -> NO Dethrone trigger
  let gFdStack := dtDeclareAttackersToStack gFd #[mId]
  let faceDownNoTrig := gFdStack.stack.isEmpty && dtCounters gFdStack mId == 0
  -- (ii) Turning face up AFTER attackers are declared does NOT retroactively trigger Dethrone!
  let gTurnedAfter := Idle.settle (mustApply (mustApply (dtEveryColor gFdStack ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let afterDeclNoRetroOk :=
    !(gTurnedAfter.object! mId).status.faceDown &&
    gTurnedAfter.stack.isEmpty &&
    dtCounters gTurnedAfter mId == 0
  -- (iii) Turning face up BEFORE Declare Attackers (in Beginning of Combat) -> Dethrone triggers!
  let gBoc := skipTo gFd .beginningOfCombat 30
  let gTurnedBefore := Idle.settle (mustApply (mustApply (dtEveryColor gBoc ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gBeforeStack := dtDeclareAttackersToStack gTurnedBefore #[mId]
  let gBeforeRes := Idle.settle gBeforeStack 20
  let beforeDeclTriggersOk :=
    !(gBeforeRes.object! mId).status.faceDown &&
    gBeforeStack.stack.size == 1 &&
    dtCounters gBeforeRes mId == 1
  -- (iv) Layer 6 grant to face-down Morph -> triggers while still face down!
  let gFdGrant := gFd.createEffect
    (.layered (.objects #[mId]) (.abilities { keywords := #[Keyword.dethrone] } .none) .untilEndOfTurn)
  let gFdGrantStack := dtDeclareAttackersToStack gFdGrant #[mId]
  let gFdGrantRes := Idle.settle gFdGrantStack 20
  let faceDownGrantOk :=
    (gFdGrantRes.object! mId).status.faceDown &&
    gFdGrantStack.stack.size == 1 &&
    dtCounters gFdGrantRes mId == 1
  faceDownNoTrig && afterDeclNoRetroOk && beforeDeclTriggersOk && faceDownGrantOk

-- 5e. CR 603.2d trigger doubling, 3-player FFA multiplayer (incl. `mostLife` vs
-- `mostLifeAmongOpponents`, simultaneous tied opponents, and CR 800.4a departed highest-life
-- player exclusion), Two-Headed Giant shared life & combat (CR 805.10b via CR 810.7, CR 810.9a),
-- and `Game.replayEvents` determinism
#guard
  -- (i) Permanent trigger doubler & attack-trigger doubler (*Isshin*) BOTH double Dethrone!
  let gPd0 := addPermanent (addPermanent dtMain dtPermanentDoubler ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rPd := (namedPermanent gPd0 "Throne Raider Test").id
  let gPdStack := dtDeclareAttackersToStack gPd0 #[rPd]
  let gPdRes := Idle.settle gPdStack 20
  let gAd0 := addPermanent (addPermanent dtMain dtAttackDoubler ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rAd := (namedPermanent gAd0 "Throne Raider Test").id
  let gAdStack := dtDeclareAttackersToStack gAd0 #[rAd]
  let gAdRes := Idle.settle gAdStack 20
  let doublersOk :=
    gPdStack.stack.size == 2 && dtCounters gPdRes rPd == 2 &&
    gAdStack.stack.size == 2 && dtCounters gAdRes rAd == 2
  -- (ii) ETB-only (*Panharmonicon*) and combat-damage-only doublers do NOT double Dethrone!
  let gEtb0 := addPermanent (addPermanent dtMain dtEtbDoubler ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rEtb := (namedPermanent gEtb0 "Throne Raider Test").id
  let gCd0 := addPermanent (addPermanent dtMain dtCombatDamageDoubler ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rCd := (namedPermanent gCd0 "Throne Raider Test").id
  let wrongDoublersOk :=
    (dtDeclareAttackersToStack gEtb0 #[rEtb]).stack.size == 1 &&
    (dtDeclareAttackersToStack gCd0 #[rCd]).stack.size == 1
  -- (iii) 3-player FFA multiplayer:
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  -- (iii-a) `mostLife` vs `mostLifeAmongOpponents`: P0=30, P1=25, P2=20. P1 has most among opponents
  -- but NOT most among all players (P0=30 > 25) -> attacking P1 does NOT trigger Dethrone!
  let g3SelfHigh := ((addPermanent g3p0 dtRaider ap3 ap3).setLifeTotal ap3 30).setLifeTotal opp3A 25
  let r3Self := (namedPermanent g3SelfHigh "Throne Raider Test").id
  let ffaSelfHighestOk := (dtDeclareAttackersToStack g3SelfHigh #[r3Self] (defender := opp3A)).stack.isEmpty
  -- (iii-b) Tied opponents: P0=20, P1=25, P2=25 -> attacking P1 with Raider and P2 with Scourge -> BOTH trigger!
  let g3Tie := (((addPermanent (addPermanent g3p0 dtRaider ap3 ap3) dtScourge ap3 ap3).setLifeTotal opp3A 25).setLifeTotal opp3B 25)
  let r3TieA := (namedPermanent g3Tie "Throne Raider Test").id
  let r3TieB := (namedPermanent g3Tie "Throne Dragon Test").id
  let g3TieRes := Idle.settle (dtDeclareAttackersToStack g3Tie #[r3TieA, r3TieB] (each? := some #[some opp3A, some opp3B])) 30
  let ffaTiedOppsOk := dtCounters g3TieRes r3TieA == 1 && dtCounters g3TieRes r3TieB == 1
  -- (iii-c) Split life: P0=20, P1=25, P2=15 -> attacking P1 triggers Raider, attacking P2 does NOT trigger Scourge!
  let g3Split := (((addPermanent (addPermanent g3p0 dtRaider ap3 ap3) dtScourge ap3 ap3).setLifeTotal opp3A 25).setLifeTotal opp3B 15)
  let r3SpA := (namedPermanent g3Split "Throne Raider Test").id
  let r3SpB := (namedPermanent g3Split "Throne Dragon Test").id
  let g3SpRes := Idle.settle (dtDeclareAttackersToStack g3Split #[r3SpA, r3SpB] (each? := some #[some opp3A, some opp3B])) 30
  let ffaSplitOk := dtCounters g3SpRes r3SpA == 1 && dtCounters g3SpRes r3SpB == 0
  -- (iii-d) CR 800.4a / 104.3a departed highest-life player exclusion: P2 has 50 life (strictly highest)
  -- and concedes (leaves the game); remaining living players are P0=20, P1=25 -> attacking P1 triggers!
  let g3Dep0 := (((addPermanent g3p0 dtRaider ap3 ap3).setLifeTotal opp3A 25).setLifeTotal opp3B 50)
  let g3Dep1 := mustApply g3Dep0 opp3B .concede
  let r3Dep := (namedPermanent g3Dep1 "Throne Raider Test").id
  let g3DepRes := Idle.settle (dtDeclareAttackersToStack g3Dep1 #[r3Dep] (defender := opp3A)) 30
  let ffaDepartedOk :=
    !g3Dep1.stillInGame opp3B &&
    dtCounters g3DepRes r3Dep == 1
  -- (iv) Two-Headed Giant (CR 805.10b via CR 810.7, CR 810.9a shared team life):
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let oppTeam := g2h0.livingPlayers.filter fun pl => pl.id != p0 && !g2h0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g2hBase := addPermanent (FraRulingTests.enterPermanent g2h0 dtTestPlaneswalker oppB) dtRaider p0 p0
  let r2h := (namedPermanent g2hBase "Throne Raider Test").id
  let pw2h := (namedPermanent g2hBase "Test Walker Dethrone").id
  -- Equal team life (30 vs 30): attacking either oppA or oppB triggers Dethrone; attacking oppB's planeswalker does NOT!
  let g2hEqA := Idle.settle (dtDeclareAttackersToStack g2hBase #[r2h] (defender := oppA)) 30
  let g2hEqB := Idle.settle (dtDeclareAttackersToStack g2hBase #[r2h] (defender := oppB)) 30
  let g2hEqPw := dtDeclareAttackersToStack g2hBase #[r2h] (pwId? := some pw2h)
  -- Active team ahead (35 vs 30): does NOT trigger!
  let g2hAhead := g2hBase.setLifeTotal p0 35
  let g2hAheadStack := dtDeclareAttackersToStack g2hAhead #[r2h] (defender := oppA)
  -- Defending team ahead (25 vs 30): triggers!
  let g2hBehind := g2hBase.setLifeTotal p0 25
  let g2hBehindRes := Idle.settle (dtDeclareAttackersToStack g2hBehind #[r2h] (defender := oppB)) 30
  let twoHgOk :=
    dtCounters g2hEqA r2h == 1 &&
    dtCounters g2hEqB r2h == 1 &&
    g2hEqPw.stack.isEmpty &&
    g2hAheadStack.stack.isEmpty &&
    dtCounters g2hBehindRes r2h == 1
  -- (v) `Game.replayEvents` determinism on a multi-trigger Dethrone combat sequence
  let gRep0 := addPermanent dtMain dtDoubleDethrone ⟨0⟩ ⟨0⟩
  let rRep := (namedPermanent gRep0 "Twin Usurper Test").id
  let gRepEnd := Idle.settle (dtDeclareAttackersToStack gRep0 #[rRep]) 30
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    dtCounters replayed rRep == 2
  doublersOk && wrongDoublersOk && ffaSelfHighestOk && ffaTiedOppsOk && ffaSplitOk &&
    ffaDepartedOk && twoHgOk && replayOk

end Mtg.Engine.Tests
