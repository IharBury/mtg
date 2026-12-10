import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Frenzy (CR 702.68)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.68 (`702.68a–b`):
- Parser, AST, `CountedKeyword.frenzy`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `HasTextChange` identity,
  negative bare/invalid parse guards, and `renderFullOracle` structural `BEq CardDef`
  round-trips across standalone, inline, duplicate, *Frenzy Sliver*, static/tribal/
  temporary/mass grant, Equipment/Aura, token, mechanic-label (`Max speed —`,
  `Solved —`, `∞ —`), Backup, keyword-predicate (`with` / `without frenzy`),
  `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.68a core "attacks and isn't blocked" semantics: unblocked attacker triggers in
  Declare Blockers step (CR 509.1h / 509.3g) via the stack with priority before the
  `+N/+0` power bonus applies (toughness unchanged), dealing boosted combat damage;
  non-trigger guards for blocked (single or multi-blocked), blocked-then-blocker-removed
  (CR 509.1h / 509.3g), blocking creature with Frenzy, blocked Trampler with Frenzy, and
  Sneak entering attacking after blockers are declared (CR 508.4 / 509.3g / 702.190);
  entering attacking before Declare Blockers via Myriad DOES trigger Frenzy (CR 509.3g);
  unblocked planeswalker attacks trigger Frenzy while blocked planeswalker attacks do not;
  `Frenzy 0` still triggers onto the stack without altering P/T; `0/2` unblocked attacker,
  First strike, Double strike, Lifelink, and Infect combat timing (CR 509 / 510)
- Duration, cleanup expiry (CR 514.2), multiple combat phases in a single turn, and
  mid-stack resolution edge cases (attacker loses all abilities after triggering per
  CR 113.7a, controller change, death/bounce/blink per CR 400.7, phasing out per
  CR 702.26b, and crewed Vehicles)
- CR 702.68b cumulative multiple instances (printed duplicate `Frenzy 1, frenzy 1`,
  mixed `Frenzy 1, frenzy 2` prompting CR 603.3b trigger ordering, *Stifle* countering
  one trigger while the other resolves, two *Frenzy Sliver*s stacking on Slivers,
  printed + global lord + Equipment stacking, and double-cast temporary grant with
  cleanup expiry)
- CR 613 Layers 1a, 3, 6, and 7b–7d: clones/copies (CR 707.2), Layer 3 text-change
  immunity (CR 612.2), Layer 6 grants (*Frenzy Sliver*, tribal lord, Aura, Emblem,
  token, `Max speed —` incl. CR 702.178b non-battlefield guard, `Solved —`, `∞ —`,
  Backup), Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a
  timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, keyword
  predicates (`with` / `without frenzy` on battlefield & graveyard), Layer 7b base P/T
  setting, and Layer 7d P/T switching
- Face-down Morph/Manifest masking (CR 708.2a: hidden face down, turning face up before
  vs. after blockers are declared, and Layer 6 grant while face down)
- CR 603.2d trigger doubling (Sliver permanent trigger doubler doubles Frenzy;
  attack-trigger-only doubler does NOT double Frenzy per CR 509.3g), 3-player FFA
  multiplayer (mixed blocked/unblocked attackers plus CR 506.4c / 509.1h / 800.4
  departed-defender unblocked triggering both before and during Declare Blockers),
  Two-Headed Giant joint blocking and shared team life total (CR 810.7 / 805.10d /
  810.9), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def frMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def frEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def frRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def frLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

private def frPoison (g : Game) (p : PlayerId) : Nat :=
  (g.player p).poison

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def frStackWaitingTriggers (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack _ => go (applyIdle g) n
      | _ => g
  go g 16

/-- Advance from precombat main into declare blockers with `attackerIds` attacking `defender`
(or `pwId?` if attacking a planeswalker). -/
private def frAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let act : Action :=
    match pwId? with
    | some pwId => .declareAttackers attackerIds (planeswalkers := attackerIds.map (fun _ => some pwId))
    | none => .declareAttackers attackerIds (defender := some defender)
  let g2 := mustApply g1 p act
  skipToPending g2 .declareBlockers 40

/-- Declare blockers and place all triggered abilities onto the stack without resolving them. -/
private def frDeclareBlockersToStack (g : Game) (blocks : Array (ObjectId × ObjectId)) : Game :=
  let bp := g.currentBlockersPlayer
  frStackWaitingTriggers (mustApply g bp (.declareBlockers blocks))

/-- Advance to the next `Step.precombatMain` of `p`. -/
private def frNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def frIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def frIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.68a–b) -/

private def frFrenzySliver : CardDef :=
  fromOracle [
    "Frenzy Sliver Test", "{1}{B}", "Creature — Sliver", "1/1",
    "All Sliver creatures have frenzy 1. (Whenever a Sliver attacks and isn't blocked, it gets +1/+0 until end of turn.)"
  ]

private def frRaider1 : CardDef :=
  fromOracle [
    "Frenzied Raider Test", "{1}{R}", "Creature — Goblin Berserker", "1/1",
    "Frenzy 2 (Whenever this creature attacks and isn't blocked, it gets +2/+0 until end of turn.)"
  ]

private def frHasteRaider : CardDef :=
  fromOracle [
    "Hasty Marauder Test", "{2}{R}", "Creature — Goblin Berserker", "2/2",
    "Haste, frenzy 1"
  ]

private def frGlassCannon : CardDef :=
  fromOracle [
    "Glass Berserker Test", "{1}{R}", "Creature — Human Berserker", "1/1",
    "Frenzy 3"
  ]

private def frZeroPower : CardDef :=
  fromOracle [
    "Silent Assassin Test", "{1}{B}", "Creature — Human Assassin", "0/2",
    "Frenzy 2"
  ]

private def frZeroFrenzy : CardDef :=
  fromOracle [
    "Calm Striker Test", "{R}", "Creature — Human Warrior", "2/2",
    "Frenzy 0"
  ]

private def frDoubleSame : CardDef :=
  fromOracle [
    "Twin-Fury Berserker Test", "{2}{R}", "Creature — Human Berserker", "2/2",
    "Frenzy 1, frenzy 1"
  ]

private def frDoubleMixed : CardDef :=
  fromOracle [
    "Raging Berserker Test", "{3}{R}", "Creature — Human Berserker", "2/2",
    "Frenzy 1, frenzy 2"
  ]

private def frFirstStriker : CardDef :=
  fromOracle [
    "Swift Berserker Test", "{2}{R}", "Creature — Human Berserker", "2/2",
    "First strike, frenzy 2"
  ]

private def frDoubleStriker : CardDef :=
  fromOracle [
    "Twin-Strike Berserker Test", "{3}{R}{R}", "Creature — Human Berserker", "1/2",
    "Double strike, frenzy 2"
  ]

private def frTrampler : CardDef :=
  fromOracle [
    "Charging Berserker Test", "{3}{G}", "Creature — Beast", "4/4",
    "Trample, frenzy 3"
  ]

private def frLifelinker : CardDef :=
  fromOracle [
    "Sanguine Berserker Test", "{2}{B}", "Creature — Vampire Berserker", "1/2",
    "Lifelink, frenzy 3"
  ]

private def frInfecter : CardDef :=
  fromOracle [
    "Blighted Berserker Test", "{2}{B}", "Creature — Phyrexian Berserker", "1/2",
    "Infect, frenzy 2"
  ]

private def frMyriadFrenzy : CardDef :=
  fromOracle [
    "Legion Berserker Test", "{3}{R}", "Creature — Human Berserker", "1/2",
    "Myriad, frenzy 2"
  ]

private def frSneakFrenzy : CardDef :=
  fromOracle [
    "Ambush Berserker Test", "{3}{B}", "Creature — Ninja Berserker", "2/2",
    "Frenzy 2",
    "Sneak {1}{B}"
  ]

private def frSwitchCandidate : CardDef :=
  fromOracle [
    "Bulwark Berserker Test", "{2}{R}", "Creature — Human Berserker", "1/5",
    "Frenzy 2"
  ]

private def frMorphRaider : CardDef :=
  fromOracle [
    "Masked Marauder Test", "{2}{R}", "Creature — Human Berserker", "2/2",
    "Frenzy 2",
    "Morph {1}{R}"
  ]

private def frVanilla11 : CardDef :=
  fromOracle [
    "Vanilla Footman Frenzy Test", "{W}", "Creature — Human Soldier", "1/1"
  ]

private def frVanilla22 : CardDef :=
  fromOracle [
    "Vanilla Bear Frenzy Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def frVanilla22B : CardDef :=
  fromOracle [
    "Vanilla Bear B Frenzy Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def frVanillaSliver : CardDef :=
  fromOracle [
    "Metallic Sliver Frenzy Test", "{1}", "Artifact Creature — Sliver", "1/1"
  ]

private def frGlobalLord : CardDef :=
  fromOracle [
    "Frenzy Warlord Test", "{2}{R}", "Creature — Human Warrior", "2/2",
    "Creatures you control have frenzy 1."
  ]

private def frTribalLord : CardDef :=
  fromOracle [
    "Sliver Chieftain Test", "{2}{B}", "Creature — Sliver", "2/2",
    "Other Slivers you control have frenzy 2."
  ]

private def frGrantSpell : CardDef :=
  fromOracle [
    "Bloodlust Frenzy Test", "{R}", "Instant",
    "Target creature gains frenzy 2 until end of turn."
  ]

private def frMassGrantSpell : CardDef :=
  fromOracle [
    "Battle Cry Frenzy Test", "{1}{R}", "Instant",
    "Creatures you control gain frenzy 1 until end of turn."
  ]

private def frEquipment : CardDef :=
  fromOracle [
    "Axe of Frenzy Test", "{2}", "Artifact — Equipment",
    "Equipped creature has frenzy 2.",
    "Equip {1}"
  ]

private def frAura : CardDef :=
  fromOracle [
    "Aura of Frenzy Test", "{1}{R}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has frenzy 2."
  ]

private def frTokenMaker : CardDef :=
  fromOracle [
    "Summon Berserker Test", "{1}{R}", "Sorcery",
    "Create a 1/1 red Goblin creature token with haste and frenzy 2."
  ]

private def frMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Marauder Test", "{2}{R}", "Creature — Goblin Berserker", "2/2",
    "Max speed — Frenzy 2"
  ]

private def frSolvedCase : CardDef :=
  fromOracle [
    "Case of the Blood Frenzy Test", "{1}{R}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have frenzy 1."
  ]

private def frInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Berserker Test", "{2}{R}", "Artifact Creature — Construct Berserker", "2/2",
    "{1}: Harness Harnessed Berserker Test.",
    "∞ — Frenzy 2"
  ]

private def frBackupCard : CardDef :=
  fromOracle [
    "Frenzy Instructor Test", "{3}{R}", "Creature — Human Berserker", "2/2",
    "Backup 1",
    "Frenzy 2"
  ]

private def frPredicateBuff : CardDef :=
  fromOracle [
    "Frenzy Banner Test", "{2}{R}", "Enchantment",
    "Creatures with frenzy get +1/+1."
  ]

private def frPredicateDepFirstStrike : CardDef :=
  fromOracle [
    "Frenzy Discipline Test", "{2}{R}", "Enchantment",
    "Creatures with frenzy have first strike."
  ]

private def frWithoutCantBlock : CardDef :=
  fromOracle [
    "Frenzy Arena Test", "{2}{R}", "Enchantment",
    "Creatures without frenzy can't block."
  ]

private def frLoseFrenzy2 : CardDef :=
  fromOracle [
    "Calm Frenzy Test", "{W}", "Instant",
    "Target creature loses frenzy 2 until end of turn."
  ]

private def frLoseAllInstant : CardDef :=
  fromOracle [
    "Humble Frenzy Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def frCantHaveFrenzy1 : CardDef :=
  fromOracle [
    "Tranquil Decree Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have frenzy 1."
  ]

private def frClone : CardDef :=
  fromOracle [
    "Frenzy Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Frenzy Clone Test enter as a copy of any creature on the battlefield."
  ]

private def frStifle : CardDef :=
  fromOracle [
    "Stifle Frenzy Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def frMurder : CardDef :=
  fromOracle [
    "Destroy Frenzy Target Test", "{1}{B}", "Instant",
    "Destroy target creature."
  ]

private def frPing : CardDef :=
  fromOracle [
    "Ping Frenzy Test", "{R}", "Instant",
    "Ping Frenzy Test deals 1 damage to any target."
  ]

private def frBounce : CardDef :=
  fromOracle [
    "Unsummon Frenzy Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def frBlink : CardDef :=
  fromOracle [
    "Blink Frenzy Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def frPhaseOutSpell : CardDef :=
  fromOracle [
    "Phase Out Frenzy Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def frStealInstant : CardDef :=
  fromOracle [
    "Steal Frenzy Test", "{2}{U}", "Instant",
    "Gain control of target creature until end of turn."
  ]

private def frSetBase11 : CardDef :=
  fromOracle [
    "Shrink Base Frenzy Test", "{1}{U}", "Instant",
    "Target creature has base power and toughness 1/1 until end of turn."
  ]

private def frSwitchPT : CardDef :=
  fromOracle [
    "Switch Stats Frenzy Test", "{U}", "Instant",
    "Switch target creature's power and toughness until end of turn."
  ]

private def frExtraCombat : CardDef :=
  fromOracle [
    "Second Assault Frenzy Test", "{3}{R}", "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def frVehicle : CardDef :=
  fromOracle [
    "Frenzy Chariot Test", "{3}", "Artifact — Vehicle", "2/2",
    "Frenzy 2",
    "Crew 1"
  ]

private def frTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Frenzy", "{2}{W}", "Legendary Planeswalker — Tamiyo", "5",
    "+1: You gain 1 life."
  ]

private def frSliverDoubler : CardDef :=
  fromOracle [
    "Hive Resonance Test", "{3}{B}", "Enchantment",
    "If a triggered ability of a Sliver you control triggers, that ability triggers an additional time."
  ]

private def frAttackDoubler : CardDef :=
  fromOracle [
    "Attack Echo Frenzy Test", "{2}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

-- 1a. Structural AST, keyword tags, expansion, TextChange identity, negative parse guards, and round-trips
#guard
  frRaider1.keywords == #[.counted .frenzy 2] &&
  frHasteRaider.keywords == #[Keyword.haste, .counted .frenzy 1] &&
  frGlassCannon.keywords == #[.counted .frenzy 3] &&
  frZeroPower.keywords == #[.counted .frenzy 2] &&
  frZeroFrenzy.keywords == #[.counted .frenzy 0] &&
  frDoubleSame.keywords == #[.counted .frenzy 1, .counted .frenzy 1] &&
  frDoubleMixed.keywords == #[.counted .frenzy 1, .counted .frenzy 2] &&
  frFirstStriker.keywords == #[Keyword.firstStrike, .counted .frenzy 2] &&
  frDoubleStriker.keywords == #[Keyword.doubleStrike, .counted .frenzy 2] &&
  frTrampler.keywords == #[Keyword.trample, .counted .frenzy 3] &&
  frLifelinker.keywords == #[Keyword.lifelink, .counted .frenzy 3] &&
  frInfecter.keywords == #[Keyword.infect, .counted .frenzy 2] &&
  frMyriadFrenzy.keywords == #[Keyword.myriad, .counted .frenzy 2] &&
  (KeywordAbility.counted .frenzy 1).isCumulative &&
  (KeywordAbility.counted .frenzy 0).matchesTag (.param (.counted .frenzy)) &&
  (KeywordAbility.counted .frenzy 3).matchesTag (.param (.counted .frenzy)) &&
  !(KeywordAbility.counted .frenzy 1).matchesTag (.param (.counted .bushido)) &&
  KeywordTag.ofOracle? "frenzy" == some (.param (.counted .frenzy)) &&
  (KeywordTag.param (.counted .frenzy)).oracleName == "frenzy" &&
  CountedKeyword.ofOracle? "frenzy" == some .frenzy &&
  CountedKeyword.frenzy.oracleName == "frenzy" &&
  (KeywordAbility.counted .frenzy 1).displayOrder == 112 &&
  -- Pure CR 702.68a expansion check
  (let exp := KeywordAbility.expand (.counted .frenzy 2)
   exp.triggeredAbilities.size == 1 &&
   exp.staticAbilities.isEmpty &&
   exp.activatedAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   exp.triggeredAbilities[0]!.word == .whenever &&
   exp.triggeredAbilities[0]!.pattern == .attackersUnblocked (.sameAs .this) .any &&
   !exp.triggeredAbilities[0]!.pattern.usesLookBack &&
   !exp.triggeredAbilities[0]!.pattern.isAttackTrigger &&
   exp.triggeredAbilities[0]!.effect.body == Instruction.pumpFixed .this 2 0) &&
  -- Layer 3 HasTextChange identity on `.counted .frenzy N` (CR 612.2)
  HasTextChange.applyTextChanges
    #[.replaceColorWord .red .blue, .replaceCreatureType .sliver .goblin]
    (KeywordAbility.counted .frenzy 2) == .counted .frenzy 2 &&
  -- Negative parse guards: bare/word/negative/variable/extra-token Frenzy must fail
  Parser.parseKeywordAbility "frenzy" == none &&
  Parser.parseKeywordAbility "Frenzy" == none &&
  Parser.parseKeywordAbility "frenzy one" == none &&
  Parser.parseKeywordAbility "frenzy -1" == none &&
  Parser.parseKeywordAbility "frenzy X" == none &&
  Parser.parseKeywordAbility "frenzy 1 2" == none &&
  (match parseOracleCard "Bad Frenzy\n{R}\nCreature — Goblin\n1/1\nFrenzy" with
   | .ok c => c.modellingError?.isSome | .error _ => true) &&
  (match parseOracleCard "Bad Frenzy Word\n{R}\nCreature — Goblin\n1/1\nFrenzy one" with
   | .ok c => c.modellingError?.isSome | .error _ => true) &&
  -- Canonical ToOracle round-trip across all Frenzy test cards
  [frFrenzySliver, frRaider1, frHasteRaider, frGlassCannon, frZeroPower, frZeroFrenzy,
   frDoubleSame, frDoubleMixed, frFirstStriker, frDoubleStriker, frTrampler, frLifelinker,
   frInfecter, frMyriadFrenzy, frSneakFrenzy, frSwitchCandidate, frMorphRaider,
   frGlobalLord, frTribalLord, frGrantSpell, frMassGrantSpell, frEquipment, frAura,
   frTokenMaker, frMaxSpeedCard, frSolvedCase, frInfinityCard, frBackupCard,
   frPredicateBuff, frPredicateDepFirstStrike, frWithoutCantBlock, frLoseFrenzy2,
   frLoseAllInstant, frCantHaveFrenzy1, frClone, frStifle, frMurder, frPing, frBounce,
   frBlink, frPhaseOutSpell, frStealInstant, frSetBase11, frSwitchPT, frExtraCombat,
   frVehicle, frTestPlaneswalker, frSliverDoubler, frAttackDoubler].all frRoundtripOk &&
  frRaider1.renderFullOracle.contains "Frenzy 2" &&
  (frDoubleSame.renderFullOracle.splitOn "Frenzy 1").length == 3 &&
  frFrenzySliver.renderFullOracle.contains "Sliver creatures have frenzy 1." &&
  frGrantSpell.renderFullOracle.contains "Target creature gains frenzy 2 until end of turn." &&
  frPredicateBuff.renderFullOracle.contains "Creatures with frenzy get +1/+1." &&
  frWithoutCantBlock.renderFullOracle.contains "Creature without frenzy can't block." &&
  frLoseFrenzy2.renderFullOracle.contains "Target creature loses frenzy 2 until end of turn." &&
  frCantHaveFrenzy1.renderFullOracle.contains "Creatures your opponents control can't have frenzy 1."

/-! ### 2. CR 702.68a: Core Unblocked Semantics, Non-Trigger Guards, Timing & `Frenzy 0` -/

-- 2a. Unblocked attacker triggers via stack (priority before pump), boosts ONLY power (+N/+0,
-- toughness unchanged so 1 damage still kills a 1/1 with Frenzy 3), and deals boosted combat damage
#guard
  let g0 := addPermanent frMain frGlassCannon ⟨0⟩ ⟨0⟩
  let rId := (namedPermanent g0 "Glass Berserker Test").id
  let gStack := frDeclareBlockersToStack (frAttackIntoBlockers g0 #[rId]) #[]
  let onStackOk :=
    gStack.step == .declareBlockers &&
    gStack.stack.size == 1 &&
    gStack.power (gStack.object! rId) == 1 &&
    gStack.toughness (gStack.object! rId) == 1
  let gRes := Idle.settle gStack 20
  let resolvedPumpOk :=
    gRes.stack.isEmpty &&
    gRes.power (gRes.object! rId) == 4 &&
    gRes.toughness (gRes.object! rId) == 1
  let gPost := skipTo gRes .postcombatMain 60
  let combatDmgOk :=
    frLife gPost ⟨1⟩ == 16 &&
    gPost.power (gPost.object! rId) == 4 &&
    gPost.toughness (gPost.object! rId) == 1
  -- Toughness is NOT boosted: 1 damage (Ping) after Frenzy 3 resolves still kills 4/1!
  let gPing0 := addToHand (frEveryColor gRes ⟨1⟩ 2) frPing ⟨1⟩
  let pingCard := (handCardNamed gPing0 ⟨1⟩ "Ping Frenzy Test").id
  let gPingP1 := mustApply gPing0 ⟨0⟩ .pass
  let gPingDone := Idle.settle (mustApply (mustApply (mustApply gPingP1 ⟨1⟩ (.cast pingCard)) ⟨1⟩ (.target (.permanent rId))) ⟨1⟩ .pay) 30
  let toughnessUnchangedOk := !onBattlefield gPingDone "Glass Berserker Test"
  onStackOk && resolvedPumpOk && combatDmgOk && toughnessUnchangedOk

-- 2b. Non-trigger guards (CR 509.1h / 509.3g / 702.68a):
-- blocked by 1 creature, blocked by 2 creatures, blocked-then-blocker-destroyed,
-- blocking creature with Frenzy, and blocked Trampler with Frenzy all do NOT trigger Frenzy!
#guard
  -- (i) Blocked by 1 creature -> no Frenzy trigger
  let gB1 := addPermanent (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frVanilla22 ⟨1⟩ ⟨1⟩
  let b1Atk := (namedPermanent gB1 "Frenzied Raider Test").id
  let b1Blk := (namedPermanent gB1 "Vanilla Bear Frenzy Test").id
  let gB1Stack := frDeclareBlockersToStack (frAttackIntoBlockers gB1 #[b1Atk]) #[(b1Blk, b1Atk)]
  let blockedOneNoTrig :=
    gB1Stack.stack.isEmpty &&
    gB1Stack.power (gB1Stack.object! b1Atk) == 1
  -- (ii) Blocked by 2 creatures -> no Frenzy trigger
  let gB2 := addPermanent (addPermanent (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frVanilla22 ⟨1⟩ ⟨1⟩) frVanilla22B ⟨1⟩ ⟨1⟩
  let b2Atk := (namedPermanent gB2 "Frenzied Raider Test").id
  let b2Blk1 := (namedPermanent gB2 "Vanilla Bear Frenzy Test").id
  let b2Blk2 := (namedPermanent gB2 "Vanilla Bear B Frenzy Test").id
  let gB2Stack := frDeclareBlockersToStack (frAttackIntoBlockers gB2 #[b2Atk]) #[(b2Blk1, b2Atk), (b2Blk2, b2Atk)]
  let blockedTwoNoTrig := gB2Stack.stack.isEmpty && gB2Stack.power (gB2Stack.object! b2Atk) == 1
  -- (iii) Blocked and then its sole blocker is destroyed during Declare Blockers (CR 509.1h / 509.3g):
  -- creature remains blocked and Frenzy NEVER triggers!
  let gRm0 := addToHand (frEveryColor gB1Stack ⟨0⟩ 4) frMurder ⟨0⟩
  let rmSpell := (handCardNamed gRm0 ⟨0⟩ "Destroy Frenzy Target Test").id
  let gRmDone := Idle.settle (mustApply (mustApply (mustApply gRm0 ⟨0⟩ (.cast rmSpell)) ⟨0⟩ (.target (.permanent b1Blk))) ⟨0⟩ .pay) 30
  let gRmPost := skipTo gRmDone .postcombatMain 60
  let blockerDestroyedNoTrig :=
    !onBattlefield gRmDone "Vanilla Bear Frenzy Test" &&
    gRmDone.stack.isEmpty &&
    gRmDone.power (gRmDone.object! b1Atk) == 1 &&
    frLife gRmPost ⟨1⟩ == 20
  -- (iv) Blocking creature with Frenzy does NOT trigger when blocking (contrast with Bushido!)
  let gDef0 := addPermanent (addPermanent frMain frVanilla22 ⟨0⟩ ⟨0⟩) frRaider1 ⟨1⟩ ⟨1⟩
  let defAtk := (namedPermanent gDef0 "Vanilla Bear Frenzy Test").id
  let defBlk := (namedPermanent gDef0 "Frenzied Raider Test").id
  let gDefStack := frDeclareBlockersToStack (frAttackIntoBlockers gDef0 #[defAtk]) #[(defBlk, defAtk)]
  let blockingNoTrig :=
    gDefStack.stack.isEmpty &&
    gDefStack.power (gDefStack.object! defBlk) == 1
  -- (v) Blocked creature with Trample and Frenzy 3 does NOT trigger Frenzy (deals 4-1=3 trample damage, not 7-1=6!)
  let gTr0 := addPermanent (addPermanent frMain frTrampler ⟨0⟩ ⟨0⟩) frVanilla11 ⟨1⟩ ⟨1⟩
  let trAtk := (namedPermanent gTr0 "Charging Berserker Test").id
  let trBlk := (namedPermanent gTr0 "Vanilla Footman Frenzy Test").id
  let gTrStack := frDeclareBlockersToStack (frAttackIntoBlockers gTr0 #[trAtk]) #[(trBlk, trAtk)]
  let gTrPost := skipTo gTrStack .postcombatMain 80
  let blockedTrampleNoTrig :=
    gTrStack.stack.isEmpty &&
    gTrPost.power (gTrPost.object! trAtk) == 4 &&
    frLife gTrPost ⟨1⟩ == 17
  blockedOneNoTrig && blockedTwoNoTrig && blockerDestroyedNoTrig && blockingNoTrig && blockedTrampleNoTrig

-- 2c. Entering attacking before vs. after Declare Blockers (Myriad CR 509.3g vs. Sneak CR 508.4 / 702.190),
-- Planeswalker attacks (unblocked vs. blocked), and `Frenzy 0`
#guard
  -- (i) Myriad + Frenzy 2 in 3-player FFA: token enters attacking during Declare Attackers;
  -- when not blocked in Declare Blockers, BOTH original and Myriad token trigger Frenzy 2 (CR 509.3g)!
  let gMy0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := gMy0.activePlayer
  let opps3 := gMy0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let gMy1 := addPermanent gMy0 frMyriadFrenzy ap3 ap3
  let myId := (namedPermanent gMy1 "Legion Berserker Test").id
  let gMyAtk := skipToPending gMy1 .declareAttackers 40
  let gMyAfterAtk := mustApply gMyAtk ap3 (.declareAttackers #[myId] (defender := some opp3A))
  -- Resolve Myriad trigger in Declare Attackers (choosing Accept to create the attacking token copy for opp3B)
  let rec resolveMyriad (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.step == .declareBlockers && g.pending == .declareBlockers then g
      else
        match g.pending with
        | .resolutionChoice p (.chooseBool ..) => resolveMyriad (mustApply g p .accept) n
        | _ => resolveMyriad (applyIdle g) n
  let gMyBlk1 := resolveMyriad gMyAfterAtk 40
  let myTok? := gMyBlk1.battlefield.find? fun o => o.id != myId && o.printed.isToken && o.status.attacking
  let myriadTokenOk :=
    match myTok? with
    | none => false
    | some tok =>
      -- Both opp3A and opp3B declare no blockers
      let gMyBlk2 := mustApply gMyBlk1 gMyBlk1.currentBlockersPlayer (.declareBlockers #[])
      let gMyStack :=
        if gMyBlk2.pending == .declareBlockers then
          frStackWaitingTriggers (mustApply gMyBlk2 gMyBlk2.currentBlockersPlayer (.declareBlockers #[]))
        else frStackWaitingTriggers gMyBlk2
      let gMyRes := Idle.settle gMyStack 30
      gMyStack.stack.size == 2 &&
      gMyRes.power (gMyRes.object! myId) == 3 &&
      gMyRes.power (gMyRes.object! tok.id) == 3
  -- (ii) Sneak + Frenzy 2: enters attacking AFTER blockers are declared -> does NOT trigger Frenzy (CR 508.4 / 509.3g)!
  let gSn0 := addToHand (frEveryColor (addPermanent frMain frVanilla11 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) frSneakFrenzy ⟨0⟩
  let snInit := (namedPermanent gSn0 "Vanilla Footman Frenzy Test").id
  let snCard := (handCardNamed gSn0 ⟨0⟩ "Ambush Berserker Test").id
  let gSnUnb := frEveryColor (frDeclareBlockersToStack (frAttackIntoBlockers gSn0 #[snInit]) #[]) ⟨0⟩ 4
  let gSnCast := Idle.settle (mustApply (mustApply gSnUnb ⟨0⟩ (.castWithSneak snCard snInit)) ⟨0⟩ .pay) 30
  let snPerm? := gSnCast.battlefield.find? fun o => gSnCast.name o == "Ambush Berserker Test"
  let sneakNoTrigOk :=
    match snPerm? with
    | none => false
    | some snP =>
      snP.status.attacking &&
      gSnCast.stack.isEmpty &&
      gSnCast.power snP == 2 &&
      gSnCast.toughness snP == 2
  -- (iii) Attacking a planeswalker: unblocked triggers Frenzy 2 (deals 3 to PW loyalty 5 -> 2);
  -- blocked planeswalker attack does NOT trigger Frenzy!
  let gPw0 := addPermanent (addPermanent (FraRulingTests.enterPermanent frMain frTestPlaneswalker ⟨1⟩) frRaider1 ⟨0⟩ ⟨0⟩) frVanilla22 ⟨1⟩ ⟨1⟩
  let pwAtk := (namedPermanent gPw0 "Frenzied Raider Test").id
  let pwId := (namedPermanent gPw0 "Test Walker Frenzy").id
  let pwBlk := (namedPermanent gPw0 "Vanilla Bear Frenzy Test").id
  let gPwUnbStack := frDeclareBlockersToStack (frAttackIntoBlockers gPw0 #[pwAtk] (pwId? := some pwId)) #[]
  let gPwUnbPost := skipTo gPwUnbStack .postcombatMain 80
  let gPwBlkStack := frDeclareBlockersToStack (frAttackIntoBlockers gPw0 #[pwAtk] (pwId? := some pwId)) #[(pwBlk, pwAtk)]
  let planeswalkerOk :=
    gPwUnbStack.stack.size == 1 &&
    gPwUnbPost.power (gPwUnbPost.object! pwAtk) == 3 &&
    (gPwUnbPost.object! pwId).status.counterCount .loyalty == 2 &&
    gPwBlkStack.stack.isEmpty &&
    gPwBlkStack.power (gPwBlkStack.object! pwAtk) == 1
  -- (iv) `Frenzy 0` still triggers onto the stack when unblocked without altering P/T
  let gZ0 := addPermanent frMain frZeroFrenzy ⟨0⟩ ⟨0⟩
  let zId := (namedPermanent gZ0 "Calm Striker Test").id
  let gZStack := frDeclareBlockersToStack (frAttackIntoBlockers gZ0 #[zId]) #[]
  let gZRes := Idle.settle gZStack 20
  let frenzyZeroOk :=
    gZStack.stack.size == 1 &&
    gZRes.power (gZRes.object! zId) == 2 &&
    gZRes.toughness (gZRes.object! zId) == 2
  myriadTokenOk && sneakNoTrigOk && planeswalkerOk && frenzyZeroOk

-- 2d. Combat keyword timing (CR 509 / 510): 0/2 unblocked attacker, First strike, Double strike,
-- Lifelink, and Infect all receive Frenzy's +N/+0 in Declare Blockers BEFORE combat damage!
#guard
  -- (i) 0/2 with Frenzy 2 deals 2 combat damage when unblocked
  let gZp0 := addPermanent frMain frZeroPower ⟨0⟩ ⟨0⟩
  let zpId := (namedPermanent gZp0 "Silent Assassin Test").id
  let gZpPost := skipTo (frDeclareBlockersToStack (frAttackIntoBlockers gZp0 #[zpId]) #[]) .postcombatMain 80
  let zeroPowerOk :=
    gZpPost.power (gZpPost.object! zpId) == 2 &&
    frLife gZpPost ⟨1⟩ == 18
  -- (ii) First strike 2/2 with Frenzy 2 deals 4 combat damage
  let gFs0 := addPermanent frMain frFirstStriker ⟨0⟩ ⟨0⟩
  let fsId := (namedPermanent gFs0 "Swift Berserker Test").id
  let gFsPost := skipTo (frDeclareBlockersToStack (frAttackIntoBlockers gFs0 #[fsId]) #[]) .postcombatMain 80
  let firstStrikeOk :=
    gFsPost.power (gFsPost.object! fsId) == 4 &&
    frLife gFsPost ⟨1⟩ == 16
  -- (iii) Double strike 1/2 with Frenzy 2 becomes 3/2 in Declare Blockers -> deals 3 + 3 = 6 total damage!
  let gDs0 := addPermanent frMain frDoubleStriker ⟨0⟩ ⟨0⟩
  let dsId := (namedPermanent gDs0 "Twin-Strike Berserker Test").id
  let gDsPost := skipTo (frDeclareBlockersToStack (frAttackIntoBlockers gDs0 #[dsId]) #[]) .postcombatMain 100
  let doubleStrikeOk :=
    gDsPost.power (gDsPost.object! dsId) == 3 &&
    frLife gDsPost ⟨1⟩ == 14
  -- (iv) Lifelink 1/2 with Frenzy 3 deals 4 and gains 4 life (20 -> 24, opp 20 -> 16)
  let gLl0 := addPermanent frMain frLifelinker ⟨0⟩ ⟨0⟩
  let llId := (namedPermanent gLl0 "Sanguine Berserker Test").id
  let gLlPost := skipTo (frDeclareBlockersToStack (frAttackIntoBlockers gLl0 #[llId]) #[]) .postcombatMain 80
  let lifelinkOk :=
    frLife gLlPost ⟨0⟩ == 24 &&
    frLife gLlPost ⟨1⟩ == 16
  -- (v) Infect 1/2 with Frenzy 2 deals 3 poison counters (life stays 20)
  let gIn0 := addPermanent frMain frInfecter ⟨0⟩ ⟨0⟩
  let inId := (namedPermanent gIn0 "Blighted Berserker Test").id
  let gInPost := skipTo (frDeclareBlockersToStack (frAttackIntoBlockers gIn0 #[inId]) #[]) .postcombatMain 80
  let infectOk :=
    frLife gInPost ⟨1⟩ == 20 &&
    frPoison gInPost ⟨1⟩ == 3
  zeroPowerOk && firstStrikeOk && doubleStrikeOk && lifelinkOk && infectOk

/-! ### 3. Duration, Cleanup Expiry (CR 514.2), Multiple Combats & Mid-Stack Edge Cases -/

-- 3a. Bonus persists through postcombat main, expires at cleanup (CR 514.2),
-- and stacks across two combat phases in one turn before expiring at cleanup
#guard
  let g0 := addToHand (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frExtraCombat ⟨0⟩
  let rId := (namedPermanent g0 "Frenzied Raider Test").id
  let ecCard := (handCardNamed g0 ⟨0⟩ "Second Assault Frenzy Test").id
  let gPost1 := frEveryColor (skipTo (frDeclareBlockersToStack (frAttackIntoBlockers g0 #[rId]) #[]) .postcombatMain 80) ⟨0⟩ 6
  let combat1Ok :=
    gPost1.power (gPost1.object! rId) == 3 &&
    gPost1.toughness (gPost1.object! rId) == 1 &&
    frLife gPost1 ⟨1⟩ == 17
  -- Cast extra-combat sorcery in postcombat main, attack unblocked again -> 3 + 2 = 5 power -> deals 5 more (17 -> 12)!
  let gEcCast := Idle.settle (mustApply (mustApply gPost1 ⟨0⟩ (.cast ecCard)) ⟨0⟩ .pay) 30
  let gPost2 := skipTo (frDeclareBlockersToStack (frAttackIntoBlockers gEcCast #[rId]) #[]) .postcombatMain 80
  let combat2StackedOk :=
    gPost2.power (gPost2.object! rId) == 5 &&
    gPost2.toughness (gPost2.object! rId) == 1 &&
    frLife gPost2 ⟨1⟩ == 12
  -- Advance to Player 1's precombat main (past Cleanup CR 514.2) -> both +2/+0 bonuses expired -> back to 1/1!
  let gNext := frNextMainOf gPost2 ⟨1⟩
  let expiredAtCleanupOk :=
    gNext.power (gNext.object! rId) == 1 &&
    gNext.toughness (gNext.object! rId) == 1
  combat1Ok && combat2StackedOk && expiredAtCleanupOk

-- 3b. Mid-stack resolution edge cases: ability loss (CR 113.7a), controller change,
-- death, bounce, blink (CR 400.7), phasing out (CR 702.26b), and crewed Vehicle
#guard
  -- (i) Attacker loses all abilities while Frenzy trigger is on stack (CR 113.7a) -> trigger still gives +2/+0!
  let gLa0 := addToHand (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frLoseAllInstant ⟨0⟩
  let laId := (namedPermanent gLa0 "Frenzied Raider Test").id
  let laSpell := (handCardNamed gLa0 ⟨0⟩ "Humble Frenzy Test").id
  let gLaStack := frEveryColor (frDeclareBlockersToStack (frAttackIntoBlockers gLa0 #[laId]) #[]) ⟨0⟩ 4
  let gLaDone := Idle.settle (mustApply (mustApply (mustApply gLaStack ⟨0⟩ (.cast laSpell)) ⟨0⟩ (.target (.permanent laId))) ⟨0⟩ .pay) 30
  let loseAllAfterTrigOk :=
    gLaDone.power (gLaDone.object! laId) == 3 &&
    gLaDone.toughness (gLaDone.object! laId) == 1
  -- (ii) Controller change while Frenzy trigger is on stack -> trigger still gives +2/+0 to the creature!
  let gCc0 := addToHand (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frStealInstant ⟨1⟩
  let ccId := (namedPermanent gCc0 "Frenzied Raider Test").id
  let ccSpell := (handCardNamed gCc0 ⟨1⟩ "Steal Frenzy Test").id
  let gCcStack := frDeclareBlockersToStack (frAttackIntoBlockers gCc0 #[ccId]) #[]
  let gCcP1 := frEveryColor (mustApply gCcStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gCcDone := Idle.settle (mustApply (mustApply (mustApply gCcP1 ⟨1⟩ (.cast ccSpell)) ⟨1⟩ (.target (.permanent ccId))) ⟨1⟩ .pay) 30
  let ctrlChangeOk :=
    gCcDone.controlledBy (gCcDone.object! ccId) ⟨1⟩ &&
    gCcDone.power (gCcDone.object! ccId) == 3 &&
    gCcDone.toughness (gCcDone.object! ccId) == 1
  -- (iii) Attacker destroyed before Frenzy resolves -> resolves safely with no error
  let gDk0 := addToHand (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frMurder ⟨1⟩
  let dkId := (namedPermanent gDk0 "Frenzied Raider Test").id
  let dkSpell := (handCardNamed gDk0 ⟨1⟩ "Destroy Frenzy Target Test").id
  let gDkStack := frDeclareBlockersToStack (frAttackIntoBlockers gDk0 #[dkId]) #[]
  let gDkP1 := frEveryColor (mustApply gDkStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gDkDone := Idle.settle (mustApply (mustApply (mustApply gDkP1 ⟨1⟩ (.cast dkSpell)) ⟨1⟩ (.target (.permanent dkId))) ⟨1⟩ .pay) 30
  let deadSafeOk := !onBattlefield gDkDone "Frenzied Raider Test" && gDkDone.stack.isEmpty
  -- (iv) Attacker bounced before Frenzy resolves (CR 400.7) -> resolves safely, card sits in hand
  let gBo0 := addToHand (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frBounce ⟨0⟩
  let boId := (namedPermanent gBo0 "Frenzied Raider Test").id
  let boSpell := (handCardNamed gBo0 ⟨0⟩ "Unsummon Frenzy Test").id
  let gBoStack := frEveryColor (frDeclareBlockersToStack (frAttackIntoBlockers gBo0 #[boId]) #[]) ⟨0⟩ 4
  let gBoDone := Idle.settle (mustApply (mustApply (mustApply gBoStack ⟨0⟩ (.cast boSpell)) ⟨0⟩ (.target (.permanent boId))) ⟨0⟩ .pay) 30
  let bounceOk :=
    !onBattlefield gBoDone "Frenzied Raider Test" &&
    (gBoDone.player ⟨0⟩).hand.any (fun id => gBoDone.name (gBoDone.object! id) == "Frenzied Raider Test")
  -- (v) Attacker blinked before Frenzy resolves (CR 400.7) -> new object does NOT get +2/+0!
  let gBl0 := addToHand (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frBlink ⟨0⟩
  let blId := (namedPermanent gBl0 "Frenzied Raider Test").id
  let blSpell := (handCardNamed gBl0 ⟨0⟩ "Blink Frenzy Test").id
  let gBlStack := frEveryColor (frDeclareBlockersToStack (frAttackIntoBlockers gBl0 #[blId]) #[]) ⟨0⟩ 4
  let gBlDone := Idle.settle (mustApply (mustApply (mustApply gBlStack ⟨0⟩ (.cast blSpell)) ⟨0⟩ (.target (.permanent blId))) ⟨0⟩ .pay) 30
  let blNew := namedPermanent gBlDone "Frenzied Raider Test"
  let blinkOk :=
    blNew.id != blId &&
    gBlDone.power blNew == 1 &&
    gBlDone.toughness blNew == 1
  -- (vi) Attacker phased out before Frenzy resolves (CR 702.26b) -> does NOT receive +2/+0!
  let gPh0 := addToHand (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frPhaseOutSpell ⟨0⟩
  let phId := (namedPermanent gPh0 "Frenzied Raider Test").id
  let phSpell := (handCardNamed gPh0 ⟨0⟩ "Phase Out Frenzy Test").id
  let gPhStack := frEveryColor (frDeclareBlockersToStack (frAttackIntoBlockers gPh0 #[phId]) #[]) ⟨0⟩ 4
  let gPhDone := Idle.settle (mustApply (mustApply (mustApply gPhStack ⟨0⟩ (.cast phSpell)) ⟨0⟩ (.target (.permanent phId))) ⟨0⟩ .pay) 30
  let phasedOutOk :=
    (gPhDone.object! phId).status.phasedOut &&
    !gPhDone.activeEffects.any (fun (_, s) => match s with | .pump oid _ _ => oid == phId | _ => false)
  -- (vii) Crewed Vehicle with Frenzy 2 triggers when unblocked and deals 4 combat damage!
  let gVh0 := addPermanent (addPermanent frMain frVehicle ⟨0⟩ ⟨0⟩) frVanilla22 ⟨0⟩ ⟨0⟩
  let vhId := (namedPermanent gVh0 "Frenzy Chariot Test").id
  let pilotId := (namedPermanent gVh0 "Vanilla Bear Frenzy Test").id
  let gVhCrewed := Idle.settle (mustApply (mustApply gVh0 ⟨0⟩ (.activate vhId 0)) ⟨0⟩ (.choosePermanents #[pilotId])) 20
  let gVhStack := frDeclareBlockersToStack (frAttackIntoBlockers gVhCrewed #[vhId]) #[]
  let gVhPost := skipTo gVhStack .postcombatMain 80
  let vehicleOk :=
    gVhStack.stack.size == 1 &&
    gVhPost.power (gVhPost.object! vhId) == 4 &&
    gVhPost.toughness (gVhPost.object! vhId) == 2 &&
    frLife gVhPost ⟨1⟩ == 16
  loseAllAfterTrigOk && ctrlChangeOk && deadSafeOk && bounceOk && blinkOk && phasedOutOk && vehicleOk

/-! ### 4. CR 702.68b: Cumulative Multiple Instances -/

#guard
  -- (i) Printed duplicate `Frenzy 1, frenzy 1` -> 2 independent triggers -> +2/+0 (4/2)
  let gDs0 := addPermanent frMain frDoubleSame ⟨0⟩ ⟨0⟩
  let dsId := (namedPermanent gDs0 "Twin-Fury Berserker Test").id
  let gDsStack := frDeclareBlockersToStack (frAttackIntoBlockers gDs0 #[dsId]) #[]
  let gDsRes := Idle.settle gDsStack 20
  let dupSameOk :=
    gDsStack.stack.size == 2 &&
    gDsRes.power (gDsRes.object! dsId) == 4 &&
    gDsRes.toughness (gDsRes.object! dsId) == 2
  -- (ii) Printed mixed `Frenzy 1, frenzy 2` -> prompts CR 603.3b trigger ordering -> +3/+0 (5/2)
  let gDm0 := addPermanent frMain frDoubleMixed ⟨0⟩ ⟨0⟩
  let dmId := (namedPermanent gDm0 "Raging Berserker Test").id
  let gDmRaw := mustApply (frAttackIntoBlockers gDm0 #[dmId]) ⟨1⟩ (.declareBlockers #[])
  let dmPromptedOrder := gDmRaw.pending == .chooseTriggerToStack ⟨0⟩ && gDmRaw.waitingTriggers.size == 2
  let gDmStack := frStackWaitingTriggers gDmRaw
  let gDmRes := Idle.settle gDmStack 20
  let dupMixedOk :=
    dmPromptedOrder &&
    gDmStack.stack.size == 2 &&
    gDmRes.power (gDmRes.object! dmId) == 5 &&
    gDmRes.toughness (gDmRes.object! dmId) == 2
  -- (iii) *Stifle* counters ONE of the two triggers on `Frenzy 1, frenzy 2`: only the other resolves (3/2 or 4/2, NOT 5/2!)
  let gSt0 := addToHand (addPermanent frMain frDoubleMixed ⟨0⟩ ⟨0⟩) frStifle ⟨1⟩
  let stId := (namedPermanent gSt0 "Raging Berserker Test").id
  let stCard := (handCardNamed gSt0 ⟨1⟩ "Stifle Frenzy Test").id
  let gStStack := frDeclareBlockersToStack (frAttackIntoBlockers gSt0 #[stId]) #[]
  let topTrigId := gStStack.stack.back!.objectId
  let gStP1 := frEveryColor (mustApply gStStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gStDone := Idle.settle (mustApply (mustApply (mustApply gStP1 ⟨1⟩ (.cast stCard)) ⟨1⟩ (.target (.card topTrigId))) ⟨1⟩ .pay) 30
  let stifleOneOk :=
    gStStack.stack.size == 2 &&
    ((gStDone.power (gStDone.object! stId) == 3 && gStDone.toughness (gStDone.object! stId) == 2) ||
     (gStDone.power (gStDone.object! stId) == 4 && gStDone.toughness (gStDone.object! stId) == 2))
  -- (iv) Two *Frenzy Sliver*s (`All Sliver creatures have frenzy 1.` x2) + vanilla Sliver (1/1):
  -- unblocked vanilla Sliver has two separate Frenzy 1 instances -> 2 triggers -> 3/1!
  let gSl0 := addPermanent (addPermanent (addPermanent frMain frFrenzySliver ⟨0⟩ ⟨0⟩) frFrenzySliver ⟨0⟩ ⟨0⟩) frVanillaSliver ⟨0⟩ ⟨0⟩
  let slVan := (namedPermanent gSl0 "Metallic Sliver Frenzy Test").id
  let gSlStack := frDeclareBlockersToStack (frAttackIntoBlockers gSl0 #[slVan]) #[]
  let gSlRes := Idle.settle gSlStack 20
  let doubleFrenzySliverOk :=
    gSlStack.stack.size == 2 &&
    gSlRes.power (gSlRes.object! slVan) == 3 &&
    gSlRes.toughness (gSlRes.object! slVan) == 1
  -- (v) Printed Frenzy 2 + Global Lord (Frenzy 1) + Equipment (Frenzy 2) -> 3 triggers -> +5/+0 (1/1 -> 6/1)!
  let gTri0 := frEveryColor (addPermanent (addPermanent (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frGlobalLord ⟨0⟩ ⟨0⟩) frEquipment ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let triR := (namedPermanent gTri0 "Frenzied Raider Test").id
  let triEq := (namedPermanent gTri0 "Axe of Frenzy Test").id
  let gTriEq := Idle.settle (mustApply (mustApply (mustApply gTri0 ⟨0⟩ (.activate triEq 0)) ⟨0⟩ (.target (.permanent triR))) ⟨0⟩ .pay) 20
  let gTriStack := frDeclareBlockersToStack (frAttackIntoBlockers gTriEq #[triR]) #[]
  let gTriRes := Idle.settle gTriStack 30
  let tripleStackOk :=
    gTriStack.stack.size == 3 &&
    gTriRes.power (gTriRes.object! triR) == 6 &&
    gTriRes.toughness (gTriRes.object! triR) == 1
  -- (vi) Double-cast temporary grant (`Bloodlust Frenzy`: Frenzy 2) on vanilla 2/2 -> 2 triggers -> +4/+0 (6/2), then expires at cleanup!
  let gDc0 := addToHand (addToHand (frEveryColor (addPermanent frMain frVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) frGrantSpell ⟨0⟩) frGrantSpell ⟨0⟩
  let dcBear := (namedPermanent gDc0 "Vanilla Bear Frenzy Test").id
  let dcSp1 := (handCardNamed gDc0 ⟨0⟩ "Bloodlust Frenzy Test").id
  let gDc1 := Idle.settle (mustApply (mustApply (mustApply gDc0 ⟨0⟩ (.cast dcSp1)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let dcSp2 := (handCardNamed gDc1 ⟨0⟩ "Bloodlust Frenzy Test").id
  let gDc2 := Idle.settle (mustApply (mustApply (mustApply gDc1 ⟨0⟩ (.cast dcSp2)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let gDcStack := frDeclareBlockersToStack (frAttackIntoBlockers gDc2 #[dcBear]) #[]
  let gDcRes := Idle.settle gDcStack 20
  let gDcPost := skipTo gDcRes .postcombatMain 80
  let gDcNext := frNextMainOf gDcPost ⟨1⟩
  let doubleTempOk :=
    gDcStack.stack.size == 2 &&
    gDcRes.power (gDcRes.object! dcBear) == 6 &&
    gDcRes.toughness (gDcRes.object! dcBear) == 2 &&
    frLife gDcPost ⟨1⟩ == 14 &&
    onBattlefield gDcNext "Vanilla Bear Frenzy Test" &&
    gDcNext.power (gDcNext.object! dcBear) == 2 &&
    gDcNext.effectiveKeywords (gDcNext.object! dcBear) == #[]
  dupSameOk && dupMixedOk && stifleOneOk && doubleFrenzySliverOk && tripleStackOk && doubleTempOk

/-! ### 5. CR 613 Layers (1a, 3, 6, 7b–7d), Face-Down (CR 708), CR 603.2d Doubling, Multiplayer, 2HG & Replay -/

-- 5a. Layer 1a Copy (CR 707.2) and Layer 3 Text-Change immunity (CR 612.2)
#guard
  -- Clone copying Hasty Marauder (Haste, Frenzy 1) copies Frenzy 1 and triggers when unblocked!
  let gCp0 := addPermanent (addToHand (frEveryColor frMain ⟨0⟩ 6) frClone ⟨0⟩) frHasteRaider ⟨0⟩ ⟨0⟩
  let hrId := (namedPermanent gCp0 "Hasty Marauder Test").id
  let clCard := (handCardNamed gCp0 ⟨0⟩ "Frenzy Clone Test").id
  let gCpPrompt := mustApply (mustApply (mustApply (mustApply gCp0 ⟨0⟩ (.cast clCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpEnt : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some hrId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gCpPrompt 20
    | _ => Idle.settle gCpPrompt 20
  let clonePerm? := gCpEnt.battlefield.find? fun o => o.id != hrId && gCpEnt.name o == "Hasty Marauder Test"
  let copyPrintedOk :=
    match clonePerm? with
    | none => false
    | some cl =>
      let gClStack := frDeclareBlockersToStack (frAttackIntoBlockers gCpEnt #[cl.id]) #[]
      let gClRes := Idle.settle gClStack 20
      gClStack.stack.size == 1 &&
      gClRes.power (gClRes.object! cl.id) == 3 &&
      gClRes.toughness (gClRes.object! cl.id) == 2
  -- Clone copying a vanilla creature with a temporary Layer 6 Frenzy 2 grant does NOT copy Frenzy!
  let gT0 := addPermanent (addToHand (frEveryColor frMain ⟨0⟩ 6) frClone ⟨0⟩) frVanilla22 ⟨0⟩ ⟨0⟩
  let tSrc := (namedPermanent gT0 "Vanilla Bear Frenzy Test").id
  let gT1 := gT0.createEffect
    (.layered (.objects #[tSrc]) (.abilities { keywords := #[.counted .frenzy 2] } .none) .untilEndOfTurn)
  let tClCard := (handCardNamed gT1 ⟨0⟩ "Frenzy Clone Test").id
  let gTPrompt := mustApply (mustApply (mustApply (mustApply gT1 ⟨0⟩ (.cast tClCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gTEnt : Game :=
    match gTPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some tSrc) with
      | some cid => Idle.settle (mustApply gTPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gTPrompt 20
    | _ => Idle.settle gTPrompt 20
  let tClone? := gTEnt.battlefield.find? fun o => o.id != tSrc && gTEnt.name o == "Vanilla Bear Frenzy Test"
  let tempNotCopiedOk :=
    (gTEnt.effectiveKeywords (gTEnt.object! tSrc)).contains (.counted .frenzy 2) &&
    match tClone? with
    | some cl => !(gTEnt.effectiveKeywords cl).contains (.counted .frenzy 2)
    | none => false
  -- Layer 3 Text-Change immunity (CR 612.2): text changes leave Frenzy intact and triggering!
  let gTc0 := addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩
  let tcId := (namedPermanent gTc0 "Frenzied Raider Test").id
  let gTc1 := gTc0.createEffect (.layered (.objects #[tcId]) (.text (.replaceColorWord .red .blue)) .untilEndOfTurn)
    |>.createEffect (.layered (.objects #[tcId]) (.text (.replaceCreatureType .goblin .elf)) .untilEndOfTurn)
  let gTcStack := frDeclareBlockersToStack (frAttackIntoBlockers gTc1 #[tcId]) #[]
  let gTcRes := Idle.settle gTcStack 20
  let textChangeOk :=
    gTcStack.stack.size == 1 &&
    gTcRes.power (gTcRes.object! tcId) == 3 &&
    gTcRes.toughness (gTcRes.object! tcId) == 1
  copyPrintedOk && tempNotCopiedOk && textChangeOk

-- 5b. Layer 6 Grants: *Frenzy Sliver* (grants to all Slivers incl. itself & opponent's Slivers, NOT non-Slivers),
-- Tribal lord (`Other Slivers you control`), Aura, Emblem, Token with Frenzy,
-- `Max speed —` (incl. CR 702.178b non-battlefield guard), `Solved —`, `∞ —`, and `Backup`
#guard
  -- *Frenzy Sliver* grants Frenzy 1 to itself, your other Sliver, and opponent's Sliver, NOT to non-Slivers!
  let gFs0 := addPermanent (addPermanent (addPermanent frMain frFrenzySliver ⟨0⟩ ⟨0⟩) frVanillaSliver ⟨0⟩ ⟨0⟩) frVanilla22 ⟨0⟩ ⟨0⟩
  let fsSliver := (namedPermanent gFs0 "Frenzy Sliver Test").id
  let fsOtherSliver := (namedPermanent gFs0 "Metallic Sliver Frenzy Test").id
  let fsBear := (namedPermanent gFs0 "Vanilla Bear Frenzy Test").id
  let gFsSelfRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gFs0 #[fsSliver]) #[]) 20
  let gFsOtherRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gFs0 #[fsOtherSliver]) #[]) 20
  let gFsBearStack := frDeclareBlockersToStack (frAttackIntoBlockers gFs0 #[fsBear]) #[]
  let frenzySliverOk :=
    gFsSelfRes.power (gFsSelfRes.object! fsSliver) == 2 &&
    gFsSelfRes.toughness (gFsSelfRes.object! fsSliver) == 1 &&
    gFsOtherRes.power (gFsOtherRes.object! fsOtherSliver) == 2 &&
    gFsBearStack.stack.isEmpty
  -- Tribal lord (`Other Slivers you control have frenzy 2`) grants to other Sliver, NOT itself and NOT Bear
  let gTr0 := addPermanent (addPermanent (addPermanent frMain frTribalLord ⟨0⟩ ⟨0⟩) frVanillaSliver ⟨0⟩ ⟨0⟩) frVanilla22 ⟨0⟩ ⟨0⟩
  let trLord := (namedPermanent gTr0 "Sliver Chieftain Test").id
  let trSliv := (namedPermanent gTr0 "Metallic Sliver Frenzy Test").id
  let trBear := (namedPermanent gTr0 "Vanilla Bear Frenzy Test").id
  let gTrSlivRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gTr0 #[trSliv]) #[]) 20
  let gTrLordStack := frDeclareBlockersToStack (frAttackIntoBlockers gTr0 #[trLord]) #[]
  let gTrBearStack := frDeclareBlockersToStack (frAttackIntoBlockers gTr0 #[trBear]) #[]
  let tribalOk :=
    gTrSlivRes.power (gTrSlivRes.object! trSliv) == 3 &&
    gTrLordStack.stack.isEmpty &&
    gTrBearStack.stack.isEmpty
  -- Aura grant
  let gAu0 := addPermanent frMain frVanilla22 ⟨0⟩ ⟨0⟩
  let auBear := namedPermanent gAu0 "Vanilla Bear Frenzy Test"
  let gAu1 := addAttachedAura gAu0 frAura auBear ⟨0⟩ ⟨0⟩
  let gAuRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gAu1 #[auBear.id]) #[]) 20
  let auraOk := gAuRes.power (gAuRes.object! auBear.id) == 4 && gAuRes.toughness (gAuRes.object! auBear.id) == 2
  -- Command-zone Emblem grant
  let embDef : CardDef := {
    name := "Frenzy Emblem"
    types := #[]
    staticAbilities := frGlobalLord.staticAbilities
  }
  let gEmb0 := (addPermanent frMain frVanilla22 ⟨0⟩ ⟨0⟩).createCommandObject ⟨0⟩ embDef
  let embBear := (namedPermanent gEmb0 "Vanilla Bear Frenzy Test").id
  let gEmbRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gEmb0 #[embBear]) #[]) 20
  let emblemOk := gEmbRes.power (gEmbRes.object! embBear) == 3 && gEmbRes.toughness (gEmbRes.object! embBear) == 2
  -- Token created with haste and Frenzy 2 attacks immediately and gets +2/+0 (3/1)!
  let gTk0 := addToHand (frEveryColor frMain ⟨0⟩ 4) frTokenMaker ⟨0⟩
  let tkSpell := (handCardNamed gTk0 ⟨0⟩ "Summon Berserker Test").id
  let gTk1 := Idle.settle (mustApply (mustApply gTk0 ⟨0⟩ (.cast tkSpell)) ⟨0⟩ .pay) 20
  let tkObj? := gTk1.battlefield.find? fun o => o.printed.isToken && gTk1.controlledBy o ⟨0⟩ && gTk1.hasSubtype o .goblin
  let tokenOk :=
    match tkObj? with
    | none => false
    | some tk =>
      let gTkStack := frDeclareBlockersToStack (frAttackIntoBlockers gTk1 #[tk.id]) #[]
      let gTkRes := Idle.settle gTkStack 20
      gTkStack.stack.size == 1 &&
      gTkRes.power (gTkRes.object! tk.id) == 3 &&
      gTkRes.toughness (gTkRes.object! tk.id) == 1
  -- Max speed — Frenzy 2: inactive at speed 3, active at speed 4 on battlefield, NEVER granted in hand (CR 702.178b)!
  let gMs0 := addToHand (addPermanent frMain frMaxSpeedCard ⟨0⟩ ⟨0⟩) frMaxSpeedCard ⟨0⟩
  let msId := (namedPermanent gMs0 "Speed Marauder Test").id
  let msHandId := (handCardNamed gMs0 ⟨0⟩ "Speed Marauder Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let gMs3Stack := frDeclareBlockersToStack (frAttackIntoBlockers gMs3 #[msId]) #[]
  let gMs4Res := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gMs4 #[msId]) #[]) 20
  let maxSpeedOk :=
    gMs3Stack.stack.isEmpty &&
    gMs4Res.power (gMs4Res.object! msId) == 4 &&
    gMs4Res.toughness (gMs4Res.object! msId) == 2 &&
    (gMs4.effectiveKeywords (gMs4.object! msHandId)).isEmpty
  -- Solved — Creatures you control have frenzy 1
  let gSol0 := addPermanent (addPermanent frMain frSolvedCase ⟨0⟩ ⟨0⟩) frVanilla22 ⟨0⟩ ⟨0⟩
  let solCase := (namedPermanent gSol0 "Case of the Blood Frenzy Test").id
  let solBear := (namedPermanent gSol0 "Vanilla Bear Frenzy Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCase)
  let solvedOk :=
    (frDeclareBlockersToStack (frAttackIntoBlockers gSol0 #[solBear]) #[]).stack.isEmpty &&
    (let gSolRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gSol1 #[solBear]) #[]) 20
     gSolRes.power (gSolRes.object! solBear) == 3 && gSolRes.toughness (gSolRes.object! solBear) == 2)
  -- ∞ — Frenzy 2
  let gInf0 := addPermanent frMain frInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Berserker Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (frDeclareBlockersToStack (frAttackIntoBlockers gInf0 #[infId]) #[]).stack.isEmpty &&
    (let gInfRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gInf1 #[infId]) #[]) 20
     gInfRes.power (gInfRes.object! infId) == 4 && gInfRes.toughness (gInfRes.object! infId) == 2)
  -- Backup 1 + Frenzy 2 transfers Frenzy 2 onto another creature until EOT!
  let gBk0 := addPermanent (addToHand (frEveryColor frMain ⟨0⟩ 6) frBackupCard ⟨0⟩) frVanilla22 ⟨0⟩ ⟨0⟩
  let bkBear := (namedPermanent gBk0 "Vanilla Bear Frenzy Test").id
  let bkCard := (handCardNamed gBk0 ⟨0⟩ "Frenzy Instructor Test").id
  let gBkEtb := mustApply (mustApply (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBear))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gBkResolved #[bkBear]) #[]) 20
  -- 2/2 + 1/+1 counter from Backup 1 = 3/3, + Frenzy 2 = 5/3!
  let backupOk :=
    gBkRes.power (gBkRes.object! bkBear) == 5 &&
    gBkRes.toughness (gBkRes.object! bkBear) == 3
  frenzySliverOk && tribalOk && auraOk && emblemOk && tokenOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 5c. Layer 6 Removals, Timestamps (CR 613.7a), `cantHaveKeywords` (CR 101.2),
-- Dependencies (CR 613.8), Keyword Predicates (battlefield & graveyard), and Layer 7b / 7d interactions
#guard
  -- Selective `loseKeywords` removes Frenzy 2 while preserving Frenzy 1 on `Frenzy 1, frenzy 2`!
  let gRem0 := addToHand (frEveryColor (addPermanent frMain frDoubleMixed ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) frLoseFrenzy2 ⟨0⟩
  let remId := (namedPermanent gRem0 "Raging Berserker Test").id
  let remSpell := (handCardNamed gRem0 ⟨0⟩ "Calm Frenzy Test").id
  let gRem1 := Idle.settle (mustApply (mustApply (mustApply gRem0 ⟨0⟩ (.cast remSpell)) ⟨0⟩ (.target (.permanent remId))) ⟨0⟩ .pay) 20
  let gRemStack := frDeclareBlockersToStack (frAttackIntoBlockers gRem1 #[remId]) #[]
  let gRemRes := Idle.settle gRemStack 20
  let selectiveLoseOk :=
    gRemStack.stack.size == 1 &&
    gRemRes.power (gRemRes.object! remId) == 3 &&
    gRemRes.toughness (gRemRes.object! remId) == 2
  -- `loseAllAbilities` BEFORE declare blockers prevents Frenzy from triggering
  let gLa0 := addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩
  let laId := (namedPermanent gLa0 "Frenzied Raider Test").id
  let gLa1 := gLa0.createEffect (.layered (.objects #[laId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllBeforeOk := (frDeclareBlockersToStack (frAttackIntoBlockers gLa1 #[laId]) #[]).stack.isEmpty
  -- CR 613.7a timestamps: loseAll then grant Frenzy 1 -> triggers; grant Frenzy 1 then loseAll -> does NOT trigger
  let gTsA0 := addPermanent frMain frVanilla22 ⟨0⟩ ⟨0⟩
  let tsAId := (namedPermanent gTsA0 "Vanilla Bear Frenzy Test").id
  let gTsA2 := (gTsA0.createEffect (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[.counted .frenzy 1] } .none) .untilEndOfTurn)
  let tsLoseThenGrantOk := (frDeclareBlockersToStack (frAttackIntoBlockers gTsA2 #[tsAId]) #[]).stack.size == 1
  let gTsB2 := (gTsA0.createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[.counted .frenzy 1] } .none) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)
  let tsGrantThenLoseOk := (frDeclareBlockersToStack (frAttackIntoBlockers gTsB2 #[tsAId]) #[]).stack.isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses opponent's Frenzy 1 (printed & later-granted), keeps Frenzy 2!
  let gCh0 := addPermanent (addPermanent frMain frDoubleMixed ⟨0⟩ ⟨0⟩) frCantHaveFrenzy1 ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Raging Berserker Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[.counted .frenzy 1] } .none) .untilEndOfTurn)
  let gChStack := frDeclareBlockersToStack (frAttackIntoBlockers gCh1 #[chId]) #[]
  let gChRes := Idle.settle gChStack 20
  let cantHaveOk :=
    gChStack.stack.size == 1 &&
    gChRes.power (gChRes.object! chId) == 4 &&
    gChRes.toughness (gChRes.object! chId) == 2
  -- CR 613.8 Layer 6 dependency: `"Creatures with frenzy have first strike."` + `"All Sliver creatures have frenzy 1."`
  -- in BOTH timestamp orders!
  let gDep1 := addPermanent (addPermanent (addPermanent frMain frPredicateDepFirstStrike ⟨0⟩ ⟨0⟩) frVanillaSliver ⟨0⟩ ⟨0⟩) frFrenzySliver ⟨0⟩ ⟨0⟩
  let depSliv1 := (namedPermanent gDep1 "Metallic Sliver Frenzy Test").id
  let gDep2 := addPermanent (addPermanent (addPermanent frMain frFrenzySliver ⟨0⟩ ⟨0⟩) frVanillaSliver ⟨0⟩ ⟨0⟩) frPredicateDepFirstStrike ⟨0⟩ ⟨0⟩
  let depSliv2 := (namedPermanent gDep2 "Metallic Sliver Frenzy Test").id
  let depOk :=
    gDep1.hasFirstStrike (gDep1.object! depSliv1) &&
    gDep2.hasFirstStrike (gDep2.object! depSliv2)
  -- Keyword predicates: `"Creatures with frenzy get +1/+1"` (includes Frenzy 0!),
  -- `"Creatures without frenzy can't block"`, and graveyard creature-with-frenzy query!
  let gPr0 := insertObject
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent frMain frPredicateBuff ⟨0⟩ ⟨0⟩) frWithoutCantBlock ⟨0⟩ ⟨0⟩) frZeroFrenzy ⟨0⟩ ⟨0⟩) frVanilla22 ⟨1⟩ ⟨1⟩) frRaider1 ⟨1⟩ ⟨1⟩)
    frHasteRaider ⟨0⟩ (.graveyard ⟨0⟩)
  let prZ := (namedPermanent gPr0 "Calm Striker Test").id
  let prVan := (namedPermanent gPr0 "Vanilla Bear Frenzy Test").id
  let prRdr := (namedPermanent gPr0 "Frenzied Raider Test").id
  let gPrBlk := frAttackIntoBlockers gPr0 #[prZ]
  let gyFrenzyMatches :=
    EvalExpr.evalObjects gPr0 { controller := ⟨0⟩ }
      (.inZones .yourGraveyard (.all #[.hasType .creature, .hasKeyword (.param (.counted .frenzy))]))
  let predOk :=
    gPr0.power (gPr0.object! prZ) == 3 && gPr0.toughness (gPr0.object! prZ) == 3 &&
    gPr0.power (gPr0.object! prRdr) == 2 && gPr0.toughness (gPr0.object! prRdr) == 2 &&
    gPr0.power (gPr0.object! prVan) == 2 &&
    !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prZ) &&
    gPrBlk.canBlock (gPrBlk.object! prRdr) (gPrBlk.object! prZ) &&
    frIsErr (gPrBlk.declareBlockers ⟨1⟩ #[(prVan, prZ)]) &&
    frIsOk (gPrBlk.declareBlockers ⟨1⟩ #[(prRdr, prZ)]) &&
    gyFrenzyMatches.size == 1
  -- Layer 7b setBasePT + Layer 7c Frenzy: set base P/T to 1/1 on 2/2 with Frenzy 1+2 (+3/+0) -> 4/1!
  let gL7b0 := addToHand (addPermanent frMain frDoubleMixed ⟨0⟩ ⟨0⟩) frSetBase11 ⟨0⟩
  let l7bId := (namedPermanent gL7b0 "Raging Berserker Test").id
  let l7bSpell := (handCardNamed gL7b0 ⟨0⟩ "Shrink Base Frenzy Test").id
  let gL7bRes := frEveryColor (Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gL7b0 #[l7bId]) #[]) 20) ⟨0⟩ 4
  let gL7bShrunk := Idle.settle (mustApply (mustApply (mustApply gL7bRes ⟨0⟩ (.cast l7bSpell)) ⟨0⟩ (.target (.permanent l7bId))) ⟨0⟩ .pay) 20
  let layer7bOk :=
    gL7bShrunk.power (gL7bShrunk.object! l7bId) == 4 &&
    gL7bShrunk.toughness (gL7bShrunk.object! l7bId) == 1
  -- Layer 7d switchPT + Layer 7c Frenzy: 1/5 Frenzy 2 gets +2/+0 -> 3/5 -> switched -> 5/3!
  let gL7d0 := addToHand (addPermanent frMain frSwitchCandidate ⟨0⟩ ⟨0⟩) frSwitchPT ⟨0⟩
  let l7dId := (namedPermanent gL7d0 "Bulwark Berserker Test").id
  let l7dSpell := (handCardNamed gL7d0 ⟨0⟩ "Switch Stats Frenzy Test").id
  let gL7dRes := frEveryColor (Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gL7d0 #[l7dId]) #[]) 20) ⟨0⟩ 4
  let gL7dSw := Idle.settle (mustApply (mustApply (mustApply gL7dRes ⟨0⟩ (.cast l7dSpell)) ⟨0⟩ (.target (.permanent l7dId))) ⟨0⟩ .pay) 20
  let layer7dOk :=
    gL7dSw.power (gL7dSw.object! l7dId) == 5 &&
    gL7dSw.toughness (gL7dSw.object! l7dId) == 3
  selectiveLoseOk && loseAllBeforeOk && tsLoseThenGrantOk && tsGrantThenLoseOk &&
    cantHaveOk && depOk && predOk && layer7bOk && layer7dOk

-- 5d. Face-down Morph masking (CR 708.2a): hidden while face down, works if turned face up before
-- blockers, does NOT retroactively trigger if turned face up after blockers, and Layer 6 grant works face down
#guard
  let gFd0 := frEveryColor (addPermanent frMain frMorphRaider ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let mId := (namedPermanent gFd0 "Masked Marauder Test").id
  let gFd := setFaceDown gFd0 mId true
  -- (i) Face down when unblocked -> no Frenzy trigger, stays 2/2
  let gFdStack := frDeclareBlockersToStack (frAttackIntoBlockers gFd #[mId]) #[]
  let faceDownNoTrig := gFdStack.stack.isEmpty && gFdStack.power (gFdStack.object! mId) == 2
  -- (ii) Turning face up AFTER blockers are declared (in declare-blockers priority) does NOT retroactively trigger Frenzy!
  let gTurnedAfter := Idle.settle (mustApply (mustApply (frEveryColor gFdStack ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let afterBlockNoRetroOk :=
    !(gTurnedAfter.object! mId).status.faceDown &&
    gTurnedAfter.stack.isEmpty &&
    gTurnedAfter.power (gTurnedAfter.object! mId) == 2
  -- (iii) Turning face up BEFORE blockers are declared -> Frenzy 2 triggers -> 4/2!
  let gTurnedBefore := Idle.settle (mustApply (mustApply gFd ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gBeforeStack := frDeclareBlockersToStack (frAttackIntoBlockers gTurnedBefore #[mId]) #[]
  let gBeforeRes := Idle.settle gBeforeStack 20
  let beforeBlockTriggersOk :=
    gBeforeStack.stack.size == 1 &&
    gBeforeRes.power (gBeforeRes.object! mId) == 4 &&
    gBeforeRes.toughness (gBeforeRes.object! mId) == 2
  -- (iv) Face-down Morph granted Frenzy 2 in Layer 6 -> triggers while still face down -> 4/2!
  let gFdGrant := gFd.createEffect
    (.layered (.objects #[mId]) (.abilities { keywords := #[.counted .frenzy 2] } .none) .untilEndOfTurn)
  let gFdGrantStack := frDeclareBlockersToStack (frAttackIntoBlockers gFdGrant #[mId]) #[]
  let gFdGrantRes := Idle.settle gFdGrantStack 20
  let faceDownGrantOk :=
    (gFdGrantRes.object! mId).status.faceDown &&
    gFdGrantStack.stack.size == 1 &&
    gFdGrantRes.power (gFdGrantRes.object! mId) == 4 &&
    gFdGrantRes.toughness (gFdGrantRes.object! mId) == 2
  faceDownNoTrig && afterBlockNoRetroOk && beforeBlockTriggersOk && faceDownGrantOk

-- 5e. CR 603.2d trigger doubling (Sliver doubler doubles Frenzy; attack-trigger doubler does NOT per CR 509.3g),
-- 3-player FFA (mixed blocked/unblocked + CR 506.4c / 509.1h / 800.4 departed defender before & during Declare Blockers),
-- Two-Headed Giant joint blocking & shared team life (CR 810.7 / 805.10d / 810.9), and `Game.replayEvents` determinism
#guard
  -- (i) Sliver permanent trigger doubler DOUBLES Frenzy 1 -> 2 triggers -> +2/+0 (3/1)
  let gSd0 := addPermanent (addPermanent frMain frSliverDoubler ⟨0⟩ ⟨0⟩) frFrenzySliver ⟨0⟩ ⟨0⟩
  let sdSliv := (namedPermanent gSd0 "Frenzy Sliver Test").id
  let gSdStack := frDeclareBlockersToStack (frAttackIntoBlockers gSd0 #[sdSliv]) #[]
  let gSdRes := Idle.settle gSdStack 20
  let sliverDoublerOk :=
    gSdStack.stack.size == 2 &&
    gSdRes.power (gSdRes.object! sdSliv) == 3 &&
    gSdRes.toughness (gSdRes.object! sdSliv) == 1
  -- (ii) Attack-trigger-only doubler does NOT double Frenzy 1 (CR 509.3g) -> 1 trigger -> +1/+0 (2/1)
  let gAd0 := addPermanent (addPermanent frMain frAttackDoubler ⟨0⟩ ⟨0⟩) frFrenzySliver ⟨0⟩ ⟨0⟩
  let adSliv := (namedPermanent gAd0 "Frenzy Sliver Test").id
  let gAdStack := frDeclareBlockersToStack (frAttackIntoBlockers gAd0 #[adSliv]) #[]
  let gAdRes := Idle.settle gAdStack 20
  let attackDoublerNoDoubleOk :=
    gAdStack.stack.size == 1 &&
    gAdRes.power (gAdRes.object! adSliv) == 2 &&
    gAdRes.toughness (gAdRes.object! adSliv) == 1
  -- (iii-a) 3-player FFA: attack Player 1 (blocked) and Player 2 (unblocked) simultaneously ->
  -- ONLY the unblocked attacker triggers Frenzy!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let g3p1 := addPermanent (addPermanent (addPermanent g3p0 frRaider1 ap3 ap3) frHasteRaider ap3 ap3) frVanilla22 opp3A opp3A
  let r3 := (namedPermanent g3p1 "Frenzied Raider Test").id
  let h3 := (namedPermanent g3p1 "Hasty Marauder Test").id
  let blk3A := (namedPermanent g3p1 "Vanilla Bear Frenzy Test").id
  let g3pAtk := skipToPending g3p1 .declareAttackers 40
  let g3pDecl := mustApply g3pAtk ap3 (.declareAttackers #[r3, h3] (each := #[some opp3A, some opp3B]))
  let g3pBlk1 := skipToPending g3pDecl .declareBlockers 40
  -- opp3A blocks r3; opp3B leaves h3 unblocked
  let g3pBlk2 := mustApply g3pBlk1 opp3A (.declareBlockers #[(blk3A, r3)])
  let g3pStack := frStackWaitingTriggers (mustApply g3pBlk2 opp3B (.declareBlockers #[]))
  let g3pRes := Idle.settle g3pStack 30
  let threePlayerMixedOk :=
    g3pStack.stack.size == 1 &&
    g3pRes.power (g3pRes.object! r3) == 1 &&
    g3pRes.power (g3pRes.object! h3) == 3
  -- (iii-b) 3-player FFA CR 506.4c / 509.1h / 509.3g / 800.4: Player 0 attacks ONLY Player 1 with Frenzy 2;
  -- Player 1 concedes BEFORE Declare Blockers (during Declare Attackers priority) while Player 2 lives ->
  -- attacker remains attacking (CR 506.4c), becomes unblocked in Declare Blockers (`Turns.lean`, CR 509.1h),
  -- and triggers Frenzy 2 (+2/+0 -> 3/1)!
  let g3d0 := addPermanent g3p0 frRaider1 ap3 ap3
  let r3d := (namedPermanent g3d0 "Frenzied Raider Test").id
  let g3dAtk := mustApply (skipToPending g3d0 .declareAttackers 40) ap3 (.declareAttackers #[r3d] (defender := some opp3A))
  let g3dConc := mustApply g3dAtk opp3A .concede
  let g3dPost := skipTo g3dConc .postcombatMain 80
  let departedBeforeBlockersOk :=
    !g3dPost.over &&
    !g3dPost.stillInGame opp3A &&
    g3dPost.power (g3dPost.object! r3d) == 3 &&
    g3dPost.toughness (g3dPost.object! r3d) == 1
  -- (iii-c) 3-player FFA CR 506.4c / 509.1h / 800.4j: Player 1 concedes DURING `Pending.declareBlockers` ->
  -- `Leaving/Redirect.lean` emits `remainedUnblocked` -> triggers Frenzy 2 (+2/+0 -> 3/1)!
  let g3eBlk := frAttackIntoBlockers g3d0 #[r3d] (defender := opp3A)
  let g3eConc := mustApply g3eBlk opp3A .concede
  let g3ePost := skipTo g3eConc .postcombatMain 80
  let departedDuringBlockersOk :=
    !g3ePost.over &&
    !g3ePost.stillInGame opp3A &&
    g3ePost.power (g3ePost.object! r3d) == 3 &&
    g3ePost.toughness (g3ePost.object! r3d) == 1
  -- (iv) Two-Headed Giant (CR 810.7 / 805.10d / 810.9):
  -- (a) Teammate `oppB` blocks Frenzy attacker attacking `oppA` -> blocked -> Frenzy does NOT trigger!
  -- (b) Unblocked against defending team -> Frenzy 2 triggers once (1/1 -> 3/1) and deals 3 to team life (30 -> 27)!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let oppTeam := g2h0.livingPlayers.filter fun pl => pl.id != p0 && !g2h0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g2h1 := addPermanent (addPermanent g2h0 frRaider1 p0 p0) frVanilla22 oppB oppB
  let r2h := (namedPermanent g2h1 "Frenzied Raider Test").id
  let blkB2h := (namedPermanent g2h1 "Vanilla Bear Frenzy Test").id
  let g2hBlk := frAttackIntoBlockers g2h1 #[r2h] (defender := oppA)
  let g2hBlockedStack := frDeclareBlockersToStack g2hBlk #[(blkB2h, r2h)]
  let g2hUnbStack := frDeclareBlockersToStack g2hBlk #[]
  let g2hUnbPost := skipTo g2hUnbStack .postcombatMain 80
  let twoHgOk :=
    g2hBlockedStack.stack.isEmpty &&
    g2hBlockedStack.power (g2hBlockedStack.object! r2h) == 1 &&
    g2hUnbStack.stack.size == 1 &&
    g2hUnbPost.power (g2hUnbPost.object! r2h) == 3 &&
    frLife g2hUnbPost oppA == 27 &&
    frLife g2hUnbPost oppB == 27
  -- (v) Deterministic `Game.replayEvents` replay matches live post-combat state!
  let gRp0 := addPermanent frMain frDoubleMixed ⟨0⟩ ⟨0⟩
  let rpId := (namedPermanent gRp0 "Raging Berserker Test").id
  let gRpEnd := skipTo (frDeclareBlockersToStack (frAttackIntoBlockers gRp0 #[rpId]) #[]) .postcombatMain 100
  let replayed := Game.replayEvents gRpEnd.events
  let replayOk :=
    replayed == gRpEnd &&
    replayed.power (replayed.object! rpId) == 5 &&
    replayed.toughness (replayed.object! rpId) == 2 &&
    frLife replayed ⟨1⟩ == 15
  sliverDoublerOk && attackDoublerNoDoubleOk && threePlayerMixedOk &&
    departedBeforeBlockersOk && departedDuringBlockersOk && twoHgOk && replayOk

end Mtg.Engine.Tests
