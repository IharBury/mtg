import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Bushido (CR 702.45)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.45 (`702.45a–b`):
- Parser, AST, `CountedKeyword.bushido`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `HasTextChange` identity,
  negative bare/invalid parse guards, and `renderFullOracle` structural `BEq CardDef`
  round-trips across standalone, inline, duplicate, static/tribal/temporary/mass grant,
  Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup,
  keyword-predicate (`with` / `without bushido`), `loseKeywords`, and `cantHaveKeywords`
  Oracle forms
- CR 702.45a core blocking & becoming-blocked semantics: unblocked attackers do not
  trigger; blocked attackers and blocking creatures each trigger in Declare Blockers
  step before combat damage; multi-blocked attackers trigger only once (CR 509.3c);
  both attacker and blocker with Bushido stack in APNAP order (CR 603.3b); attacking
  a planeswalker (blocked vs. unblocked); `Bushido 0` still triggers onto the stack
  without altering P/T; First strike, Double strike, Trample, and Lifelink combat
  damage timing (CR 509 / 510)
- Duration, cleanup expiry (CR 514.2), multiple combat phases in a single turn, and
  mid-stack resolution edge cases (blocker removed before resolution, attacker loses
  all abilities after triggering per CR 113.7a, controller change, leave-battlefield
  & blink per CR 400.7, phasing out per CR 702.26b, and animated noncreature becoming
  noncreature while trigger is on stack per CR 611.2c)
- CR 702.45b cumulative multiple instances (printed duplicate `Bushido 1` + `Bushido 1`,
  mixed `Bushido 1` + `Bushido 2`, printed + static lord + Equipment stacking, *Stifle*
  countering one trigger while the other resolves, and double-cast temporary grant with
  cleanup expiry)
- CR 613 Layers 1a, 3, 6, and 7b–7d: clones/copies (CR 707.2), Layer 3 text-change
  immunity (CR 612.2), Layer 6 grants (global & tribal statics, Equipment, Aura, Emblem,
  `Max speed —` incl. CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup,
  tokens), Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a
  timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, keyword
  predicates (`with` / `without bushido`), Layer 7b base P/T setting, and Layer 7d P/T
  switching
- Face-down Morph/Manifest masking (CR 708.2a: hidden face down, turning face up before
  vs. after blockers are declared, and Layer 6 grant while face down)
- CR 603.2d trigger doubling (permanent trigger doubler doubles Bushido; attack-trigger-only
  doubler does not), Two-Headed Giant joint blocking (CR 810.7 / 805.10d), and
  `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def buMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def buEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def buRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def buStackWaitingTriggers (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack _ => go (applyIdle g) n
      | _ => g
  go g 16

/-- Advance from precombat main into declare blockers with `attackerIds` attacking `defender`
(or `pwId?` if attacking a planeswalker). -/
private def buAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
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
private def buDeclareBlockersToStack (g : Game) (blocks : Array (ObjectId × ObjectId)) : Game :=
  let bp := g.currentBlockersPlayer
  buStackWaitingTriggers (mustApply g bp (.declareBlockers blocks))

/-- Advance to the next `Step.precombatMain` of `p`. -/
private def buNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def buIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def buIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.45a–b) -/

private def buDevotedRetainer : CardDef :=
  fromOracle [
    "Devoted Retainer Test", "{W}", "Creature — Human Samurai", "1/1",
    "Bushido 1 (Whenever this creature blocks or becomes blocked, it gets +1/+1 until end of turn.)"
  ]

private def buKitsuneBlademaster : CardDef :=
  fromOracle [
    "Kitsune Blademaster Test", "{2}{W}", "Creature — Fox Samurai", "2/2",
    "First strike, bushido 1 (Whenever this creature blocks or becomes blocked, it gets +1/+1 until end of turn.)"
  ]

private def buKonda : CardDef :=
  fromOracle [
    "Konda, Lord of Eiganjo Test", "{5}{W}{W}", "Legendary Creature — Human Samurai", "3/3",
    "Vigilance, indestructible",
    "Bushido 5 (Whenever this creature blocks or becomes blocked, it gets +5/+5 until end of turn.)"
  ]

private def buRoninHoundmaster : CardDef :=
  fromOracle [
    "Ronin Houndmaster Test", "{2}{R}", "Creature — Human Samurai", "2/2",
    "Haste",
    "Bushido 1 (Whenever this creature blocks or becomes blocked, it gets +1/+1 until end of turn.)"
  ]

private def buZero : CardDef :=
  fromOracle [
    "Humble Initiate Test", "{W}", "Creature — Human Samurai", "2/2",
    "Bushido 0"
  ]

private def buDoubleSame : CardDef :=
  fromOracle [
    "Twin-Blade Samurai Test", "{2}{W}", "Creature — Human Samurai", "2/2",
    "Bushido 1, bushido 1"
  ]

private def buDoubleMixed : CardDef :=
  fromOracle [
    "Master Duelist Test", "{3}{W}", "Creature — Human Samurai", "2/2",
    "Bushido 1, bushido 2"
  ]

private def buDoubleStrike : CardDef :=
  fromOracle [
    "Twin-Strike Samurai Test", "{3}{W}{W}", "Creature — Human Samurai", "2/3",
    "Double strike, bushido 2"
  ]

private def buTrampler : CardDef :=
  fromOracle [
    "Charging Samurai Test", "{3}{G}", "Creature — Human Samurai", "3/3",
    "Trample, bushido 2"
  ]

private def buLifelinker : CardDef :=
  fromOracle [
    "Serene Samurai Test", "{2}{W}", "Creature — Human Samurai", "2/2",
    "Lifelink, bushido 2"
  ]

private def buSwitchCandidate : CardDef :=
  fromOracle [
    "Stalwart Samurai Test", "{2}{W}", "Creature — Human Samurai", "1/4",
    "Bushido 2"
  ]

private def buMorphSamurai : CardDef :=
  fromOracle [
    "Masked Ronin Test", "{2}{W}", "Creature — Human Samurai", "2/2",
    "Bushido 2",
    "Morph {1}{W}"
  ]

private def buVanilla11 : CardDef :=
  fromOracle [
    "Vanilla Footman 1/1 Test", "{W}", "Creature — Human Soldier", "1/1"
  ]

private def buVanilla22 : CardDef :=
  fromOracle [
    "Vanilla Bear 2/2 Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def buVanilla22B : CardDef :=
  fromOracle [
    "Vanilla Bear B Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def buVanilla33 : CardDef :=
  fromOracle [
    "Vanilla Beast 3/3 Test", "{2}{G}", "Creature — Beast", "3/3"
  ]

private def buVanilla48 : CardDef :=
  fromOracle [
    "Vanilla Colossus 4/8 Test", "{4}{G}", "Creature — Giant", "4/8"
  ]

private def buVanillaSamurai : CardDef :=
  fromOracle [
    "Uninitiated Samurai Test", "{1}{W}", "Creature — Human Samurai", "2/2"
  ]

private def buGlobalLord : CardDef :=
  fromOracle [
    "Dojo Sensei Test", "{2}{W}", "Creature — Human Samurai", "2/2",
    "Creatures you control have bushido 1."
  ]

private def buTribalLord : CardDef :=
  fromOracle [
    "Samurai Banneret Test", "{2}{W}", "Creature — Human Samurai", "2/2",
    "Other Samurai you control have bushido 2."
  ]

private def buGrantSpell : CardDef :=
  fromOracle [
    "Battle Focus Test", "{W}", "Instant",
    "Target creature gains bushido 2 until end of turn."
  ]

private def buMassGrantSpell : CardDef :=
  fromOracle [
    "Call to Bushido Test", "{1}{W}", "Instant",
    "Creatures you control gain bushido 1 until end of turn."
  ]

private def buEquipment : CardDef :=
  fromOracle [
    "Katana of Honor Test", "{2}", "Artifact — Equipment",
    "Equipped creature has bushido 2.",
    "Equip {1}"
  ]

private def buAura : CardDef :=
  fromOracle [
    "Code of Honor Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has bushido 2."
  ]

private def buTokenMaker : CardDef :=
  fromOracle [
    "Summon Retainer Test", "{1}{W}", "Sorcery",
    "Create a 1/1 white Samurai creature token with bushido 1."
  ]

private def buMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Ronin Test", "{2}{R}", "Creature — Human Samurai", "2/2",
    "Max speed — Bushido 2"
  ]

private def buSolvedCase : CardDef :=
  fromOracle [
    "Case of the Iron Blade Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have bushido 1."
  ]

private def buInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Samurai Test", "{2}{W}", "Artifact Creature — Construct Samurai", "2/2",
    "{1}: Harness Harnessed Samurai Test.",
    "∞ — Bushido 2"
  ]

private def buBackupCard : CardDef :=
  fromOracle [
    "Bushido Instructor Test", "{3}{W}", "Creature — Human Samurai", "2/2",
    "Backup 1",
    "Bushido 2"
  ]

private def buPredicateBuff : CardDef :=
  fromOracle [
    "Eiganjo Standard Test", "{2}{W}", "Enchantment",
    "Creatures with bushido get +1/+1."
  ]

private def buPredicateDepFirstStrike : CardDef :=
  fromOracle [
    "Honor Discipline Test", "{2}{W}", "Enchantment",
    "Creatures with bushido have first strike."
  ]

private def buWithoutCantBlock : CardDef :=
  fromOracle [
    "Honor Duel Gate Test", "{2}{W}", "Enchantment",
    "Creatures without bushido can't block."
  ]

private def buLoseBushido2 : CardDef :=
  fromOracle [
    "Disarm Bushido Test", "{W}", "Instant",
    "Target creature loses bushido 2 until end of turn."
  ]

private def buLoseAllInstant : CardDef :=
  fromOracle [
    "Humble Blade Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def buCantHaveBushido1 : CardDef :=
  fromOracle [
    "Dishonor Decree Test", "{2}{B}", "Enchantment",
    "Creatures your opponents control can't have bushido 1."
  ]

private def buClone : CardDef :=
  fromOracle [
    "Samurai Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Samurai Clone Test enter as a copy of any creature on the battlefield."
  ]

private def buStifle : CardDef :=
  fromOracle [
    "Stifle Bushido Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def buMurder : CardDef :=
  fromOracle [
    "Destroy Creature Test", "{1}{B}", "Instant",
    "Destroy target creature."
  ]

private def buShock : CardDef :=
  fromOracle [
    "Shock Bushido Test", "{R}", "Instant",
    "Shock Bushido Test deals 2 damage to any target."
  ]

private def buBounce : CardDef :=
  fromOracle [
    "Unsummon Bushido Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def buBlink : CardDef :=
  fromOracle [
    "Blink Bushido Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def buPhaseOutSpell : CardDef :=
  fromOracle [
    "Phase Out Bushido Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def buStealInstant : CardDef :=
  fromOracle [
    "Steal Bushido Test", "{2}{U}", "Instant",
    "Gain control of target creature until end of turn."
  ]

private def buSetBase11 : CardDef :=
  fromOracle [
    "Shrink Base Test", "{1}{U}", "Instant",
    "Target creature has base power and toughness 1/1 until end of turn."
  ]

private def buSwitchPT : CardDef :=
  fromOracle [
    "Switch Stats Test", "{U}", "Instant",
    "Switch target creature's power and toughness until end of turn."
  ]

private def buExtraCombat : CardDef :=
  fromOracle [
    "Second Assault Test", "{3}{R}", "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def buVehicle : CardDef :=
  fromOracle [
    "War Chariot Test", "{3}", "Artifact — Vehicle", "2/2",
    "Bushido 2",
    "Crew 1"
  ]

private def buTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Bushido", "{2}{W}", "Legendary Planeswalker — Tamiyo", "4",
    "+1: You gain 1 life."
  ]

private def buSamuraiDoubler : CardDef :=
  fromOracle [
    "Grand Sensei Test", "{3}{W}", "Enchantment",
    "If a triggered ability of a Samurai you control triggers, that ability triggers an additional time."
  ]

private def buAttackDoubler : CardDef :=
  fromOracle [
    "Attack Echo Test", "{2}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

-- 1a. Structural AST, keyword tags, expansion, TextChange identity, negative parse guards, and round-trips
#guard
  buDevotedRetainer.keywords == #[.counted .bushido 1] &&
  buKitsuneBlademaster.keywords == #[Keyword.firstStrike, .counted .bushido 1] &&
  buKonda.keywords == #[Keyword.vigilance, Keyword.indestructible, .counted .bushido 5] &&
  buRoninHoundmaster.keywords == #[Keyword.haste, .counted .bushido 1] &&
  buZero.keywords == #[.counted .bushido 0] &&
  buDoubleSame.keywords == #[.counted .bushido 1, .counted .bushido 1] &&
  buDoubleMixed.keywords == #[.counted .bushido 1, .counted .bushido 2] &&
  (KeywordAbility.counted .bushido 1).isCumulative &&
  (KeywordAbility.counted .bushido 0).matchesTag (.param (.counted .bushido)) &&
  (KeywordAbility.counted .bushido 5).matchesTag (.param (.counted .bushido)) &&
  KeywordTag.ofOracle? "bushido" == some (.param (.counted .bushido)) &&
  (KeywordTag.param (.counted .bushido)).oracleName == "bushido" &&
  CountedKeyword.ofOracle? "bushido" == some .bushido &&
  CountedKeyword.bushido.oracleName == "bushido" &&
  -- Pure CR 702.45a expansion check
  (let exp := KeywordAbility.expand (.counted .bushido 2)
   exp.triggeredAbilities.size == 1 &&
   exp.staticAbilities.isEmpty &&
   exp.activatedAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   exp.triggeredAbilities[0]!.word == .whenever &&
   exp.triggeredAbilities[0]!.pattern ==
     .or (.blocks (.sameAs .this)) (.becomesBlocked (.sameAs .this)) &&
   exp.triggeredAbilities[0]!.effect.body == Instruction.pumpFixed .this 2 2) &&
  -- Layer 3 HasTextChange identity on `.counted .bushido N` (CR 612.2)
  HasTextChange.applyTextChanges
    #[.replaceColorWord .white .blue, .replaceCreatureType .samurai .goblin]
    (KeywordAbility.counted .bushido 2) == .counted .bushido 2 &&
  -- Negative parse guards: bare/word/negative/variable/extra-token Bushido must fail
  Parser.parseKeywordAbility "bushido" == none &&
  Parser.parseKeywordAbility "Bushido" == none &&
  Parser.parseKeywordAbility "bushido one" == none &&
  Parser.parseKeywordAbility "bushido -1" == none &&
  Parser.parseKeywordAbility "bushido X" == none &&
  Parser.parseKeywordAbility "bushido 1 2" == none &&
  (match parseOracleCard "Bad Bushido\n{W}\nCreature — Human Samurai\n1/1\nBushido" with
   | .ok c => c.modellingError?.isSome | .error _ => true) &&
  (match parseOracleCard "Bad Bushido Word\n{W}\nCreature — Human Samurai\n1/1\nBushido one" with
   | .ok c => c.modellingError?.isSome | .error _ => true) &&
  -- Canonical ToOracle round-trip across all Bushido test cards
  [buDevotedRetainer, buKitsuneBlademaster, buKonda, buRoninHoundmaster, buZero,
   buDoubleSame, buDoubleMixed, buDoubleStrike, buTrampler, buLifelinker, buSwitchCandidate,
   buMorphSamurai, buGlobalLord, buTribalLord, buGrantSpell, buMassGrantSpell,
   buEquipment, buAura, buTokenMaker, buMaxSpeedCard, buSolvedCase, buInfinityCard,
   buBackupCard, buPredicateBuff, buPredicateDepFirstStrike, buWithoutCantBlock,
   buLoseBushido2, buLoseAllInstant, buCantHaveBushido1, buClone, buStifle,
   buMurder, buShock, buBounce, buBlink, buPhaseOutSpell, buStealInstant,
   buSetBase11, buSwitchPT, buExtraCombat, buVehicle, buTestPlaneswalker,
   buSamuraiDoubler, buAttackDoubler].all buRoundtripOk &&
  buDevotedRetainer.renderFullOracle.contains "Bushido 1" &&
  (buDoubleSame.renderFullOracle.splitOn "Bushido 1").length == 3 &&
  buGrantSpell.renderFullOracle.contains "Target creature gains bushido 2 until end of turn." &&
  buPredicateBuff.renderFullOracle.contains "Creatures with bushido get +1/+1." &&
  buWithoutCantBlock.renderFullOracle.contains "Creature without bushido can't block." &&
  buLoseBushido2.renderFullOracle.contains "Target creature loses bushido 2 until end of turn." &&
  buCantHaveBushido1.renderFullOracle.contains "Creatures your opponents control can't have bushido 1."

/-! ### 2. CR 702.45a: Core Blocking & Becoming-Blocked Semantics, Timing & `Bushido 0` -/

-- 2a. Unblocked attacker does NOT trigger; blocked attacker triggers once and survives 1/1 blocker;
-- blocking creature with Bushido triggers once and trades with 2/2 attacker
#guard
  -- Unblocked: 1/1 Bushido 1 deals 1 damage and never triggers
  let gUn0 := addPermanent buMain buDevotedRetainer ⟨0⟩ ⟨0⟩
  let unId := (namedPermanent gUn0 "Devoted Retainer Test").id
  let gUnBlk := buAttackIntoBlockers gUn0 #[unId]
  let gUnAfterBlk := buDeclareBlockersToStack gUnBlk #[]
  let unNoTrig := gUnAfterBlk.stack.isEmpty
  let gUnPost := skipTo gUnAfterBlk .postcombatMain 80
  let unblockedOk :=
    unNoTrig &&
    gUnPost.power (gUnPost.object! unId) == 1 &&
    gUnPost.toughness (gUnPost.object! unId) == 1 &&
    (gUnPost.player ⟨1⟩).life == 19
  -- Blocked attacker: 1/1 Bushido 1 blocked by 1/1 triggers once -> 2/2 -> kills 1/1, survives with 1 damage
  let gBa0 := addPermanent (addPermanent buMain buDevotedRetainer ⟨0⟩ ⟨0⟩) buVanilla11 ⟨1⟩ ⟨1⟩
  let baAtk := (namedPermanent gBa0 "Devoted Retainer Test").id
  let baBlk := (namedPermanent gBa0 "Vanilla Footman 1/1 Test").id
  let gBaStack := buDeclareBlockersToStack (buAttackIntoBlockers gBa0 #[baAtk]) #[(baBlk, baAtk)]
  let baOnStack := gBaStack.stack.size == 1 && gBaStack.power (gBaStack.object! baAtk) == 1
  let gBaRes := Idle.settle gBaStack 20
  let baBuffed := gBaRes.power (gBaRes.object! baAtk) == 2 && gBaRes.toughness (gBaRes.object! baAtk) == 2
  let gBaPost := skipTo gBaRes .postcombatMain 80
  let blockedAttackerOk :=
    baOnStack && baBuffed &&
    onBattlefield gBaPost "Devoted Retainer Test" &&
    !onBattlefield gBaPost "Vanilla Footman 1/1 Test" &&
    gBaPost.power (gBaPost.object! baAtk) == 2 &&
    gBaPost.toughness (gBaPost.object! baAtk) == 2 &&
    (gBaPost.object! baAtk).status.damage == 1
  -- Blocking creature: 1/1 Bushido 1 blocks 2/2 -> triggers once -> 2/2 -> trades with 2/2
  let gBb0 := addPermanent (addPermanent buMain buVanilla22 ⟨0⟩ ⟨0⟩) buDevotedRetainer ⟨1⟩ ⟨1⟩
  let bbAtk := (namedPermanent gBb0 "Vanilla Bear 2/2 Test").id
  let bbBlk := (namedPermanent gBb0 "Devoted Retainer Test").id
  let gBbStack := buDeclareBlockersToStack (buAttackIntoBlockers gBb0 #[bbAtk]) #[(bbBlk, bbAtk)]
  let bbOnStack := gBbStack.stack.size == 1 && gBbStack.stack[0]!.controller == ⟨1⟩
  let gBbRes := Idle.settle gBbStack 20
  let bbBuffed := gBbRes.power (gBbRes.object! bbBlk) == 2 && gBbRes.toughness (gBbRes.object! bbBlk) == 2
  let gBbPost := skipTo gBbRes .postcombatMain 80
  let blockerOk :=
    bbOnStack && bbBuffed &&
    !onBattlefield gBbPost "Vanilla Bear 2/2 Test" &&
    !onBattlefield gBbPost "Devoted Retainer Test"
  unblockedOk && blockedAttackerOk && blockerOk

-- 2b. CR 509.3c / 702.45a: Multi-blocked attacker triggers Bushido ONLY ONCE (NOT once per blocker);
-- both attacker and blocker with Bushido stack in APNAP order (CR 603.3b)
#guard
  -- Konda (3/3 Bushido 5) blocked by TWO 2/2s -> triggers ONCE -> 8/8 (NOT 13/13)
  let gMb0 := addPermanent (addPermanent (addPermanent buMain buKonda ⟨0⟩ ⟨0⟩) buVanilla22 ⟨1⟩ ⟨1⟩) buVanilla22B ⟨1⟩ ⟨1⟩
  let kondaId := (namedPermanent gMb0 "Konda, Lord of Eiganjo Test").id
  let blkA := (namedPermanent gMb0 "Vanilla Bear 2/2 Test").id
  let blkB := (namedPermanent gMb0 "Vanilla Bear B Test").id
  let gMbStack := buDeclareBlockersToStack (buAttackIntoBlockers gMb0 #[kondaId]) #[(blkA, kondaId), (blkB, kondaId)]
  let gMbRes := Idle.settle gMbStack 20
  let multiBlockOnceOk :=
    gMbStack.stack.size == 1 &&
    gMbRes.power (gMbRes.object! kondaId) == 8 &&
    gMbRes.toughness (gMbRes.object! kondaId) == 8
  -- Both attacker (P0) and blocker (P1) have Bushido 1: APNAP puts P0 on bottom, P1 on top -> P1 resolves first!
  let gAp0 := addPermanent (addPermanent buMain buDevotedRetainer ⟨0⟩ ⟨0⟩) buDevotedRetainer ⟨1⟩ ⟨1⟩
  let p0Sam := (gAp0.battlefield.find? fun o => gAp0.controlledBy o ⟨0⟩ && o.printed.name == "Devoted Retainer Test").get!.id
  let p1Sam := (gAp0.battlefield.find? fun o => gAp0.controlledBy o ⟨1⟩ && o.printed.name == "Devoted Retainer Test").get!.id
  let gApStack := buDeclareBlockersToStack (buAttackIntoBlockers gAp0 #[p0Sam]) #[(p1Sam, p0Sam)]
  let apnapOrderOk :=
    gApStack.stack.size == 2 &&
    gApStack.stack[0]!.controller == ⟨0⟩ &&
    gApStack.stack[1]!.controller == ⟨1⟩
  -- Resolve top trigger (P1's blocker) first: P1's Samurai is 2/2 while P0's attacker is still 1/1
  let gAfterTop := mustApply (mustApply gApStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let topFirstOk :=
    gAfterTop.stack.size == 1 &&
    gAfterTop.power (gAfterTop.object! p1Sam) == 2 &&
    gAfterTop.power (gAfterTop.object! p0Sam) == 1
  let gApRes := Idle.settle gAfterTop 20
  let bothBuffedOk :=
    gApRes.power (gApRes.object! p0Sam) == 2 && gApRes.toughness (gApRes.object! p0Sam) == 2 &&
    gApRes.power (gApRes.object! p1Sam) == 2 && gApRes.toughness (gApRes.object! p1Sam) == 2
  multiBlockOnceOk && apnapOrderOk && topFirstOk && bothBuffedOk

-- 2c. Attacking a planeswalker (blocked vs. unblocked) and `Bushido 0` (CR 107.1b / 702.45a)
#guard
  let gPw0 := addPermanent (addPermanent (FraRulingTests.enterPermanent buMain buTestPlaneswalker ⟨1⟩) buDevotedRetainer ⟨0⟩ ⟨0⟩) buVanilla11 ⟨1⟩ ⟨1⟩
  let pwId := (namedPermanent gPw0 "Test Walker Bushido").id
  let samId := (namedPermanent gPw0 "Devoted Retainer Test").id
  let blkId := (namedPermanent gPw0 "Vanilla Footman 1/1 Test").id
  let gPwBlk := buAttackIntoBlockers gPw0 #[samId] (pwId? := some pwId)
  -- Unblocked attacking planeswalker -> no Bushido trigger, deals 1 loyalty damage
  let gPwUnblkStack := buDeclareBlockersToStack gPwBlk #[]
  let gPwUnblkPost := skipTo gPwUnblkStack .postcombatMain 80
  let pwUnblkOk :=
    gPwUnblkStack.stack.isEmpty &&
    (gPwUnblkPost.object! pwId).status.counterCount .loyalty == 3 &&
    gPwUnblkPost.power (gPwUnblkPost.object! samId) == 1
  -- Blocked attacking planeswalker -> triggers Bushido 1 -> becomes 2/2, kills 1/1, planeswalker untouched
  let gPwBlockedStack := buDeclareBlockersToStack gPwBlk #[(blkId, samId)]
  let gPwBlockedPost := skipTo gPwBlockedStack .postcombatMain 80
  let pwBlockedOk :=
    gPwBlockedStack.stack.size == 1 &&
    onBattlefield gPwBlockedPost "Devoted Retainer Test" &&
    !onBattlefield gPwBlockedPost "Vanilla Footman 1/1 Test" &&
    (gPwBlockedPost.object! pwId).status.counterCount .loyalty == 4 &&
    gPwBlockedPost.power (gPwBlockedPost.object! samId) == 2
  -- Bushido 0 still triggers onto the stack on block & becomes-blocked, resolves cleanly, leaves P/T at 2/2
  let gZ0 := addPermanent (addPermanent buMain buZero ⟨0⟩ ⟨0⟩) buVanilla22 ⟨1⟩ ⟨1⟩
  let zId := (namedPermanent gZ0 "Humble Initiate Test").id
  let zBlk := (namedPermanent gZ0 "Vanilla Bear 2/2 Test").id
  let gZStack := buDeclareBlockersToStack (buAttackIntoBlockers gZ0 #[zId]) #[(zBlk, zId)]
  let gZRes := Idle.settle gZStack 20
  let bushidoZeroOk :=
    gZStack.stack.size == 1 &&
    gZRes.power (gZRes.object! zId) == 2 &&
    gZRes.toughness (gZRes.object! zId) == 2
  pwUnblkOk && pwBlockedOk && bushidoZeroOk

-- 2d. Combat damage keyword interactions: First strike, Double strike, Trample, and Lifelink (CR 509 / 510)
#guard
  -- First strike + Bushido 1 (Kitsune Blademaster 2/2) vs 3/3: becomes 3/3 before First Strike -> kills 3/3 unharmed!
  let gFs0 := addPermanent (addPermanent buMain buKitsuneBlademaster ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let fsId := (namedPermanent gFs0 "Kitsune Blademaster Test").id
  let fsBlk := (namedPermanent gFs0 "Vanilla Beast 3/3 Test").id
  let gFsPost := skipTo (buDeclareBlockersToStack (buAttackIntoBlockers gFs0 #[fsId]) #[(fsBlk, fsId)]) .postcombatMain 100
  let firstStrikeOk :=
    onBattlefield gFsPost "Kitsune Blademaster Test" &&
    !onBattlefield gFsPost "Vanilla Beast 3/3 Test" &&
    gFsPost.power (gFsPost.object! fsId) == 3 &&
    (gFsPost.object! fsId).status.damage == 0
  -- Double strike + Bushido 2 (2/3) vs 4/8: becomes 4/5 before First Strike -> deals 4 + 4 = 8 kills 4/8 and survives taking 4!
  let gDs0 := addPermanent (addPermanent buMain buDoubleStrike ⟨0⟩ ⟨0⟩) buVanilla48 ⟨1⟩ ⟨1⟩
  let dsId := (namedPermanent gDs0 "Twin-Strike Samurai Test").id
  let dsBlk := (namedPermanent gDs0 "Vanilla Colossus 4/8 Test").id
  let gDsPost := skipTo (buDeclareBlockersToStack (buAttackIntoBlockers gDs0 #[dsId]) #[(dsBlk, dsId)]) .postcombatMain 120
  let doubleStrikeOk :=
    onBattlefield gDsPost "Twin-Strike Samurai Test" &&
    !onBattlefield gDsPost "Vanilla Colossus 4/8 Test" &&
    (gDsPost.object! dsId).status.damage == 4
  -- Trample + Bushido 2 (3/3) blocked by 2/2: becomes 5/5 -> assigns 2 lethal + 3 trample to defending player!
  let gTr0 := addPermanent (addPermanent buMain buTrampler ⟨0⟩ ⟨0⟩) buVanilla22 ⟨1⟩ ⟨1⟩
  let trId := (namedPermanent gTr0 "Charging Samurai Test").id
  let trBlk := (namedPermanent gTr0 "Vanilla Bear 2/2 Test").id
  let gTrPost := skipTo (buDeclareBlockersToStack (buAttackIntoBlockers gTr0 #[trId]) #[(trBlk, trId)]) .postcombatMain 100
  let trampleOk :=
    onBattlefield gTrPost "Charging Samurai Test" &&
    !onBattlefield gTrPost "Vanilla Bear 2/2 Test" &&
    (gTrPost.player ⟨1⟩).life == 17
  -- Lifelink + Bushido 2 (2/2) blocked by 3/3: becomes 4/4 -> deals 4 combat damage and gains 4 life!
  let gLl0 := addPermanent (addPermanent buMain buLifelinker ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let llId := (namedPermanent gLl0 "Serene Samurai Test").id
  let llBlk := (namedPermanent gLl0 "Vanilla Beast 3/3 Test").id
  let gLlPost := skipTo (buDeclareBlockersToStack (buAttackIntoBlockers gLl0 #[llId]) #[(llBlk, llId)]) .postcombatMain 100
  let lifelinkOk :=
    onBattlefield gLlPost "Serene Samurai Test" &&
    !onBattlefield gLlPost "Vanilla Beast 3/3 Test" &&
    (gLlPost.player ⟨0⟩).life == 24
  firstStrikeOk && doubleStrikeOk && trampleOk && lifelinkOk

/-! ### 3. Duration, Cleanup Expiry, Multiple Combats & Mid-Stack Resolution Edge Cases -/

-- 3a. Until-EOT persistence across Postcombat Main & cleanup expiry (CR 514.2), plus multiple combats in one turn
#guard
  -- Kitsune Blademaster (2/2 First strike, Bushido 1) kills 3/3 cleanly -> stays 3/3 in postcombat main ->
  -- survives 2-damage Shock in postcombat main -> cleanup clears both 2 damage and +1/+1 simultaneously -> 2/2 next turn!
  let gDur0 := addToHand (addPermanent (addPermanent buMain buKitsuneBlademaster ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩) buShock ⟨0⟩
  let kbId := (namedPermanent gDur0 "Kitsune Blademaster Test").id
  let durBlk := (namedPermanent gDur0 "Vanilla Beast 3/3 Test").id
  let shockId := (handCardNamed gDur0 ⟨0⟩ "Shock Bushido Test").id
  let gDurPost := buEveryColor (skipTo (buDeclareBlockersToStack (buAttackIntoBlockers gDur0 #[kbId]) #[(durBlk, kbId)]) .postcombatMain 100) ⟨0⟩ 4
  let gShocked := Idle.settle (mustApply (mustApply (mustApply gDurPost ⟨0⟩ (.cast shockId)) ⟨0⟩ (.target (.permanent kbId))) ⟨0⟩ .pay) 20
  let survivedPostMain :=
    onBattlefield gShocked "Kitsune Blademaster Test" &&
    gShocked.power (gShocked.object! kbId) == 3 &&
    gShocked.toughness (gShocked.object! kbId) == 3 &&
    (gShocked.object! kbId).status.damage == 2
  let gNextTurn := buNextMainOf gShocked ⟨1⟩
  let expiredAtCleanup :=
    onBattlefield gNextTurn "Kitsune Blademaster Test" &&
    gNextTurn.power (gNextTurn.object! kbId) == 2 &&
    gNextTurn.toughness (gNextTurn.object! kbId) == 2 &&
    (gNextTurn.object! kbId).status.damage == 0
  -- Multiple combat phases in one turn: Kitsune Blademaster triggers Bushido 1 in Combat 1 (3/3),
  -- then casts extra-combat sorcery in postcombat main and becomes blocked again in Combat 2 (4/4!),
  -- then expires back to 2/2 on next turn!
  let gMc0 := addToHand (addPermanent (addPermanent (addPermanent buMain buKitsuneBlademaster ⟨0⟩ ⟨0⟩) buVanilla11 ⟨1⟩ ⟨1⟩) buVanilla22 ⟨1⟩ ⟨1⟩) buExtraCombat ⟨0⟩
  let mcKb := (namedPermanent gMc0 "Kitsune Blademaster Test").id
  let mcBlk1 := (namedPermanent gMc0 "Vanilla Footman 1/1 Test").id
  let mcBlk2 := (namedPermanent gMc0 "Vanilla Bear 2/2 Test").id
  let ecCard := (handCardNamed gMc0 ⟨0⟩ "Second Assault Test").id
  let gMcPost1 := buEveryColor (skipTo (buDeclareBlockersToStack (buAttackIntoBlockers gMc0 #[mcKb]) #[(mcBlk1, mcKb)]) .postcombatMain 100) ⟨0⟩ 6
  let combat1Ok := gMcPost1.power (gMcPost1.object! mcKb) == 3 && gMcPost1.toughness (gMcPost1.object! mcKb) == 3
  let gMcExtra := Idle.settle (mustApply (mustApply gMcPost1 ⟨0⟩ (.cast ecCard)) ⟨0⟩ .pay) 20
  let gMcPost2 := skipTo (buDeclareBlockersToStack (buAttackIntoBlockers gMcExtra #[mcKb]) #[(mcBlk2, mcKb)]) .postcombatMain 100
  let combat2StackedOk :=
    onBattlefield gMcPost2 "Kitsune Blademaster Test" &&
    !onBattlefield gMcPost2 "Vanilla Bear 2/2 Test" &&
    gMcPost2.power (gMcPost2.object! mcKb) == 4 &&
    gMcPost2.toughness (gMcPost2.object! mcKb) == 4
  let gMcNext := buNextMainOf gMcPost2 ⟨1⟩
  let multiCombatExpiredOk :=
    gMcNext.power (gMcNext.object! mcKb) == 2 &&
    gMcNext.toughness (gMcNext.object! mcKb) == 2
  survivedPostMain && expiredAtCleanup && combat1Ok && combat2StackedOk && multiCombatExpiredOk

-- 3b. Mid-stack edge cases: blocker killed, attacker loses all abilities (CR 113.7a), controller change,
-- leave-battlefield / blink (CR 400.7), phasing out (CR 702.26b), and noncreature Vehicle de-animation (CR 611.2c)
#guard
  -- (i) Blocker destroyed while attacker's Bushido trigger is on stack -> attacker STILL gets +1/+1 until EOT!
  let gKb0 := addToHand (addPermanent (addPermanent buMain buDevotedRetainer ⟨0⟩ ⟨0⟩) buVanilla22 ⟨1⟩ ⟨1⟩) buMurder ⟨0⟩
  let kbAtk := (namedPermanent gKb0 "Devoted Retainer Test").id
  let kbBlk := (namedPermanent gKb0 "Vanilla Bear 2/2 Test").id
  let kbKill := (handCardNamed gKb0 ⟨0⟩ "Destroy Creature Test").id
  let gKbStack := buEveryColor (buDeclareBlockersToStack (buAttackIntoBlockers gKb0 #[kbAtk]) #[(kbBlk, kbAtk)]) ⟨0⟩ 4
  let gKbDone := Idle.settle (mustApply (mustApply (mustApply gKbStack ⟨0⟩ (.cast kbKill)) ⟨0⟩ (.target (.permanent kbBlk))) ⟨0⟩ .pay) 30
  let blockerKilledOk :=
    !onBattlefield gKbDone "Vanilla Bear 2/2 Test" &&
    onBattlefield gKbDone "Devoted Retainer Test" &&
    gKbDone.power (gKbDone.object! kbAtk) == 2 &&
    gKbDone.toughness (gKbDone.object! kbAtk) == 2
  -- (i-b) Attacker destroyed while blocker's Bushido trigger is on stack -> blocker STILL gets +1/+1 until EOT!
  let gKa0 := addToHand (addPermanent (addPermanent buMain buVanilla22 ⟨0⟩ ⟨0⟩) buDevotedRetainer ⟨1⟩ ⟨1⟩) buMurder ⟨1⟩
  let kaAtk := (namedPermanent gKa0 "Vanilla Bear 2/2 Test").id
  let kaBlk := (namedPermanent gKa0 "Devoted Retainer Test").id
  let kaKill := (handCardNamed gKa0 ⟨1⟩ "Destroy Creature Test").id
  let gKaStack := buDeclareBlockersToStack (buAttackIntoBlockers gKa0 #[kaAtk]) #[(kaBlk, kaAtk)]
  let gKaP1 := buEveryColor (mustApply gKaStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gKaDone := Idle.settle (mustApply (mustApply (mustApply gKaP1 ⟨1⟩ (.cast kaKill)) ⟨1⟩ (.target (.permanent kaAtk))) ⟨1⟩ .pay) 30
  let attackerKilledOk :=
    !onBattlefield gKaDone "Vanilla Bear 2/2 Test" &&
    onBattlefield gKaDone "Devoted Retainer Test" &&
    gKaDone.power (gKaDone.object! kaBlk) == 2 &&
    gKaDone.toughness (gKaDone.object! kaBlk) == 2
  -- (ii) Attacker loses all abilities while Bushido trigger is on stack (CR 113.7a) -> trigger STILL resolves!
  let gLa0 := addToHand (addPermanent (addPermanent buMain buDevotedRetainer ⟨0⟩ ⟨0⟩) buVanilla11 ⟨1⟩ ⟨1⟩) buLoseAllInstant ⟨0⟩
  let laAtk := (namedPermanent gLa0 "Devoted Retainer Test").id
  let laBlk := (namedPermanent gLa0 "Vanilla Footman 1/1 Test").id
  let laSpell := (handCardNamed gLa0 ⟨0⟩ "Humble Blade Test").id
  let gLaStack := buEveryColor (buDeclareBlockersToStack (buAttackIntoBlockers gLa0 #[laAtk]) #[(laBlk, laAtk)]) ⟨0⟩ 4
  let gLaDone := Idle.settle (mustApply (mustApply (mustApply gLaStack ⟨0⟩ (.cast laSpell)) ⟨0⟩ (.target (.permanent laAtk))) ⟨0⟩ .pay) 30
  let loseAllAfterTrigOk :=
    (gLaDone.effectiveKeywords (gLaDone.object! laAtk)).isEmpty &&
    gLaDone.power (gLaDone.object! laAtk) == 2 &&
    gLaDone.toughness (gLaDone.object! laAtk) == 2
  -- (iii) Controller change while Bushido trigger is on stack -> permanent STILL gets +1/+1 under new controller!
  let gCc0 := addToHand (addPermanent (addPermanent buMain buDevotedRetainer ⟨0⟩ ⟨0⟩) buVanilla11 ⟨1⟩ ⟨1⟩) buStealInstant ⟨1⟩
  let ccAtk := (namedPermanent gCc0 "Devoted Retainer Test").id
  let ccBlk := (namedPermanent gCc0 "Vanilla Footman 1/1 Test").id
  let ccSpell := (handCardNamed gCc0 ⟨1⟩ "Steal Bushido Test").id
  let gCcStack := buDeclareBlockersToStack (buAttackIntoBlockers gCc0 #[ccAtk]) #[(ccBlk, ccAtk)]
  let gCcP1 := buEveryColor (mustApply gCcStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gCcDone := Idle.settle (mustApply (mustApply (mustApply gCcP1 ⟨1⟩ (.cast ccSpell)) ⟨1⟩ (.target (.permanent ccAtk))) ⟨1⟩ .pay) 30
  let ctrlChangeOk :=
    gCcDone.controlledBy (gCcDone.object! ccAtk) ⟨1⟩ &&
    gCcDone.power (gCcDone.object! ccAtk) == 2 &&
    gCcDone.toughness (gCcDone.object! ccAtk) == 2
  -- (iv) Bounced & blinked before Bushido resolves (CR 400.7) -> resolves cleanly; blinked new object is 1/1!
  let gBo0 := addToHand (addPermanent (addPermanent buMain buDevotedRetainer ⟨0⟩ ⟨0⟩) buVanilla11 ⟨1⟩ ⟨1⟩) buBounce ⟨0⟩
  let boAtk := (namedPermanent gBo0 "Devoted Retainer Test").id
  let boBlk := (namedPermanent gBo0 "Vanilla Footman 1/1 Test").id
  let boSpell := (handCardNamed gBo0 ⟨0⟩ "Unsummon Bushido Test").id
  let gBoStack := buEveryColor (buDeclareBlockersToStack (buAttackIntoBlockers gBo0 #[boAtk]) #[(boBlk, boAtk)]) ⟨0⟩ 4
  let gBoDone := Idle.settle (mustApply (mustApply (mustApply gBoStack ⟨0⟩ (.cast boSpell)) ⟨0⟩ (.target (.permanent boAtk))) ⟨0⟩ .pay) 30
  let bounceOk := !onBattlefield gBoDone "Devoted Retainer Test" && gBoDone.stack.isEmpty
  let gBl0 := addToHand (addPermanent (addPermanent buMain buDevotedRetainer ⟨0⟩ ⟨0⟩) buVanilla11 ⟨1⟩ ⟨1⟩) buBlink ⟨0⟩
  let blAtk := (namedPermanent gBl0 "Devoted Retainer Test").id
  let blBlk := (namedPermanent gBl0 "Vanilla Footman 1/1 Test").id
  let blSpell := (handCardNamed gBl0 ⟨0⟩ "Blink Bushido Test").id
  let gBlStack := buEveryColor (buDeclareBlockersToStack (buAttackIntoBlockers gBl0 #[blAtk]) #[(blBlk, blAtk)]) ⟨0⟩ 4
  let gBlDone := Idle.settle (mustApply (mustApply (mustApply gBlStack ⟨0⟩ (.cast blSpell)) ⟨0⟩ (.target (.permanent blAtk))) ⟨0⟩ .pay) 30
  let blNew := namedPermanent gBlDone "Devoted Retainer Test"
  let blinkOk :=
    blNew.id != blAtk &&
    gBlDone.power blNew == 1 &&
    gBlDone.toughness blNew == 1
  -- (v) Phased out before Bushido resolves (CR 702.26b) -> does NOT receive +1/+1 when phased back in
  let gPh0 := addToHand (addPermanent (addPermanent buMain buDevotedRetainer ⟨0⟩ ⟨0⟩) buVanilla11 ⟨1⟩ ⟨1⟩) buPhaseOutSpell ⟨0⟩
  let phAtk := (namedPermanent gPh0 "Devoted Retainer Test").id
  let phBlk := (namedPermanent gPh0 "Vanilla Footman 1/1 Test").id
  let phSpell := (handCardNamed gPh0 ⟨0⟩ "Phase Out Bushido Test").id
  let gPhStack := buEveryColor (buDeclareBlockersToStack (buAttackIntoBlockers gPh0 #[phAtk]) #[(phBlk, phAtk)]) ⟨0⟩ 4
  let gPhDone := Idle.settle (mustApply (mustApply (mustApply gPhStack ⟨0⟩ (.cast phSpell)) ⟨0⟩ (.target (.permanent phAtk))) ⟨0⟩ .pay) 30
  let phasedOutOk :=
    (gPhDone.object! phAtk).status.phasedOut &&
    !gPhDone.activeEffects.any (fun (_, s) => match s with | .pump oid _ _ => oid == phAtk | _ => false)
  -- (vi) Crewed Vehicle with Bushido 2 triggers when blocked!
  let gVh0 := addPermanent (addPermanent (addPermanent buMain buVehicle ⟨0⟩ ⟨0⟩) buVanilla22 ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let vhId := (namedPermanent gVh0 "War Chariot Test").id
  let pilotId := (namedPermanent gVh0 "Vanilla Bear 2/2 Test").id
  let vhBlk := (namedPermanent gVh0 "Vanilla Beast 3/3 Test").id
  let gVhCrewed := Idle.settle (mustApply (mustApply gVh0 ⟨0⟩ (.activate vhId 0)) ⟨0⟩ (.choosePermanents #[pilotId])) 20
  let gVhStack := buDeclareBlockersToStack (buAttackIntoBlockers gVhCrewed #[vhId]) #[(vhBlk, vhId)]
  let gVhRes := Idle.settle gVhStack 20
  let vehicleOk :=
    gVhStack.stack.size == 1 &&
    gVhRes.power (gVhRes.object! vhId) == 4 &&
    gVhRes.toughness (gVhRes.object! vhId) == 4
  blockerKilledOk && attackerKilledOk && loseAllAfterTrigOk && ctrlChangeOk && bounceOk && blinkOk && phasedOutOk && vehicleOk

/-! ### 4. CR 702.45b: Cumulative Multiple Instances -/

#guard
  -- Printed duplicate `Bushido 1, bushido 1` -> 2 independent triggers -> +2/+2 (4/4)
  let gDs0 := addPermanent (addPermanent buMain buDoubleSame ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let dsId := (namedPermanent gDs0 "Twin-Blade Samurai Test").id
  let dsBlk := (namedPermanent gDs0 "Vanilla Beast 3/3 Test").id
  let gDsStack := buDeclareBlockersToStack (buAttackIntoBlockers gDs0 #[dsId]) #[(dsBlk, dsId)]
  let gDsRes := Idle.settle gDsStack 20
  let dupSameOk :=
    gDsStack.stack.size == 2 &&
    gDsRes.power (gDsRes.object! dsId) == 4 &&
    gDsRes.toughness (gDsRes.object! dsId) == 4
  -- Printed mixed `Bushido 1, bushido 2` -> prompts CR 603.3b trigger ordering (2 distinct triggers) -> +3/+3 (5/5),
  -- both when becoming blocked and when blocking!
  let gDm0 := addPermanent (addPermanent buMain buDoubleMixed ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let dmId := (namedPermanent gDm0 "Master Duelist Test").id
  let dmBlk := (namedPermanent gDm0 "Vanilla Beast 3/3 Test").id
  let gDmRaw := mustApply (buAttackIntoBlockers gDm0 #[dmId]) ⟨1⟩ (.declareBlockers #[(dmBlk, dmId)])
  let dmPromptedOrder := gDmRaw.pending == .chooseTriggerToStack ⟨0⟩ && gDmRaw.waitingTriggers.size == 2
  let gDmStack := buStackWaitingTriggers gDmRaw
  let gDmRes := Idle.settle gDmStack 20
  let gDmDef0 := addPermanent (addPermanent buMain buVanilla33 ⟨0⟩ ⟨0⟩) buDoubleMixed ⟨1⟩ ⟨1⟩
  let dmDefAtk := (namedPermanent gDmDef0 "Vanilla Beast 3/3 Test").id
  let dmDefBlk := (namedPermanent gDmDef0 "Master Duelist Test").id
  let gDmDefStack := buDeclareBlockersToStack (buAttackIntoBlockers gDmDef0 #[dmDefAtk]) #[(dmDefBlk, dmDefAtk)]
  let gDmDefRes := Idle.settle gDmDefStack 20
  let dupMixedOk :=
    dmPromptedOrder &&
    gDmStack.stack.size == 2 &&
    gDmRes.power (gDmRes.object! dmId) == 5 &&
    gDmRes.toughness (gDmRes.object! dmId) == 5 &&
    gDmDefStack.stack.size == 2 &&
    gDmDefRes.power (gDmDefRes.object! dmDefBlk) == 5 &&
    gDmDefRes.toughness (gDmDefRes.object! dmDefBlk) == 5
  -- Stifle counters ONE of the two triggers on `Bushido 1, bushido 2`: only the other resolves (either 3/3 or 4/4, NOT 5/5!)
  let gSt0 := addToHand (addPermanent (addPermanent buMain buDoubleMixed ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩) buStifle ⟨1⟩
  let stId := (namedPermanent gSt0 "Master Duelist Test").id
  let stBlk := (namedPermanent gSt0 "Vanilla Beast 3/3 Test").id
  let stCard := (handCardNamed gSt0 ⟨1⟩ "Stifle Bushido Test").id
  let gStStack := buDeclareBlockersToStack (buAttackIntoBlockers gSt0 #[stId]) #[(stBlk, stId)]
  let topTrigId := gStStack.stack.back!.objectId
  let gStP1 := buEveryColor (mustApply gStStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gStDone := Idle.settle (mustApply (mustApply (mustApply gStP1 ⟨1⟩ (.cast stCard)) ⟨1⟩ (.target (.card topTrigId))) ⟨1⟩ .pay) 30
  let stifleOneOk :=
    gStStack.stack.size == 2 &&
    ((gStDone.power (gStDone.object! stId) == 3 && gStDone.toughness (gStDone.object! stId) == 3) ||
     (gStDone.power (gStDone.object! stId) == 4 && gStDone.toughness (gStDone.object! stId) == 4))
  -- Printed Bushido 1 + Global Lord (Bushido 1) + Equipment (Bushido 2) -> 3 triggers -> +4/+4 (1/1 -> 5/5)!
  let gTri0 := buEveryColor (addPermanent (addPermanent (addPermanent (addPermanent buMain buDevotedRetainer ⟨0⟩ ⟨0⟩) buGlobalLord ⟨0⟩ ⟨0⟩) buEquipment ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let triSam := (namedPermanent gTri0 "Devoted Retainer Test").id
  let triEq := (namedPermanent gTri0 "Katana of Honor Test").id
  let triBlk := (namedPermanent gTri0 "Vanilla Beast 3/3 Test").id
  let gTriEq := Idle.settle (mustApply (mustApply (mustApply gTri0 ⟨0⟩ (.activate triEq 0)) ⟨0⟩ (.target (.permanent triSam))) ⟨0⟩ .pay) 20
  let gTriStack := buDeclareBlockersToStack (buAttackIntoBlockers gTriEq #[triSam]) #[(triBlk, triSam)]
  let gTriRes := Idle.settle gTriStack 30
  let tripleStackOk :=
    gTriStack.stack.size == 3 &&
    gTriRes.power (gTriRes.object! triSam) == 5 &&
    gTriRes.toughness (gTriRes.object! triSam) == 5
  -- Double-cast temporary grant (`Battle Focus`: Bushido 2) on vanilla 2/2 -> 2 triggers -> +4/+4 (6/6), then expires at cleanup!
  let gDc0 := addToHand (addToHand (buEveryColor (addPermanent (addPermanent buMain buVanilla22 ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) buGrantSpell ⟨0⟩) buGrantSpell ⟨0⟩
  let dcBear := (namedPermanent gDc0 "Vanilla Bear 2/2 Test").id
  let dcBlk := (namedPermanent gDc0 "Vanilla Beast 3/3 Test").id
  let dcSp1 := (handCardNamed gDc0 ⟨0⟩ "Battle Focus Test").id
  let gDc1 := Idle.settle (mustApply (mustApply (mustApply gDc0 ⟨0⟩ (.cast dcSp1)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let dcSp2 := (handCardNamed gDc1 ⟨0⟩ "Battle Focus Test").id
  let gDc2 := Idle.settle (mustApply (mustApply (mustApply gDc1 ⟨0⟩ (.cast dcSp2)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let gDcStack := buDeclareBlockersToStack (buAttackIntoBlockers gDc2 #[dcBear]) #[(dcBlk, dcBear)]
  let gDcRes := Idle.settle gDcStack 20
  let gDcPost := skipTo gDcRes .postcombatMain 80
  let gDcNext := buNextMainOf gDcPost ⟨1⟩
  let doubleTempOk :=
    gDcStack.stack.size == 2 &&
    gDcRes.power (gDcRes.object! dcBear) == 6 &&
    gDcRes.toughness (gDcRes.object! dcBear) == 6 &&
    onBattlefield gDcNext "Vanilla Bear 2/2 Test" &&
    gDcNext.power (gDcNext.object! dcBear) == 2 &&
    gDcNext.effectiveKeywords (gDcNext.object! dcBear) == #[]
  dupSameOk && dupMixedOk && stifleOneOk && tripleStackOk && doubleTempOk

/-! ### 5. CR 613 Layers (1a, 3, 6, 7b–7d), Face-Down (CR 708), CR 603.2d Doubling & 2HG / Replay -/

-- 5a. Layer 1a Copy (CR 707.2) and Layer 3 Text-Change immunity (CR 612.2)
#guard
  -- Clone copying Ronin Houndmaster (Haste, Bushido 1) copies Bushido 1 and triggers on combat!
  let gCp0 := addPermanent (addPermanent (addToHand (buEveryColor buMain ⟨0⟩ 6) buClone ⟨0⟩) buRoninHoundmaster ⟨0⟩ ⟨0⟩) buVanilla22 ⟨1⟩ ⟨1⟩
  let rhId := (namedPermanent gCp0 "Ronin Houndmaster Test").id
  let cpBlk := (namedPermanent gCp0 "Vanilla Bear 2/2 Test").id
  let clCard := (handCardNamed gCp0 ⟨0⟩ "Samurai Clone Test").id
  let gCpPrompt := mustApply (mustApply (mustApply (mustApply gCp0 ⟨0⟩ (.cast clCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpEnt : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some rhId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gCpPrompt 20
    | _ => Idle.settle gCpPrompt 20
  let clonePerm? := gCpEnt.battlefield.find? fun o => o.id != rhId && gCpEnt.name o == "Ronin Houndmaster Test"
  let copyPrintedOk :=
    match clonePerm? with
    | none => false
    | some cl =>
      let gClStack := buDeclareBlockersToStack (buAttackIntoBlockers gCpEnt #[cl.id]) #[(cpBlk, cl.id)]
      let gClRes := Idle.settle gClStack 20
      gClStack.stack.size == 1 &&
      gClRes.power (gClRes.object! cl.id) == 3 &&
      gClRes.toughness (gClRes.object! cl.id) == 3
  -- Clone copying a vanilla creature with a temporary Layer 6 Bushido 2 grant does NOT copy Bushido!
  let gT0 := addPermanent (addToHand (buEveryColor buMain ⟨0⟩ 6) buClone ⟨0⟩) buVanilla22 ⟨0⟩ ⟨0⟩
  let tSrc := (namedPermanent gT0 "Vanilla Bear 2/2 Test").id
  let gT1 := gT0.createEffect
    (.layered (.objects #[tSrc]) (.abilities { keywords := #[.counted .bushido 2] } .none) .untilEndOfTurn)
  let tClCard := (handCardNamed gT1 ⟨0⟩ "Samurai Clone Test").id
  let gTPrompt := mustApply (mustApply (mustApply (mustApply gT1 ⟨0⟩ (.cast tClCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gTEnt : Game :=
    match gTPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some tSrc) with
      | some cid => Idle.settle (mustApply gTPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gTPrompt 20
    | _ => Idle.settle gTPrompt 20
  let tClone? := gTEnt.battlefield.find? fun o => o.id != tSrc && gTEnt.name o == "Vanilla Bear 2/2 Test"
  let tempNotCopiedOk :=
    (gTEnt.effectiveKeywords (gTEnt.object! tSrc)).contains (.counted .bushido 2) &&
    match tClone? with
    | some cl => !(gTEnt.effectiveKeywords cl).contains (.counted .bushido 2)
    | none => false
  -- Layer 3 Text-Change immunity (CR 612.2): text changes leave Bushido intact and triggering!
  let gTc0 := addPermanent (addPermanent buMain buDevotedRetainer ⟨0⟩ ⟨0⟩) buVanilla11 ⟨1⟩ ⟨1⟩
  let tcId := (namedPermanent gTc0 "Devoted Retainer Test").id
  let tcBlk := (namedPermanent gTc0 "Vanilla Footman 1/1 Test").id
  let gTc1 := gTc0.createEffect (.layered (.objects #[tcId]) (.text (.replaceColorWord .white .blue)) .untilEndOfTurn)
    |>.createEffect (.layered (.objects #[tcId]) (.text (.replaceCreatureType .samurai .goblin)) .untilEndOfTurn)
  let gTcStack := buDeclareBlockersToStack (buAttackIntoBlockers gTc1 #[tcId]) #[(tcBlk, tcId)]
  let gTcRes := Idle.settle gTcStack 20
  let textChangeOk :=
    gTcStack.stack.size == 1 &&
    gTcRes.power (gTcRes.object! tcId) == 2 &&
    gTcRes.toughness (gTcRes.object! tcId) == 2
  copyPrintedOk && tempNotCopiedOk && textChangeOk

-- 5b. Layer 6 Grants: Tribal lord, Aura, Emblem, Token with Bushido, `Max speed —` (incl. CR 702.178b),
-- `Solved —`, `∞ —`, and `Backup`
#guard
  -- Tribal lord grants Bushido 2 to other Samurai, NOT to itself and NOT to non-Samurai
  let gTr0 := addPermanent (addPermanent (addPermanent (addPermanent buMain buTribalLord ⟨0⟩ ⟨0⟩) buVanillaSamurai ⟨0⟩ ⟨0⟩) buVanilla22 ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let trLord := (namedPermanent gTr0 "Samurai Banneret Test").id
  let trSam := (namedPermanent gTr0 "Uninitiated Samurai Test").id
  let trBear := (namedPermanent gTr0 "Vanilla Bear 2/2 Test").id
  let trBlk := (namedPermanent gTr0 "Vanilla Beast 3/3 Test").id
  let gTrSamRes := Idle.settle (buDeclareBlockersToStack (buAttackIntoBlockers gTr0 #[trSam]) #[(trBlk, trSam)]) 20
  let gTrLordStack := buDeclareBlockersToStack (buAttackIntoBlockers gTr0 #[trLord]) #[(trBlk, trLord)]
  let gTrBearStack := buDeclareBlockersToStack (buAttackIntoBlockers gTr0 #[trBear]) #[(trBlk, trBear)]
  let tribalOk :=
    gTrSamRes.power (gTrSamRes.object! trSam) == 4 &&
    gTrLordStack.stack.isEmpty &&
    gTrBearStack.stack.isEmpty
  -- Aura grant
  let gAu0 := addPermanent (addPermanent buMain buVanilla22 ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let auBear := namedPermanent gAu0 "Vanilla Bear 2/2 Test"
  let auBlk := (namedPermanent gAu0 "Vanilla Beast 3/3 Test").id
  let gAu1 := addAttachedAura gAu0 buAura auBear ⟨0⟩ ⟨0⟩
  let gAuRes := Idle.settle (buDeclareBlockersToStack (buAttackIntoBlockers gAu1 #[auBear.id]) #[(auBlk, auBear.id)]) 20
  let auraOk := gAuRes.power (gAuRes.object! auBear.id) == 4 && gAuRes.toughness (gAuRes.object! auBear.id) == 4
  -- Command-zone Emblem grant
  let embDef : CardDef := {
    name := "Bushido Emblem"
    types := #[]
    staticAbilities := buGlobalLord.staticAbilities
  }
  let gEmb0 := (addPermanent (addPermanent buMain buVanilla22 ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩).createCommandObject ⟨0⟩ embDef
  let embBear := (namedPermanent gEmb0 "Vanilla Bear 2/2 Test").id
  let embBlk := (namedPermanent gEmb0 "Vanilla Beast 3/3 Test").id
  let gEmbRes := Idle.settle (buDeclareBlockersToStack (buAttackIntoBlockers gEmb0 #[embBear]) #[(embBlk, embBear)]) 20
  let emblemOk := gEmbRes.power (gEmbRes.object! embBear) == 3 && gEmbRes.toughness (gEmbRes.object! embBear) == 3
  -- Token created with Bushido 1 triggers when blocking!
  let gTk0 := addToHand (buEveryColor (addPermanent buMain buVanilla22 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) buTokenMaker ⟨0⟩
  let tkSpell := (handCardNamed gTk0 ⟨0⟩ "Summon Retainer Test").id
  let gTk1 := Idle.settle (mustApply (mustApply gTk0 ⟨0⟩ (.cast tkSpell)) ⟨0⟩ .pay) 20
  let tkObj? := gTk1.battlefield.find? fun o => o.printed.isToken && gTk1.controlledBy o ⟨0⟩ && gTk1.hasSubtype o .samurai
  let tokenOk :=
    match tkObj? with
    | none => false
    | some tk =>
      let gP1Turn := buNextMainOf gTk1 ⟨1⟩
      let p1Bear := (namedPermanent gP1Turn "Vanilla Bear 2/2 Test").id
      let gTkStack := buDeclareBlockersToStack (buAttackIntoBlockers gP1Turn #[p1Bear] (defender := ⟨0⟩)) #[(tk.id, p1Bear)]
      let gTkRes := Idle.settle gTkStack 20
      gTkStack.stack.size == 1 &&
      gTkRes.power (gTkRes.object! tk.id) == 2 &&
      gTkRes.toughness (gTkRes.object! tk.id) == 2
  -- Max speed — Bushido 2: inactive at speed 3, active at speed 4 on battlefield, NEVER granted in hand (CR 702.178b)!
  let gMs0 := addToHand (addPermanent (addPermanent buMain buMaxSpeedCard ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩) buMaxSpeedCard ⟨0⟩
  let msId := (namedPermanent gMs0 "Speed Ronin Test").id
  let msHandId := (handCardNamed gMs0 ⟨0⟩ "Speed Ronin Test").id
  let msBlk := (namedPermanent gMs0 "Vanilla Beast 3/3 Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let gMs3Stack := buDeclareBlockersToStack (buAttackIntoBlockers gMs3 #[msId]) #[(msBlk, msId)]
  let gMs4Res := Idle.settle (buDeclareBlockersToStack (buAttackIntoBlockers gMs4 #[msId]) #[(msBlk, msId)]) 20
  let maxSpeedOk :=
    gMs3Stack.stack.isEmpty &&
    gMs4Res.power (gMs4Res.object! msId) == 4 &&
    gMs4Res.toughness (gMs4Res.object! msId) == 4 &&
    (gMs4.effectiveKeywords (gMs4.object! msHandId)).isEmpty
  -- Solved — Creatures you control have bushido 1
  let gSol0 := addPermanent (addPermanent (addPermanent buMain buSolvedCase ⟨0⟩ ⟨0⟩) buVanilla22 ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let solCase := (namedPermanent gSol0 "Case of the Iron Blade Test").id
  let solBear := (namedPermanent gSol0 "Vanilla Bear 2/2 Test").id
  let solBlk := (namedPermanent gSol0 "Vanilla Beast 3/3 Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCase)
  let solvedOk :=
    (buDeclareBlockersToStack (buAttackIntoBlockers gSol0 #[solBear]) #[(solBlk, solBear)]).stack.isEmpty &&
    (let gSolRes := Idle.settle (buDeclareBlockersToStack (buAttackIntoBlockers gSol1 #[solBear]) #[(solBlk, solBear)]) 20
     gSolRes.power (gSolRes.object! solBear) == 3 && gSolRes.toughness (gSolRes.object! solBear) == 3)
  -- ∞ — Bushido 2
  let gInf0 := addPermanent (addPermanent buMain buInfinityCard ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let infId := (namedPermanent gInf0 "Harnessed Samurai Test").id
  let infBlk := (namedPermanent gInf0 "Vanilla Beast 3/3 Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (buDeclareBlockersToStack (buAttackIntoBlockers gInf0 #[infId]) #[(infBlk, infId)]).stack.isEmpty &&
    (let gInfRes := Idle.settle (buDeclareBlockersToStack (buAttackIntoBlockers gInf1 #[infId]) #[(infBlk, infId)]) 20
     gInfRes.power (gInfRes.object! infId) == 4 && gInfRes.toughness (gInfRes.object! infId) == 4)
  -- Backup 1 + Bushido 2 transfers Bushido 2 onto another creature until EOT!
  let gBk0 := addPermanent (addPermanent (addToHand (buEveryColor buMain ⟨0⟩ 6) buBackupCard ⟨0⟩) buVanilla22 ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let bkBear := (namedPermanent gBk0 "Vanilla Bear 2/2 Test").id
  let bkBlk := (namedPermanent gBk0 "Vanilla Beast 3/3 Test").id
  let bkCard := (handCardNamed gBk0 ⟨0⟩ "Bushido Instructor Test").id
  let gBkEtb := mustApply (mustApply (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBear))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkRes := Idle.settle (buDeclareBlockersToStack (buAttackIntoBlockers gBkResolved #[bkBear]) #[(bkBlk, bkBear)]) 20
  -- 2/2 + 1/+1 counter from Backup 1 = 3/3, + Bushido 2 = 5/5!
  let backupOk :=
    gBkRes.power (gBkRes.object! bkBear) == 5 &&
    gBkRes.toughness (gBkRes.object! bkBear) == 5
  tribalOk && auraOk && emblemOk && tokenOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 5c. Layer 6 Removals, Timestamps (CR 613.7a), `cantHaveKeywords` (CR 101.2),
-- Dependencies (CR 613.8), Keyword Predicates, and Layer 7b / 7d interactions
#guard
  -- Selective `loseKeywords` removes Bushido 2 while preserving Bushido 1 on `Bushido 1, bushido 2`!
  let gRem0 := addToHand (buEveryColor (addPermanent (addPermanent buMain buDoubleMixed ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) buLoseBushido2 ⟨0⟩
  let remId := (namedPermanent gRem0 "Master Duelist Test").id
  let remBlk := (namedPermanent gRem0 "Vanilla Beast 3/3 Test").id
  let remSpell := (handCardNamed gRem0 ⟨0⟩ "Disarm Bushido Test").id
  let gRem1 := Idle.settle (mustApply (mustApply (mustApply gRem0 ⟨0⟩ (.cast remSpell)) ⟨0⟩ (.target (.permanent remId))) ⟨0⟩ .pay) 20
  let gRemStack := buDeclareBlockersToStack (buAttackIntoBlockers gRem1 #[remId]) #[(remBlk, remId)]
  let gRemRes := Idle.settle gRemStack 20
  let selectiveLoseOk :=
    gRemStack.stack.size == 1 &&
    gRemRes.power (gRemRes.object! remId) == 3 &&
    gRemRes.toughness (gRemRes.object! remId) == 3
  -- `loseAllAbilities` BEFORE declare blockers prevents Bushido from triggering
  let gLa0 := addPermanent (addPermanent buMain buDevotedRetainer ⟨0⟩ ⟨0⟩) buVanilla11 ⟨1⟩ ⟨1⟩
  let laId := (namedPermanent gLa0 "Devoted Retainer Test").id
  let laBlk := (namedPermanent gLa0 "Vanilla Footman 1/1 Test").id
  let gLa1 := gLa0.createEffect (.layered (.objects #[laId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllBeforeOk := (buDeclareBlockersToStack (buAttackIntoBlockers gLa1 #[laId]) #[(laBlk, laId)]).stack.isEmpty
  -- CR 613.7a timestamps: loseAll then grant Bushido 1 -> triggers; grant Bushido 1 then loseAll -> does NOT trigger
  let gTsA0 := addPermanent (addPermanent buMain buVanilla22 ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let tsAId := (namedPermanent gTsA0 "Vanilla Bear 2/2 Test").id
  let tsABlk := (namedPermanent gTsA0 "Vanilla Beast 3/3 Test").id
  let gTsA2 := (gTsA0.createEffect (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[.counted .bushido 1] } .none) .untilEndOfTurn)
  let tsLoseThenGrantOk := (buDeclareBlockersToStack (buAttackIntoBlockers gTsA2 #[tsAId]) #[(tsABlk, tsAId)]).stack.size == 1
  let gTsB2 := (gTsA0.createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[.counted .bushido 1] } .none) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)
  let tsGrantThenLoseOk := (buDeclareBlockersToStack (buAttackIntoBlockers gTsB2 #[tsAId]) #[(tsABlk, tsAId)]).stack.isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses opponent's Bushido 1 (printed & later-granted), keeps Bushido 2!
  let gCh0 := addPermanent (addPermanent (addPermanent buMain buDoubleMixed ⟨0⟩ ⟨0⟩) buCantHaveBushido1 ⟨1⟩ ⟨1⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Master Duelist Test").id
  let chBlk := (namedPermanent gCh0 "Vanilla Beast 3/3 Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[.counted .bushido 1] } .none) .untilEndOfTurn)
  let gChStack := buDeclareBlockersToStack (buAttackIntoBlockers gCh1 #[chId]) #[(chBlk, chId)]
  let gChRes := Idle.settle gChStack 20
  let cantHaveOk :=
    gChStack.stack.size == 1 &&
    gChRes.power (gChRes.object! chId) == 4 &&
    gChRes.toughness (gChRes.object! chId) == 4
  -- CR 613.8 Layer 6 dependency: `"Creatures with bushido have first strike."` + `"Creatures you control have bushido 1."`
  -- in BOTH timestamp orders!
  let gDep1 := addPermanent (addPermanent (addPermanent buMain buPredicateDepFirstStrike ⟨0⟩ ⟨0⟩) buVanilla22 ⟨0⟩ ⟨0⟩) buGlobalLord ⟨0⟩ ⟨0⟩
  let depBear1 := (namedPermanent gDep1 "Vanilla Bear 2/2 Test").id
  let gDep2 := addPermanent (addPermanent (addPermanent buMain buGlobalLord ⟨0⟩ ⟨0⟩) buVanilla22 ⟨0⟩ ⟨0⟩) buPredicateDepFirstStrike ⟨0⟩ ⟨0⟩
  let depBear2 := (namedPermanent gDep2 "Vanilla Bear 2/2 Test").id
  let depOk :=
    gDep1.hasFirstStrike (gDep1.object! depBear1) &&
    gDep2.hasFirstStrike (gDep2.object! depBear2)
  -- Keyword predicates: `"Creatures with bushido get +1/+1"` (includes Bushido 0!) & `"Creatures without bushido can't block"`
  let gPr0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent buMain buPredicateBuff ⟨0⟩ ⟨0⟩) buWithoutCantBlock ⟨0⟩ ⟨0⟩) buZero ⟨0⟩ ⟨0⟩) buVanilla22 ⟨1⟩ ⟨1⟩) buDevotedRetainer ⟨1⟩ ⟨1⟩
  let prZ := (namedPermanent gPr0 "Humble Initiate Test").id
  let prVan := (namedPermanent gPr0 "Vanilla Bear 2/2 Test").id
  let prSam := (namedPermanent gPr0 "Devoted Retainer Test").id
  let gPrBlk := buAttackIntoBlockers gPr0 #[prZ]
  let predOk :=
    gPr0.power (gPr0.object! prZ) == 3 && gPr0.toughness (gPr0.object! prZ) == 3 &&
    gPr0.power (gPr0.object! prSam) == 2 && gPr0.toughness (gPr0.object! prSam) == 2 &&
    gPr0.power (gPr0.object! prVan) == 2 &&
    !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prZ) &&
    gPrBlk.canBlock (gPrBlk.object! prSam) (gPrBlk.object! prZ) &&
    buIsErr (gPrBlk.declareBlockers ⟨1⟩ #[(prVan, prZ)]) &&
    buIsOk (gPrBlk.declareBlockers ⟨1⟩ #[(prSam, prZ)])
  -- Layer 7b setBasePT + Layer 7c Bushido: set base P/T to 1/1 on 3/3 Bushido 5 -> 6/6!
  let gL7b0 := addToHand (addPermanent (addPermanent buMain buKonda ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩) buSetBase11 ⟨0⟩
  let l7bId := (namedPermanent gL7b0 "Konda, Lord of Eiganjo Test").id
  let l7bBlk := (namedPermanent gL7b0 "Vanilla Beast 3/3 Test").id
  let l7bSpell := (handCardNamed gL7b0 ⟨0⟩ "Shrink Base Test").id
  let gL7bRes := buEveryColor (Idle.settle (buDeclareBlockersToStack (buAttackIntoBlockers gL7b0 #[l7bId]) #[(l7bBlk, l7bId)]) 20) ⟨0⟩ 4
  let gL7bShrunk := Idle.settle (mustApply (mustApply (mustApply gL7bRes ⟨0⟩ (.cast l7bSpell)) ⟨0⟩ (.target (.permanent l7bId))) ⟨0⟩ .pay) 20
  let layer7bOk :=
    gL7bShrunk.power (gL7bShrunk.object! l7bId) == 6 &&
    gL7bShrunk.toughness (gL7bShrunk.object! l7bId) == 6
  -- Layer 7d switchPT + Layer 7c Bushido: 1/4 Bushido 2 gets +2/+2 -> 3/6 -> switched -> 6/3!
  let gL7d0 := addToHand (addPermanent (addPermanent buMain buSwitchCandidate ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩) buSwitchPT ⟨0⟩
  let l7dId := (namedPermanent gL7d0 "Stalwart Samurai Test").id
  let l7dBlk := (namedPermanent gL7d0 "Vanilla Beast 3/3 Test").id
  let l7dSpell := (handCardNamed gL7d0 ⟨0⟩ "Switch Stats Test").id
  let gL7dRes := buEveryColor (Idle.settle (buDeclareBlockersToStack (buAttackIntoBlockers gL7d0 #[l7dId]) #[(l7dBlk, l7dId)]) 20) ⟨0⟩ 4
  let gL7dSw := Idle.settle (mustApply (mustApply (mustApply gL7dRes ⟨0⟩ (.cast l7dSpell)) ⟨0⟩ (.target (.permanent l7dId))) ⟨0⟩ .pay) 20
  let layer7dOk :=
    gL7dSw.power (gL7dSw.object! l7dId) == 6 &&
    gL7dSw.toughness (gL7dSw.object! l7dId) == 3
  selectiveLoseOk && loseAllBeforeOk && tsLoseThenGrantOk && tsGrantThenLoseOk &&
    cantHaveOk && depOk && predOk && layer7bOk && layer7dOk

-- 5d. Face-down Morph masking (CR 708.2a): hidden while face down, works if turned face up before
-- blockers, does NOT retroactively trigger if turned face up after blockers, and Layer 6 grant works face down
#guard
  let gFd0 := buEveryColor (addPermanent (addPermanent buMain buMorphSamurai ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let mId := (namedPermanent gFd0 "Masked Ronin Test").id
  let blkId := (namedPermanent gFd0 "Vanilla Beast 3/3 Test").id
  let gFd := setFaceDown gFd0 mId true
  -- (i) Face down when blocked -> no Bushido trigger, stays 2/2
  let gFdStack := buDeclareBlockersToStack (buAttackIntoBlockers gFd #[mId]) #[(blkId, mId)]
  let faceDownNoTrig := gFdStack.stack.isEmpty && gFdStack.power (gFdStack.object! mId) == 2
  -- (ii) Turning face up AFTER blockers are declared (in declare-blockers priority) does NOT retroactively trigger Bushido!
  let gTurnedAfter := Idle.settle (mustApply (mustApply (buEveryColor gFdStack ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let afterBlockNoRetroOk :=
    !(gTurnedAfter.object! mId).status.faceDown &&
    gTurnedAfter.stack.isEmpty &&
    gTurnedAfter.power (gTurnedAfter.object! mId) == 2
  -- (iii) Turning face up BEFORE blockers are declared -> Bushido 2 triggers -> 4/4!
  let gTurnedBefore := Idle.settle (mustApply (mustApply gFd ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gBeforeStack := buDeclareBlockersToStack (buAttackIntoBlockers gTurnedBefore #[mId]) #[(blkId, mId)]
  let gBeforeRes := Idle.settle gBeforeStack 20
  let beforeBlockTriggersOk :=
    gBeforeStack.stack.size == 1 &&
    gBeforeRes.power (gBeforeRes.object! mId) == 4 &&
    gBeforeRes.toughness (gBeforeRes.object! mId) == 4
  -- (iv) Face-down Morph granted Bushido 2 in Layer 6 -> triggers while still face down -> 4/4!
  let gFdGrant := gFd.createEffect
    (.layered (.objects #[mId]) (.abilities { keywords := #[.counted .bushido 2] } .none) .untilEndOfTurn)
  let gFdGrantStack := buDeclareBlockersToStack (buAttackIntoBlockers gFdGrant #[mId]) #[(blkId, mId)]
  let gFdGrantRes := Idle.settle gFdGrantStack 20
  let faceDownGrantOk :=
    (gFdGrantRes.object! mId).status.faceDown &&
    gFdGrantStack.stack.size == 1 &&
    gFdGrantRes.power (gFdGrantRes.object! mId) == 4 &&
    gFdGrantRes.toughness (gFdGrantRes.object! mId) == 4
  faceDownNoTrig && afterBlockNoRetroOk && beforeBlockTriggersOk && faceDownGrantOk

-- 5e. CR 603.2d trigger doubling (Samurai doubler doubles Bushido; attack-trigger doubler does NOT),
-- Two-Headed Giant joint blocking (CR 810.7 / 805.10d), and `Game.replayEvents` determinism
#guard
  -- Samurai permanent trigger doubler DOUBLES Bushido 1 -> 2 triggers -> +2/+2 (3/3)
  let gSd0 := addPermanent (addPermanent (addPermanent buMain buSamuraiDoubler ⟨0⟩ ⟨0⟩) buDevotedRetainer ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let sdSam := (namedPermanent gSd0 "Devoted Retainer Test").id
  let sdBlk := (namedPermanent gSd0 "Vanilla Beast 3/3 Test").id
  let gSdStack := buDeclareBlockersToStack (buAttackIntoBlockers gSd0 #[sdSam]) #[(sdBlk, sdSam)]
  let gSdRes := Idle.settle gSdStack 20
  let samuraiDoublerOk :=
    gSdStack.stack.size == 2 &&
    gSdRes.power (gSdRes.object! sdSam) == 3 &&
    gSdRes.toughness (gSdRes.object! sdSam) == 3
  -- Attack-trigger-only doubler does NOT double Bushido 1 -> 1 trigger -> +1/+1 (2/2)
  let gAd0 := addPermanent (addPermanent (addPermanent buMain buAttackDoubler ⟨0⟩ ⟨0⟩) buDevotedRetainer ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let adSam := (namedPermanent gAd0 "Devoted Retainer Test").id
  let adBlk := (namedPermanent gAd0 "Vanilla Beast 3/3 Test").id
  let gAdStack := buDeclareBlockersToStack (buAttackIntoBlockers gAd0 #[adSam]) #[(adBlk, adSam)]
  let gAdRes := Idle.settle gAdStack 20
  let attackDoublerNoDoubleOk :=
    gAdStack.stack.size == 1 &&
    gAdRes.power (gAdRes.object! adSam) == 2 &&
    gAdRes.toughness (gAdRes.object! adSam) == 2
  -- Two-Headed Giant (CR 810.7 / 805.10d): Konda (3/3 Bushido 5) blocked by TWO teammates (one with Bushido 1)
  -- -> Konda triggers ONCE (8/8), teammate's blocker triggers ONCE (2/2)!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let oppTeam := g2h0.livingPlayers.filter fun pl => pl.id != p0 && !g2h0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g2h1 := addPermanent (addPermanent (addPermanent g2h0 buKonda p0 p0) buDevotedRetainer oppA oppA) buVanilla22 oppB oppB
  let k2h := (namedPermanent g2h1 "Konda, Lord of Eiganjo Test").id
  let blkA2h := (namedPermanent g2h1 "Devoted Retainer Test").id
  let blkB2h := (namedPermanent g2h1 "Vanilla Bear 2/2 Test").id
  let g2hBlk := buAttackIntoBlockers g2h1 #[k2h] (defender := oppA)
  let g2hStack := buDeclareBlockersToStack g2hBlk #[(blkA2h, k2h), (blkB2h, k2h)]
  let g2hRes := Idle.settle g2hStack 20
  let twoHgOk :=
    g2hStack.stack.size == 2 &&
    g2hRes.power (g2hRes.object! k2h) == 8 &&
    g2hRes.toughness (g2hRes.object! k2h) == 8 &&
    g2hRes.power (g2hRes.object! blkA2h) == 2 &&
    g2hRes.toughness (g2hRes.object! blkA2h) == 2
  -- Deterministic `Game.replayEvents` replay matches live post-combat state!
  let gRp0 := addPermanent (addPermanent buMain buKitsuneBlademaster ⟨0⟩ ⟨0⟩) buVanilla33 ⟨1⟩ ⟨1⟩
  let rpKb := (namedPermanent gRp0 "Kitsune Blademaster Test").id
  let rpBlk := (namedPermanent gRp0 "Vanilla Beast 3/3 Test").id
  let gRp1 := skipTo (buDeclareBlockersToStack (buAttackIntoBlockers gRp0 #[rpKb]) #[(rpBlk, rpKb)]) .postcombatMain 100
  let replayed := gRp0.replayEvents (gRp1.events.extract gRp0.events.size gRp1.events.size)
  let replayOk :=
    onBattlefield replayed "Kitsune Blademaster Test" &&
    !onBattlefield replayed "Vanilla Beast 3/3 Test" &&
    replayed.power (replayed.object! rpKb) == 3 &&
    replayed.toughness (replayed.object! rpKb) == 3 &&
    (replayed.object! rpKb).status.damage == 0
  samuraiDoublerOk && attackDoublerNoDoubleOk && twoHgOk && replayOk

end Mtg.Engine.Tests
