import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-! ## Consolidated from `Rampage.lean` -/

section
/-!
# Rampage (CR 702.23)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.23 (`702.23a–c`):
- Parser, AST, `CountedKeyword.rampage`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `HasTextChange` identity,
  negative bare/invalid parse guards, and `renderFullOracle` structural `BEq CardDef`
  round-trips across standalone, inline, duplicate, static/tribal/temporary/mass grant,
  Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup,
  keyword-predicate (`with` / `without rampage`), `loseKeywords`, and `cantHaveKeywords`
  Oracle forms
- CR 702.23a core "becomes blocked ... beyond the first" semantics: blocked by 1
  creature triggers onto the stack with priority before resolving to `+0/+0`; blocked by
  2, 3, or 4 creatures triggers ONLY ONCE per combat (CR 509.3c) and grants `+N/+N`,
  `+2N/+2N`, or `+3N/+3N` until end of turn BEFORE combat damage; `Rampage 0` triggers
  onto the stack without altering P/T; non-trigger guards for unblocked attacker,
  blocking creature with Rampage (contrast with Bushido), Sneak entering attacking after
  blockers are declared (CR 508.4 / 702.190), and non-attacking creature
- Combat paths & keyword interactions: Myriad entering attacking before Declare Blockers
  (CR 508.4 / 509.3c), planeswalker attacks including CR 506.4c planeswalker destruction
  before resolution (attacker continues attacking and blockers continue blocking so
  Rampage still counts them), Trample + Rampage (CR 510.1c / 702.19b), First strike /
  Double strike combat timing, Menace + Rampage (CR 702.111a), 0-power attacker,
  Lifelink, Infect, crewed Vehicles, and CR 115.10 non-targeting (works with Shroud on
  attacker and Hexproof/Shroud on blockers)
- CR 702.23b single resolution-time calculation & mid-stack edge cases:
  blockers removed before resolution reduce or zero out the bonus (3→2 blockers gives
  `+N/+N`, 2→1 gives `+0/+0`, 2→0 clamps at `+0/+0` never negative, blocker removed from
  combat / phased out CR 702.26b / losing creature type CR 506.4 excluded); blockers
  removed AFTER resolution do NOT change the locked-in bonus (CR 611.2d / 702.23b);
  a blocker added before resolution increases the bonus whereas a blocker added after
  resolution does NOT (CR 702.23b); attacker losing all abilities mid-stack still gets
  the bonus (CR 113.7a); attacker leaving/blinking (CR 400.7) or phasing out (CR 702.26b)
  before resolution resolves cleanly with no bonus; attacker removed from combat while
  staying on the battlefield (explicit CR 506.4 removal, control change, or stopping
  being a creature) counts 0 blockers (`+0/+0`) while blockers remain blocking creatures
  (CR 509.1g); until-EOT persistence & cleanup expiry (CR 514.2); multiple combat phases
  in one turn; and 3-player FFA defending-player departure (CR 800.4a)
- CR 702.23c cumulative multiple instances: printed duplicate `Rampage 1, rampage 1`,
  mixed `Rampage 1, rampage 2` prompting CR 603.3b trigger ordering, mid-stack blocker
  removal between two Rampage triggers (CR 702.23b + 702.23c independent calculation),
  *Stifle* countering one trigger while the other resolves, two global Rampage lords,
  printed + global lord + Equipment stacking, and double-cast temporary grant with
  CR 514.2 cleanup expiry
- CR 613 Layers 1a, 3, 6, and 7b–7d: clones/copies (CR 707.2), Layer 3 text-change
  immunity (CR 612.2), Layer 7b `setBasePT` (CR 613.4b) & Layer 7d `switchPT`
  (CR 613.4d) interactions with Layer 7c Rampage (CR 613.4c), Layer 6 grants (tribal
  lord, Aura, Emblem, token, `Max speed —` incl. CR 702.178b non-battlefield guard,
  `Solved —`, `∞ —`, Backup), Layer 6 removals (`loseAllAbilities`, selective
  `loseKeywords`), CR 613.7b timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 Layer 6
  dependencies, keyword predicates (`with` / `without rampage` on battlefield &
  graveyard), face-down Morph masking (CR 708.2a / 708.8), CR 603.2d trigger doubling
  (permanent doubler vs. attack-trigger-only non-doubling per CR 509.3c), 3-player FFA
  multiplayer, Two-Headed Giant joint blocking across both defending teammates
  (CR 810.7 / 805.10d), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Rampage
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def rpMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def rpEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def rpRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def rpLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def rpStackWaitingTriggers (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack _ => go (applyIdle g) n
      | _ => g
  go g 16

/-- Advance from precombat main into declare blockers with `attackerIds` attacking `defender`
(or `pwId?` if attacking a planeswalker). -/
private def rpAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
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
private def rpDeclareBlockersToStack (g : Game) (blocks : Array (ObjectId × ObjectId)) : Game :=
  let bp := g.currentBlockersPlayer
  rpStackWaitingTriggers (mustApply g bp (.declareBlockers blocks))

/-- Advance to the next `Step.precombatMain` of `p`. -/
private def rpNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def rpIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def rpIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.23a–c) -/

private def rpGiant2 : CardDef :=
  fromOracle [
    "Craw Giant Rampage Test", "{3}{G}{G}", "Creature — Giant", "2/2",
    "Rampage 2 (Whenever this creature becomes blocked, it gets +2/+2 until end of turn for each creature blocking it beyond the first.)"
  ]

private def rpBeast3 : CardDef :=
  fromOracle [
    "Ferocious Giant Rampage Test", "{4}{G}{G}", "Creature — Giant", "3/3",
    "Rampage 3"
  ]

private def rpHasteRampage1 : CardDef :=
  fromOracle [
    "Hasty Giant Rampage Test", "{2}{R}", "Creature — Giant Warrior", "2/2",
    "Haste, rampage 1"
  ]

private def rpZeroPower : CardDef :=
  fromOracle [
    "Dormant Giant Rampage Test", "{1}{G}", "Creature — Giant", "0/2",
    "Rampage 2"
  ]

private def rpZeroRampage : CardDef :=
  fromOracle [
    "Calm Giant Rampage Test", "{1}{G}", "Creature — Giant", "2/2",
    "Rampage 0"
  ]

private def rpDoubleSame : CardDef :=
  fromOracle [
    "Twin-Fury Giant Rampage Test", "{3}{G}", "Creature — Giant", "2/2",
    "Rampage 1, rampage 1"
  ]

private def rpDoubleMixed : CardDef :=
  fromOracle [
    "Overwhelming Giant Rampage Test", "{4}{G}", "Creature — Giant", "2/2",
    "Rampage 1, rampage 2"
  ]

private def rpTrampler : CardDef :=
  fromOracle [
    "Trampling Giant Rampage Test", "{4}{G}{G}", "Creature — Giant", "4/4",
    "Trample, rampage 2"
  ]

private def rpFirstStriker : CardDef :=
  fromOracle [
    "Swift Giant Rampage Test", "{3}{R}", "Creature — Giant", "2/2",
    "First strike, rampage 2"
  ]

private def rpDoubleStriker : CardDef :=
  fromOracle [
    "Twin-Strike Giant Rampage Test", "{4}{R}", "Creature — Giant", "2/2",
    "Double strike, rampage 2"
  ]

private def rpMenace : CardDef :=
  fromOracle [
    "Menacing Giant Rampage Test", "{3}{R}", "Creature — Giant", "2/2",
    "Menace, rampage 2"
  ]

private def rpLifelinker : CardDef :=
  fromOracle [
    "Vampiric Giant Rampage Test", "{3}{W}", "Creature — Giant", "2/2",
    "Lifelink, rampage 2"
  ]

private def rpInfecter : CardDef :=
  fromOracle [
    "Blighted Giant Rampage Test", "{3}{G}", "Creature — Phyrexian Giant", "2/2",
    "Infect, rampage 2"
  ]

private def rpShroudAttacker : CardDef :=
  fromOracle [
    "Veiled Giant Rampage Test", "{3}{U}{G}", "Creature — Giant", "2/2",
    "Shroud, rampage 2"
  ]

private def rpAsym14 : CardDef :=
  fromOracle [
    "Stalwart Giant Rampage Test", "{2}{G}", "Creature — Giant", "1/4",
    "Rampage 2"
  ]

private def rpMyriadRampage : CardDef :=
  fromOracle [
    "Legion Giant Rampage Test", "{4}{G}", "Creature — Giant", "2/2",
    "Myriad, rampage 2"
  ]

private def rpSneakRampage : CardDef :=
  fromOracle [
    "Ambush Giant Rampage Test", "{3}{G}", "Creature — Giant", "2/2",
    "Sneak {1}{G}",
    "Rampage 2"
  ]

private def rpMorphGiant : CardDef :=
  fromOracle [
    "Masked Giant Rampage Test", "{3}{G}", "Creature — Giant", "2/2",
    "Rampage 2",
    "Morph {1}{G}"
  ]

private def rpVanilla11 : CardDef :=
  fromOracle [
    "Vanilla Footman Rampage Test", "{W}", "Creature — Human Soldier", "1/1"
  ]

private def rpVanilla11B : CardDef :=
  fromOracle [
    "Vanilla Footman B Rampage Test", "{W}", "Creature — Human Soldier", "1/1"
  ]

private def rpVanilla11C : CardDef :=
  fromOracle [
    "Vanilla Footman C Rampage Test", "{W}", "Creature — Human Soldier", "1/1"
  ]

private def rpVanilla11D : CardDef :=
  fromOracle [
    "Vanilla Footman D Rampage Test", "{W}", "Creature — Human Soldier", "1/1"
  ]

private def rpVanilla22 : CardDef :=
  fromOracle [
    "Vanilla Bear Rampage Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def rpVanilla22B : CardDef :=
  fromOracle [
    "Vanilla Bear B Rampage Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def rpVanillaGiant : CardDef :=
  fromOracle [
    "Hill Giant Rampage Test", "{3}{R}", "Creature — Giant", "3/3"
  ]

private def rpWall05 : CardDef :=
  fromOracle [
    "Stone Wall Rampage Test", "{1}{W}", "Creature — Wall", "0/5",
    "Defender"
  ]

private def rpWall05B : CardDef :=
  fromOracle [
    "Stone Wall B Rampage Test", "{1}{W}", "Creature — Wall", "0/5",
    "Defender"
  ]

private def rpWall05C : CardDef :=
  fromOracle [
    "Stone Wall C Rampage Test", "{1}{W}", "Creature — Wall", "0/5",
    "Defender"
  ]

private def rpHexproofBlocker : CardDef :=
  fromOracle [
    "Hexproof Guard Rampage Test", "{1}{G}", "Creature — Elf", "1/5",
    "Hexproof"
  ]

private def rpShroudBlocker : CardDef :=
  fromOracle [
    "Shroud Guard Rampage Test", "{1}{U}", "Creature — Illusion", "1/5",
    "Shroud"
  ]

private def rpGlobalLord : CardDef :=
  fromOracle [
    "Rampage Warlord Test", "{2}{G}", "Creature — Giant Warrior", "2/2",
    "Creatures you control have rampage 1."
  ]

private def rpTribalLord : CardDef :=
  fromOracle [
    "Giant Chieftain Rampage Test", "{2}{R}", "Creature — Giant", "2/2",
    "Other Giants you control have rampage 2."
  ]

private def rpGrantSpell : CardDef :=
  fromOracle [
    "Surge of Rampage Test", "{G}", "Instant",
    "Target creature gains rampage 2 until end of turn."
  ]

private def rpMassGrantSpell : CardDef :=
  fromOracle [
    "Mass Rampage Test", "{1}{G}", "Instant",
    "Creatures you control gain rampage 1 until end of turn."
  ]

private def rpEquipment : CardDef :=
  fromOracle [
    "Axe of Rampage Test", "{2}", "Artifact — Equipment",
    "Equipped creature has rampage 2.",
    "Equip {1}"
  ]

private def rpAura : CardDef :=
  fromOracle [
    "Aura of Rampage Test", "{1}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has rampage 2."
  ]

private def rpTokenMaker : CardDef :=
  fromOracle [
    "Call Rampager Test", "{2}{G}", "Sorcery",
    "Create a 2/2 green Giant creature token with haste and rampage 2."
  ]

private def rpMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Giant Rampage Test", "{2}{G}", "Creature — Giant Warrior", "2/2",
    "Max speed — Rampage 2"
  ]

private def rpSolvedCase : CardDef :=
  fromOracle [
    "Case of the Stampede Test", "{1}{G}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have rampage 1."
  ]

private def rpInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Giant Rampage Test", "{2}{G}", "Artifact Creature — Construct Giant", "2/2",
    "{1}: Harness Harnessed Giant Rampage Test.",
    "∞ — Rampage 2"
  ]

private def rpBackupCard : CardDef :=
  fromOracle [
    "Rampage Instructor Test", "{3}{G}", "Creature — Giant Warrior", "2/2",
    "Backup 1",
    "Rampage 2"
  ]

private def rpPredicateBuff : CardDef :=
  fromOracle [
    "Rampage Banner Test", "{2}{G}", "Enchantment",
    "Creatures with rampage get +1/+1."
  ]

private def rpPredicateDepMenace : CardDef :=
  fromOracle [
    "Rampage Discipline Test", "{2}{R}", "Enchantment",
    "Creatures with rampage have menace."
  ]

private def rpWithoutCantBlock : CardDef :=
  fromOracle [
    "Rampage Arena Test", "{2}{G}", "Enchantment",
    "Creatures without rampage can't block."
  ]

private def rpLoseRampage2 : CardDef :=
  fromOracle [
    "Calm Stampede Test", "{W}", "Instant",
    "Target creature loses rampage 2 until end of turn."
  ]

private def rpLoseAllInstant : CardDef :=
  fromOracle [
    "Humble Rampage Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def rpCantHaveRampage1 : CardDef :=
  fromOracle [
    "Orderly Decree Rampage Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have rampage 1."
  ]

private def rpClone : CardDef :=
  fromOracle [
    "Rampage Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Rampage Clone Test enter as a copy of any creature on the battlefield."
  ]

private def rpStifle : CardDef :=
  fromOracle [
    "Stifle Rampage Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def rpMurder : CardDef :=
  fromOracle [
    "Destroy Rampage Target Test", "{1}{B}", "Instant",
    "Destroy target creature."
  ]

private def rpDestroyPw : CardDef :=
  fromOracle [
    "Downfall Rampage Test", "{1}{B}", "Instant",
    "Destroy target planeswalker."
  ]

private def rpBounce : CardDef :=
  fromOracle [
    "Unsummon Rampage Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def rpBlink : CardDef :=
  fromOracle [
    "Blink Rampage Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def rpPhaseOutSpell : CardDef :=
  fromOracle [
    "Phase Out Rampage Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def rpStealInstant : CardDef :=
  fromOracle [
    "Steal Rampage Test", "{2}{U}", "Instant",
    "Gain control of target creature until end of turn."
  ]

private def rpRemoveFromCombatSpell : CardDef :=
  fromOracle [
    "Withdraw Rampage Test", "{W}", "Instant",
    "Remove target attacking creature from combat."
  ]

private def rpSetBase11 : CardDef :=
  fromOracle [
    "Shrink Base Rampage Test", "{U}", "Instant",
    "Target creature has base power and toughness 1/1 until end of turn."
  ]

private def rpSwitchPT : CardDef :=
  fromOracle [
    "Switch Stats Rampage Test", "{U}", "Instant",
    "Switch target creature's power and toughness until end of turn."
  ]

private def rpExtraCombat : CardDef :=
  fromOracle [
    "Second Assault Rampage Test", "{3}{R}", "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def rpVehicle : CardDef :=
  fromOracle [
    "Rampage Chariot Test", "{3}", "Artifact — Vehicle", "2/2",
    "Rampage 2",
    "Crew 1"
  ]

private def rpTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Rampage", "{2}{W}", "Legendary Planeswalker — Tamiyo", "5",
    "+1: You gain 1 life."
  ]

private def rpGiantDoubler : CardDef :=
  fromOracle [
    "Giant Resonance Rampage Test", "{3}{G}", "Enchantment",
    "If a triggered ability of a Giant you control triggers, that ability triggers an additional time."
  ]

private def rpAttackDoubler : CardDef :=
  fromOracle [
    "Attack Echo Rampage Test", "{2}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

-- 1a. Structural AST, keyword tags, expansion, TextChange identity, negative parse guards, and round-trips
#guard
  let tag : KeywordTag := .param (.counted .rampage)
  let astOk :=
    CountedKeyword.all.contains .rampage &&
    CountedKeyword.rampage.oracleName == "rampage" &&
    CountedKeyword.ofOracle? "rampage" == some .rampage &&
    CountedKeyword.rampage.isCumulative &&
    CountedKeyword.rampage.displayOffset == 16 &&
    (KeywordAbility.counted .rampage 2).displayOrder == 134 &&
    (KeywordAbility.counted .rampage 2).displayOrder < (KeywordAbility.foretell CostSpec.empty).displayOrder &&
    (KeywordAbility.counted .rampage 2).isCumulative &&
    (KeywordAbility.counted .rampage 0).matchesTag tag &&
    (KeywordAbility.counted .rampage 2).matchesTag tag &&
    !(KeywordAbility.counted .bushido 2).matchesTag tag &&
    !(KeywordAbility.counted .frenzy 2).matchesTag tag &&
    !(KeywordAbility.counted .poisonous 2).matchesTag tag &&
    !(KeywordAbility.counted .afflict 2).matchesTag tag &&
    KeywordTag.ofOracle? "rampage" == some tag &&
    tag.oracleName == "rampage" &&
    rpGiant2.keywords == #[.counted .rampage 2] &&
    rpBeast3.keywords == #[.counted .rampage 3] &&
    rpHasteRampage1.keywords == #[Keyword.haste, .counted .rampage 1] &&
    rpZeroRampage.keywords == #[.counted .rampage 0] &&
    rpDoubleSame.keywords == #[.counted .rampage 1, .counted .rampage 1] &&
    rpDoubleMixed.keywords == #[.counted .rampage 1, .counted .rampage 2]
  let exp := KeywordAbility.expand (.counted .rampage 3)
  let expectedBonus : ValueExpr :=
    .binary .mul (.const 3)
      (.binary .max (.const 0)
        (.binary .sub
          (.aggregate .count .one
            (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
          (.const 1)))
  let expandOk :=
    exp.triggeredAbilities.size == 1 &&
    exp.staticAbilities.isEmpty &&
    exp.activatedAbilities.isEmpty &&
    exp.specialActions.isEmpty &&
    exp.triggeredAbilities[0]?.any (fun tr =>
      tr.word == .whenever &&
      tr.pattern == .becomesBlocked (.sameAs .this) &&
      tr.interveningIf?.isNone &&
      tr.effect.targets.isEmpty &&
      tr.effect.body == .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT expectedBonus expectedBonus)))
  let tcOk :=
    HasTextChange.applyTextChanges
      #[.replaceColorWord .green .blue, .replaceCreatureType .giant .elf]
      (KeywordAbility.counted .rampage 2) == .counted .rampage 2
  -- Negative parse guards: bare/word/negative/variable/extra-token Rampage must fail
  let negOk :=
    Parser.parseKeywordAbility "rampage" == none &&
    Parser.parseKeywordAbility "Rampage" == none &&
    Parser.parseKeywordAbility "rampage two" == none &&
    Parser.parseKeywordAbility "rampage -1" == none &&
    Parser.parseKeywordAbility "rampage X" == none &&
    Parser.parseKeywordAbility "rampage 1 2" == none &&
    (match parseOracleCard "Bad Rampage 1\n{2}{G}\nCreature — Giant\n2/2\nRampage" with
     | .ok c => c.modellingError?.isSome | .error _ => true) &&
    (match parseOracleCard "Bad Rampage 2\n{2}{G}\nCreature — Giant\n2/2\nRampage two" with
     | .ok c => c.modellingError?.isSome | .error _ => true) &&
    (match parseOracleCard "Bad Rampage 3\n{2}{G}\nCreature — Giant\n2/2\nRampage -1" with
     | .ok c => c.modellingError?.isSome | .error _ => true) &&
    (match parseOracleCard "Bad Rampage 4\n{2}{G}\nCreature — Giant\n2/2\nRampage X" with
     | .ok c => c.modellingError?.isSome | .error _ => true)
  let roundtripsOk :=
    [rpGiant2, rpBeast3, rpHasteRampage1, rpZeroPower, rpZeroRampage,
     rpDoubleSame, rpDoubleMixed, rpTrampler, rpFirstStriker, rpDoubleStriker,
     rpMenace, rpLifelinker, rpInfecter, rpShroudAttacker, rpAsym14,
     rpMyriadRampage, rpSneakRampage, rpMorphGiant, rpGlobalLord, rpTribalLord,
     rpGrantSpell, rpMassGrantSpell, rpEquipment, rpAura, rpTokenMaker,
     rpMaxSpeedCard, rpSolvedCase, rpInfinityCard, rpBackupCard,
     rpPredicateBuff, rpPredicateDepMenace, rpWithoutCantBlock,
     rpLoseRampage2, rpCantHaveRampage1, rpVehicle].all rpRoundtripOk &&
    rpGiant2.renderFullOracle.contains "Rampage 2" &&
    (rpDoubleSame.renderFullOracle.splitOn "Rampage 1").length == 3 &&
    rpGlobalLord.renderFullOracle.contains "Creatures you control have rampage 1." &&
    rpGrantSpell.renderFullOracle.contains "Target creature gains rampage 2 until end of turn." &&
    rpPredicateBuff.renderFullOracle.contains "Creatures with rampage get +1/+1." &&
    rpWithoutCantBlock.renderFullOracle.contains "Creature without rampage can't block." &&
    rpLoseRampage2.renderFullOracle.contains "Target creature loses rampage 2 until end of turn." &&
    rpCantHaveRampage1.renderFullOracle.contains "Creatures your opponents control can't have rampage 1."
  astOk && expandOk && tcOk && negOk && roundtripsOk

/-! ### 2. CR 702.23a: Core "Beyond the First" Scaling, Timing & Non-Trigger Guards -/

-- 2a. Blocked by 1, 2, 3, and 4 creatures (single trigger per combat per CR 509.3c,
-- priority window on stack before resolution, `+N*(k-1)/+N*(k-1)` before combat damage),
-- plus `Rampage 0`
#guard
  -- (i) Blocked by 1 creature: triggers onto stack (2/2 while on stack), resolves to +0/+0 (still 2/2!)
  let g1 := addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩) rpWall05 ⟨1⟩ ⟨1⟩
  let atk1 := (namedPermanent g1 "Craw Giant Rampage Test").id
  let blk1 := (namedPermanent g1 "Stone Wall Rampage Test").id
  let g1Stack := rpDeclareBlockersToStack (rpAttackIntoBlockers g1 #[atk1]) #[(blk1, atk1)]
  let g1Res := Idle.settle g1Stack 20
  let oneBlockerOk :=
    g1Stack.step == .declareBlockers &&
    g1Stack.stack.size == 1 &&
    g1Stack.power (g1Stack.object! atk1) == 2 && g1Stack.toughness (g1Stack.object! atk1) == 2 &&
    g1Res.step == .declareBlockers &&
    g1Res.stack.isEmpty &&
    g1Res.power (g1Res.object! atk1) == 2 && g1Res.toughness (g1Res.object! atk1) == 2
  -- (ii) Blocked by 2 creatures: triggers ONCE (CR 509.3c), 2/2 Rampage 2 -> 4/4 before combat damage!
  let g2 := addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩) rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let atk2 := (namedPermanent g2 "Craw Giant Rampage Test").id
  let blk2a := (namedPermanent g2 "Stone Wall Rampage Test").id
  let blk2b := (namedPermanent g2 "Stone Wall B Rampage Test").id
  let g2Stack := rpDeclareBlockersToStack (rpAttackIntoBlockers g2 #[atk2]) #[(blk2a, atk2), (blk2b, atk2)]
  let g2Res := Idle.settle g2Stack 20
  let twoBlockersOk :=
    g2Stack.stack.size == 1 &&
    g2Stack.power (g2Stack.object! atk2) == 2 && g2Stack.toughness (g2Stack.object! atk2) == 2 &&
    g2Res.power (g2Res.object! atk2) == 4 && g2Res.toughness (g2Res.object! atk2) == 4
  -- (iii) Blocked by 3 1/1s: triggers ONCE, 2/2 Rampage 2 -> 6/6 (+4/+4), survives combat and kills all 3 1/1s!
  let g3 := addPermanent (addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩)
    rpVanilla11 ⟨1⟩ ⟨1⟩) rpVanilla11B ⟨1⟩ ⟨1⟩) rpVanilla11C ⟨1⟩ ⟨1⟩
  let atk3 := (namedPermanent g3 "Craw Giant Rampage Test").id
  let blk3a := (namedPermanent g3 "Vanilla Footman Rampage Test").id
  let blk3b := (namedPermanent g3 "Vanilla Footman B Rampage Test").id
  let blk3c := (namedPermanent g3 "Vanilla Footman C Rampage Test").id
  let g3Stack := rpDeclareBlockersToStack (rpAttackIntoBlockers g3 #[atk3])
    #[(blk3a, atk3), (blk3b, atk3), (blk3c, atk3)]
  let g3Res := Idle.settle g3Stack 20
  let g3Asgn := skipToPending g3Res (.assignCombatDamage ⟨0⟩ true) 40
  let g3Dealt := mustApply g3Asgn ⟨0⟩ (.assignCombatDamage #[{
    source := atk3, toCreatures := #[(blk3a, 2), (blk3b, 2), (blk3c, 2)] }])
  let g3Post := skipTo g3Dealt .postcombatMain 100
  let threeBlockersOk :=
    g3Stack.stack.size == 1 &&
    g3Res.power (g3Res.object! atk3) == 6 && g3Res.toughness (g3Res.object! atk3) == 6 &&
    onBattlefield g3Post "Craw Giant Rampage Test" &&
    !onBattlefield g3Post "Vanilla Footman Rampage Test" &&
    !onBattlefield g3Post "Vanilla Footman B Rampage Test" &&
    !onBattlefield g3Post "Vanilla Footman C Rampage Test"
  -- (iv) Blocked by 4 creatures: 3/3 Rampage 3 -> +9/+9 (12/12)!
  let g4 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent rpMain rpBeast3 ⟨0⟩ ⟨0⟩)
    rpVanilla11 ⟨1⟩ ⟨1⟩) rpVanilla11B ⟨1⟩ ⟨1⟩) rpVanilla11C ⟨1⟩ ⟨1⟩) rpVanilla11D ⟨1⟩ ⟨1⟩
  let atk4 := (namedPermanent g4 "Ferocious Giant Rampage Test").id
  let b4a := (namedPermanent g4 "Vanilla Footman Rampage Test").id
  let b4b := (namedPermanent g4 "Vanilla Footman B Rampage Test").id
  let b4c := (namedPermanent g4 "Vanilla Footman C Rampage Test").id
  let b4d := (namedPermanent g4 "Vanilla Footman D Rampage Test").id
  let g4Stack := rpDeclareBlockersToStack (rpAttackIntoBlockers g4 #[atk4])
    #[(b4a, atk4), (b4b, atk4), (b4c, atk4), (b4d, atk4)]
  let g4Res := Idle.settle g4Stack 20
  let fourBlockersOk :=
    g4Stack.stack.size == 1 &&
    g4Res.power (g4Res.object! atk4) == 12 && g4Res.toughness (g4Res.object! atk4) == 12
  -- (v) `Rampage 0` blocked by 3 creatures: still triggers onto stack, resolves with +0/+0!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent rpMain rpZeroRampage ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpWall05C ⟨1⟩ ⟨1⟩
  let atk0 := (namedPermanent g0 "Calm Giant Rampage Test").id
  let b0a := (namedPermanent g0 "Stone Wall Rampage Test").id
  let b0b := (namedPermanent g0 "Stone Wall B Rampage Test").id
  let b0c := (namedPermanent g0 "Stone Wall C Rampage Test").id
  let g0Stack := rpDeclareBlockersToStack (rpAttackIntoBlockers g0 #[atk0])
    #[(b0a, atk0), (b0b, atk0), (b0c, atk0)]
  let g0Res := Idle.settle g0Stack 20
  let rampageZeroOk :=
    g0Stack.stack.size == 1 &&
    g0Res.power (g0Res.object! atk0) == 2 && g0Res.toughness (g0Res.object! atk0) == 2
  oneBlockerOk && twoBlockersOk && threeBlockersOk && fourBlockersOk && rampageZeroOk

-- 2b. Non-trigger guards: unblocked attacker, blocking creature with Rampage (contrast with Bushido),
-- Sneak entering attacking after blockers are declared (CR 508.4 / 702.190), and non-attacking creature
#guard
  -- (i) Unblocked attacker with Rampage 2 -> no trigger, stays 2/2, deals 2 combat damage (20 -> 18)
  let gU0 := addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩
  let uAtk := (namedPermanent gU0 "Craw Giant Rampage Test").id
  let gUStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gU0 #[uAtk]) #[]
  let gUPost := skipTo gUStack .postcombatMain 80
  let unblockedNoTrig :=
    gUStack.stack.isEmpty &&
    gUStack.power (gUStack.object! uAtk) == 2 &&
    rpLife gUPost ⟨1⟩ == 18
  -- (ii) Blocking creature with Rampage 2 does NOT trigger when blocking (contrast with Bushido!)
  let gDef0 := addPermanent (addPermanent (addPermanent rpMain rpVanilla22 ⟨0⟩ ⟨0⟩)
    rpGiant2 ⟨1⟩ ⟨1⟩) rpWall05 ⟨1⟩ ⟨1⟩
  let defAtk := (namedPermanent gDef0 "Vanilla Bear Rampage Test").id
  let defBlk := (namedPermanent gDef0 "Craw Giant Rampage Test").id
  let defBlk2 := (namedPermanent gDef0 "Stone Wall Rampage Test").id
  let gDefStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gDef0 #[defAtk])
    #[(defBlk, defAtk), (defBlk2, defAtk)]
  let blockingNoTrig :=
    gDefStack.stack.isEmpty &&
    gDefStack.power (gDefStack.object! defBlk) == 2 &&
    gDefStack.toughness (gDefStack.object! defBlk) == 2
  -- (iii) Sneak + Rampage 2: enters attacking AFTER blockers are declared -> unblocked, no trigger!
  let gSn0 := addToHand (rpEveryColor (addPermanent rpMain rpVanilla11 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) rpSneakRampage ⟨0⟩
  let snInit := (namedPermanent gSn0 "Vanilla Footman Rampage Test").id
  let snCard := (handCardNamed gSn0 ⟨0⟩ "Ambush Giant Rampage Test").id
  let gSnUnb := rpEveryColor (rpDeclareBlockersToStack (rpAttackIntoBlockers gSn0 #[snInit]) #[]) ⟨0⟩ 4
  let gSnCast := Idle.settle (mustApply (mustApply gSnUnb ⟨0⟩ (.castWithSneak snCard snInit)) ⟨0⟩ .pay) 30
  let snId := (namedPermanent gSnCast "Ambush Giant Rampage Test").id
  let sneakNoTrig :=
    gSnCast.stack.isEmpty &&
    gSnCast.power (gSnCast.object! snId) == 2 && gSnCast.toughness (gSnCast.object! snId) == 2
  -- (iv) Non-attacking Rampage creature sitting idle while another creature is double-blocked -> no trigger!
  let gIdle0 := addPermanent (addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩)
    rpVanilla22 ⟨0⟩ ⟨0⟩) rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let idleBear := (namedPermanent gIdle0 "Vanilla Bear Rampage Test").id
  let idleGiant := (namedPermanent gIdle0 "Craw Giant Rampage Test").id
  let iBlk1 := (namedPermanent gIdle0 "Stone Wall Rampage Test").id
  let iBlk2 := (namedPermanent gIdle0 "Stone Wall B Rampage Test").id
  let gIdleStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gIdle0 #[idleBear])
    #[(iBlk1, idleBear), (iBlk2, idleBear)]
  let idleNoTrig :=
    gIdleStack.stack.isEmpty &&
    gIdleStack.power (gIdleStack.object! idleGiant) == 2
  unblockedNoTrig && blockingNoTrig && sneakNoTrig && idleNoTrig

-- 2c. Special combat paths: Myriad entering attacking before Declare Blockers (CR 508.4 / 509.3c),
-- planeswalker attacks incl. CR 506.4c planeswalker destruction before resolution,
-- Trample + Rampage (CR 510.1c / 702.19b), First strike / Double strike, Menace, Lifelink,
-- Infect, 0-power attacker, crewed Vehicle, and CR 115.10 non-targeting (Shroud/Hexproof)
#guard
  -- (i) Myriad + Rampage 2 in 3-player FFA: original double-blocked by oppA (+2/+2 -> 4/4)
  -- and Myriad token triple-blocked by oppB (+4/+4 -> 6/6)!
  let gMy0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := gMy0.activePlayer
  let opps3 := gMy0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let gMy1 :=
    addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent gMy0
      rpMyriadRampage ap3 ap3)
      rpWall05 opp3A opp3A) rpWall05B opp3A opp3A)
      rpWall05 opp3B opp3B) rpWall05B opp3B opp3B) rpWall05C opp3B opp3B
  let myId := (namedPermanent gMy1 "Legion Giant Rampage Test").id
  let gMyAfterAtk := mustApply (skipToPending gMy1 .declareAttackers 40) ap3
    (.declareAttackers #[myId] (defender := some opp3A))
  let gMyBlk := skipToPending gMyAfterAtk .declareBlockers 60
  let myTok? := gMyBlk.battlefield.find? fun o => o.id != myId && o.printed.isToken && gMyBlk.controlledBy o ap3
  let myriadOk :=
    match myTok? with
    | none => false
    | some tok =>
      let oppABlks := (gMyBlk.permanentsOf opp3A).map (·.id)
      let oppBBlks := (gMyBlk.permanentsOf opp3B).map (·.id)
      let gB1 := mustApply gMyBlk opp3A (.declareBlockers (oppABlks.map (·, myId)))
      let gBStack := rpStackWaitingTriggers (mustApply gB1 opp3B (.declareBlockers (oppBBlks.map (·, tok.id))))
      let gBRes := Idle.settle gBStack 30
      gBStack.stack.size == 2 &&
      gBRes.power (gBRes.object! myId) == 4 && gBRes.toughness (gBRes.object! myId) == 4 &&
      gBRes.power (gBRes.object! tok.id) == 6 && gBRes.toughness (gBRes.object! tok.id) == 6
  -- (ii) Planeswalker attack: double-blocked while attacking PW -> +2/+2 (4/4);
  -- even if the attacked PW is destroyed BEFORE Rampage resolves (CR 506.4c: attacker continues
  -- attacking and blockers continue blocking!), Rampage STILL gives +2/+2 (4/4)!
  -- Unblocked PW attack -> no trigger!
  let gPw0 := addToHand
    (addPermanent (addPermanent (addPermanent (FraRulingTests.enterPermanent rpMain rpTestPlaneswalker ⟨1⟩)
      rpGiant2 ⟨0⟩ ⟨0⟩) rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpDestroyPw ⟨0⟩
  let pwId := (namedPermanent gPw0 "Test Walker Rampage").id
  let pwAtk := (namedPermanent gPw0 "Craw Giant Rampage Test").id
  let pwB1 := (namedPermanent gPw0 "Stone Wall Rampage Test").id
  let pwB2 := (namedPermanent gPw0 "Stone Wall B Rampage Test").id
  let pwKill := (handCardNamed gPw0 ⟨0⟩ "Downfall Rampage Test").id
  let gPwBlk := rpAttackIntoBlockers gPw0 #[pwAtk] (pwId? := some pwId)
  let gPwUnb := rpDeclareBlockersToStack gPwBlk #[]
  let gPwStack := rpEveryColor (rpDeclareBlockersToStack gPwBlk #[(pwB1, pwAtk), (pwB2, pwAtk)]) ⟨0⟩ 4
  let gPwNormal := Idle.settle gPwStack 20
  let gPwKilledBefore := Idle.settle
    (mustApply (mustApply (mustApply gPwStack ⟨0⟩ (.cast pwKill)) ⟨0⟩ (.target (.permanent pwId))) ⟨0⟩ .pay) 30
  let planeswalkerOk :=
    gPwUnb.stack.isEmpty &&
    gPwStack.stack.size == 1 &&
    gPwNormal.power (gPwNormal.object! pwAtk) == 4 && gPwNormal.toughness (gPwNormal.object! pwAtk) == 4 &&
    !onBattlefield gPwKilledBefore "Test Walker Rampage" &&
    gPwKilledBefore.power (gPwKilledBefore.object! pwAtk) == 4 &&
    gPwKilledBefore.toughness (gPwKilledBefore.object! pwAtk) == 4
  -- (iii) Trample + Rampage 2 (CR 510.1c / 702.19b): 4/4 Trample + Rampage 2 double-blocked by two 2/2s
  -- becomes 6/6 before combat damage -> kills both 2/2s (4 lethal) and tramples 2 over (life 20 -> 18)!
  let gTr0 := addPermanent (addPermanent (addPermanent rpMain rpTrampler ⟨0⟩ ⟨0⟩)
    rpVanilla22 ⟨1⟩ ⟨1⟩) rpVanilla22B ⟨1⟩ ⟨1⟩
  let trAtk := (namedPermanent gTr0 "Trampling Giant Rampage Test").id
  let trB1 := (namedPermanent gTr0 "Vanilla Bear Rampage Test").id
  let trB2 := (namedPermanent gTr0 "Vanilla Bear B Rampage Test").id
  let gTrPost := skipTo (rpDeclareBlockersToStack (rpAttackIntoBlockers gTr0 #[trAtk])
    #[(trB1, trAtk), (trB2, trAtk)]) .postcombatMain 100
  let trampleOk :=
    onBattlefield gTrPost "Trampling Giant Rampage Test" &&
    !onBattlefield gTrPost "Vanilla Bear Rampage Test" &&
    !onBattlefield gTrPost "Vanilla Bear B Rampage Test" &&
    rpLife gTrPost ⟨1⟩ == 18
  -- (iv) First strike + Rampage 2: 2/2 First strike + Rampage 2 double-blocked by two 2/2s becomes 4/4
  -- BEFORE first-strike damage, killing both 2/2s without taking regular combat damage back!
  let gFs0 := addPermanent (addPermanent (addPermanent rpMain rpFirstStriker ⟨0⟩ ⟨0⟩)
    rpVanilla22 ⟨1⟩ ⟨1⟩) rpVanilla22B ⟨1⟩ ⟨1⟩
  let fsAtk := (namedPermanent gFs0 "Swift Giant Rampage Test").id
  let fsB1 := (namedPermanent gFs0 "Vanilla Bear Rampage Test").id
  let fsB2 := (namedPermanent gFs0 "Vanilla Bear B Rampage Test").id
  let gFsRes := Idle.settle (rpDeclareBlockersToStack (rpAttackIntoBlockers gFs0 #[fsAtk])
    #[(fsB1, fsAtk), (fsB2, fsAtk)]) 20
  let gFsAsgn := skipToPending gFsRes (.assignCombatDamage ⟨0⟩ true) 40
  let gFsPost := skipTo (mustApply gFsAsgn ⟨0⟩ (.assignCombatDamage #[{
    source := fsAtk, toCreatures := #[(fsB1, 2), (fsB2, 2)] }])) .postcombatMain 100
  let firstStrikeOk :=
    onBattlefield gFsPost "Swift Giant Rampage Test" &&
    (gFsPost.object! fsAtk).status.damage == 0 &&
    !onBattlefield gFsPost "Vanilla Bear Rampage Test" &&
    !onBattlefield gFsPost "Vanilla Bear B Rampage Test"
  -- (v) Double strike + Rampage 2: 2/2 Double strike + Rampage 2 double-blocked by two 0/5 Walls ->
  -- becomes 4/4 before first-strike step, deals 4 in first strike + 4 in regular = 8 total (kills 1 Wall + 3 on other)!
  let gDs0 := addPermanent (addPermanent (addPermanent rpMain rpDoubleStriker ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let dsAtk := (namedPermanent gDs0 "Twin-Strike Giant Rampage Test").id
  let dsB1 := (namedPermanent gDs0 "Stone Wall Rampage Test").id
  let dsB2 := (namedPermanent gDs0 "Stone Wall B Rampage Test").id
  let gDsRes := Idle.settle (rpDeclareBlockersToStack (rpAttackIntoBlockers gDs0 #[dsAtk])
    #[(dsB1, dsAtk), (dsB2, dsAtk)]) 20
  let gDsAsgn1 := skipToPending gDsRes (.assignCombatDamage ⟨0⟩ true) 40
  let gDsStep1 := mustApply gDsAsgn1 ⟨0⟩ (.assignCombatDamage #[{
    source := dsAtk, toCreatures := #[(dsB1, 4)] }])
  let gDsAsgn2 := skipToPending gDsStep1 (.assignCombatDamage ⟨0⟩ true) 40
  let gDsPost := skipTo (mustApply gDsAsgn2 ⟨0⟩ (.assignCombatDamage #[{
    source := dsAtk, toCreatures := #[(dsB1, 1), (dsB2, 3)] }])) .postcombatMain 100
  let dsAliveWalls := (gDsPost.permanentsOf ⟨1⟩).filter (fun o => gDsPost.hasSubtype o .wall)
  let doubleStrikeOk :=
    onBattlefield gDsPost "Twin-Strike Giant Rampage Test" &&
    dsAliveWalls.size == 1 &&
    dsAliveWalls[0]!.status.damage == 3
  -- (vi) Menace + Rampage 2 (CR 702.111a): 1 blocker is illegal, 2 blockers trigger Rampage 2 (+2/+2 -> 4/4)!
  let gMn0 := addPermanent (addPermanent (addPermanent rpMain rpMenace ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let mnAtk := (namedPermanent gMn0 "Menacing Giant Rampage Test").id
  let mnB1 := (namedPermanent gMn0 "Stone Wall Rampage Test").id
  let mnB2 := (namedPermanent gMn0 "Stone Wall B Rampage Test").id
  let gMnBlk := rpAttackIntoBlockers gMn0 #[mnAtk]
  let gMnRes := Idle.settle (rpDeclareBlockersToStack gMnBlk #[(mnB1, mnAtk), (mnB2, mnAtk)]) 20
  let menaceOk :=
    rpIsErr (gMnBlk.declareBlockers ⟨1⟩ #[(mnB1, mnAtk)]) &&
    gMnRes.power (gMnRes.object! mnAtk) == 4 && gMnRes.toughness (gMnRes.object! mnAtk) == 4
  -- (vii) Lifelink + Infect + 0-power attacker + crewed Vehicle + CR 115.10 non-targeting (Shroud/Hexproof)!
  let gLl0 := addPermanent (addPermanent (addPermanent rpMain rpLifelinker ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let llAtk := (namedPermanent gLl0 "Vampiric Giant Rampage Test").id
  let llB1 := (namedPermanent gLl0 "Stone Wall Rampage Test").id
  let llB2 := (namedPermanent gLl0 "Stone Wall B Rampage Test").id
  let gLlPost := skipTo (rpDeclareBlockersToStack (rpAttackIntoBlockers gLl0 #[llAtk])
    #[(llB1, llAtk), (llB2, llAtk)]) .postcombatMain 100
  let lifelinkOk := rpLife gLlPost ⟨0⟩ == 24
  let gInf0 := addPermanent (addPermanent (addPermanent rpMain rpInfecter ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let infAtk := (namedPermanent gInf0 "Blighted Giant Rampage Test").id
  let infB1 := (namedPermanent gInf0 "Stone Wall Rampage Test").id
  let infB2 := (namedPermanent gInf0 "Stone Wall B Rampage Test").id
  let gInfPost := skipTo (rpDeclareBlockersToStack (rpAttackIntoBlockers gInf0 #[infAtk])
    #[(infB1, infAtk), (infB2, infAtk)]) .postcombatMain 100
  let totalMinusCounters :=
    (gInfPost.permanentsOf ⟨1⟩).foldl (fun acc o => acc + o.status.minusOneMinusOne) 0
  let infectOk := totalMinusCounters == 4
  let gZp0 := addPermanent (addPermanent (addPermanent rpMain rpZeroPower ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let zpAtk := (namedPermanent gZp0 "Dormant Giant Rampage Test").id
  let zpB1 := (namedPermanent gZp0 "Stone Wall Rampage Test").id
  let zpB2 := (namedPermanent gZp0 "Stone Wall B Rampage Test").id
  let gZpRes := Idle.settle (rpDeclareBlockersToStack (rpAttackIntoBlockers gZp0 #[zpAtk])
    #[(zpB1, zpAtk), (zpB2, zpAtk)]) 20
  let zeroPowerOk := gZpRes.power (gZpRes.object! zpAtk) == 2 && gZpRes.toughness (gZpRes.object! zpAtk) == 4
  let gVh0 := addPermanent (addPermanent (addPermanent (addPermanent rpMain rpVehicle ⟨0⟩ ⟨0⟩)
    rpVanilla11 ⟨0⟩ ⟨0⟩) rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let vhId := (namedPermanent gVh0 "Rampage Chariot Test").id
  let vhPilot := (namedPermanent gVh0 "Vanilla Footman Rampage Test").id
  let vhB1 := (namedPermanent gVh0 "Stone Wall Rampage Test").id
  let vhB2 := (namedPermanent gVh0 "Stone Wall B Rampage Test").id
  let gVhCrew := Idle.settle (mustApply (mustApply gVh0 ⟨0⟩ (.activate vhId 0)) ⟨0⟩ (.choosePermanents #[vhPilot])) 20
  let gVhRes := Idle.settle (rpDeclareBlockersToStack (rpAttackIntoBlockers gVhCrew #[vhId])
    #[(vhB1, vhId), (vhB2, vhId)]) 20
  let vehicleOk := gVhRes.power (gVhRes.object! vhId) == 4 && gVhRes.toughness (gVhRes.object! vhId) == 4
  let gSh0 := addPermanent (addPermanent (addPermanent rpMain rpShroudAttacker ⟨0⟩ ⟨0⟩)
    rpHexproofBlocker ⟨1⟩ ⟨1⟩) rpShroudBlocker ⟨1⟩ ⟨1⟩
  let shAtk := (namedPermanent gSh0 "Veiled Giant Rampage Test").id
  let shB1 := (namedPermanent gSh0 "Hexproof Guard Rampage Test").id
  let shB2 := (namedPermanent gSh0 "Shroud Guard Rampage Test").id
  let gShRes := Idle.settle (rpDeclareBlockersToStack (rpAttackIntoBlockers gSh0 #[shAtk])
    #[(shB1, shAtk), (shB2, shAtk)]) 20
  let nonTargetingOk := gShRes.power (gShRes.object! shAtk) == 4 && gShRes.toughness (gShRes.object! shAtk) == 4
  myriadOk && planeswalkerOk && trampleOk && firstStrikeOk && doubleStrikeOk &&
    menaceOk && lifelinkOk && infectOk && zeroPowerOk && vehicleOk && nonTargetingOk

/-! ### 3. CR 702.23b: Resolution-Time Calculation, Mid-Stack Changes, CR 506.4 & Duration -/

-- 3a. Blocker count changes BEFORE vs. AFTER resolution (CR 702.23b):
-- destroying/phasing/removing-from-combat/de-creaturing blockers before resolution reduces or
-- zeroes (never negates) the bonus; destroying/removing blockers AFTER resolution keeps the
-- locked-in bonus; adding a blocker before resolution increases the bonus while adding after does not
#guard
  -- (i) 3 blockers declared -> 1 destroyed BEFORE resolution -> counts 2 blockers -> +2/+2 (4/4, NOT 6/6!)
  let g3to2 := addToHand
    (addPermanent (addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩)
      rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpWall05C ⟨1⟩ ⟨1⟩) rpMurder ⟨0⟩
  let a32 := (namedPermanent g3to2 "Craw Giant Rampage Test").id
  let b32a := (namedPermanent g3to2 "Stone Wall Rampage Test").id
  let b32b := (namedPermanent g3to2 "Stone Wall B Rampage Test").id
  let b32c := (namedPermanent g3to2 "Stone Wall C Rampage Test").id
  let m32 := (handCardNamed g3to2 ⟨0⟩ "Destroy Rampage Target Test").id
  let g32Stack := rpEveryColor (rpDeclareBlockersToStack (rpAttackIntoBlockers g3to2 #[a32])
    #[(b32a, a32), (b32b, a32), (b32c, a32)]) ⟨0⟩ 4
  let g32Done := Idle.settle
    (mustApply (mustApply (mustApply g32Stack ⟨0⟩ (.cast m32)) ⟨0⟩ (.target (.permanent b32c))) ⟨0⟩ .pay) 30
  let threeToTwoOk :=
    g32Done.power (g32Done.object! a32) == 4 && g32Done.toughness (g32Done.object! a32) == 4
  -- (ii) 2 blockers declared -> 1 destroyed BEFORE resolution -> counts 1 blocker -> +0/+0 (2/2!)
  let g2to1 := addToHand
    (addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩)
      rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpMurder ⟨0⟩
  let a21 := (namedPermanent g2to1 "Craw Giant Rampage Test").id
  let b21a := (namedPermanent g2to1 "Stone Wall Rampage Test").id
  let b21b := (namedPermanent g2to1 "Stone Wall B Rampage Test").id
  let m21 := (handCardNamed g2to1 ⟨0⟩ "Destroy Rampage Target Test").id
  let g21Stack := rpEveryColor (rpDeclareBlockersToStack (rpAttackIntoBlockers g2to1 #[a21])
    #[(b21a, a21), (b21b, a21)]) ⟨0⟩ 4
  let g21Done := Idle.settle
    (mustApply (mustApply (mustApply g21Stack ⟨0⟩ (.cast m21)) ⟨0⟩ (.target (.permanent b21b))) ⟨0⟩ .pay) 30
  let twoToOneOk :=
    g21Done.power (g21Done.object! a21) == 2 && g21Done.toughness (g21Done.object! a21) == 2
  -- (iii) 2 blockers declared -> BOTH destroyed BEFORE resolution -> counts 0 blockers -> max(0, 0 - 1) = 0 (2/2, NOT 0/0!)
  let g2to0 := addToHand (addToHand
    (addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩)
      rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpMurder ⟨0⟩) rpMurder ⟨0⟩
  let a20 := (namedPermanent g2to0 "Craw Giant Rampage Test").id
  let b20a := (namedPermanent g2to0 "Stone Wall Rampage Test").id
  let b20b := (namedPermanent g2to0 "Stone Wall B Rampage Test").id
  let g20Stack := rpEveryColor (rpDeclareBlockersToStack (rpAttackIntoBlockers g2to0 #[a20])
    #[(b20a, a20), (b20b, a20)]) ⟨0⟩ 6
  let m20a := (handCardNamed g20Stack ⟨0⟩ "Destroy Rampage Target Test").id
  let g20Cast1 := mustApply (mustApply (mustApply g20Stack ⟨0⟩ (.cast m20a)) ⟨0⟩ (.target (.permanent b20a))) ⟨0⟩ .pay
  let m20b := (handCardNamed g20Cast1 ⟨0⟩ "Destroy Rampage Target Test").id
  let g20Cast2 := mustApply (mustApply (mustApply g20Cast1 ⟨0⟩ (.cast m20b)) ⟨0⟩ (.target (.permanent b20b))) ⟨0⟩ .pay
  let g20Done := Idle.settle g20Cast2 40
  let twoToZeroClampOk :=
    onBattlefield g20Done "Craw Giant Rampage Test" &&
    g20Done.power (g20Done.object! a20) == 2 && g20Done.toughness (g20Done.object! a20) == 2
  -- (iv) Blocker phased out (CR 702.26b), removed from combat (CR 506.4), or losing creature type (CR 506.4)
  -- BEFORE resolution -> excluded from count (2 blockers -> 1 blocker -> +0/+0)!
  let gPh0 := addToHand
    (addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩)
      rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpPhaseOutSpell ⟨0⟩
  let aPh := (namedPermanent gPh0 "Craw Giant Rampage Test").id
  let bPh1 := (namedPermanent gPh0 "Stone Wall Rampage Test").id
  let bPh2 := (namedPermanent gPh0 "Stone Wall B Rampage Test").id
  let spPh := (handCardNamed gPh0 ⟨0⟩ "Phase Out Rampage Test").id
  let gPhStack := rpEveryColor (rpDeclareBlockersToStack (rpAttackIntoBlockers gPh0 #[aPh]) #[(bPh1, aPh), (bPh2, aPh)]) ⟨0⟩ 4
  let gPhDone := Idle.settle
    (mustApply (mustApply (mustApply gPhStack ⟨0⟩ (.cast spPh)) ⟨0⟩ (.target (.permanent bPh2))) ⟨0⟩ .pay) 30
  let gRfcBlkStack := gPhStack.removeFromCombat (gPhStack.object! bPh2)
  let gRfcBlkDone := Idle.settle gRfcBlkStack 20
  let gDeCreat := gPhStack.withBatch none fun g =>
    g.createEffect (.layered (.objects #[bPh2]) (.types .add #[] #[] #[] #[.creature]) .untilEndOfTurn)
  let gDeCreatDone := Idle.settle gDeCreat 20
  let blockerExcludedOk :=
    gPhDone.power (gPhDone.object! aPh) == 2 && gPhDone.toughness (gPhDone.object! aPh) == 2 &&
    gRfcBlkDone.power (gRfcBlkDone.object! aPh) == 2 && gRfcBlkDone.toughness (gRfcBlkDone.object! aPh) == 2 &&
    gDeCreatDone.power (gDeCreatDone.object! aPh) == 2 && gDeCreatDone.toughness (gDeCreatDone.object! aPh) == 2
  -- (v) CR 702.23b locked-in bonus: 3 blockers declared -> Rampage 2 resolves (+4/+4 -> 6/6) ->
  -- THEN 2 blockers are destroyed and the 3rd is removed from combat AFTER resolution -> STILL 6/6!
  let gLock0 := addToHand (addToHand
    (addPermanent (addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩)
      rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpWall05C ⟨1⟩ ⟨1⟩) rpMurder ⟨0⟩) rpMurder ⟨0⟩
  let aLk := (namedPermanent gLock0 "Craw Giant Rampage Test").id
  let bLk1 := (namedPermanent gLock0 "Stone Wall Rampage Test").id
  let bLk2 := (namedPermanent gLock0 "Stone Wall B Rampage Test").id
  let bLk3 := (namedPermanent gLock0 "Stone Wall C Rampage Test").id
  let gLkRes := rpEveryColor (Idle.settle
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gLock0 #[aLk]) #[(bLk1, aLk), (bLk2, aLk), (bLk3, aLk)]) 20) ⟨0⟩ 6
  let mLk1 := (handCardNamed gLkRes ⟨0⟩ "Destroy Rampage Target Test").id
  let gLkKill1 := Idle.settle
    (mustApply (mustApply (mustApply gLkRes ⟨0⟩ (.cast mLk1)) ⟨0⟩ (.target (.permanent bLk1))) ⟨0⟩ .pay) 20
  let mLk2 := (handCardNamed gLkKill1 ⟨0⟩ "Destroy Rampage Target Test").id
  let gLkKill2 := Idle.settle
    (mustApply (mustApply (mustApply gLkKill1 ⟨0⟩ (.cast mLk2)) ⟨0⟩ (.target (.permanent bLk2))) ⟨0⟩ .pay) 20
  let gLkAllGone := gLkKill2.removeFromCombat (gLkKill2.object! bLk3)
  let lockedAfterResOk :=
    gLkRes.power (gLkRes.object! aLk) == 6 && gLkRes.toughness (gLkRes.object! aLk) == 6 &&
    gLkKill2.power (gLkKill2.object! aLk) == 6 && gLkKill2.toughness (gLkKill2.object! aLk) == 6 &&
    gLkAllGone.power (gLkAllGone.object! aLk) == 6 && gLkAllGone.toughness (gLkAllGone.object! aLk) == 6
  -- (vi) CR 702.23b added blocker BEFORE vs. AFTER resolution:
  -- Blocked by 1 Wall (trigger on stack) -> 2nd Wall becomes blocking BEFORE resolution -> resolves to +2/+2 (4/4)!
  -- Blocked by 1 Wall -> trigger resolves (+0/+0 -> 2/2) -> 2nd Wall becomes blocking AFTER resolution -> stays 2/2!
  let gAdd0 := addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let aAdd := (namedPermanent gAdd0 "Craw Giant Rampage Test").id
  let bAdd1 := (namedPermanent gAdd0 "Stone Wall Rampage Test").id
  let bAdd2 := (namedPermanent gAdd0 "Stone Wall B Rampage Test").id
  let gAddStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gAdd0 #[aAdd]) #[(bAdd1, aAdd)]
  let gAddBefore := Idle.settle (gAddStack.record (GameEvent.blockersDeclared gAddStack.turnNumber ⟨1⟩
    #[(gAddStack.snapshot (gAddStack.object! bAdd2), aAdd)])) 20
  let gAddRes := Idle.settle gAddStack 20
  let gAddAfter := gAddRes.record (GameEvent.blockersDeclared gAddRes.turnNumber ⟨1⟩
    #[(gAddRes.snapshot (gAddRes.object! bAdd2), aAdd)])
  let addedBlockerTimingOk :=
    gAddBefore.power (gAddBefore.object! aAdd) == 4 && gAddBefore.toughness (gAddBefore.object! aAdd) == 4 &&
    gAddAfter.power (gAddAfter.object! aAdd) == 2 && gAddAfter.toughness (gAddAfter.object! aAdd) == 2
  threeToTwoOk && twoToOneOk && twoToZeroClampOk && blockerExcludedOk &&
    lockedAfterResOk && addedBlockerTimingOk

-- 3b. Mid-stack attacker state changes (CR 113.7a ability loss, CR 400.7 death/bounce/blink,
-- CR 702.26b phasing, CR 506.4 removal from combat / control change / de-creaturing while
-- blockers stay blocking creatures per CR 509.1g), cleanup expiry (CR 514.2), multiple combats,
-- and 3-player FFA defending-player departure (CR 800.4a)
#guard
  -- (i) Attacker loses all abilities mid-stack (CR 113.7a) -> Rampage trigger STILL resolves (+2/+2 -> 4/4)!
  let gLa0 := addToHand
    (addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩)
      rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpLoseAllInstant ⟨0⟩
  let laId := (namedPermanent gLa0 "Craw Giant Rampage Test").id
  let laB1 := (namedPermanent gLa0 "Stone Wall Rampage Test").id
  let laB2 := (namedPermanent gLa0 "Stone Wall B Rampage Test").id
  let laSp := (handCardNamed gLa0 ⟨0⟩ "Humble Rampage Test").id
  let gLaStack := rpEveryColor (rpDeclareBlockersToStack (rpAttackIntoBlockers gLa0 #[laId]) #[(laB1, laId), (laB2, laId)]) ⟨0⟩ 4
  let gLaDone := Idle.settle
    (mustApply (mustApply (mustApply gLaStack ⟨0⟩ (.cast laSp)) ⟨0⟩ (.target (.permanent laId))) ⟨0⟩ .pay) 30
  let loseAllMidStackOk :=
    gLaDone.power (gLaDone.object! laId) == 4 && gLaDone.toughness (gLaDone.object! laId) == 4
  -- (ii) Attacker destroyed, bounced, blinked (CR 400.7), or phased out (CR 702.26b) mid-stack ->
  -- trigger resolves cleanly with no crash and blinked new object has no Rampage bonus (stays 2/2)!
  let gMv0 := addToHand (addToHand (addToHand (addToHand
    (addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩)
      rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩)
    rpMurder ⟨0⟩) rpBounce ⟨0⟩) rpBlink ⟨0⟩) rpPhaseOutSpell ⟨0⟩
  let mvId := (namedPermanent gMv0 "Craw Giant Rampage Test").id
  let mvB1 := (namedPermanent gMv0 "Stone Wall Rampage Test").id
  let mvB2 := (namedPermanent gMv0 "Stone Wall B Rampage Test").id
  let spDie := (handCardNamed gMv0 ⟨0⟩ "Destroy Rampage Target Test").id
  let spBnc := (handCardNamed gMv0 ⟨0⟩ "Unsummon Rampage Test").id
  let spBlk := (handCardNamed gMv0 ⟨0⟩ "Blink Rampage Test").id
  let spPho := (handCardNamed gMv0 ⟨0⟩ "Phase Out Rampage Test").id
  let gMvStack := rpEveryColor (rpDeclareBlockersToStack (rpAttackIntoBlockers gMv0 #[mvId]) #[(mvB1, mvId), (mvB2, mvId)]) ⟨0⟩ 6
  let gDied := Idle.settle (mustApply (mustApply (mustApply gMvStack ⟨0⟩ (.cast spDie)) ⟨0⟩ (.target (.permanent mvId))) ⟨0⟩ .pay) 30
  let gBncd := Idle.settle (mustApply (mustApply (mustApply gMvStack ⟨0⟩ (.cast spBnc)) ⟨0⟩ (.target (.permanent mvId))) ⟨0⟩ .pay) 30
  let gBlkd := Idle.settle (mustApply (mustApply (mustApply gMvStack ⟨0⟩ (.cast spBlk)) ⟨0⟩ (.target (.permanent mvId))) ⟨0⟩ .pay) 30
  let gPhod := Idle.settle (mustApply (mustApply (mustApply gMvStack ⟨0⟩ (.cast spPho)) ⟨0⟩ (.target (.permanent mvId))) ⟨0⟩ .pay) 30
  let blinkedNew := namedPermanent gBlkd "Craw Giant Rampage Test"
  let leavePhaseMidStackOk :=
    !onBattlefield gDied "Craw Giant Rampage Test" && gDied.stack.isEmpty &&
    !onBattlefield gBncd "Craw Giant Rampage Test" && gBncd.stack.isEmpty &&
    blinkedNew.id != mvId && gBlkd.power blinkedNew == 2 && gBlkd.toughness blinkedNew == 2 &&
    (gPhod.object! mvId).status.phasedOut && gPhod.stack.isEmpty
  -- (iii) Attacker removed from combat while remaining on the battlefield (CR 506.4:
  -- explicit Withdraw, opponent steals attacker, or attacker stops being a creature) ->
  -- 0 creatures are blocking it anymore so bonus is +0/+0 (2/2, NOT 4/4!), while blockers
  -- remain "blocking creatures" (CR 509.1g)!
  let gRfc0 := addToHand (addToHand
    (addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩)
      rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩)
    rpRemoveFromCombatSpell ⟨0⟩) rpStealInstant ⟨1⟩
  let rfcId := (namedPermanent gRfc0 "Craw Giant Rampage Test").id
  let rfcB1 := (namedPermanent gRfc0 "Stone Wall Rampage Test").id
  let rfcB2 := (namedPermanent gRfc0 "Stone Wall B Rampage Test").id
  let spWdr := (handCardNamed gRfc0 ⟨0⟩ "Withdraw Rampage Test").id
  let spStl := (handCardNamed gRfc0 ⟨1⟩ "Steal Rampage Test").id
  let gRfcStack := rpEveryColor (rpDeclareBlockersToStack (rpAttackIntoBlockers gRfc0 #[rfcId]) #[(rfcB1, rfcId), (rfcB2, rfcId)]) ⟨0⟩ 6
  let gWdrDone := Idle.settle
    (mustApply (mustApply (mustApply gRfcStack ⟨0⟩ (.cast spWdr)) ⟨0⟩ (.target (.permanent rfcId))) ⟨0⟩ .pay) 30
  let gStlP1 := rpEveryColor (mustApply gRfcStack ⟨0⟩ .pass) ⟨1⟩ 6
  let gStlDone := Idle.settle
    (mustApply (mustApply (mustApply gStlP1 ⟨1⟩ (.cast spStl)) ⟨1⟩ (.target (.permanent rfcId))) ⟨1⟩ .pay) 30
  let gAtkDeCreat := gRfcStack.withBatch none fun g =>
    g.createEffect (.layered (.objects #[rfcId]) (.types .add #[] #[] #[] #[.creature]) .untilEndOfTurn)
  let gAtkDeCreatDone := Idle.settle gAtkDeCreat 20
  let blk1StillBlocking :=
    EvalExpr.evalObjects gWdrDone { controller := ⟨1⟩ }
      (.inZones .battlefield (.all #[.named (.literal "Stone Wall Rampage Test"), .combatRole .blocking]))
  let attackerRemovedFromCombatOk :=
    gWdrDone.power (gWdrDone.object! rfcId) == 2 && gWdrDone.toughness (gWdrDone.object! rfcId) == 2 &&
    !blk1StillBlocking.isEmpty &&
    gStlDone.controlledBy (gStlDone.object! rfcId) ⟨1⟩ &&
    gStlDone.power (gStlDone.object! rfcId) == 2 && gStlDone.toughness (gStlDone.object! rfcId) == 2 &&
    !(gAtkDeCreatDone.object! rfcId).status.attacking &&
    gAtkDeCreatDone.power (gAtkDeCreatDone.object! rfcId) == 2 &&
    gAtkDeCreatDone.toughness (gAtkDeCreatDone.object! rfcId) == 2
  -- (iv) Persistence into postcombat main, multiple combat phases stacking in one turn,
  -- and cleanup expiry (CR 514.2) back to 2/2 on next turn!
  let gMc0 := addToHand (addPermanent (addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpWall05C ⟨1⟩ ⟨1⟩) rpExtraCombat ⟨0⟩
  let mcId := (namedPermanent gMc0 "Craw Giant Rampage Test").id
  let mcB1 := (namedPermanent gMc0 "Stone Wall Rampage Test").id
  let mcB2 := (namedPermanent gMc0 "Stone Wall B Rampage Test").id
  let mcB3 := (namedPermanent gMc0 "Stone Wall C Rampage Test").id
  let ecCard := (handCardNamed gMc0 ⟨0⟩ "Second Assault Rampage Test").id
  -- Combat 1: double-blocked -> +2/+2 (4/4 in postcombat main)
  let gMcPost1 := rpEveryColor (skipTo (rpDeclareBlockersToStack (rpAttackIntoBlockers gMc0 #[mcId])
    #[(mcB1, mcId), (mcB2, mcId)]) .postcombatMain 100) ⟨0⟩ 6
  let gMcExtra := Idle.settle (mustApply (mustApply gMcPost1 ⟨0⟩ (.cast ecCard)) ⟨0⟩ .pay) 20
  -- Combat 2: triple-blocked -> +4/+4 more (8/8 in second postcombat main!)
  let gMcPost2 := skipTo (rpDeclareBlockersToStack (rpAttackIntoBlockers gMcExtra #[mcId])
    #[(mcB1, mcId), (mcB2, mcId), (mcB3, mcId)]) .postcombatMain 100
  -- Next turn: expired at cleanup (CR 514.2) back to 2/2!
  let gMcNext := rpNextMainOf gMcPost2 ⟨1⟩
  let multiCombatCleanupOk :=
    gMcPost1.power (gMcPost1.object! mcId) == 4 && gMcPost1.toughness (gMcPost1.object! mcId) == 4 &&
    gMcPost2.power (gMcPost2.object! mcId) == 8 && gMcPost2.toughness (gMcPost2.object! mcId) == 8 &&
    gMcNext.power (gMcNext.object! mcId) == 2 && gMcNext.toughness (gMcNext.object! mcId) == 2
  -- (v) 3-player FFA CR 800.4a defending-player departure while Rampage is on stack:
  -- defending player's owned blockers leave the game -> 0 blockers remain -> +0/+0 (2/2)!
  let gDep0 := skipTo miniThreePlayer .precombatMain 40
  let apD := gDep0.activePlayer
  let oppDA := (gDep0.livingOpponents apD)[0]!.id
  let gDep1 := addPermanent (addPermanent (addPermanent gDep0 rpGiant2 apD apD)
    rpWall05 oppDA oppDA) rpWall05B oppDA oppDA
  let dAtk := (namedPermanent gDep1 "Craw Giant Rampage Test").id
  let dB1 := (namedPermanent gDep1 "Stone Wall Rampage Test").id
  let dB2 := (namedPermanent gDep1 "Stone Wall B Rampage Test").id
  let gDepStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gDep1 #[dAtk] (defender := oppDA))
    #[(dB1, dAtk), (dB2, dAtk)]
  let gDepDone := Idle.settle (mustApply gDepStack oppDA .concede) 30
  let depPlayerOk :=
    !gDepDone.over &&
    gDepDone.power (gDepDone.object! dAtk) == 2 && gDepDone.toughness (gDepDone.object! dAtk) == 2
  loseAllMidStackOk && leavePhaseMidStackOk && attackerRemovedFromCombatOk &&
    multiCombatCleanupOk && depPlayerOk

/-! ### 4. CR 702.23c: Cumulative Multiple Instances -/

-- 4a. Printed duplicates (`Rampage 1, rampage 1`), mixed (`Rampage 1, rampage 2` prompting
-- CR 603.3b trigger ordering), mid-stack blocker kill BETWEEN two Rampage triggers
-- (CR 702.23b + 702.23c), *Stifle*, dual lords, printed + lord + Equipment, and double temp grant
#guard
  -- (i) Printed duplicate `Rampage 1, rampage 1` triple-blocked -> 2 triggers -> +2/+2 + +2/+2 = +4/+4 (6/6)!
  let gDs0 := addPermanent (addPermanent (addPermanent (addPermanent rpMain rpDoubleSame ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpWall05C ⟨1⟩ ⟨1⟩
  let dsId := (namedPermanent gDs0 "Twin-Fury Giant Rampage Test").id
  let dsB1 := (namedPermanent gDs0 "Stone Wall Rampage Test").id
  let dsB2 := (namedPermanent gDs0 "Stone Wall B Rampage Test").id
  let dsB3 := (namedPermanent gDs0 "Stone Wall C Rampage Test").id
  let gDsStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gDs0 #[dsId])
    #[(dsB1, dsId), (dsB2, dsId), (dsB3, dsId)]
  let gDsRes := Idle.settle gDsStack 20
  let dupSameOk :=
    gDsStack.stack.size == 2 &&
    gDsRes.power (gDsRes.object! dsId) == 6 && gDsRes.toughness (gDsRes.object! dsId) == 6
  -- (ii) Mixed `Rampage 1, rampage 2` triple-blocked: prompts CR 603.3b trigger ordering ->
  -- +2/+2 + +4/+4 = +6/+6 (8/8)!
  let gDm0 := addPermanent (addPermanent (addPermanent (addPermanent rpMain rpDoubleMixed ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpWall05C ⟨1⟩ ⟨1⟩
  let dmId := (namedPermanent gDm0 "Overwhelming Giant Rampage Test").id
  let dmB1 := (namedPermanent gDm0 "Stone Wall Rampage Test").id
  let dmB2 := (namedPermanent gDm0 "Stone Wall B Rampage Test").id
  let dmB3 := (namedPermanent gDm0 "Stone Wall C Rampage Test").id
  let gDmBlk := rpAttackIntoBlockers gDm0 #[dmId]
  let gDmDecl := mustApply gDmBlk ⟨1⟩ (.declareBlockers #[(dmB1, dmId), (dmB2, dmId), (dmB3, dmId)])
  let dmPromptedOrder := match gDmDecl.pending with | .chooseTriggerToStack _ => true | _ => false
  let gDmStack := rpStackWaitingTriggers gDmDecl
  let gDmRes := Idle.settle gDmStack 20
  let dupMixedOk :=
    dmPromptedOrder && gDmStack.stack.size == 2 &&
    gDmRes.power (gDmRes.object! dmId) == 8 && gDmRes.toughness (gDmRes.object! dmId) == 8
  -- (iii) CR 702.23b + 702.23c: kill 1 of 3 blockers BETWEEN the two triggers of `Rampage 1, rampage 2`!
  -- First trigger resolves with 3 blockers (2 beyond first), then 1 blocker dies before the second
  -- trigger resolves with 2 blockers (1 beyond first) -> total bonus is either 2*2 + 1*1 = +5/+5 (7/7)
  -- or 1*2 + 2*1 = +4/+4 (6/6), strictly less than +6/+6 (8/8)!
  let gMid0 := addToHand gDm0 rpMurder ⟨0⟩
  let midM := (handCardNamed gMid0 ⟨0⟩ "Destroy Rampage Target Test").id
  let gMidStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gMid0 #[dmId])
    #[(dmB1, dmId), (dmB2, dmId), (dmB3, dmId)]
  -- Resolve ONLY the top trigger (both players pass once), leaving the second trigger on stack
  let gMidAfter1 := rpEveryColor (mustApply (mustApply gMidStack ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨0⟩ 4
  let gMidKill := Idle.settle
    (mustApply (mustApply (mustApply gMidAfter1 ⟨0⟩ (.cast midM)) ⟨0⟩ (.target (.permanent dmB3))) ⟨0⟩ .pay) 30
  let midBetweenOk :=
    gMidAfter1.stack.size == 1 &&
    (gMidKill.power (gMidKill.object! dmId) == 7 || gMidKill.power (gMidKill.object! dmId) == 6) &&
    gMidKill.power (gMidKill.object! dmId) == gMidKill.toughness (gMidKill.object! dmId)
  -- (iv) *Stifle* counters ONE trigger of `Rampage 1, rampage 2` (triple-blocked) ->
  -- only +2/+2 (4/4) or +4/+4 (6/6), NOT +6/+6 (8/8)!
  let gSt0 := addToHand gDm0 rpStifle ⟨1⟩
  let stCard := (handCardNamed gSt0 ⟨1⟩ "Stifle Rampage Test").id
  let gStStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gSt0 #[dmId])
    #[(dmB1, dmId), (dmB2, dmId), (dmB3, dmId)]
  let topTrigId := gStStack.stack.back!.objectId
  let gStP1 := rpEveryColor (mustApply gStStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gStDone := Idle.settle
    (mustApply (mustApply (mustApply gStP1 ⟨1⟩ (.cast stCard)) ⟨1⟩ (.target (.card topTrigId))) ⟨1⟩ .pay) 30
  let stifleOneOk :=
    gStStack.stack.size == 2 &&
    (gStDone.power (gStDone.object! dmId) == 4 || gStDone.power (gStDone.object! dmId) == 6)
  -- (v) Two global Rampage 1 lords + vanilla 2/2 double-blocked -> 2 triggers -> +1/+1 + +1/+1 = 4/4!
  let gGl0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent rpMain
    rpGlobalLord ⟨0⟩ ⟨0⟩) rpGlobalLord ⟨0⟩ ⟨0⟩) rpVanilla22 ⟨0⟩ ⟨0⟩) rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let glBear := (namedPermanent gGl0 "Vanilla Bear Rampage Test").id
  let glB1 := (namedPermanent gGl0 "Stone Wall Rampage Test").id
  let glB2 := (namedPermanent gGl0 "Stone Wall B Rampage Test").id
  let gGlStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gGl0 #[glBear]) #[(glB1, glBear), (glB2, glBear)]
  let gGlRes := Idle.settle gGlStack 20
  let doubleLordOk := gGlStack.stack.size == 2 && gGlRes.power (gGlRes.object! glBear) == 4
  -- (vi) Printed Rampage 1 + global Rampage 1 lord + Equipment Rampage 2 double-blocked ->
  -- 3 triggers -> +1 + +1 + +2 = +4/+4 (2/2 -> 6/6)!
  let gTr0 := rpEveryColor (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent rpMain rpHasteRampage1 ⟨0⟩ ⟨0⟩)
    rpGlobalLord ⟨0⟩ ⟨0⟩) rpEquipment ⟨0⟩ ⟨0⟩) rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let trG := (namedPermanent gTr0 "Hasty Giant Rampage Test").id
  let trEq := (namedPermanent gTr0 "Axe of Rampage Test").id
  let trB1 := (namedPermanent gTr0 "Stone Wall Rampage Test").id
  let trB2 := (namedPermanent gTr0 "Stone Wall B Rampage Test").id
  let gTr1 := Idle.settle (mustApply (mustApply (mustApply gTr0 ⟨0⟩ (.activate trEq 0)) ⟨0⟩ (.target (.permanent trG))) ⟨0⟩ .pay) 20
  let gTrStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gTr1 #[trG]) #[(trB1, trG), (trB2, trG)]
  let gTrRes := Idle.settle gTrStack 20
  let tripleStackOk := gTrStack.stack.size == 3 && gTrRes.power (gTrRes.object! trG) == 6
  -- (vii) Double-cast temporary grant (`Rampage 2` x2) double-blocked -> 2 triggers -> +4/+4 (6/6),
  -- then both grants and bonuses expire at cleanup (CR 514.2)!
  let gDc0 := addToHand (addToHand (rpEveryColor
    (addPermanent (addPermanent (addPermanent rpMain rpVanilla22 ⟨0⟩ ⟨0⟩)
      rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) rpGrantSpell ⟨0⟩) rpGrantSpell ⟨0⟩
  let dcBear := (namedPermanent gDc0 "Vanilla Bear Rampage Test").id
  let dcB1 := (namedPermanent gDc0 "Stone Wall Rampage Test").id
  let dcB2 := (namedPermanent gDc0 "Stone Wall B Rampage Test").id
  let dcSp1 := (handCardNamed gDc0 ⟨0⟩ "Surge of Rampage Test").id
  let gDc1 := Idle.settle (mustApply (mustApply (mustApply gDc0 ⟨0⟩ (.cast dcSp1)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let dcSp2 := (handCardNamed gDc1 ⟨0⟩ "Surge of Rampage Test").id
  let gDc2 := Idle.settle (mustApply (mustApply (mustApply gDc1 ⟨0⟩ (.cast dcSp2)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let gDcStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gDc2 #[dcBear]) #[(dcB1, dcBear), (dcB2, dcBear)]
  let gDcRes := Idle.settle gDcStack 20
  let gDcNext := rpNextMainOf gDcRes ⟨1⟩
  let doubleTempOk :=
    gDcStack.stack.size == 2 &&
    gDcRes.power (gDcRes.object! dcBear) == 6 && gDcRes.toughness (gDcRes.object! dcBear) == 6 &&
    gDcNext.effectiveKeywords (gDcNext.object! dcBear) == #[] &&
    gDcNext.power (gDcNext.object! dcBear) == 2 && gDcNext.toughness (gDcNext.object! dcBear) == 2
  dupSameOk && dupMixedOk && midBetweenOk && stifleOneOk &&
    doubleLordOk && tripleStackOk && doubleTempOk

/-! ### 5. CR 613 Layers (1a, 3, 6, 7b–7d), Morph (CR 708), Doubling, Multiplayer, 2HG & Replay -/

-- 5a. Layer 1a Copy (CR 707.2), Layer 3 Text-Change immunity (CR 612.2), and
-- Layer 7b `setBasePT` (CR 613.4b) + Layer 7c Rampage (CR 613.4c) + Layer 7d `switchPT` (CR 613.4d)
#guard
  -- (i) Clone copying Hasty Giant (Haste, Rampage 1) copies printed Rampage 1 and triggers when double-blocked!
  let gCl0 := addToHand (rpEveryColor
    (addPermanent (addPermanent (addPermanent rpMain rpHasteRampage1 ⟨0⟩ ⟨0⟩)
      rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) rpClone ⟨0⟩
  let origId := (namedPermanent gCl0 "Hasty Giant Rampage Test").id
  let clB1 := (namedPermanent gCl0 "Stone Wall Rampage Test").id
  let clB2 := (namedPermanent gCl0 "Stone Wall B Rampage Test").id
  let clCard := (handCardNamed gCl0 ⟨0⟩ "Rampage Clone Test").id
  let gClCast := mustApply (mustApply (mustApply (mustApply gCl0 ⟨0⟩ (.cast clCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gClEnt : Game :=
    match gClCast.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origId) with
      | some cid => Idle.settle (mustApply gClCast p (.chooseReplacement cid)) 20
      | none => Idle.settle gClCast 20
    | _ => Idle.settle gClCast 20
  let clObj? := gClEnt.battlefield.find? fun o => o.id != origId && gClEnt.name o == "Hasty Giant Rampage Test"
  let clonePrintedOk :=
    match clObj? with
    | none => false
    | some cl =>
      let gClRes := Idle.settle
        (rpDeclareBlockersToStack (rpAttackIntoBlockers gClEnt #[cl.id]) #[(clB1, cl.id), (clB2, cl.id)]) 20
      gClRes.power (gClRes.object! cl.id) == 3 && gClRes.toughness (gClRes.object! cl.id) == 3
  -- (ii) Clone copying a creature with temporary Layer-6 Rampage 2 does NOT copy non-copiable grant (CR 707.2)!
  let gTmp0 := addToHand (rpEveryColor (addPermanent rpMain rpVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) rpClone ⟨0⟩
  let tSrc := (namedPermanent gTmp0 "Vanilla Bear Rampage Test").id
  let tCard := (handCardNamed gTmp0 ⟨0⟩ "Rampage Clone Test").id
  let gTmp1 := gTmp0.createEffect
    (.layered (.objects #[tSrc]) (.abilities { keywords := #[.counted .rampage 2] } .none) .untilEndOfTurn)
  let gTCast := mustApply (mustApply (mustApply (mustApply gTmp1 ⟨0⟩ (.cast tCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gTEnt : Game :=
    match gTCast.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some tSrc) with
      | some cid => Idle.settle (mustApply gTCast p (.chooseReplacement cid)) 20
      | none => Idle.settle gTCast 20
    | _ => Idle.settle gTCast 20
  let tClone? := gTEnt.battlefield.find? fun o => o.id != tSrc && gTEnt.name o == "Vanilla Bear Rampage Test"
  let cloneNoTempOk :=
    (gTEnt.effectiveKeywords (gTEnt.object! tSrc)).contains (.counted .rampage 2) &&
    match tClone? with
    | none => false
    | some cl => !(gTEnt.effectiveKeywords cl).contains (.counted .rampage 2)
  -- (iii) Layer 3 Text-Change immunity (CR 612.2): replacing color/creature-type words leaves Rampage intact!
  let gTc0 := addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let tcId := (namedPermanent gTc0 "Craw Giant Rampage Test").id
  let tcB1 := (namedPermanent gTc0 "Stone Wall Rampage Test").id
  let tcB2 := (namedPermanent gTc0 "Stone Wall B Rampage Test").id
  let gTc1 := gTc0.createEffect
    (.layered (.objects #[tcId]) (.text (.replaceColorWord .green .blue)) .untilEndOfTurn)
  let gTcRes := Idle.settle
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gTc1 #[tcId]) #[(tcB1, tcId), (tcB2, tcId)]) 20
  let textChangeOk :=
    gTcRes.power (gTcRes.object! tcId) == 4 && gTcRes.toughness (gTcRes.object! tcId) == 4
  -- (iv) Layer 7b `setBasePT` (CR 613.4b) + Layer 7c Rampage (CR 613.4c):
  -- Cast `Shrink Base` (base P/T -> 1/1) AFTER Rampage 3 resolves on triple-blocked 3/3 (+6/+6) ->
  -- Layer 7b (1/1) applies BEFORE Layer 7c (+6/+6) regardless of timestamp -> 7/7!
  let gL7b0 := addToHand
    (addPermanent (addPermanent (addPermanent (addPermanent rpMain rpBeast3 ⟨0⟩ ⟨0⟩)
      rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpWall05C ⟨1⟩ ⟨1⟩) rpSetBase11 ⟨0⟩
  let l7bId := (namedPermanent gL7b0 "Ferocious Giant Rampage Test").id
  let l7bB1 := (namedPermanent gL7b0 "Stone Wall Rampage Test").id
  let l7bB2 := (namedPermanent gL7b0 "Stone Wall B Rampage Test").id
  let l7bB3 := (namedPermanent gL7b0 "Stone Wall C Rampage Test").id
  let l7bSp := (handCardNamed gL7b0 ⟨0⟩ "Shrink Base Rampage Test").id
  let gL7bRes := rpEveryColor (Idle.settle
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gL7b0 #[l7bId])
      #[(l7bB1, l7bId), (l7bB2, l7bId), (l7bB3, l7bId)]) 20) ⟨0⟩ 4
  let gL7bAfter := Idle.settle
    (mustApply (mustApply (mustApply gL7bRes ⟨0⟩ (.cast l7bSp)) ⟨0⟩ (.target (.permanent l7bId))) ⟨0⟩ .pay) 20
  let layer7bOk :=
    gL7bRes.power (gL7bRes.object! l7bId) == 9 && gL7bRes.toughness (gL7bRes.object! l7bId) == 9 &&
    gL7bAfter.power (gL7bAfter.object! l7bId) == 7 && gL7bAfter.toughness (gL7bAfter.object! l7bId) == 7
  -- (v) Layer 7c Rampage (CR 613.4c) + Layer 7d `switchPT` (CR 613.4d):
  -- 1/4 Rampage 2 double-blocked -> gets +2/+2 (3/6), then switched in Layer 7d -> 6/3!
  let gL7d0 := addToHand
    (addPermanent (addPermanent (addPermanent rpMain rpAsym14 ⟨0⟩ ⟨0⟩)
      rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpSwitchPT ⟨0⟩
  let l7dId := (namedPermanent gL7d0 "Stalwart Giant Rampage Test").id
  let l7dB1 := (namedPermanent gL7d0 "Stone Wall Rampage Test").id
  let l7dB2 := (namedPermanent gL7d0 "Stone Wall B Rampage Test").id
  let l7dSp := (handCardNamed gL7d0 ⟨0⟩ "Switch Stats Rampage Test").id
  let gL7dRes := rpEveryColor (Idle.settle
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gL7d0 #[l7dId]) #[(l7dB1, l7dId), (l7dB2, l7dId)]) 20) ⟨0⟩ 4
  let gL7dSw := Idle.settle
    (mustApply (mustApply (mustApply gL7dRes ⟨0⟩ (.cast l7dSp)) ⟨0⟩ (.target (.permanent l7dId))) ⟨0⟩ .pay) 20
  let layer7dOk :=
    gL7dRes.power (gL7dRes.object! l7dId) == 3 && gL7dRes.toughness (gL7dRes.object! l7dId) == 6 &&
    gL7dSw.power (gL7dSw.object! l7dId) == 6 && gL7dSw.toughness (gL7dSw.object! l7dId) == 3
  clonePrintedOk && cloneNoTempOk && textChangeOk && layer7bOk && layer7dOk

-- 5b. Layer 6 Grants: Tribal lord, Aura, Command-zone Emblem, Token, `Max speed —` (incl.
-- CR 702.178b non-battlefield guard), `Solved —`, `∞ —`, and Backup
#guard
  -- Tribal lord: grants Rampage 2 to other Giants (3/3 -> 5/5), NOT to Bears!
  let gTr0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent rpMain
    rpTribalLord ⟨0⟩ ⟨0⟩) rpVanillaGiant ⟨0⟩ ⟨0⟩) rpVanilla22 ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let trGiant := (namedPermanent gTr0 "Hill Giant Rampage Test").id
  let trBear := (namedPermanent gTr0 "Vanilla Bear Rampage Test").id
  let trB1 := (namedPermanent gTr0 "Stone Wall Rampage Test").id
  let trB2 := (namedPermanent gTr0 "Stone Wall B Rampage Test").id
  let gTrGRes := Idle.settle
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gTr0 #[trGiant]) #[(trB1, trGiant), (trB2, trGiant)]) 20
  let gTrBearStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gTr0 #[trBear]) #[(trB1, trBear), (trB2, trBear)]
  let tribalOk :=
    gTrGRes.power (gTrGRes.object! trGiant) == 5 && gTrGRes.toughness (gTrGRes.object! trGiant) == 5 &&
    gTrBearStack.stack.isEmpty
  -- Aura grant
  let gAu0 := addPermanent (addPermanent (addPermanent rpMain rpVanilla22 ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let auBear := namedPermanent gAu0 "Vanilla Bear Rampage Test"
  let auB1 := (namedPermanent gAu0 "Stone Wall Rampage Test").id
  let auB2 := (namedPermanent gAu0 "Stone Wall B Rampage Test").id
  let gAu1 := addAttachedAura gAu0 rpAura auBear ⟨0⟩ ⟨0⟩
  let gAuRes := Idle.settle
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gAu1 #[auBear.id]) #[(auB1, auBear.id), (auB2, auBear.id)]) 20
  let auraOk := gAuRes.power (gAuRes.object! auBear.id) == 4 && gAuRes.toughness (gAuRes.object! auBear.id) == 4
  -- Command-zone Emblem grant
  let embDef : CardDef := {
    name := "Rampage Emblem"
    types := #[]
    staticAbilities := rpGlobalLord.staticAbilities
  }
  let gEmb0 := (addPermanent (addPermanent (addPermanent rpMain rpVanilla22 ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩).createCommandObject ⟨0⟩ embDef
  let embBear := (namedPermanent gEmb0 "Vanilla Bear Rampage Test").id
  let embB1 := (namedPermanent gEmb0 "Stone Wall Rampage Test").id
  let embB2 := (namedPermanent gEmb0 "Stone Wall B Rampage Test").id
  let gEmbRes := Idle.settle
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gEmb0 #[embBear]) #[(embB1, embBear), (embB2, embBear)]) 20
  let emblemOk := gEmbRes.power (gEmbRes.object! embBear) == 3 && gEmbRes.toughness (gEmbRes.object! embBear) == 3
  -- Token created with haste and Rampage 2 attacks immediately and gets +2/+2 (4/4) when double-blocked!
  let gTk0 := addPermanent (addPermanent (addToHand (rpEveryColor rpMain ⟨0⟩ 4) rpTokenMaker ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let tkSpell := (handCardNamed gTk0 ⟨0⟩ "Call Rampager Test").id
  let tkB1 := (namedPermanent gTk0 "Stone Wall Rampage Test").id
  let tkB2 := (namedPermanent gTk0 "Stone Wall B Rampage Test").id
  let gTk1 := Idle.settle (mustApply (mustApply gTk0 ⟨0⟩ (.cast tkSpell)) ⟨0⟩ .pay) 20
  let tkObj? := gTk1.battlefield.find? fun o => o.printed.isToken && gTk1.controlledBy o ⟨0⟩ && gTk1.hasSubtype o .giant
  let tokenOk :=
    match tkObj? with
    | none => false
    | some tk =>
      let gTkRes := Idle.settle
        (rpDeclareBlockersToStack (rpAttackIntoBlockers gTk1 #[tk.id]) #[(tkB1, tk.id), (tkB2, tk.id)]) 20
      gTkRes.power (gTkRes.object! tk.id) == 4 && gTkRes.toughness (gTkRes.object! tk.id) == 4
  -- Max speed — Rampage 2: inactive at speed 3, active at speed 4 on battlefield, NEVER granted in hand (CR 702.178b)!
  let gMs0 := addPermanent (addPermanent (addToHand (addPermanent rpMain rpMaxSpeedCard ⟨0⟩ ⟨0⟩)
    rpMaxSpeedCard ⟨0⟩) rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let msId := (namedPermanent gMs0 "Speed Giant Rampage Test").id
  let msB1 := (namedPermanent gMs0 "Stone Wall Rampage Test").id
  let msB2 := (namedPermanent gMs0 "Stone Wall B Rampage Test").id
  let msHandId := (handCardNamed gMs0 ⟨0⟩ "Speed Giant Rampage Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let gMs3Stack := rpDeclareBlockersToStack (rpAttackIntoBlockers gMs3 #[msId]) #[(msB1, msId), (msB2, msId)]
  let gMs4Res := Idle.settle
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gMs4 #[msId]) #[(msB1, msId), (msB2, msId)]) 20
  let maxSpeedOk :=
    gMs3Stack.stack.isEmpty &&
    gMs4Res.power (gMs4Res.object! msId) == 4 && gMs4Res.toughness (gMs4Res.object! msId) == 4 &&
    (gMs4.effectiveKeywords (gMs4.object! msHandId)).isEmpty
  -- Solved — Creatures you control have rampage 1
  let gSol0 := addPermanent (addPermanent (addPermanent (addPermanent rpMain rpSolvedCase ⟨0⟩ ⟨0⟩)
    rpVanilla22 ⟨0⟩ ⟨0⟩) rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let solCase := (namedPermanent gSol0 "Case of the Stampede Test").id
  let solBear := (namedPermanent gSol0 "Vanilla Bear Rampage Test").id
  let solB1 := (namedPermanent gSol0 "Stone Wall Rampage Test").id
  let solB2 := (namedPermanent gSol0 "Stone Wall B Rampage Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCase)
  let gSolRes := Idle.settle
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gSol1 #[solBear]) #[(solB1, solBear), (solB2, solBear)]) 20
  let solvedOk :=
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gSol0 #[solBear]) #[(solB1, solBear), (solB2, solBear)]).stack.isEmpty &&
    gSolRes.power (gSolRes.object! solBear) == 3 && gSolRes.toughness (gSolRes.object! solBear) == 3
  -- ∞ — Rampage 2
  let gInf0 := addPermanent (addPermanent (addPermanent rpMain rpInfinityCard ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let infId := (namedPermanent gInf0 "Harnessed Giant Rampage Test").id
  let infB1 := (namedPermanent gInf0 "Stone Wall Rampage Test").id
  let infB2 := (namedPermanent gInf0 "Stone Wall B Rampage Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let gInfRes := Idle.settle
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gInf1 #[infId]) #[(infB1, infId), (infB2, infId)]) 20
  let infinityOk :=
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gInf0 #[infId]) #[(infB1, infId), (infB2, infId)]).stack.isEmpty &&
    gInfRes.power (gInfRes.object! infId) == 4 && gInfRes.toughness (gInfRes.object! infId) == 4
  -- Backup 1 + Rampage 2 transfers Rampage 2 onto another creature until EOT (2/2 + +1/+1 counter + +2/+2 = 5/5)!
  let gBk0 := addPermanent (addPermanent (addPermanent (addToHand (rpEveryColor rpMain ⟨0⟩ 6) rpBackupCard ⟨0⟩)
    rpVanilla22 ⟨0⟩ ⟨0⟩) rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let bkBear := (namedPermanent gBk0 "Vanilla Bear Rampage Test").id
  let bkB1 := (namedPermanent gBk0 "Stone Wall Rampage Test").id
  let bkB2 := (namedPermanent gBk0 "Stone Wall B Rampage Test").id
  let bkCard := (handCardNamed gBk0 ⟨0⟩ "Rampage Instructor Test").id
  let gBkEtb := mustApply (mustApply (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBear))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkRes := Idle.settle
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gBkResolved #[bkBear]) #[(bkB1, bkBear), (bkB2, bkBear)]) 20
  let backupOk :=
    gBkRes.power (gBkRes.object! bkBear) == 5 && gBkRes.toughness (gBkRes.object! bkBear) == 5
  tribalOk && auraOk && emblemOk && tokenOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 5c. Layer 6 Removals, Timestamps (CR 613.7b), `cantHaveKeywords` (CR 101.2),
-- Dependencies (CR 613.8), and Keyword Predicates (battlefield & graveyard)
#guard
  -- Selective `loseKeywords` removes Rampage 2 while preserving Rampage 1 on `Rampage 1, rampage 2`!
  let gRem0 := addToHand (rpEveryColor
    (addPermanent (addPermanent (addPermanent rpMain rpDoubleMixed ⟨0⟩ ⟨0⟩)
      rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) rpLoseRampage2 ⟨0⟩
  let remId := (namedPermanent gRem0 "Overwhelming Giant Rampage Test").id
  let remB1 := (namedPermanent gRem0 "Stone Wall Rampage Test").id
  let remB2 := (namedPermanent gRem0 "Stone Wall B Rampage Test").id
  let remSp := (handCardNamed gRem0 ⟨0⟩ "Calm Stampede Test").id
  let gRem1 := Idle.settle
    (mustApply (mustApply (mustApply gRem0 ⟨0⟩ (.cast remSp)) ⟨0⟩ (.target (.permanent remId))) ⟨0⟩ .pay) 20
  let gRemStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gRem1 #[remId]) #[(remB1, remId), (remB2, remId)]
  let gRemRes := Idle.settle gRemStack 20
  let selectiveLoseOk :=
    gRemStack.stack.size == 1 &&
    gRemRes.power (gRemRes.object! remId) == 3 && gRemRes.toughness (gRemRes.object! remId) == 3
  -- `loseAllAbilities` BEFORE declare blockers prevents Rampage from triggering
  let gLa0 := addPermanent (addPermanent (addPermanent rpMain rpGiant2 ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let laId := (namedPermanent gLa0 "Craw Giant Rampage Test").id
  let laB1 := (namedPermanent gLa0 "Stone Wall Rampage Test").id
  let laB2 := (namedPermanent gLa0 "Stone Wall B Rampage Test").id
  let gLa1 := gLa0.createEffect (.layered (.objects #[laId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllBeforeOk :=
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gLa1 #[laId]) #[(laB1, laId), (laB2, laId)]).stack.isEmpty
  -- CR 613.7b timestamps: loseAll then grant Rampage 1 -> triggers (+1/+1); grant Rampage 1 then loseAll -> does NOT trigger
  let gTsA0 := addPermanent (addPermanent (addPermanent rpMain rpVanilla22 ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let tsAId := (namedPermanent gTsA0 "Vanilla Bear Rampage Test").id
  let tsB1 := (namedPermanent gTsA0 "Stone Wall Rampage Test").id
  let tsB2 := (namedPermanent gTsA0 "Stone Wall B Rampage Test").id
  let gTsA2 := (gTsA0.createEffect (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[.counted .rampage 1] } .none) .untilEndOfTurn)
  let gTsARes := Idle.settle
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gTsA2 #[tsAId]) #[(tsB1, tsAId), (tsB2, tsAId)]) 20
  let tsLoseThenGrantOk := gTsARes.power (gTsARes.object! tsAId) == 3
  let gTsB2 := (gTsA0.createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[.counted .rampage 1] } .none) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)
  let tsGrantThenLoseOk :=
    (rpDeclareBlockersToStack (rpAttackIntoBlockers gTsB2 #[tsAId]) #[(tsB1, tsAId), (tsB2, tsAId)]).stack.isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses opponent's Rampage 1 (printed & later-granted), keeps Rampage 2!
  let gCh0 := addPermanent (addPermanent (addPermanent (addPermanent rpMain rpDoubleMixed ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpCantHaveRampage1 ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Overwhelming Giant Rampage Test").id
  let chB1 := (namedPermanent gCh0 "Stone Wall Rampage Test").id
  let chB2 := (namedPermanent gCh0 "Stone Wall B Rampage Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[.counted .rampage 1] } .none) .untilEndOfTurn)
  let gChStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gCh1 #[chId]) #[(chB1, chId), (chB2, chId)]
  let gChRes := Idle.settle gChStack 20
  let cantHaveOk :=
    gChStack.stack.size == 1 &&
    gChRes.power (gChRes.object! chId) == 4 && gChRes.toughness (gChRes.object! chId) == 4
  -- CR 613.8 Layer 6 dependency: `"Creatures with rampage have menace."` + `"Creatures you control have rampage 1."`
  -- in BOTH timestamp orders!
  let gDep1 := addPermanent (addPermanent (addPermanent rpMain rpPredicateDepMenace ⟨0⟩ ⟨0⟩)
    rpVanilla22 ⟨0⟩ ⟨0⟩) rpGlobalLord ⟨0⟩ ⟨0⟩
  let depBear1 := (namedPermanent gDep1 "Vanilla Bear Rampage Test").id
  let gDep2 := addPermanent (addPermanent (addPermanent rpMain rpGlobalLord ⟨0⟩ ⟨0⟩)
    rpVanilla22 ⟨0⟩ ⟨0⟩) rpPredicateDepMenace ⟨0⟩ ⟨0⟩
  let depBear2 := (namedPermanent gDep2 "Vanilla Bear Rampage Test").id
  let depOk :=
    gDep1.hasMenace (gDep1.object! depBear1) &&
    gDep2.hasMenace (gDep2.object! depBear2)
  -- Keyword predicates: `"Creatures with rampage get +1/+1"` (includes Rampage 0!),
  -- `"Creatures without rampage can't block"`, and graveyard creature-with-rampage query!
  let gPr0 := insertObject
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent rpMain rpPredicateBuff ⟨0⟩ ⟨0⟩)
      rpWithoutCantBlock ⟨0⟩ ⟨0⟩) rpZeroRampage ⟨0⟩ ⟨0⟩) rpVanilla22 ⟨1⟩ ⟨1⟩) rpGiant2 ⟨1⟩ ⟨1⟩)
    rpHasteRampage1 ⟨0⟩ (.graveyard ⟨0⟩)
  let prZ := (namedPermanent gPr0 "Calm Giant Rampage Test").id
  let prVan := (namedPermanent gPr0 "Vanilla Bear Rampage Test").id
  let prGnt := (namedPermanent gPr0 "Craw Giant Rampage Test").id
  let gPrBlk := rpAttackIntoBlockers gPr0 #[prZ]
  let gyRampageMatches :=
    EvalExpr.evalObjects gPr0 { controller := ⟨0⟩ }
      (.inZones .yourGraveyard (.all #[.hasType .creature, .hasKeyword (.param (.counted .rampage))]))
  let predOk :=
    gPr0.power (gPr0.object! prZ) == 3 && gPr0.toughness (gPr0.object! prZ) == 3 &&
    gPr0.power (gPr0.object! prGnt) == 3 && gPr0.toughness (gPr0.object! prGnt) == 3 &&
    gPr0.power (gPr0.object! prVan) == 2 &&
    !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prZ) &&
    gPrBlk.canBlock (gPrBlk.object! prGnt) (gPrBlk.object! prZ) &&
    rpIsErr (gPrBlk.declareBlockers ⟨1⟩ #[(prVan, prZ)]) &&
    rpIsOk (gPrBlk.declareBlockers ⟨1⟩ #[(prGnt, prZ)]) &&
    gyRampageMatches.size == 1
  selectiveLoseOk && loseAllBeforeOk && tsLoseThenGrantOk && tsGrantThenLoseOk &&
    cantHaveOk && depOk && predOk

-- 5d. Face-down Morph masking (CR 708.2a / 708.8): hidden while face down, works if turned
-- face up before blockers, does NOT retroactively trigger if turned face up after blockers,
-- and Layer 6 grant works while face down
#guard
  let gFd0 := rpEveryColor (addPermanent (addPermanent (addPermanent rpMain rpMorphGiant ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let mId := (namedPermanent gFd0 "Masked Giant Rampage Test").id
  let mB1 := (namedPermanent gFd0 "Stone Wall Rampage Test").id
  let mB2 := (namedPermanent gFd0 "Stone Wall B Rampage Test").id
  let gFd := setFaceDown gFd0 mId true
  -- (i) Face down when double-blocked -> no Rampage trigger, stays 2/2
  let gFdStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gFd #[mId]) #[(mB1, mId), (mB2, mId)]
  let faceDownNoTrig := gFdStack.stack.isEmpty && gFdStack.power (gFdStack.object! mId) == 2
  -- (ii) Turning face up AFTER blockers are declared does NOT retroactively trigger Rampage (CR 708.8)!
  let gTurnedAfter := Idle.settle (mustApply (mustApply (rpEveryColor gFdStack ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let afterBlockNoRetroOk :=
    !(gTurnedAfter.object! mId).status.faceDown &&
    gTurnedAfter.stack.isEmpty &&
    gTurnedAfter.power (gTurnedAfter.object! mId) == 2 &&
    gTurnedAfter.toughness (gTurnedAfter.object! mId) == 2
  -- (iii) Turning face up BEFORE blockers are declared -> Rampage 2 triggers when double-blocked -> 4/4!
  let gTurnedBefore := Idle.settle (mustApply (mustApply gFd ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gBeforeStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gTurnedBefore #[mId]) #[(mB1, mId), (mB2, mId)]
  let gBeforeRes := Idle.settle gBeforeStack 20
  let beforeBlockTriggersOk :=
    gBeforeStack.stack.size == 1 &&
    gBeforeRes.power (gBeforeRes.object! mId) == 4 && gBeforeRes.toughness (gBeforeRes.object! mId) == 4
  -- (iv) Face-down Morph granted Rampage 2 in Layer 6 -> triggers while still face down -> 4/4!
  let gFdGrant := gFd.createEffect
    (.layered (.objects #[mId]) (.abilities { keywords := #[.counted .rampage 2] } .none) .untilEndOfTurn)
  let gFdGrantStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gFdGrant #[mId]) #[(mB1, mId), (mB2, mId)]
  let gFdGrantRes := Idle.settle gFdGrantStack 20
  let faceDownGrantOk :=
    (gFdGrantRes.object! mId).status.faceDown &&
    gFdGrantStack.stack.size == 1 &&
    gFdGrantRes.power (gFdGrantRes.object! mId) == 4 && gFdGrantRes.toughness (gFdGrantRes.object! mId) == 4
  faceDownNoTrig && afterBlockNoRetroOk && beforeBlockTriggersOk && faceDownGrantOk

-- 5e. CR 603.2d trigger doubling (Giant doubler doubles Rampage; attack-trigger-only doubler
-- does NOT per CR 509.3c), 3-player FFA multiplayer, Two-Headed Giant joint blocking across
-- both defending teammates (CR 810.7 / 805.10d), and `Game.replayEvents` determinism
#guard
  -- (i) Giant permanent trigger doubler DOUBLES Rampage 2 when double-blocked -> 2 triggers -> +4/+4 (6/6)!
  let gGd0 := addPermanent (addPermanent (addPermanent (addPermanent rpMain rpGiantDoubler ⟨0⟩ ⟨0⟩)
    rpGiant2 ⟨0⟩ ⟨0⟩) rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let gdAtk := (namedPermanent gGd0 "Craw Giant Rampage Test").id
  let gdB1 := (namedPermanent gGd0 "Stone Wall Rampage Test").id
  let gdB2 := (namedPermanent gGd0 "Stone Wall B Rampage Test").id
  let gGdStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gGd0 #[gdAtk]) #[(gdB1, gdAtk), (gdB2, gdAtk)]
  let gGdRes := Idle.settle gGdStack 20
  let giantDoublerOk :=
    gGdStack.stack.size == 2 &&
    gGdRes.power (gGdRes.object! gdAtk) == 6 && gGdRes.toughness (gGdRes.object! gdAtk) == 6
  -- (ii) Attack-trigger-only doubler does NOT double Rampage 2 (CR 509.3c) -> 1 trigger -> +2/+2 (4/4)!
  let gAd0 := addPermanent (addPermanent (addPermanent (addPermanent rpMain rpAttackDoubler ⟨0⟩ ⟨0⟩)
    rpGiant2 ⟨0⟩ ⟨0⟩) rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩
  let adAtk := (namedPermanent gAd0 "Craw Giant Rampage Test").id
  let adB1 := (namedPermanent gAd0 "Stone Wall Rampage Test").id
  let adB2 := (namedPermanent gAd0 "Stone Wall B Rampage Test").id
  let gAdStack := rpDeclareBlockersToStack (rpAttackIntoBlockers gAd0 #[adAtk]) #[(adB1, adAtk), (adB2, adAtk)]
  let gAdRes := Idle.settle gAdStack 20
  let attackDoublerNoDoubleOk :=
    gAdStack.stack.size == 1 &&
    gAdRes.power (gAdRes.object! adAtk) == 4 && gAdRes.toughness (gAdRes.object! adAtk) == 4
  -- (iii) 3-player FFA: attack opp3A (Rampage 2, double-blocked -> 4/4) and opp3B (Rampage 3, triple-blocked -> 9/9);
  -- single-blocked opp3B stays 3/3!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let g3p1 :=
    addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g3p0
      rpGiant2 ap3 ap3) rpBeast3 ap3 ap3)
      rpWall05 opp3A opp3A) rpWall05B opp3A opp3A)
      rpWall05 opp3B opp3B) rpWall05B opp3B opp3B) rpWall05C opp3B opp3B
  let a3 := (namedPermanent g3p1 "Craw Giant Rampage Test").id
  let b3 := (namedPermanent g3p1 "Ferocious Giant Rampage Test").id
  let aBlks := (g3p1.permanentsOf opp3A).map (·.id)
  let bBlks := (g3p1.permanentsOf opp3B).map (·.id)
  let g3pDecl := mustApply (skipToPending g3p1 .declareAttackers 40) ap3
    (.declareAttackers #[a3, b3] (each := #[some opp3A, some opp3B]))
  let g3pBlk1 := skipToPending g3pDecl .declareBlockers 40
  let g3pBothBlk2 := mustApply g3pBlk1 opp3A (.declareBlockers (aBlks.map (·, a3)))
  let g3pBothStack := rpStackWaitingTriggers (mustApply g3pBothBlk2 opp3B (.declareBlockers (bBlks.map (·, b3))))
  let g3pBothRes := Idle.settle g3pBothStack 30
  let g3pSingleBlk2 := mustApply g3pBlk1 opp3A (.declareBlockers (aBlks.map (·, a3)))
  let g3pSingleStack := rpStackWaitingTriggers (mustApply g3pSingleBlk2 opp3B (.declareBlockers #[(bBlks[0]!, b3)]))
  let g3pSingleRes := Idle.settle g3pSingleStack 30
  let threePlayerOk :=
    g3pBothStack.stack.size == 2 &&
    g3pBothRes.power (g3pBothRes.object! a3) == 4 && g3pBothRes.toughness (g3pBothRes.object! a3) == 4 &&
    g3pBothRes.power (g3pBothRes.object! b3) == 9 && g3pBothRes.toughness (g3pBothRes.object! b3) == 9 &&
    g3pSingleStack.stack.size == 2 &&
    g3pSingleRes.power (g3pSingleRes.object! a3) == 4 &&
    g3pSingleRes.power (g3pSingleRes.object! b3) == 3 && g3pSingleRes.toughness (g3pSingleRes.object! b3) == 3
  -- (iv) Two-Headed Giant joint blocking (CR 810.7 / 805.10d):
  -- Teammate `oppA` blocks with 1 Wall AND teammate `oppB` jointly blocks with 1 Wall = 2 total blockers
  -- -> 1 creature beyond the first -> Rampage 3 gives +3/+3 (3/3 -> 6/6)!
  -- If only `oppB` blocks with 1 Wall -> 0 beyond the first -> stays 3/3!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let oppTeam := g2h0.livingPlayers.filter fun pl => pl.id != p0 && !g2h0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g2h1 := addPermanent (addPermanent (addPermanent g2h0 rpBeast3 p0 p0)
    rpWall05 oppA oppA) rpWall05B oppB oppB
  let r2h := (namedPermanent g2h1 "Ferocious Giant Rampage Test").id
  let blkA2h := (namedPermanent g2h1 "Stone Wall Rampage Test").id
  let blkB2h := (namedPermanent g2h1 "Stone Wall B Rampage Test").id
  let g2hBlk := rpAttackIntoBlockers g2h1 #[r2h] (defender := oppA)
  let g2hJointStack := rpDeclareBlockersToStack g2hBlk #[(blkA2h, r2h), (blkB2h, r2h)]
  let g2hJointRes := Idle.settle g2hJointStack 20
  let g2hSoloStack := rpDeclareBlockersToStack g2hBlk #[(blkB2h, r2h)]
  let g2hSoloRes := Idle.settle g2hSoloStack 20
  let twoHgOk :=
    g2hJointStack.stack.size == 1 &&
    g2hJointRes.power (g2hJointRes.object! r2h) == 6 && g2hJointRes.toughness (g2hJointRes.object! r2h) == 6 &&
    g2hSoloStack.stack.size == 1 &&
    g2hSoloRes.power (g2hSoloRes.object! r2h) == 3 && g2hSoloRes.toughness (g2hSoloRes.object! r2h) == 3
  -- (v) Deterministic `Game.replayEvents` replay matches live post-combat state!
  let gRp0 := addPermanent (addPermanent (addPermanent (addPermanent rpMain rpDoubleMixed ⟨0⟩ ⟨0⟩)
    rpWall05 ⟨1⟩ ⟨1⟩) rpWall05B ⟨1⟩ ⟨1⟩) rpWall05C ⟨1⟩ ⟨1⟩
  let rpAtk := (namedPermanent gRp0 "Overwhelming Giant Rampage Test").id
  let rpB1 := (namedPermanent gRp0 "Stone Wall Rampage Test").id
  let rpB2 := (namedPermanent gRp0 "Stone Wall B Rampage Test").id
  let rpB3 := (namedPermanent gRp0 "Stone Wall C Rampage Test").id
  let gRpEnd := skipTo (rpDeclareBlockersToStack (rpAttackIntoBlockers gRp0 #[rpAtk])
    #[(rpB1, rpAtk), (rpB2, rpAtk), (rpB3, rpAtk)]) .postcombatMain 100
  let replayed := Game.replayEvents gRpEnd.events
  let replayOk :=
    replayed == gRpEnd &&
    replayed.power (replayed.object! rpAtk) == 8 &&
    replayed.toughness (replayed.object! rpAtk) == 8
  giantDoublerOk && attackDoublerNoDoubleOk && threePlayerOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Rampage
end

/-! ## Consolidated from `Bushido.lean` -/

section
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

namespace Mtg.Engine.Tests.Bushido
open Mtg.Engine.Tests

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

end Mtg.Engine.Tests.Bushido
end

/-! ## Consolidated from `Fabricate.lean` -/

section
/-!
# Fabricate (CR 702.123)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.123 (`702.123a`–`702.123b`):
- Parser, AST, `CountedKeyword.fabricate`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `TokenSpec.fabricateServo`,
  non-keyword-counter guard (CR 122.1b), `HasTextChange` identity (CR 612.1 / 612.2 / 207.2a /
  702.1), strict numeric negative parse guards & coexistence with the existing sorcery named
  *Fabricate*, and `renderFullOracle` structural `BEq CardDef` round-trips across standalone,
  reminder text, inline, duplicate, mixed, `Fabricate 0`, noncreature, static/temporary grant,
  Equipment/Aura, token, copy modification, Emblem, mechanic-label (`Max speed —`, `Solved —`,
  `∞ —`), Backup, keyword-predicate (`with` / `without fabricate`), `loseKeywords`, and
  `cantHaveKeywords` Oracle forms
- CR 702.123a core ETB trigger semantics: casting and direct-to-battlefield entry trigger onto
  the stack with a priority window before the resolution-time choice (CR 608.2d); accepting puts
  `N` `+1/+1` counters on this permanent (`0` Servos) and fires counter watchers; declining
  creates `N` exact `1/1` colorless Servo artifact creature tokens (`isToken = true`,
  `name = "Servo"`, `types = #[.artifact, .creature]`, `subtypes = #[.servo]`,
  `colors = ColorSet.empty`, `manaValue = 0`, untapped, summoning sick, no keywords) firing both
  artifact and creature ETB watchers; `Fabricate 0` triggers cleanly with zero counter/token
  replacements or watchers; noncreature permanents (Artifact & Enchantment, `"this permanent"`,
  CR 122.1); CR 115.10a non-targeting through Shroud, Hexproof, and Protection; and
  non-battlefield cast-countered/discard/mill non-trigger guards (CR 113.6)
- CR 614.17b / 608.2d / 101.2 / 118.12 / 704.5f / 400.7 / 702.26b mid-stack & unpayable-cost edge
  cases: because putting the `N` `+1/+1` counters is a CR 118.12 resolution cost
  (`CostItem.putCounters`), when the permanent is destroyed/bounced/exiled before resolution,
  dies as `0/0` or under `-2 / -2` to CR 704.5f SBA before resolution (still triggering per
  CR 113.7a), blinks into a new object (CR 400.7), phases out (CR 702.26b, while phasing back in
  per CR 702.26d does not trigger), or is blocked by CR 101.2 `cantHaveCountersPutOn` (global &
  `+1/+1`-specific, while leaving noncreature artifacts free to pay counters), the unpayable cost
  prompt is skipped (CR 614.17b / 608.2d) and `N` Servos are created; also covers mid-stack
  ability loss (CR 113.7a), mid-stack control change (CR 603.3a / 109.5: original controller
  chooses counters on the stolen permanent or Servos under their own control), *Stifle*, and
  CR 704.5q `+1/+1` / `-1 / -1` counter annihilation
- CR 702.123b cumulative multiple instances: printed duplicates, mixed `Fabricate 1` +
  `Fabricate 2` with independent counter/Servo choices per trigger, printed + static grant, and
  *Stifle* countering one trigger while the second resolves
- CR 118.12 / 614.16 / 616.1 counter & token replacements: *Doubling Season* alone does NOT double
  Fabricate's CR 118.12 counter cost (`N` counters, `0` Servos) while doubling declined Servos
  (`2*N` Servos); non-effect-only *Doc Samson* (`N + 1` counters) and *Primal Vigor* (`2*N`
  counters / `2*N` Servos) apply directly; *Doubling Season* + *Doc Samson* applies *Doc Samson*
  first without a CR 616.1 ordering prompt and then lets *Doubling Season* double that replacement
  event per CR 614.16's second sentence (`(N + 1) * 2 = 6` counters); non-commuting *Primal Vigor*
  + *Doc Samson* interactive ordering (`5` vs. `6` counters, `0` Servos per CR 118.12);
  non-commuting token doubler + extra-Food interactive ordering when declining; and *Solemnity* +
  *Doubling Season* creating `2*N` Servos without prompting (CR 614.17b / 101.2)
- CR 613 Layers 1a, 3, and 6, Morph masking (CR 708.2 / 708.8), & transforming DFCs (CR 712.11a /
  712.15): *Clone* (CR 707.5), token copies (CR 707.2), token-with-fabricate & copy-mod grants,
  Layer 3 text-change immunity (CR 612.2 `Servo → Elf` & `white → red`), Emblem, `Max speed —`
  (incl. CR 702.178b non-battlefield guard), `Solved —`, `∞ —`, Backup (CR 702.165), removals
  (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps, CR 101.2
  `cantHaveKeywords`, CR 613.8 dependencies, and `"with"`/`"without fabricate"` predicates
  (battlefield & graveyard)
- CR 603.2d trigger doubling & suppression (*Panharmonicon* doubles Fabricate; attack-only and
  dies-only doublers do not; ETB suppressor suppresses it), 3-player FFA (incl. CR 800.4a
  departure), Two-Headed Giant per-head control isolation (CR 810.5), and `Game.replayEvents`
  determinism
-/

namespace Mtg.Engine.Tests.Fabricate
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def fabMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def fabEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def fabRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def fabStackWaitingTriggers (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack _ => go (applyIdle g) n
      | _ => g
  go g 16

/-- Cast a non-targeted spell from `caster`'s hand, pay its cost, and resolve the spell onto the
battlefield, stopping with any resulting ETB triggers sitting on the stack. -/
private def fabCastToEtbStack (g : Game) (caster : PlayerId) (cardId : ObjectId) : Game :=
  let g1 := mustApply (mustApply g caster (.cast cardId)) caster .pay
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass
  fabStackWaitingTriggers g2

/-- Put `c` directly onto the battlefield under `ctrl` via a resolution move (without casting),
stopping with any ETB triggers sitting on the stack. -/
private def fabPutToBattlefieldEtbStack (g : Game) (c : CardDef) (ctrl : PlayerId) : Game × ObjectId :=
  let g0 := addToHand g c ctrl
  let cid := (handCardNamed g0 ctrl c.name).id
  let g1 := g0.applyAbilityEffect ctrl
    { body := .moveZone (.inZones .yourHand (.sameAs .this)) (.battlefield .controller) .put {} }
    #[] (some cid)
  let g2 := fabStackWaitingTriggers (g1.receivePriority g1.activePlayer)
  let pid := (g2.battlefield.filter (fun o => g2.name o == c.name && g2.controlledBy o ctrl)).back?.map (·.id)
    |>.getD cid
  (g2, pid)

/-- Pass priority around all living players once to resolve the top stack entry to its prompt or completion. -/
private def fabPassAllOnce (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.pending != .none || g.stack.isEmpty then g
      else
        let prevSize := g.stack.size
        let g1 := mustApply g g.priority .pass
        if g1.stack.size < prevSize || g1.pending != .none then g1
        else go g1 n
  go g 8

/-- Resolve ONLY the top stack entry, answering `.accept` (`true` = put counters) or `.decline`
(`false` = create Servos) if it opens a `chooseBool` prompt, without draining deeper stack entries. -/
private def fabResolveOneChoice (g : Game) (chooseCounters : Bool) : Game :=
  let g1 := fabPassAllOnce g
  let g2 :=
    match g1.pending with
    | .resolutionChoice p _ =>
      mustApply g1 p (if chooseCounters then .accept else .decline)
    | _ => g1
  fabStackWaitingTriggers g2

/-- Resolve the top Fabricate trigger on the stack, answering `.accept` (`true` = put counters)
or `.decline` (`false` = create Servos) when prompted, then settling remaining idle steps. -/
private def fabResolveTopChoice (g : Game) (chooseCounters : Bool) : Game :=
  Idle.settle (fabResolveOneChoice g chooseCounters) 24

/-- All live Servo artifact creature tokens on the battlefield controlled by `p`. -/
private def fabServosOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .servo

/-- All live Food tokens on the battlefield controlled by `p`. -/
private def fabFoodsOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .food

private def fabIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.123a–b) -/

private def fabWeaponcraft : CardDef :=
  fromOracle [
    "Weaponcraft Enthusiast Test", "{2}{B}", "Creature — Aetherborn Artificer", "0/1",
    "Fabricate 2 (When this creature enters, put two +1/+1 counters on it or create two 1/1 colorless Servo artifact creature tokens.)"
  ]

private def fabGlintSleeve : CardDef :=
  fromOracle [
    "Glint-Sleeve Artisan Test", "{2}{W}", "Creature — Dwarf Artificer", "2/2",
    "Fabricate 1"
  ]

private def fabAngelOfInvention : CardDef :=
  fromOracle [
    "Angel of Invention Test", "{3}{W}{W}", "Creature — Angel", "2/1",
    "Flying, vigilance, lifelink, fabricate 2"
  ]

private def fabZeroCreature : CardDef :=
  fromOracle [
    "Zero Blueprint Test", "{1}{W}", "Creature — Human Artificer", "2/2",
    "Fabricate 0"
  ]

private def fabZeroToughness : CardDef :=
  fromOracle [
    "Fragile Construct Test", "{2}", "Artifact Creature — Construct", "0/0",
    "Fabricate 2"
  ]

private def fabDoublePrinted : CardDef :=
  fromOracle [
    "Twin Foundry Test", "{3}{W}", "Creature — Dwarf Artificer", "2/2",
    "Fabricate 1",
    "Fabricate 1"
  ]

private def fabMixedPrinted : CardDef :=
  fromOracle [
    "Master Inventor Test", "{4}{W}", "Creature — Human Artificer", "2/2",
    "Fabricate 1",
    "Fabricate 2"
  ]

private def fabInlineDouble : CardDef :=
  fromOracle [
    "Inline Twin Artificer Test", "{3}{W}", "Creature — Human Artificer", "2/2",
    "Fabricate 1, fabricate 2"
  ]

private def fabNoncreatureArtifact : CardDef :=
  fromOracle [
    "Kaladesh Dynamo Test", "{3}", "Artifact",
    "Fabricate 2"
  ]

private def fabNoncreatureEnchantment : CardDef :=
  fromOracle [
    "Consulate Blueprint Test", "{2}{W}", "Enchantment",
    "Fabricate 2"
  ]

private def fabVanillaBear : CardDef :=
  fromOracle [
    "Foundry Bear Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def fabStaticCreatureGrant : CardDef :=
  fromOracle [
    "Foundry Assembly Test", "{2}{W}", "Enchantment",
    "Creatures you control have fabricate 2."
  ]

private def fabStaticGrant1 : CardDef :=
  fromOracle [
    "Apprentice Foundry Test", "{2}{W}", "Enchantment",
    "Creatures you control have fabricate 1."
  ]

private def fabTempGrantSpell : CardDef :=
  fromOracle [
    "Inspired Craft Test", "{W}", "Instant",
    "Target creature gains fabricate 2 until end of turn."
  ]

private def fabEquipGrant : CardDef :=
  fromOracle [
    "Artificer's Wrench Test", "{2}", "Artifact — Equipment",
    "Equipped creature has fabricate 2.",
    "Equip {1}"
  ]

private def fabAuraGrant : CardDef :=
  fromOracle [
    "Ghirapur Blessing Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has fabricate 2."
  ]

private def fabTokenWithFabricate : CardDef :=
  fromOracle [
    "Summon Artificer Test", "{2}{W}", "Sorcery",
    "Create a 2/2 white Dwarf creature token with fabricate 2."
  ]

private def fabCopyModWithFabricate : CardDef :=
  fromOracle [
    "Mirror Artificer Test", "{3}{U}", "Sorcery",
    "Create a token that's a copy of target creature you control, except it has fabricate 2."
  ]

private def fabEmblemSpell : CardDef :=
  fromOracle [
    "Consulate Emblem Test", "{3}{W}", "Sorcery",
    "You get an emblem with \"Creatures you control have fabricate 2.\""
  ]

private def fabMaxSpeedCreature : CardDef :=
  fromOracle [
    "Aether Racer Test", "{2}{W}", "Creature — Human Artificer", "2/2",
    "Max speed — Fabricate 2"
  ]

private def fabSolvedCase : CardDef :=
  fromOracle [
    "Case of the Fair Foundry Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more artifacts.",
    "Solved — Creatures you control have fabricate 2."
  ]

private def fabInfinityCreature : CardDef :=
  fromOracle [
    "Harnessed Inventor Test", "{2}{W}", "Creature — Human Artificer", "2/2",
    "{1}: Harness Harnessed Inventor Test.",
    "∞ — Fabricate 2"
  ]

private def fabBackupCreature : CardDef :=
  fromOracle [
    "Guild Mentor Test", "{3}{W}", "Creature — Human Artificer", "2/2",
    "Backup 1",
    "Fabricate 2"
  ]

private def fabPredBuff : CardDef :=
  fromOracle [
    "Servo Foundry Hall Test", "{2}{W}", "Enchantment",
    "Creatures with fabricate get +1/+1."
  ]

private def fabPredDepLifelink : CardDef :=
  fromOracle [
    "Inventor's Sanctuary Test", "{2}{W}", "Enchantment",
    "Creatures with fabricate have lifelink."
  ]

private def fabWithoutCantBlock : CardDef :=
  fromOracle [
    "Fair Security Test", "{2}{W}", "Enchantment",
    "Creatures without fabricate can't block."
  ]

private def fabLoseFabricate2Spell : CardDef :=
  fromOracle [
    "Revoke Blueprint Test", "{U}", "Instant",
    "Target creature loses fabricate 2 until end of turn."
  ]

private def fabStaticLoseAllCreatures : CardDef :=
  fromOracle [
    "Humility Fabricate Test", "{2}{W}{W}", "Enchantment",
    "Creatures lose all abilities."
  ]

private def fabStaticLoseFabricate2 : CardDef :=
  fromOracle [
    "Nullify Blueprint Test", "{2}{W}", "Enchantment",
    "Creatures lose fabricate 2."
  ]

private def fabCantHaveFabricate1 : CardDef :=
  fromOracle [
    "Consulate Embargo Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have fabricate 1."
  ]

private def fabMorphCreature : CardDef :=
  fromOracle [
    "Hidden Artificer Test", "{2}{W}", "Creature — Human Artificer", "2/2",
    "Fabricate 2",
    "Morph {1}"
  ]

private def fabDfcBackFabricate : CardDef :=
  fromOracle [
    "Novice Tinker Test", "{1}{W}", "Creature — Human", "2/2",
    "//",
    "Master Servo-Maker Test", "Creature — Human Artificer", "3/3",
    "Color indicator: White",
    "Fabricate 2"
  ]

private def fabShroudProtCreature : CardDef :=
  fromOracle [
    "Veiled Inventor Test", "{2}{W}", "Creature — Human Artificer", "2/2",
    "Shroud, hexproof, protection from white, fabricate 2"
  ]

private def fabMinusTwoMiasma : CardDef :=
  fromOracle [
    "Kaladesh Miasma Test", "{2}{B}{B}", "Enchantment",
    "All creatures get -2/-2."
  ]

private def fabSolemnityGlobal : CardDef :=
  fromOracle [
    "Solemnity Fabricate Test", "{2}{W}", "Enchantment",
    "Creatures can't have counters put on them."
  ]

private def fabNoPlusOneCreatures : CardDef :=
  fromOracle [
    "Blightbeetle Fabricate Test", "{1}{B}", "Enchantment",
    "Creatures can't have +1/+1 counters put on them."
  ]

private def fabDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Season Fabricate Test", "{4}{G}", "Enchantment",
    "If an effect would create one or more tokens under your control, it creates twice that many of those tokens instead.",
    "If an effect would put one or more counters on a permanent you control, it puts twice that many of those counters on that permanent instead."
  ]

private def fabDocSamson : CardDef :=
  fromOracle [
    "Doc Samson Fabricate Test", "{2}{G}", "Creature — Human Scientist", "3/3",
    "If you would put one or more counters on a permanent you control, put that many plus one of each of those kinds of counters on that permanent instead."
  ]

private def fabPrimalVigor : CardDef :=
  fromOracle [
    "Primal Vigor Fabricate Test", "{4}{G}", "Enchantment",
    "If one or more tokens would be created, twice that many of those tokens are created instead.",
    "If one or more +1/+1 counters would be put on a creature, twice that many +1/+1 counters are put on that creature instead."
  ]

private def fabTokenDoubler : CardDef :=
  fromOracle [
    "Anointed Procession Fabricate Test", "{3}{W}", "Enchantment",
    "If one or more tokens would be created under your control, twice that many of those tokens are created instead."
  ]

private def fabExtraFoodRepl : CardDef :=
  fromOracle [
    "Peregrin Took Fabricate Test", "{2}{G}", "Creature — Halfling Citizen", "2/3",
    "If you would create one or more tokens, instead create those tokens plus an additional Food token."
  ]

private def fabPanharmonicon : CardDef :=
  fromOracle [
    "Panharmonicon Fabricate Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def fabAttackDoubler : CardDef :=
  fromOracle [
    "Isshin Fabricate Test", "{3}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def fabDiesDoubler : CardDef :=
  fromOracle [
    "Teysa Fabricate Test", "{2}{W}{B}", "Enchantment",
    "If a creature dying causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def fabEtbSuppressor : CardDef :=
  fromOracle [
    "Hushbringer Fabricate Test", "{2}", "Artifact",
    "Artifacts and creatures entering the battlefield don't cause abilities to trigger."
  ]

private def fabClone : CardDef :=
  fromOracle [
    "Clone Fabricate Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def fabStifle : CardDef :=
  fromOracle [
    "Stifle Fabricate Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def fabCounterspell : CardDef :=
  fromOracle [
    "Counterspell Fabricate Test", "{U}{U}", "Instant",
    "Counter target spell."
  ]

private def fabInstantDestroy : CardDef :=
  fromOracle [
    "Murder Fabricate Test", "{1}{B}{B}", "Instant",
    "Destroy target creature."
  ]

private def fabInstantBounce : CardDef :=
  fromOracle [
    "Unsummon Fabricate Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def fabInstantExile : CardDef :=
  fromOracle [
    "Path Fabricate Test", "{W}", "Instant",
    "Exile target creature."
  ]

private def fabInstantBlink : CardDef :=
  fromOracle [
    "Cloudshift Fabricate Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under your control."
  ]

private def fabInstantPhaseOut : CardDef :=
  fromOracle [
    "Slip Out Fabricate Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def fabInstantSteal : CardDef :=
  fromOracle [
    "Instant Control Fabricate Test", "{2}{U}", "Instant",
    "Gain control of target creature."
  ]

private def fabInstantStripAll : CardDef :=
  fromOracle [
    "Dress Down Instant Fabricate Test", "{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def fabArtifactEtbWatcher : CardDef :=
  fromOracle [
    "Reckless Fireweaver Fabricate Test", "{1}{R}", "Creature — Human Artificer", "1/3",
    "Whenever an artifact you control enters, you gain 1 life."
  ]

private def fabCreatureEtbWatcher : CardDef :=
  fromOracle [
    "Soul Warden Fabricate Test", "{W}", "Creature — Human Cleric", "1/1",
    "Whenever another creature enters, you gain 1 life."
  ]

private def fabCounterWatcher : CardDef :=
  fromOracle [
    "Counter Watcher Fabricate Test", "{1}{G}", "Creature — Elf", "1/1",
    "Whenever one or more +1/+1 counters are put on a creature you control, you gain 1 life."
  ]

private def fabPersistWithFabricate : CardDef :=
  fromOracle [
    "Undying Servo-Smith Test", "{2}{W}", "Creature — Dwarf Artificer", "2/2",
    "Persist, fabricate 2"
  ]

-- 1a. AST identity, parsing, tag round-trip, cumulative (CR 702.123b), displayOrder,
-- TokenSpec.fabricateServo, KeywordAbility.expand, HasTextChange, CR 122.1b non-keyword-counter
-- guard, strict negative guards, and coexistence with existing sorcery `Catalog.fabricate`!
#guard
  CountedKeyword.fabricate.oracleName == "fabricate" &&
  CountedKeyword.ofOracle? "fabricate" == some .fabricate &&
  CountedKeyword.all.contains .fabricate &&
  CountedKeyword.fabricate.isCumulative &&
  (KeywordAbility.counted .fabricate 2).isCumulative &&
  CountedKeyword.fabricate.displayOffset == 20 &&
  (KeywordAbility.counted .fabricate 2).displayOrder == 138 &&
  (KeywordAbility.counted .fabricate 2).displayOrder < (KeywordAbility.foretell {}).displayOrder &&
  (KeywordAbility.counted .fabricate 2).matchesTag (.param (.counted .fabricate)) &&
  (KeywordAbility.counted .fabricate 0).matchesTag (.param (.counted .fabricate)) &&
  !(KeywordAbility.counted .fabricate 2).matchesTag (.param (.counted .afterlife)) &&
  ParamKeywordTag.ofOracle? "fabricate" == some (.counted .fabricate) &&
  (ParamKeywordTag.counted .fabricate).oracleName == "fabricate" &&
  CounterKind.all.all (fun k => k.grantedKeyword? != some (.counted .fabricate 1)) &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .servo .elf, .replaceColorWord .white .red]
    (KeywordAbility.counted .fabricate 2) == .counted .fabricate 2 &&
  KeywordAbility.merge #[.counted .fabricate 1] #[.counted .fabricate 1] ==
    #[.counted .fabricate 1, .counted .fabricate 1] &&
  TokenSpec.fabricateServo ==
    TokenSpec.creature #[.servo] 1 1 ColorSet.empty (types := #[.artifact, .creature]) &&
  fabWeaponcraft.keywords == #[.counted .fabricate 2] &&
  fabGlintSleeve.keywords == #[.counted .fabricate 1] &&
  fabAngelOfInvention.keywords ==
    #[Keyword.flying, Keyword.vigilance, Keyword.lifelink, .counted .fabricate 2] &&
  fabZeroCreature.keywords == #[.counted .fabricate 0] &&
  fabDoublePrinted.keywords == #[.counted .fabricate 1, .counted .fabricate 1] &&
  fabMixedPrinted.keywords == #[.counted .fabricate 1, .counted .fabricate 2] &&
  fabInlineDouble.keywords == #[.counted .fabricate 1, .counted .fabricate 2] &&
  -- Negative parse guards: bare `Fabricate`, word `Fabricate one`, negative `Fabricate -1`, `Fabricate X`
  fabIsErr (parseOracleCard "Bad Bare Fab\n{2}\nCreature — Construct\n2/2\nFabricate") &&
  fabIsErr (parseOracleCard "Bad Word Fab\n{2}\nCreature — Construct\n2/2\nFabricate one") &&
  fabIsErr (parseOracleCard "Bad Neg Fab\n{2}\nCreature — Construct\n2/2\nFabricate -1") &&
  fabIsErr (parseOracleCard "Bad X Fab\n{2}\nCreature — Construct\n2/2\nFabricate X") &&
  -- Existing SPG sorcery named `Fabricate` still parses with zero Fabricate keywords!
  (match parseOracleCard "Fabricate\n{2}{U}\nSorcery\nSearch your library for an artifact card, reveal it, put it into your hand, then shuffle." with
   | .ok c => c.name == "Fabricate" && c.keywords.isEmpty
   | .error _ => false)

-- 1b. Canonical `ToOracle` structural `BEq CardDef` round-trips across all Oracle forms
#guard
  let allCards : Array CardDef := #[
    fabWeaponcraft, fabGlintSleeve, fabAngelOfInvention, fabZeroCreature, fabZeroToughness,
    fabDoublePrinted, fabMixedPrinted, fabInlineDouble, fabNoncreatureArtifact,
    fabNoncreatureEnchantment, fabStaticCreatureGrant, fabStaticGrant1, fabTempGrantSpell,
    fabEquipGrant, fabAuraGrant, fabTokenWithFabricate, fabCopyModWithFabricate,
    fabEmblemSpell, fabMaxSpeedCreature, fabSolvedCase, fabInfinityCreature, fabBackupCreature,
    fabPredBuff, fabPredDepLifelink, fabWithoutCantBlock, fabLoseFabricate2Spell,
    fabStaticLoseAllCreatures, fabStaticLoseFabricate2, fabCantHaveFabricate1,
    fabMorphCreature, fabDfcBackFabricate, fabShroudProtCreature, fabPersistWithFabricate
  ]
  allCards.all fabRoundtripOk &&
  fabGlintSleeve.renderFullOracle.contains "Fabricate 1" &&
  fabZeroCreature.renderFullOracle.contains "Fabricate 0" &&
  fabStaticCreatureGrant.renderFullOracle.contains "Creatures you control have fabricate 2." &&
  fabTempGrantSpell.renderFullOracle.contains "Target creature gains fabricate 2 until end of turn." &&
  fabPredBuff.renderFullOracle.contains "Creatures with fabricate get +1/+1." &&
  fabWithoutCantBlock.renderFullOracle.contains "without fabricate can't block." &&
  fabLoseFabricate2Spell.renderFullOracle.contains "Target creature loses fabricate 2 until end of turn." &&
  fabCantHaveFabricate1.renderFullOracle.contains "Creatures your opponents control can't have fabricate 1."

/-! ### 2. Core CR 702.123a ETB Semantics, Resolution-Time Choice, Token Spec, `Fabricate 0`,
Noncreature Permanents, Non-Targeting (CR 115.10a), & Non-Battlefield Guards (CR 113.6) -/

-- 2a. Casting & direct-to-battlefield entry: stack priority window before choice (CR 608.2d),
-- accept -> +1/+1 counters (fires counter watcher, 0 Servos), decline -> exact 1/1 colorless
-- Servo artifact creature tokens (fires BOTH artifact and creature ETB watchers, 0 counters)!
#guard
  let g0 := addToHand (fabEveryColor fabMain ⟨0⟩ 6) fabWeaponcraft ⟨0⟩
  let cid := (handCardNamed g0 ⟨0⟩ "Weaponcraft Enthusiast Test").id
  let gStack := fabCastToEtbStack g0 ⟨0⟩ cid
  let ent := namedPermanent gStack "Weaponcraft Enthusiast Test"
  -- Trigger is sitting on the stack; no choice prompt yet, 0 counters, 0 Servos!
  let stackWindowOk :=
    gStack.stack.size == 1 &&
    gStack.pending == .none &&
    ent.status.plusOnePlusOne == 0 &&
    (fabServosOf gStack ⟨0⟩).isEmpty
  -- Passing priority opens the resolution-time optional choice for P0!
  let gPrompt := fabPassAllOnce gStack
  let promptOk :=
    match gPrompt.pending with
    | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩
    | _ => false
  -- Branch A: Accept -> 2 +1/+1 counters on Weaponcraft Enthusiast (0/1 -> 2/3), 0 Servos!
  let gAcc := Idle.settle (mustApply gPrompt ⟨0⟩ .accept) 24
  let entAcc := gAcc.object! ent.id
  let acceptOk :=
    entAcc.status.plusOnePlusOne == 2 &&
    gAcc.power entAcc == 2 &&
    gAcc.toughness entAcc == 3 &&
    (fabServosOf gAcc ⟨0⟩).isEmpty
  -- Branch B: Decline -> 2 exact 1/1 colorless Servo artifact creature tokens, 0 counters!
  let gDec := Idle.settle (mustApply gPrompt ⟨0⟩ .decline) 24
  let entDec := gDec.object! ent.id
  let servos := fabServosOf gDec ⟨0⟩
  let declineOk :=
    entDec.status.plusOnePlusOne == 0 &&
    gDec.power entDec == 0 &&
    gDec.toughness entDec == 1 &&
    servos.size == 2 &&
    servos.all fun s =>
      s.printed.isToken &&
      gDec.name s == "Servo" &&
      gDec.isArtifact s &&
      gDec.isCreature s &&
      gDec.hasSubtype s .servo &&
      gDec.colors s == ColorSet.empty &&
      gDec.power s == 1 &&
      gDec.toughness s == 1 &&
      gDec.objectManaValue s == 0 &&
      !s.status.tapped &&
      gDec.hasSummoningSickness s &&
      (gDec.effectiveKeywords s).isEmpty
  -- Direct-to-battlefield entry (without casting) also triggers Fabricate!
  let (gDirStack, dirId) := fabPutToBattlefieldEtbStack fabMain fabGlintSleeve ⟨0⟩
  let gDirAcc := fabResolveTopChoice gDirStack true
  let gDirDec := fabResolveTopChoice gDirStack false
  let directOk :=
    gDirStack.stack.size == 1 &&
    (gDirAcc.object! dirId).status.plusOnePlusOne == 1 &&
    (fabServosOf gDirAcc ⟨0⟩).isEmpty &&
    (gDirDec.object! dirId).status.plusOnePlusOne == 0 &&
    (fabServosOf gDirDec ⟨0⟩).size == 1
  -- Watchers: Servo tokens trigger BOTH artifact ETB and creature ETB watchers (NOT counter watcher);
  -- accepting counters triggers counter watcher (NOT artifact ETB watcher)!
  let gW0 := addPermanent (addPermanent (addPermanent fabMain fabArtifactEtbWatcher ⟨0⟩ ⟨0⟩)
    fabCreatureEtbWatcher ⟨0⟩ ⟨0⟩) fabCounterWatcher ⟨0⟩ ⟨0⟩
  let baseLife := (gW0.player ⟨0⟩).life
  let (gWStack, _) := fabPutToBattlefieldEtbStack gW0 fabWeaponcraft ⟨0⟩
  -- Note: Soul Warden also triggered for Weaponcraft Enthusiast entering (+1 life)
  let gWAcc := Idle.settle (fabResolveTopChoice gWStack true) 24
  -- Accept: +1 (Soul Warden for Enthusiast) + 1 (Counter Watcher for 2 +1/+1 counters) = +2 life
  let gWDec := Idle.settle (fabResolveTopChoice gWStack false) 24
  -- Decline: +1 (Soul Warden for Enthusiast) + 2 (Fireweaver for 2 artifact Servos) + 2 (Soul Warden for 2 creature Servos) = +5 life
  let watchersOk :=
    (gWAcc.player ⟨0⟩).life == baseLife + 2 &&
    (gWDec.player ⟨0⟩).life == baseLife + 5
  stackWindowOk && promptOk && acceptOk && declineOk && directOk && watchersOk

-- 2b. `Fabricate 0`, Noncreature permanents (`"this permanent"`), Non-targeting (CR 115.10a),
-- and Non-battlefield non-trigger guards (CR 113.6)!
#guard
  -- (i) `Fabricate 0` triggers onto the stack, prompts on resolution; both accept and decline
  -- yield 0 counters, 0 Servos, and do NOT trigger Doubling Season / Doc Samson / watchers!
  let gZ0 := addPermanent (addPermanent (addPermanent (addPermanent fabMain fabDoublingSeason ⟨0⟩ ⟨0⟩)
    fabDocSamson ⟨0⟩ ⟨0⟩) fabCounterWatcher ⟨0⟩ ⟨0⟩) fabArtifactEtbWatcher ⟨0⟩ ⟨0⟩
  let zLife0 := (gZ0.player ⟨0⟩).life
  let (gZStack, zId) := fabPutToBattlefieldEtbStack gZ0 fabZeroCreature ⟨0⟩
  let gZAcc := fabResolveTopChoice gZStack true
  let gZDec := fabResolveTopChoice gZStack false
  let zeroOk :=
    gZStack.stack.size == 1 &&
    (gZAcc.object! zId).status.plusOnePlusOne == 0 &&
    (fabServosOf gZAcc ⟨0⟩).isEmpty &&
    (gZAcc.player ⟨0⟩).life == zLife0 &&
    (gZDec.object! zId).status.plusOnePlusOne == 0 &&
    (fabServosOf gZDec ⟨0⟩).isEmpty &&
    (gZDec.player ⟨0⟩).life == zLife0
  -- (ii) Noncreature Artifact & Enchantment with Fabricate 2 trigger and support both counters
  -- (CR 122.1) and Servo creation!
  let (gArtStack, artId) := fabPutToBattlefieldEtbStack fabMain fabNoncreatureArtifact ⟨0⟩
  let gArtAcc := fabResolveTopChoice gArtStack true
  let gArtDec := fabResolveTopChoice gArtStack false
  let (gEncStack, encId) := fabPutToBattlefieldEtbStack fabMain fabNoncreatureEnchantment ⟨0⟩
  let gEncAcc := fabResolveTopChoice gEncStack true
  let gEncDec := fabResolveTopChoice gEncStack false
  let noncreatureOk :=
    gArtStack.stack.size == 1 &&
    !gArtAcc.isCreature (gArtAcc.object! artId) &&
    (gArtAcc.object! artId).status.plusOnePlusOne == 2 &&
    (fabServosOf gArtAcc ⟨0⟩).isEmpty &&
    (gArtDec.object! artId).status.plusOnePlusOne == 0 &&
    (fabServosOf gArtDec ⟨0⟩).size == 2 &&
    gEncStack.stack.size == 1 &&
    !gEncAcc.isCreature (gEncAcc.object! encId) &&
    (gEncAcc.object! encId).status.plusOnePlusOne == 2 &&
    (fabServosOf gEncDec ⟨0⟩).size == 2
  -- (iii) CR 115.10a non-targeting: Shroud + Hexproof + Protection from white creature STILL gets
  -- +1/+1 counters from its own Fabricate 2 trigger!
  let (gProtStack, protId) := fabPutToBattlefieldEtbStack fabMain fabShroudProtCreature ⟨0⟩
  let gProtAcc := fabResolveTopChoice gProtStack true
  let nonTargetOk :=
    (gProtAcc.object! protId).status.plusOnePlusOne == 2 &&
    gProtAcc.power (gProtAcc.object! protId) == 4 &&
    gProtAcc.toughness (gProtAcc.object! protId) == 4
  -- (iv) Non-battlefield non-trigger guards (CR 113.6): countered spell, discard, mill do NOT trigger!
  let gCnt0 := addToHand (addToHand (fabEveryColor (fabEveryColor fabMain ⟨0⟩ 6) ⟨1⟩ 4)
    fabGlintSleeve ⟨0⟩) fabCounterspell ⟨1⟩
  let cntSpellId := (handCardNamed gCnt0 ⟨0⟩ "Glint-Sleeve Artisan Test").id
  let csId := (handCardNamed gCnt0 ⟨1⟩ "Counterspell Fabricate Test").id
  let gCntCast := mustApply (mustApply gCnt0 ⟨0⟩ (.cast cntSpellId)) ⟨0⟩ .pay
  let gCntPass := mustApply gCntCast ⟨0⟩ .pass
  let gCntCountered := Idle.settle
    (mustApply (proposeTargeted gCntPass ⟨1⟩ csId (.card gCntPass.stack[0]!.objectId)) ⟨1⟩ .pay) 24
  let gDisc := Idle.settle (addToHand fabMain fabGlintSleeve ⟨0⟩ |>.applyAbilityEffect ⟨0⟩
    { body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard {} } #[] none) 12
  let gMill := Idle.settle (addToLibraryTop fabMain fabGlintSleeve ⟨0⟩ |>.applyAbilityEffect ⟨0⟩
    { body := .moveZone (.topOfLibrary .you (.const 1)) .graveyard .mill {} } #[] none) 12
  let nonBfOk :=
    gCntCountered.stack.isEmpty && (fabServosOf gCntCountered ⟨0⟩).isEmpty &&
    gDisc.stack.isEmpty && (fabServosOf gDisc ⟨0⟩).isEmpty &&
    gMill.stack.isEmpty && (fabServosOf gMill ⟨0⟩).isEmpty
  zeroOk && noncreatureOk && nonTargetOk && nonBfOk

/-! ### 3. Mid-Stack & Impossible-Counter Edge Cases (CR 608.2d / 101.2 / 113.7a / 400.7 /
603.3a / 702.26b,d / 704.5f,q) -/

-- 3a. Destroy, Bounce, Exile, 0-toughness SBA (CR 704.5f), Blink (CR 400.7), & Phasing
-- (CR 702.26b,d): when the permanent is no longer on the battlefield (or phased out) on
-- resolution, CR 608.2d skips the impossible counter prompt and creates N Servos!
#guard
  -- (i) Destroyed in response -> NO prompt, creates 2 Servos!
  let (gDestStack, destId) := fabPutToBattlefieldEtbStack (fabEveryColor fabMain ⟨1⟩ 6) fabWeaponcraft ⟨0⟩
  let gDest0 := addToHand (mustApply gDestStack ⟨0⟩ .pass) fabInstantDestroy ⟨1⟩
  let mId := (handCardNamed gDest0 ⟨1⟩ "Murder Fabricate Test").id
  let gDestKill := mustApply (proposeTargeted gDest0 ⟨1⟩ mId (.permanent destId)) ⟨1⟩ .pay
  let gDestMid := fabPassAllOnce gDestKill -- resolves Murder -> Enthusiast dies
  let gDestAfter := fabPassAllOnce gDestMid -- resolves Fabricate -> must NOT prompt!
  let destroyOk :=
    gDestAfter.pending == .none &&
    gDestAfter.stack.isEmpty &&
    (fabServosOf gDestAfter ⟨0⟩).size == 2
  -- (ii) Bounced in response -> NO prompt, creates 2 Servos!
  let (gBncStack, bncId) := fabPutToBattlefieldEtbStack (fabEveryColor fabMain ⟨1⟩ 4) fabWeaponcraft ⟨0⟩
  let gBnc0 := addToHand (mustApply gBncStack ⟨0⟩ .pass) fabInstantBounce ⟨1⟩
  let uId := (handCardNamed gBnc0 ⟨1⟩ "Unsummon Fabricate Test").id
  let gBncCast := mustApply (proposeTargeted gBnc0 ⟨1⟩ uId (.permanent bncId)) ⟨1⟩ .pay
  let gBncMid := fabPassAllOnce gBncCast
  let gBncAfter := fabPassAllOnce gBncMid
  let bounceOk :=
    gBncAfter.pending == .none &&
    gBncAfter.stack.isEmpty &&
    (fabServosOf gBncAfter ⟨0⟩).size == 2
  -- (iii) Exiled in response -> NO prompt, creates 2 Servos!
  let (gExStack, exId) := fabPutToBattlefieldEtbStack (fabEveryColor fabMain ⟨1⟩ 4) fabWeaponcraft ⟨0⟩
  let gEx0 := addToHand (mustApply gExStack ⟨0⟩ .pass) fabInstantExile ⟨1⟩
  let pId := (handCardNamed gEx0 ⟨1⟩ "Path Fabricate Test").id
  let gExCast := mustApply (proposeTargeted gEx0 ⟨1⟩ pId (.permanent exId)) ⟨1⟩ .pay
  let gExMid := fabPassAllOnce gExCast
  let gExAfter := fabPassAllOnce gExMid
  let exileOk :=
    gExAfter.pending == .none &&
    gExAfter.stack.isEmpty &&
    (fabServosOf gExAfter ⟨0⟩).size == 2
  -- (iv) 0/0 creature with Fabricate 2 AND 2/2 creature entering under -2 / -2 Miasma both die
  -- immediately to CR 704.5f SBA before Fabricate resolves -> triggers still resolve (CR 113.7a)
  -- without prompt (CR 608.2d) and create Servos (which fire artifact ETB watchers before dying to Miasma)!
  let (gZ00Stack, _) := fabPutToBattlefieldEtbStack fabMain fabZeroToughness ⟨0⟩
  let gZ00After := fabPassAllOnce gZ00Stack
  let gMia0 := addPermanent (addPermanent fabMain fabMinusTwoMiasma ⟨1⟩ ⟨1⟩) fabArtifactEtbWatcher ⟨0⟩ ⟨0⟩
  let miaLife0 := (gMia0.player ⟨0⟩).life
  let (gMiaStack, _) := fabPutToBattlefieldEtbStack gMia0 fabGlintSleeve ⟨0⟩
  let gMiaAfter := Idle.settle (fabPassAllOnce gMiaStack) 24
  let zeroToughnessOk :=
    gZ00Stack.stack.size == 1 &&
    !(gZ00Stack.battlefield.any (fun o => gZ00Stack.name o == "Fragile Construct Test")) &&
    gZ00After.pending == .none &&
    gZ00After.stack.isEmpty &&
    (fabServosOf gZ00After ⟨0⟩).size == 2 &&
    gMiaStack.stack.size == 1 &&
    !(gMiaStack.battlefield.any (fun o => gMiaStack.name o == "Glint-Sleeve Artisan Test")) &&
    (gMiaAfter.player ⟨0⟩).life == miaLife0 + 1 &&
    (fabServosOf gMiaAfter ⟨0⟩).isEmpty
  -- (v) Blinked in response (CR 400.7): new entry creates Trigger #2 (prompts -> accept puts 2 counters
  -- on new permanent), while old Trigger #1 sees old object left battlefield -> NO prompt, creates 2 Servos!
  let (gBlkStack, blkOldId) := fabPutToBattlefieldEtbStack (fabEveryColor fabMain ⟨0⟩ 4) fabWeaponcraft ⟨0⟩
  let gBlk0 := addToHand gBlkStack fabInstantBlink ⟨0⟩
  let csBlinkId := (handCardNamed gBlk0 ⟨0⟩ "Cloudshift Fabricate Test").id
  let gBlkCast := mustApply (proposeTargeted gBlk0 ⟨0⟩ csBlinkId (.permanent blkOldId)) ⟨0⟩ .pay
  let gBlkMid := fabStackWaitingTriggers (fabPassAllOnce gBlkCast) -- Cloudshift resolved; 2 Fabricate triggers on stack
  let blkNewId := (namedPermanent gBlkMid "Weaponcraft Enthusiast Test").id
  -- Top trigger is Trigger #2 (new object): prompts -> accept puts 2 counters on blkNewId
  let gBlkAfterNew := fabPassAllOnce gBlkMid
  let gBlkAccNew := mustApply gBlkAfterNew ⟨0⟩ .accept
  -- Bottom trigger is Trigger #1 (old object): resolves with NO prompt and creates 2 Servos!
  let gBlkAfterOld := fabPassAllOnce gBlkAccNew
  let blinkOk :=
    blkNewId != blkOldId &&
    gBlkMid.stack.size == 2 &&
    (match gBlkAfterNew.pending with | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩ | _ => false) &&
    gBlkAfterOld.pending == .none &&
    gBlkAfterOld.stack.isEmpty &&
    (gBlkAfterOld.object! blkNewId).status.plusOnePlusOne == 2 &&
    (fabServosOf gBlkAfterOld ⟨0⟩).size == 2
  -- (vi) Phased out in response (CR 702.26b) -> NO prompt, creates 2 Servos! And phasing back in
  -- on next untap (CR 702.26d) does NOT trigger Fabricate!
  let (gPhStack, phId) := fabPutToBattlefieldEtbStack (fabEveryColor fabMain ⟨0⟩ 4) fabWeaponcraft ⟨0⟩
  let gPh0 := addToHand gPhStack fabInstantPhaseOut ⟨0⟩
  let slipId := (handCardNamed gPh0 ⟨0⟩ "Slip Out Fabricate Test").id
  let gPhCast := mustApply (proposeTargeted gPh0 ⟨0⟩ slipId (.permanent phId)) ⟨0⟩ .pay
  let gPhMid := fabPassAllOnce gPhCast -- phased out!
  let gPhAfter := fabPassAllOnce gPhMid -- Fabricate resolves without prompt -> 2 Servos!
  let gPhNextTurn := skipTo (skipTo gPhAfter .end 40) .precombatMain 80
  let gPhNextOwn :=
    if gPhNextTurn.activePlayer == ⟨0⟩ then gPhNextTurn
    else skipTo (skipTo gPhNextTurn .end 40) .precombatMain 80
  let phasingOk :=
    (gPhMid.object! phId).status.phasedOut &&
    gPhAfter.pending == .none &&
    gPhAfter.stack.isEmpty &&
    (fabServosOf gPhAfter ⟨0⟩).size == 2 &&
    !(gPhNextOwn.object! phId).status.phasedOut &&
    (fabServosOf gPhNextOwn ⟨0⟩).size == 2 &&
    (gPhNextOwn.object! phId).status.plusOnePlusOne == 0
  destroyOk && bounceOk && exileOk && zeroToughnessOk && blinkOk && phasingOk

-- 3b. CR 101.2 `cantHaveCountersPutOn` (global & `+1/+1`-specific vs. noncreature Artifact),
-- mid-stack ability loss (CR 113.7a), mid-stack control change (CR 603.3a / 109.5), *Stifle*,
-- and CR 704.5q `+1/+1` / `-1/-1` counter annihilation!
#guard
  -- (i) Global `Creatures can't have counters put on them` and `+1/+1`-specific `Creatures can't
  -- have +1/+1 counters put on them`: creature with Fabricate 2 skips impossible counter choice
  -- (CR 608.2d / 101.2) and creates 2 Servos; noncreature Artifact under creature-only block STILL
  -- prompts and can take 2 +1/+1 counters!
  let gSol0 := addPermanent fabMain fabSolemnityGlobal ⟨1⟩ ⟨1⟩
  let (gSolStack, solId) := fabPutToBattlefieldEtbStack gSol0 fabWeaponcraft ⟨0⟩
  let gSolAfter := fabPassAllOnce gSolStack
  let gBb0 := addPermanent fabMain fabNoPlusOneCreatures ⟨1⟩ ⟨1⟩
  let (gBbCrStack, bbCrId) := fabPutToBattlefieldEtbStack gBb0 fabWeaponcraft ⟨0⟩
  let gBbCrAfter := fabPassAllOnce gBbCrStack
  let (gBbArtStack, bbArtId) := fabPutToBattlefieldEtbStack gBb0 fabNoncreatureArtifact ⟨0⟩
  let gBbArtAcc := fabResolveTopChoice gBbArtStack true
  let cantPutOk :=
    gSolAfter.pending == .none &&
    (gSolAfter.object! solId).status.plusOnePlusOne == 0 &&
    (fabServosOf gSolAfter ⟨0⟩).size == 2 &&
    gBbCrAfter.pending == .none &&
    (gBbCrAfter.object! bbCrId).status.plusOnePlusOne == 0 &&
    (fabServosOf gBbCrAfter ⟨0⟩).size == 2 &&
    (gBbArtAcc.object! bbArtId).status.plusOnePlusOne == 2 &&
    (fabServosOf gBbArtAcc ⟨0⟩).isEmpty
  -- (ii) Mid-stack ability loss (CR 113.7a): losing all abilities after triggering does NOT stop
  -- Fabricate from resolving and offering counters or Servos!
  let (gLossStack, lossId) := fabPutToBattlefieldEtbStack (fabEveryColor fabMain ⟨1⟩ 4) fabWeaponcraft ⟨0⟩
  let gLoss0 := addToHand (mustApply gLossStack ⟨0⟩ .pass) fabInstantStripAll ⟨1⟩
  let ddId := (handCardNamed gLoss0 ⟨1⟩ "Dress Down Instant Fabricate Test").id
  let gLossCast := mustApply (proposeTargeted gLoss0 ⟨1⟩ ddId (.permanent lossId)) ⟨1⟩ .pay
  let gLossMid := fabPassAllOnce gLossCast -- creature now has no abilities
  let gLossAcc := fabResolveTopChoice gLossMid true
  let gLossDec := fabResolveTopChoice gLossMid false
  let abilityLossOk :=
    (gLossMid.effectiveKeywords (gLossMid.object! lossId)).isEmpty &&
    (gLossAcc.object! lossId).status.plusOnePlusOne == 2 &&
    (fabServosOf gLossDec ⟨0⟩).size == 2
  -- (iii) Mid-stack control change (CR 603.3a / 109.5): P1 steals Weaponcraft Enthusiast before
  -- P0's Fabricate trigger resolves -> P0 STILL chooses: accepting puts 2 +1/+1 counters on the
  -- P1-controlled permanent; declining creates 2 Servos under P0's control!
  let (gStealStack, stealId) := fabPutToBattlefieldEtbStack (fabEveryColor fabMain ⟨1⟩ 6) fabWeaponcraft ⟨0⟩
  let gSteal0 := addToHand (mustApply gStealStack ⟨0⟩ .pass) fabInstantSteal ⟨1⟩
  let stId := (handCardNamed gSteal0 ⟨1⟩ "Instant Control Fabricate Test").id
  let gStealCast := mustApply (proposeTargeted gSteal0 ⟨1⟩ stId (.permanent stealId)) ⟨1⟩ .pay
  let gStealMid := fabPassAllOnce gStealCast -- P1 now controls stealId
  let gStealPrompt := fabPassAllOnce gStealMid
  let gStealAcc := Idle.settle (mustApply gStealPrompt ⟨0⟩ .accept) 24
  let gStealDec := Idle.settle (mustApply gStealPrompt ⟨0⟩ .decline) 24
  let stealOk :=
    gStealMid.controlledBy (gStealMid.object! stealId) ⟨1⟩ &&
    (match gStealPrompt.pending with | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩ | _ => false) &&
    gStealAcc.controlledBy (gStealAcc.object! stealId) ⟨1⟩ &&
    (gStealAcc.object! stealId).status.plusOnePlusOne == 2 &&
    (fabServosOf gStealAcc ⟨0⟩).isEmpty && (fabServosOf gStealAcc ⟨1⟩).isEmpty &&
    (gStealDec.object! stealId).status.plusOnePlusOne == 0 &&
    (fabServosOf gStealDec ⟨0⟩).size == 2 && (fabServosOf gStealDec ⟨1⟩).isEmpty
  -- (iv) *Stifle* counters a Fabricate trigger cleanly (0 counters, 0 Servos)!
  let (gStfStack, stfId) := fabPutToBattlefieldEtbStack (fabEveryColor fabMain ⟨1⟩ 4) fabWeaponcraft ⟨0⟩
  let trigStackId := gStfStack.stack[0]!.objectId
  let gStf0 := addToHand (mustApply gStfStack ⟨0⟩ .pass) fabStifle ⟨1⟩
  let stfCardId := (handCardNamed gStf0 ⟨1⟩ "Stifle Fabricate Test").id
  let gStfDone := Idle.settle (mustApply (proposeTargeted gStf0 ⟨1⟩ stfCardId (.card trigStackId)) ⟨1⟩ .pay) 24
  let stifleOk :=
    gStfDone.stack.isEmpty &&
    (gStfDone.object! stfId).status.plusOnePlusOne == 0 &&
    (fabServosOf gStfDone ⟨0⟩).isEmpty
  -- (v) CR 704.5q `+1/+1` / `-1/-1` counter annihilation: Persist creature with Fabricate 2 dies,
  -- returns with a `-1/-1` counter, triggers Fabricate 2, accepts 2 `+1/+1` counters -> SBA leaves
  -- 1 `+1/+1` counter and 0 `-1/-1` counters!
  let gPer0 := addToHand (addPermanent (fabEveryColor fabMain ⟨0⟩ 6) fabPersistWithFabricate ⟨0⟩ ⟨0⟩)
    fabInstantDestroy ⟨0⟩
  let perId := (namedPermanent gPer0 "Undying Servo-Smith Test").id
  let perKillId := (handCardNamed gPer0 ⟨0⟩ "Murder Fabricate Test").id
  let gPerCast := mustApply (proposeTargeted gPer0 ⟨0⟩ perKillId (.permanent perId)) ⟨0⟩ .pay
  let gPerReturned := fabStackWaitingTriggers (fabPassAllOnce (fabPassAllOnce gPerCast))
  -- Murder resolved -> Persist triggered -> Persist resolved -> returned with -1/-1 counter + Fabricate 2 on stack
  let perNew := namedPermanent gPerReturned "Undying Servo-Smith Test"
  let gPerDone := fabResolveTopChoice gPerReturned true
  let perFinal := gPerDone.object! perNew.id
  let persistAnnihilateOk :=
    perNew.status.minusOneMinusOne == 1 &&
    perFinal.status.plusOnePlusOne == 1 &&
    perFinal.status.minusOneMinusOne == 0 &&
    gPerDone.power perFinal == 3 &&
    gPerDone.toughness perFinal == 3 &&
    (fabServosOf gPerDone ⟨0⟩).isEmpty
  cantPutOk && abilityLossOk && stealOk && stifleOk && persistAnnihilateOk

/-! ### 4. CR 702.123b Cumulative Multiple Instances -/

#guard
  -- (i) Printed duplicate `Fabricate 1` + `Fabricate 1`: 2 triggers -> can choose counters on both (2),
  -- Servos on both (2), or split (1 counter + 1 Servo)!
  let (gDupStack, dupId) := fabPutToBattlefieldEtbStack fabMain fabDoublePrinted ⟨0⟩
  let gDupBothCnt := Idle.settle (fabResolveOneChoice (fabResolveOneChoice gDupStack true) true) 24
  let gDupBothSrv := Idle.settle (fabResolveOneChoice (fabResolveOneChoice gDupStack false) false) 24
  let gDupSplit := Idle.settle (fabResolveOneChoice (fabResolveOneChoice gDupStack true) false) 24
  let dupOk :=
    gDupStack.stack.size == 2 &&
    (gDupBothCnt.object! dupId).status.plusOnePlusOne == 2 && (fabServosOf gDupBothCnt ⟨0⟩).isEmpty &&
    (gDupBothSrv.object! dupId).status.plusOnePlusOne == 0 && (fabServosOf gDupBothSrv ⟨0⟩).size == 2 &&
    (gDupSplit.object! dupId).status.plusOnePlusOne == 1 && (fabServosOf gDupSplit ⟨0⟩).size == 1
  -- (ii) Mixed `Fabricate 1` + `Fabricate 2`: 2 triggers -> split choices produce either
  -- (1 counter + 2 Servos) or (2 counters + 1 Servo), total 3 counters, or total 3 Servos!
  let (gMixStack, mixId) := fabPutToBattlefieldEtbStack fabMain fabMixedPrinted ⟨0⟩
  let gMixAllCnt := Idle.settle (fabResolveOneChoice (fabResolveOneChoice gMixStack true) true) 24
  let gMixAllSrv := Idle.settle (fabResolveOneChoice (fabResolveOneChoice gMixStack false) false) 24
  let gMixOneWay := Idle.settle (fabResolveOneChoice (fabResolveOneChoice gMixStack true) false) 24
  let mixOk :=
    gMixStack.stack.size == 2 &&
    (gMixAllCnt.object! mixId).status.plusOnePlusOne == 3 && (fabServosOf gMixAllCnt ⟨0⟩).isEmpty &&
    (gMixAllSrv.object! mixId).status.plusOnePlusOne == 0 && (fabServosOf gMixAllSrv ⟨0⟩).size == 3 &&
    ((gMixOneWay.object! mixId).status.plusOnePlusOne + (fabServosOf gMixOneWay ⟨0⟩).size == 3) &&
    (gMixOneWay.object! mixId).status.plusOnePlusOne > 0 &&
    !(fabServosOf gMixOneWay ⟨0⟩).isEmpty
  -- (iii) Printed `Fabricate 1` + static grant `Fabricate 2` -> 2 triggers, *Stifle* counters one
  -- while the other still resolves!
  let gSt0 := addPermanent (fabEveryColor fabMain ⟨1⟩ 4) fabStaticCreatureGrant ⟨0⟩ ⟨0⟩
  let (gStStack, stId) := fabPutToBattlefieldEtbStack gSt0 fabGlintSleeve ⟨0⟩
  let topTrigId := gStStack.stack.back!.objectId
  let gStf0 := addToHand (mustApply gStStack ⟨0⟩ .pass) fabStifle ⟨1⟩
  let stfCardId := (handCardNamed gStf0 ⟨1⟩ "Stifle Fabricate Test").id
  let gStfCast := mustApply (proposeTargeted gStf0 ⟨1⟩ stfCardId (.card topTrigId)) ⟨1⟩ .pay
  let gStfMid := fabPassAllOnce gStfCast -- Stifle resolved -> 1 Fabricate trigger remains
  let gStfDone := fabResolveTopChoice gStfMid true
  let staticPlusStifleOk :=
    gStStack.stack.size == 2 &&
    gStfMid.stack.size == 1 &&
    ((gStfDone.object! stId).status.plusOnePlusOne == 1 ||
     (gStfDone.object! stId).status.plusOnePlusOne == 2) &&
    (fabServosOf gStfDone ⟨0⟩).isEmpty
  dupOk && mixOk && staticPlusStifleOk

/-! ### 5. CR 118.12 / 614.16 / 616.1 Counter & Token Replacement Interactions (incl. Non-Commuting Ordering) -/

#guard
  -- (i) *Doubling Season* alone (CR 118.12 + CR 614.16): putting the N +1/+1 counters is a
  -- resolution-time cost (NOT an effect), so *Doubling Season* does NOT double them (2 counters,
  -- 0 Servos); declining creates Servo tokens as an effect, which *Doubling Season* DOES double (4 Servos)!
  let gDs0 := addPermanent fabMain fabDoublingSeason ⟨0⟩ ⟨0⟩
  let (gDsStack, dsId) := fabPutToBattlefieldEtbStack gDs0 fabWeaponcraft ⟨0⟩
  let gDsAcc := fabResolveTopChoice gDsStack true
  let gDsDec := fabResolveTopChoice gDsStack false
  let doublingSeasonOk :=
    (gDsAcc.object! dsId).status.plusOnePlusOne == 2 &&
    (fabServosOf gDsAcc ⟨0⟩).isEmpty &&
    (gDsDec.object! dsId).status.plusOnePlusOne == 0 &&
    (fabServosOf gDsDec ⟨0⟩).size == 4
  -- (ii) Non-effect-only replacements apply directly to the CR 118.12 counter cost:
  -- *Doc Samson* (+1) -> 3 counters (accept) / 2 Servos (decline);
  -- *Primal Vigor* (×2) -> 4 counters (accept) / 4 Servos (decline)!
  let gDoc0 := addPermanent fabMain fabDocSamson ⟨0⟩ ⟨0⟩
  let (gDocStack, docId) := fabPutToBattlefieldEtbStack gDoc0 fabWeaponcraft ⟨0⟩
  let gDocAcc := fabResolveTopChoice gDocStack true
  let gDocDec := fabResolveTopChoice gDocStack false
  let gPv0 := addPermanent fabMain fabPrimalVigor ⟨0⟩ ⟨0⟩
  let (gPvStack, pvId) := fabPutToBattlefieldEtbStack gPv0 fabWeaponcraft ⟨0⟩
  let gPvAcc := fabResolveTopChoice gPvStack true
  let gPvDec := fabResolveTopChoice gPvStack false
  let nonEffectOnlyOk :=
    (gDocAcc.object! docId).status.plusOnePlusOne == 3 &&
    (fabServosOf gDocAcc ⟨0⟩).isEmpty &&
    (fabServosOf gDocDec ⟨0⟩).size == 2 &&
    (gPvAcc.object! pvId).status.plusOnePlusOne == 4 &&
    (fabServosOf gPvAcc ⟨0⟩).isEmpty &&
    (fabServosOf gPvDec ⟨0⟩).size == 4
  -- (iii) *Doubling Season* + *Doc Samson* (CR 118.12 + CR 614.16 second sentence):
  -- *Doubling Season* is inapplicable to the initial counter cost, so there is NO CR 616.1
  -- ordering choice; *Doc Samson* applies first (2 -> 3), and then CR 614.16's second sentence
  -- makes *Doubling Season* apply to that replacement event (3 -> 6) deterministically (0 Servos)!
  let gDsDoc0 := addPermanent (addPermanent fabMain fabDoublingSeason ⟨0⟩ ⟨0⟩) fabDocSamson ⟨0⟩ ⟨0⟩
  let (gDsDocStack, dsDocId) := fabPutToBattlefieldEtbStack gDsDoc0 fabWeaponcraft ⟨0⟩
  let gDsDocPrompt := fabPassAllOnce gDsDocStack
  let gDsDocAfter := mustApply gDsDocPrompt ⟨0⟩ .accept
  let cr614_16ChainOk :=
    gDsDocAfter.pending == .none &&
    gDsDocAfter.stack.isEmpty &&
    (gDsDocAfter.object! dsDocId).status.plusOnePlusOne == 6 &&
    (fabServosOf gDsDocAfter ⟨0⟩).isEmpty
  -- (iv) Non-commuting CR 616.1 counter replacement ordering (*Primal Vigor* + *Doc Samson*, both
  -- non-effect-only): accepting on Fabricate 2 pauses with `Pending.chooseReplacement` -> order 0
  -- vs. order 1 yields 5 vs. 6 counters (and 0 Servos in both orders per CR 118.12)!
  let gNc0 := addPermanent (addPermanent fabMain fabPrimalVigor ⟨0⟩ ⟨0⟩) fabDocSamson ⟨0⟩ ⟨0⟩
  let (gNcStack, ncId) := fabPutToBattlefieldEtbStack gNc0 fabWeaponcraft ⟨0⟩
  let gNcPrompt := fabPassAllOnce gNcStack
  let gNcRepl := mustApply gNcPrompt ⟨0⟩ .accept
  let nonCommCounterOk :=
    match gNcRepl.pending with
    | .chooseReplacement p choices =>
      choices.size == 2 && p == ⟨0⟩ &&
        let gOrd0 := Idle.settle (mustApply gNcRepl p (.chooseReplacement choices[0]!)) 24
        let gOrd1 := Idle.settle (mustApply gNcRepl p (.chooseReplacement choices[1]!)) 24
        let c0 := (gOrd0.object! ncId).status.plusOnePlusOne
        let c1 := (gOrd1.object! ncId).status.plusOnePlusOne
        ((c0 == 5 && c1 == 6) || (c0 == 6 && c1 == 5)) &&
        (fabServosOf gOrd0 ⟨0⟩).isEmpty && (fabServosOf gOrd1 ⟨0⟩).isEmpty
    | _ => false
  -- (v) Non-commuting CR 616.1 token replacement ordering (*Anointed Procession* + *Peregrin Took*):
  -- declining on Fabricate 1 pauses with `Pending.chooseReplacement` -> order yields (2 Servos + 1 Food)
  -- vs. (2 Servos + 2 Foods)!
  let gTk0 := addPermanent (addPermanent fabMain fabTokenDoubler ⟨0⟩ ⟨0⟩) fabExtraFoodRepl ⟨0⟩ ⟨0⟩
  let (gTkStack, _) := fabPutToBattlefieldEtbStack gTk0 fabGlintSleeve ⟨0⟩
  let gTkPrompt := fabPassAllOnce gTkStack
  let gTkRepl := mustApply gTkPrompt ⟨0⟩ .decline
  let nonCommTokenOk :=
    match gTkRepl.pending with
    | .chooseReplacement p choices =>
      choices.size == 2 && p == ⟨0⟩ &&
        let gOrd0 := Idle.settle (mustApply gTkRepl p (.chooseReplacement choices[0]!)) 24
        let gOrd1 := Idle.settle (mustApply gTkRepl p (.chooseReplacement choices[1]!)) 24
        let f0 := (fabFoodsOf gOrd0 ⟨0⟩).size
        let f1 := (fabFoodsOf gOrd1 ⟨0⟩).size
        (fabServosOf gOrd0 ⟨0⟩).size == 2 && (fabServosOf gOrd1 ⟨0⟩).size == 2 &&
        ((f0 == 1 && f1 == 2) || (f0 == 2 && f1 == 1))
    | _ => false
  -- (vi) *Solemnity* + *Doubling Season*: Fabricate 2 skips unpayable counter-cost choice
  -- (CR 614.17b / 608.2d / 101.2) and *Doubling Season* doubles the resulting Servos to 4!
  let gSd0 := addPermanent (addPermanent fabMain fabSolemnityGlobal ⟨1⟩ ⟨1⟩) fabDoublingSeason ⟨0⟩ ⟨0⟩
  let (gSdStack, sdId) := fabPutToBattlefieldEtbStack gSd0 fabWeaponcraft ⟨0⟩
  let gSdAfter := fabPassAllOnce gSdStack
  let solemnityDoublerOk :=
    gSdAfter.pending == .none &&
    (gSdAfter.object! sdId).status.plusOnePlusOne == 0 &&
    (fabServosOf gSdAfter ⟨0⟩).size == 4
  doublingSeasonOk && nonEffectOnlyOk && cr614_16ChainOk &&
    nonCommCounterOk && nonCommTokenOk && solemnityDoublerOk

/-! ### 6. CR 613 Layers 1a, 3, and 6, Morph Masking (CR 708.2 / 708.8), & Transforming DFCs (CR 712.11a / 712.15) -/

-- 6a. Layer 1a copies (*Clone* CR 707.5, token copy CR 707.2, token-with-fabricate, copy-mod grant)
-- and Layer 3 text-change immunity (CR 612.2 `Servo → Elf` & `white → red`)!
#guard
  -- (i) *Clone* entering as a copy of Weaponcraft Enthusiast triggers Fabricate 2 (CR 707.5)!
  let gCl0 := addToHand (addPermanent (fabEveryColor fabMain ⟨0⟩ 6) fabWeaponcraft ⟨0⟩ ⟨0⟩) fabClone ⟨0⟩
  let origId := (namedPermanent gCl0 "Weaponcraft Enthusiast Test").id
  let cloneCid := (handCardNamed gCl0 ⟨0⟩ "Clone Fabricate Test").id
  let gClCast := mustApply (mustApply gCl0 ⟨0⟩ (.cast cloneCid)) ⟨0⟩ .pay
  let gClChoose := fabPassAllOnce gClCast
  let gClStack : Game :=
    match gClChoose.pending with
    | .chooseReplacement p opts =>
      let copyRid := (opts.find? fun (r : ReplacementId) =>
        r.kind == ReplacementEffectKind.entersAsCopy && r.grantor == some origId).getD opts[0]!
      fabStackWaitingTriggers (mustApply gClChoose p (.chooseReplacement copyRid))
    | _ => fabStackWaitingTriggers gClChoose
  let clonePerm? := gClStack.battlefield.find? fun o => o.id != origId && gClStack.name o == "Weaponcraft Enthusiast Test"
  let gClAcc := fabResolveTopChoice gClStack true
  let gClDec := fabResolveTopChoice gClStack false
  let cloneOk :=
    match clonePerm? with
    | some cl =>
      gClStack.stack.size == 1 &&
      (gClAcc.object! cl.id).status.plusOnePlusOne == 2 &&
      (fabServosOf gClDec ⟨0⟩).size == 2
    | none => false
  -- (ii) Token copy of a Fabricate creature (CR 707.2) triggers Fabricate 2!
  let gTc0 := addPermanent fabMain fabWeaponcraft ⟨0⟩ ⟨0⟩
  let tcSrcId := (namedPermanent gTc0 "Weaponcraft Enthusiast Test").id
  let gTc1 := gTc0.applyAbilityEffect ⟨0⟩
    { body := .create (.tokens .you (.const 1) (.copyOf (.inZones .battlefield (.sameAs .this)) #[]) {}) }
    #[] (some tcSrcId)
  let gTcStack := fabStackWaitingTriggers (gTc1.receivePriority gTc1.activePlayer)
  let tcTok? := gTcStack.battlefield.find? fun o => o.id != tcSrcId && o.printed.isToken
  let gTcAcc := fabResolveTopChoice gTcStack true
  let tokenCopyOk :=
    match tcTok? with
    | some tk => gTcStack.stack.size == 1 && (gTcAcc.object! tk.id).status.plusOnePlusOne == 2
    | none => false
  -- (iii) `Create a 2/2 white Dwarf creature token with fabricate 2.` and
  -- `Create a token that's a copy of target creature you control, except it has fabricate 2.`
  -- both trigger Fabricate 2!
  let gFt0 := addToHand (fabEveryColor fabMain ⟨0⟩ 6) fabTokenWithFabricate ⟨0⟩
  let ftCid := (handCardNamed gFt0 ⟨0⟩ "Summon Artificer Test").id
  let gFtStack := fabCastToEtbStack gFt0 ⟨0⟩ ftCid
  let ftTok? := gFtStack.battlefield.find? fun o => o.printed.isToken && gFtStack.hasSubtype o .dwarf
  let gFtAcc := fabResolveTopChoice gFtStack true
  let gFtDec := fabResolveTopChoice gFtStack false
  let tokenGrantOk :=
    match ftTok? with
    | some tk =>
      gFtStack.stack.size == 1 &&
      (gFtAcc.object! tk.id).status.plusOnePlusOne == 2 &&
      (fabServosOf gFtDec ⟨0⟩).size == 2
    | none => false
  let gCm0 := addToHand (addPermanent (fabEveryColor fabMain ⟨0⟩ 6) fabVanillaBear ⟨0⟩ ⟨0⟩)
    fabCopyModWithFabricate ⟨0⟩
  let bearId := (namedPermanent gCm0 "Foundry Bear Test").id
  let cmCid := (handCardNamed gCm0 ⟨0⟩ "Mirror Artificer Test").id
  let gCmCast := mustApply (proposeTargeted gCm0 ⟨0⟩ cmCid (.permanent bearId)) ⟨0⟩ .pay
  let gCmStack := fabStackWaitingTriggers (fabPassAllOnce gCmCast)
  let cmTok? := gCmStack.battlefield.find? fun o => o.id != bearId && o.printed.isToken
  let gCmAcc := fabResolveTopChoice gCmStack true
  let copyModOk :=
    match cmTok? with
    | some tk => gCmStack.stack.size == 1 && (gCmAcc.object! tk.id).status.plusOnePlusOne == 2
    | none => false
  -- (iv) Layer 3 text-change immunity (CR 612.2): replacing `Servo → Elf` and `white → red`
  -- does NOT alter Fabricate's 1/1 colorless Servo artifact creature tokens!
  let (gTextStack, textId) := fabPutToBattlefieldEtbStack fabMain fabWeaponcraft ⟨0⟩
  let gTextMid := (gTextStack.createEffect
    (.layered (.objects #[textId]) (.text (.replaceCreatureType .servo .elf)) .untilEndOfTurn)).createEffect
    (.layered (.objects #[textId]) (.text (.replaceColorWord .white .red)) .untilEndOfTurn)
  let gTextDone := fabResolveTopChoice gTextMid false
  let textChangeOk :=
    let srvs := fabServosOf gTextDone ⟨0⟩
    srvs.size == 2 && srvs.all fun s =>
      gTextDone.hasSubtype s .servo && !gTextDone.hasSubtype s .elf &&
      gTextDone.colors s == ColorSet.empty && gTextDone.isArtifact s
  cloneOk && tokenCopyOk && tokenGrantOk && copyModOk && textChangeOk

-- 6b. Layer 6 grants: Emblem, `Max speed —` (incl. CR 702.178b non-battlefield guard),
-- `Solved —`, `∞ —`, and `Backup 1` (CR 702.165)!
#guard
  -- (i) Emblem granting `Creatures you control have fabricate 2.` triggers on vanilla creature ETB!
  let emblemDef : CardDef := {
    name := "Fabricate Emblem"
    types := #[]
    staticAbilities := fabStaticCreatureGrant.staticAbilities
  }
  let gEmb0 := fabMain.createCommandObject ⟨0⟩ emblemDef
  let (gEmbStack, embBearId) := fabPutToBattlefieldEtbStack gEmb0 fabVanillaBear ⟨0⟩
  let gEmbAcc := fabResolveTopChoice gEmbStack true
  let emblemOk :=
    gEmbStack.stack.size == 1 && (gEmbAcc.object! embBearId).status.plusOnePlusOne == 2
  -- (ii) `Max speed — Fabricate 2`: does NOT trigger at speed 3, DOES trigger at speed 4,
  -- and does NOT grant Fabricate in hand (CR 702.178b)!
  let gSp3 := fabMain.record (GameEvent.speedSet fabMain.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gSp4 := fabMain.record (GameEvent.speedSet fabMain.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let (gMs3Stack, _) := fabPutToBattlefieldEtbStack gSp3 fabMaxSpeedCreature ⟨0⟩
  let (gMs4Stack, ms4Id) := fabPutToBattlefieldEtbStack gSp4 fabMaxSpeedCreature ⟨0⟩
  let gMs4Acc := fabResolveTopChoice gMs4Stack true
  let gMsHand := addToHand gSp4 fabMaxSpeedCreature ⟨0⟩
  let msHandObj := handCardNamed gMsHand ⟨0⟩ "Aether Racer Test"
  let maxSpeedOk :=
    gMs3Stack.stack.isEmpty &&
    gMs4Stack.stack.size == 1 &&
    (gMs4Acc.object! ms4Id).status.plusOnePlusOne == 2 &&
    !(gMsHand.effectiveKeywords msHandObj).any (·.matchesTag (.param (.counted .fabricate)))
  -- (iii) `Solved — Creatures you control have fabricate 2.`: inactive before solved, active once solved!
  let gSol0 := addPermanent fabMain fabSolvedCase ⟨0⟩ ⟨0⟩
  let solCaseId := (namedPermanent gSol0 "Case of the Fair Foundry Test").id
  let (gSolUnsolvedStack, _) := fabPutToBattlefieldEtbStack gSol0 fabVanillaBear ⟨0⟩
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩
    { body := .permanent (.setDesignation .this .solved true) } #[] (some solCaseId)
  let (gSolSolvedStack, solBearId) := fabPutToBattlefieldEtbStack gSol1 fabVanillaBear ⟨0⟩
  let gSolSolvedAcc := fabResolveTopChoice gSolSolvedStack true
  let solvedOk :=
    gSolUnsolvedStack.stack.isEmpty &&
    gSolSolvedStack.stack.size == 1 &&
    (gSolSolvedAcc.object! solBearId).status.plusOnePlusOne == 2
  -- (iv) `∞ — Fabricate 2`: unharnessed lacks Fabricate, harnessed has Fabricate 2!
  let gInf0 := addPermanent fabMain fabInfinityCreature ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Inventor Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩
    { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    !(gInf0.effectiveKeywords (gInf0.object! infId)).any (·.matchesTag (.param (.counted .fabricate))) &&
    (gInf1.effectiveKeywords (gInf1.object! infId)).contains (.counted .fabricate 2)
  -- (v) `Backup 1` + `Fabricate 2`: grants `Fabricate 2` keyword to target creature until EOT
  -- (while its own Fabricate 2 also resolves)!
  let gBk0 := addPermanent (addToHand (fabEveryColor fabMain ⟨0⟩ 6) fabBackupCreature ⟨0⟩)
    fabVanillaBear ⟨0⟩ ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Foundry Bear Test").id
  let bkCardId := (handCardNamed gBk0 ⟨0⟩ "Guild Mentor Test").id
  let gBkCast := mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let gBkEtb := fabStackWaitingTriggers (mustApply (mustApply gBkCast ⟨0⟩ .pass) ⟨1⟩ .pass)
  let gBkTargeted :=
    match gBkEtb.pending with
    | .chooseTargets p => fabStackWaitingTriggers (mustApply gBkEtb p (.target (.permanent bkBearId)))
    | _ => gBkEtb
  let gBkDone := Idle.settle gBkTargeted 30
  let backupOk :=
    (gBkDone.effectiveKeywords (gBkDone.object! bkBearId)).contains (.counted .fabricate 2) &&
    (gBkDone.object! bkBearId).status.plusOnePlusOne == 1
  emblemOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 6c. Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps,
-- CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies, `"with"`/`"without fabricate"` predicates,
-- Morph masking (CR 708.2 / 708.8), and transforming DFCs (CR 712.11a / 712.15)!
#guard
  -- (i) Entering under `Creatures lose all abilities` or `Creatures lose fabricate 2` suppresses ETB!
  let (gNoAllStack, _) := fabPutToBattlefieldEtbStack
    (addPermanent fabMain fabStaticLoseAllCreatures ⟨0⟩ ⟨0⟩) fabWeaponcraft ⟨0⟩
  let (gNoFab2Stack, _) := fabPutToBattlefieldEtbStack
    (addPermanent fabMain fabStaticLoseFabricate2 ⟨0⟩ ⟨0⟩) fabWeaponcraft ⟨0⟩
  -- Selective `Creatures lose fabricate 2` removes Fabricate 2 while preserving Fabricate 1!
  let (gSelStack, selId) := fabPutToBattlefieldEtbStack
    (addPermanent fabMain fabStaticLoseFabricate2 ⟨0⟩ ⟨0⟩) fabMixedPrinted ⟨0⟩
  let gSelAcc := fabResolveTopChoice gSelStack true
  let removalsOk :=
    gNoAllStack.stack.isEmpty &&
    gNoFab2Stack.stack.isEmpty &&
    gSelStack.stack.size == 1 &&
    (gSelAcc.object! selId).status.plusOnePlusOne == 1
  -- (ii) CR 613.7a timestamps: lose Fabricate 2 THEN grant Fabricate 2 -> triggers;
  -- grant Fabricate 2 THEN lose Fabricate 2 -> does NOT trigger!
  let gTsA := addPermanent (addPermanent fabMain fabStaticLoseFabricate2 ⟨0⟩ ⟨0⟩) fabStaticCreatureGrant ⟨0⟩ ⟨0⟩
  let (gTsAStack, _) := fabPutToBattlefieldEtbStack gTsA fabVanillaBear ⟨0⟩
  let gTsB := addPermanent (addPermanent fabMain fabStaticCreatureGrant ⟨0⟩ ⟨0⟩) fabStaticLoseFabricate2 ⟨0⟩ ⟨0⟩
  let (gTsBStack, _) := fabPutToBattlefieldEtbStack gTsB fabVanillaBear ⟨0⟩
  let timestampsOk := gTsAStack.stack.size == 1 && gTsBStack.stack.isEmpty
  -- (iii) CR 101.2 `cantHaveKeywords`: suppresses opponent's Fabricate 1 (printed & later-granted),
  -- while preserving Fabricate 2 on `fabMixedPrinted`!
  let gCh0 := addPermanent (addPermanent fabMain fabCantHaveFabricate1 ⟨1⟩ ⟨1⟩) fabStaticGrant1 ⟨0⟩ ⟨0⟩
  let (gChStack, chId) := fabPutToBattlefieldEtbStack gCh0 fabMixedPrinted ⟨0⟩
  let gChAcc := fabResolveTopChoice gChStack true
  let cantHaveOk :=
    gChStack.stack.size == 1 && (gChAcc.object! chId).status.plusOnePlusOne == 2
  -- (iv) CR 613.8 Layer 6 dependency: `Creatures with fabricate have lifelink.` sees
  -- `Creatures you control have fabricate 2.` regardless of entry order!
  let gDepA := addPermanent (addPermanent (addPermanent fabMain fabPredDepLifelink ⟨0⟩ ⟨0⟩)
    fabStaticCreatureGrant ⟨0⟩ ⟨0⟩) fabVanillaBear ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent (addPermanent fabMain fabStaticCreatureGrant ⟨0⟩ ⟨0⟩)
    fabPredDepLifelink ⟨0⟩ ⟨0⟩) fabVanillaBear ⟨0⟩ ⟨0⟩
  let depOk :=
    gDepA.hasLifelink (namedPermanent gDepA "Foundry Bear Test") &&
    gDepB.hasLifelink (namedPermanent gDepB "Foundry Bear Test")
  -- (v) `"with fabricate"` / `"without fabricate"` predicates on battlefield (incl. `Fabricate 0`)
  -- + selective `loseKeywords` spell + graveyard `hasKeyword` check!
  let gPred0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent
    (fabEveryColor fabMain ⟨0⟩ 6) fabPredBuff ⟨0⟩ ⟨0⟩) fabWithoutCantBlock ⟨0⟩ ⟨0⟩)
    fabWeaponcraft ⟨1⟩ ⟨1⟩) fabZeroCreature ⟨1⟩ ⟨1⟩) fabVanillaBear ⟨1⟩ ⟨1⟩
  let predW := namedPermanent gPred0 "Weaponcraft Enthusiast Test"
  let predZ := namedPermanent gPred0 "Zero Blueprint Test"
  let predB := namedPermanent gPred0 "Foundry Bear Test"
  let predBeforeOk :=
    gPred0.power predW == 1 && gPred0.toughness predW == 2 &&
    gPred0.power predZ == 3 && gPred0.toughness predZ == 3 &&
    gPred0.power predB == 2 &&
    gPred0.mayDeclareAsBlocker predW &&
    gPred0.mayDeclareAsBlocker predZ &&
    !gPred0.mayDeclareAsBlocker predB
  let gPredHand := addToHand gPred0 fabLoseFabricate2Spell ⟨0⟩
  let revId := (handCardNamed gPredHand ⟨0⟩ "Revoke Blueprint Test").id
  let gPredAfter := Idle.settle (mustApply (proposeTargeted gPredHand ⟨0⟩ revId (.permanent predW.id)) ⟨0⟩ .pay) 20
  let predAfterOk :=
    gPredAfter.power (gPredAfter.object! predW.id) == 0 &&
    !gPredAfter.mayDeclareAsBlocker (gPredAfter.object! predW.id)
  let gGy := addToGraveyard fabMain fabWeaponcraft ⟨0⟩
  let gyObj := gGy.object! (gGy.player ⟨0⟩).graveyard[0]!
  let gyPredOk := (gGy.effectiveKeywords gyObj).any (·.matchesTag (.param (.counted .fabricate)))
  -- (vi) Face-down Morph masking (CR 708.2 / 702.37a / 708.8 / 116.2b):
  -- casting face-down for {3} does NOT trigger Fabricate; turning face-up for {1} does NOT trigger either!
  let gM0 := addToHand (fabEveryColor fabMain ⟨0⟩ 8) fabMorphCreature ⟨0⟩
  let mCid := (handCardNamed gM0 ⟨0⟩ "Hidden Artificer Test").id
  let gMCast := mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gMRes := fabStackWaitingTriggers (mustApply (mustApply gMCast ⟨0⟩ .pass) ⟨1⟩ .pass)
  let mPerm? := gMRes.battlefield.find? (fun o => o.status.faceDown && gMRes.controlledBy o ⟨0⟩)
  let morphOk :=
    gMRes.stack.isEmpty && (fabServosOf gMRes ⟨0⟩).isEmpty &&
    match mPerm? with
    | some mp =>
      let gUp := Idle.settle (mustApply (mustApply gMRes ⟨0⟩ (.activate mp.id 0)) ⟨0⟩ .pay) 20
      !(gUp.object! mp.id).status.faceDown &&
      (gUp.effectiveKeywords (gUp.object! mp.id)).contains (.counted .fabricate 2) &&
      (gUp.object! mp.id).status.plusOnePlusOne == 0 &&
      (fabServosOf gUp ⟨0⟩).isEmpty
    | none => false
  -- (vii) Transforming DFC (CR 712.11a / 712.15): entering front-face-up does NOT trigger back-face
  -- Fabricate 2; transforming in-place (CR 712.15) does NOT enter the battlefield so does NOT trigger;
  -- entering already transformed (CR 712.11a) DOES trigger back-face Fabricate 2!
  let (gDfcFront, dfcFrontId) := fabPutToBattlefieldEtbStack fabMain fabDfcBackFabricate ⟨0⟩
  let gDfcXform := fabStackWaitingTriggers (gDfcFront.applyAbilityEffect ⟨0⟩
    { body := .permanent (.transform .this) } #[] (some dfcFrontId))
  let gDfcBack0 := addToGraveyard fabMain fabDfcBackFabricate ⟨0⟩
  let dfcBackCid := (namedGraveyardCard gDfcBack0 ⟨0⟩ "Novice Tinker Test").id
  let (gDfcBack1, dfcBackId) := gDfcBack0.move dfcBackCid .battlefield (some ⟨0⟩) (nightBack := true)
  let gDfcBackStack := fabStackWaitingTriggers (gDfcBack1.receivePriority gDfcBack1.activePlayer)
  let gDfcBackAcc := fabResolveTopChoice gDfcBackStack true
  let dfcOk :=
    gDfcFront.stack.isEmpty &&
    (gDfcXform.object! dfcFrontId).status.transformed &&
    gDfcXform.stack.isEmpty &&
    gDfcBackStack.name (gDfcBackStack.object! dfcBackId) == "Master Servo-Maker Test" &&
    gDfcBackStack.stack.size == 1 &&
    (gDfcBackAcc.object! dfcBackId).status.plusOnePlusOne == 2
  removalsOk && timestampsOk && cantHaveOk && depOk &&
    predBeforeOk && predAfterOk && gyPredOk && morphOk && dfcOk

/-! ### 7. CR 603.2d Trigger Doubling & Suppression, Multiplayer (3-Player FFA & 2HG), & Replay Determinism -/

#guard
  -- (i) *Panharmonicon* doubles Fabricate 2 (2 triggers -> can choose counters on one and Servos on the other)!
  let gPan0 := addPermanent fabMain fabPanharmonicon ⟨0⟩ ⟨0⟩
  let (gPanStack, panId) := fabPutToBattlefieldEtbStack gPan0 fabWeaponcraft ⟨0⟩
  let gPanSplit := Idle.settle (fabResolveOneChoice (fabResolveOneChoice gPanStack true) false) 24
  let panharmoniconOk :=
    gPanStack.stack.size == 2 &&
    (gPanSplit.object! panId).status.plusOnePlusOne == 2 &&
    (fabServosOf gPanSplit ⟨0⟩).size == 2
  -- (ii) Attack-trigger-only and dies-trigger-only doublers do NOT double Fabricate!
  let gAtk0 := addPermanent fabMain fabAttackDoubler ⟨0⟩ ⟨0⟩
  let (gAtkStack, _) := fabPutToBattlefieldEtbStack gAtk0 fabWeaponcraft ⟨0⟩
  let gDies0 := addPermanent fabMain fabDiesDoubler ⟨0⟩ ⟨0⟩
  let (gDiesStack, _) := fabPutToBattlefieldEtbStack gDies0 fabWeaponcraft ⟨0⟩
  let nonEtbDoublersOk := gAtkStack.stack.size == 1 && gDiesStack.stack.size == 1
  -- (iii) Artifact-and-creature ETB suppressor suppresses Fabricate on entering creatures/artifacts!
  let gSup0 := addPermanent fabMain fabEtbSuppressor ⟨1⟩ ⟨1⟩
  let (gSupCrStack, _) := fabPutToBattlefieldEtbStack gSup0 fabWeaponcraft ⟨0⟩
  let (gSupArtStack, _) := fabPutToBattlefieldEtbStack gSup0 fabNoncreatureArtifact ⟨0⟩
  let etbSuppressOk := gSupCrStack.stack.isEmpty && gSupArtStack.stack.isEmpty
  -- (iv) 3-player FFA: permanent entering under nonactive player `opp3A` triggers under `opp3A`;
  -- declining creates Servos for `opp3A`; conceding with trigger on stack removes trigger (CR 800.4a)!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opp3A := (g3p0.livingOpponents ap3)[0]!.id
  let (g3pStack, perm3Id) := fabPutToBattlefieldEtbStack g3p0 fabWeaponcraft opp3A
  let g3pAcc := fabResolveTopChoice g3pStack true
  let g3pDec := fabResolveTopChoice g3pStack false
  let g3pConcede := Idle.settle (mustApply g3pStack opp3A .concede) 24
  let threePlayerOk :=
    (g3pAcc.object! perm3Id).status.plusOnePlusOne == 2 &&
    (fabServosOf g3pAcc ap3).isEmpty && (fabServosOf g3pAcc opp3A).isEmpty &&
    (fabServosOf g3pDec opp3A).size == 2 && (fabServosOf g3pDec ap3).isEmpty &&
    !g3pConcede.over && !g3pConcede.stillInGame opp3A &&
    (fabServosOf g3pConcede opp3A).isEmpty && (fabServosOf g3pConcede ap3).isEmpty
  -- (v) Two-Headed Giant (CR 810.5): per-head control isolation — teammate's *Doubling Season*
  -- and *Doc Samson* do NOT boost P0's Fabricate counters or Servos, and P0's Servos enter under
  -- P0 (not teammate)!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let g2hDs := addPermanent (addPermanent g2h0 fabDoublingSeason mate mate) fabDocSamson mate mate
  let (g2hStack, perm2hId) := fabPutToBattlefieldEtbStack g2hDs fabWeaponcraft p0
  let g2hAcc := fabResolveTopChoice g2hStack true
  let g2hDec := fabResolveTopChoice g2hStack false
  let twoHgOk :=
    (g2hAcc.object! perm2hId).status.plusOnePlusOne == 2 &&
    (fabServosOf g2hDec p0).size == 2 &&
    (fabServosOf g2hDec mate).isEmpty
  -- (vi) `Game.replayEvents` determinism across cast + Fabricate + interactive counter-replacement
  -- ordering (*Primal Vigor* + *Doc Samson*), CR 614.16 second-sentence chain (*Doubling Season*
  -- + *Doc Samson*), AND decline-to-Servos path!
  let gRep0 := addToHand (addPermanent (addPermanent (fabEveryColor fabMain ⟨0⟩ 6)
    fabPrimalVigor ⟨0⟩ ⟨0⟩) fabDocSamson ⟨0⟩ ⟨0⟩) fabWeaponcraft ⟨0⟩
  let repCid := (handCardNamed gRep0 ⟨0⟩ "Weaponcraft Enthusiast Test").id
  let gRepStack := fabCastToEtbStack gRep0 ⟨0⟩ repCid
  let gRepPrompt := fabPassAllOnce gRepStack
  let gRepRepl := mustApply gRepPrompt ⟨0⟩ .accept
  let replayAccOk :=
    match gRepRepl.pending with
    | .chooseReplacement p choices =>
      let gEnd := Idle.settle (mustApply gRepRepl p (.chooseReplacement choices[0]!)) 24
      let replayed := Game.replayEvents gEnd.events
      replayed == gEnd &&
      ((namedPermanent replayed "Weaponcraft Enthusiast Test").status.plusOnePlusOne == 5 ||
       (namedPermanent replayed "Weaponcraft Enthusiast Test").status.plusOnePlusOne == 6)
    | _ => false
  let gRepDecEnd := Idle.settle (mustApply gRepPrompt ⟨0⟩ .decline) 24
  let replayedDec := Game.replayEvents gRepDecEnd.events
  let replayDecOk :=
    replayedDec == gRepDecEnd &&
    (fabServosOf replayedDec ⟨0⟩).size == 4
  let gRepDs0 := addToHand (addPermanent (addPermanent (fabEveryColor fabMain ⟨0⟩ 6)
    fabDoublingSeason ⟨0⟩ ⟨0⟩) fabDocSamson ⟨0⟩ ⟨0⟩) fabWeaponcraft ⟨0⟩
  let repDsCid := (handCardNamed gRepDs0 ⟨0⟩ "Weaponcraft Enthusiast Test").id
  let gRepDsPrompt := fabPassAllOnce (fabCastToEtbStack gRepDs0 ⟨0⟩ repDsCid)
  let gRepDsEnd := Idle.settle (mustApply gRepDsPrompt ⟨0⟩ .accept) 24
  let replayedDs := Game.replayEvents gRepDsEnd.events
  let replayDsChainOk :=
    replayedDs == gRepDsEnd &&
    (namedPermanent replayedDs "Weaponcraft Enthusiast Test").status.plusOnePlusOne == 6 &&
    (fabServosOf replayedDs ⟨0⟩).isEmpty
  panharmoniconOk && nonEtbDoublersOk && etbSuppressOk &&
    threePlayerOk && twoHgOk && replayAccOk && replayDecOk && replayDsChainOk

end Mtg.Engine.Tests.Fabricate
end
