import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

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

namespace Mtg.Engine.Tests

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
    (KeywordAbility.counted .rampage 2).displayOrder == 114 &&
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

end Mtg.Engine.Tests
