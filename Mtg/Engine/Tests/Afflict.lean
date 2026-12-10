import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Afflict (CR 702.130)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.130 (`702.130a–b`):
- Parser, AST, `CountedKeyword.afflict`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `HasTextChange` identity,
  negative bare/invalid parse guards, and `renderFullOracle` structural `BEq CardDef`
  round-trips across standalone, inline, duplicate, static/tribal/temporary/mass grant,
  Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup,
  keyword-predicate (`with` / `without afflict`), `loseKeywords`, and `cantHaveKeywords`
  Oracle forms
- CR 702.130a core "becomes blocked" semantics: blocked attacker triggers in Declare
  Blockers step (CR 509.1h / 509.3c) via the stack with priority before life loss,
  causing defending player to lose `N` life before combat damage; multi-blocked attacker
  triggers only ONCE per combat (CR 509.3c); lethal Afflict kill ends the game via
  CR 704.5a SBA during Declare Blockers before combat damage; non-trigger guards for
  unblocked attacker, blocking creature with Afflict (contrast with Bushido), Sneak
  entering attacking after blockers are declared (CR 508.4 / 702.190), and non-attacking
  creature
- Loss-of-life vs. damage & targeting distinctions (CR 119.3 / 119.8 / 120.3):
  bypasses damage prevention (`Prevent all damage that would be dealt to you this turn`);
  does NOT trigger Lifelink or deal Infect poison counters; does NOT target defending
  player (bypasses player Hexproof); honors `"You can't lose life"` (CR 119.8) and
  `"Your life total can't change"`; doubles under life-loss replacement effects (CR 614);
  emits a life-loss event triggering `"Whenever an opponent loses life"` (while `Afflict 0`
  still triggers onto the stack, resolving with 0 life lost and emitting no life-loss event)
- Special combat paths: attacking a planeswalker (planeswalker's controller loses `N`
  life per CR 506.2 / 508.5 while the planeswalker remains in combat, whereas destroying
  the planeswalker while the attacker stays in combat leaves no defending player per
  CR 506.4c / 508.5 so Afflict causes no life loss; unblocked planeswalker attacks do not
  trigger), Myriad entering attacking before Declare Blockers (CR 508.4 / 509.3c),
  Trample + Afflict, First strike / Double strike timing, 0-power blocked attacker,
  multiple combat phases in one turn, and crewed Vehicles
- Mid-stack resolution & CR 506.4c / 508.5 defending-player handling: blocker destroyed
  before resolution, attacker loses all abilities after triggering (CR 113.7a), attacker
  destroyed / bounced / blinked (CR 400.7), plus 3-player FFA CR 508.5 preservation when
  the attacker is removed from combat, phased out (CR 702.26b), or stolen (including by
  the defending player) while attacking a player or live planeswalker (including when the
  planeswalker is destroyed only AFTER the attacker was removed from combat — defending
  player still loses `N` life, bystander opponent stays at 20), contrasted with destroying
  the planeswalker BEFORE removing the attacker (CR 506.4c already ended that attack -> no
  defending player -> no life loss) and CR 800.4a departed defending player (no life loss,
  no bleed onto bystander opponent)
- CR 702.130b cumulative multiple instances (printed duplicate `Afflict 1, afflict 1`,
  mixed `Afflict 1, afflict 2` prompting CR 603.3b trigger ordering, *Stifle* countering
  one trigger while the other resolves, two global Afflict lords stacking, printed +
  global lord + Equipment stacking, and double-cast temporary grant with CR 514.2 cleanup
  expiry)
- CR 613 Layers 1a, 3, and 6: clones/copies (CR 707.2), Layer 3 text-change immunity
  (CR 612.2), Layer 6 grants (global lord, tribal lord, Aura, Emblem, token,
  `Max speed —` incl. CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup),
  Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps,
  CR 101.2 `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, and keyword predicates
  (`with` / `without afflict` on battlefield & graveyard)
- Face-down Morph masking (CR 708.2a: hidden face down, turning face up before vs. after
  blockers are declared, and Layer 6 grant while face down)
- CR 603.2d trigger doubling (permanent trigger doubler doubles Afflict; attack-trigger-only
  doubler does NOT double Afflict per CR 509.3c), 3-player FFA multiplayer, Two-Headed
  Giant joint blocking, shared team life total, and team life-loss prohibition
  (CR 810.7 / 805.10b,d,e / 810.9a,h), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def afMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def afEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def afRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def afLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

private def afPoison (g : Game) (p : PlayerId) : Nat :=
  (g.player p).poison

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def afStackWaitingTriggers (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack _ => go (applyIdle g) n
      | _ => g
  go g 16

/-- Advance from precombat main into declare blockers with `attackerIds` attacking `defender`
(or `pwId?` if attacking a planeswalker). -/
private def afAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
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
private def afDeclareBlockersToStack (g : Game) (blocks : Array (ObjectId × ObjectId)) : Game :=
  let bp := g.currentBlockersPlayer
  afStackWaitingTriggers (mustApply g bp (.declareBlockers blocks))

/-- Advance to the next `Step.precombatMain` of `p`. -/
private def afNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def afIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def afIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.130a–b) -/

private def afEternal2 : CardDef :=
  fromOracle [
    "Khenra Eternal Afflict Test", "{1}{B}", "Creature — Zombie Jackal Warrior", "2/2",
    "Afflict 2 (Whenever this creature becomes blocked, defending player loses 2 life.)"
  ]

private def afRedEternal3 : CardDef :=
  fromOracle [
    "Neheb Eternal Afflict Test", "{3}{R}{R}", "Creature — Zombie Minotaur Warrior", "4/6",
    "Afflict 3 (Whenever this creature becomes blocked, defending player loses 3 life.)"
  ]

private def afHasteAfflict1 : CardDef :=
  fromOracle [
    "Hasty Eternal Afflict Test", "{2}{R}", "Creature — Zombie Warrior", "2/2",
    "Haste, afflict 1"
  ]

private def afZeroPower : CardDef :=
  fromOracle [
    "Hollow Eternal Afflict Test", "{1}{B}", "Creature — Zombie", "0/3",
    "Afflict 2"
  ]

private def afZeroAfflict : CardDef :=
  fromOracle [
    "Merciful Eternal Afflict Test", "{1}{B}", "Creature — Zombie Warrior", "2/2",
    "Afflict 0"
  ]

private def afDoubleSame : CardDef :=
  fromOracle [
    "Twin-Curse Eternal Afflict Test", "{2}{B}", "Creature — Zombie Warrior", "2/2",
    "Afflict 1, afflict 1"
  ]

private def afDoubleMixed : CardDef :=
  fromOracle [
    "Dread-Curse Eternal Afflict Test", "{3}{B}", "Creature — Zombie Warrior", "2/2",
    "Afflict 1, afflict 2"
  ]

private def afFirstStriker : CardDef :=
  fromOracle [
    "Swift Eternal Afflict Test", "{2}{R}", "Creature — Zombie Warrior", "2/2",
    "First strike, afflict 2"
  ]

private def afDoubleStriker : CardDef :=
  fromOracle [
    "Twin-Strike Eternal Afflict Test", "{3}{R}", "Creature — Zombie Warrior", "1/2",
    "Double strike, afflict 2"
  ]

private def afTrampler : CardDef :=
  fromOracle [
    "Trampling Eternal Afflict Test", "{3}{G}", "Creature — Zombie Beast", "4/4",
    "Trample, afflict 2"
  ]

private def afLifelinker : CardDef :=
  fromOracle [
    "Sanguine Eternal Afflict Test", "{2}{B}", "Creature — Zombie Vampire", "2/2",
    "Lifelink, afflict 2"
  ]

private def afInfecter : CardDef :=
  fromOracle [
    "Blighted Eternal Afflict Test", "{2}{B}", "Creature — Phyrexian Zombie", "1/2",
    "Infect, afflict 2"
  ]

private def afMyriadAfflict : CardDef :=
  fromOracle [
    "Legion Eternal Afflict Test", "{3}{B}", "Creature — Zombie Warrior", "2/2",
    "Myriad, afflict 2"
  ]

private def afSneakAfflict : CardDef :=
  fromOracle [
    "Ambush Eternal Afflict Test", "{3}{B}", "Creature — Zombie Ninja", "2/2",
    "Afflict 2",
    "Sneak {1}{B}"
  ]

private def afMorphEternal : CardDef :=
  fromOracle [
    "Masked Eternal Afflict Test", "{2}{B}", "Creature — Zombie Warrior", "2/2",
    "Afflict 2",
    "Morph {1}{B}"
  ]

private def afVanilla11 : CardDef :=
  fromOracle [
    "Vanilla Footman Afflict Test", "{W}", "Creature — Human Soldier", "1/1"
  ]

private def afVanilla22 : CardDef :=
  fromOracle [
    "Vanilla Bear Afflict Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def afVanilla22B : CardDef :=
  fromOracle [
    "Vanilla Bear B Afflict Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def afVanillaZombie : CardDef :=
  fromOracle [
    "Walking Corpse Afflict Test", "{1}{B}", "Creature — Zombie", "2/2"
  ]

private def afWall05 : CardDef :=
  fromOracle [
    "Stone Wall Afflict Test", "{1}{W}", "Creature — Wall", "0/5",
    "Defender"
  ]

private def afGlobalLord : CardDef :=
  fromOracle [
    "Afflict Warlord Test", "{2}{B}", "Creature — Zombie Warrior", "2/2",
    "Creatures you control have afflict 1."
  ]

private def afTribalLord : CardDef :=
  fromOracle [
    "Eternal Chieftain Afflict Test", "{2}{B}", "Creature — Zombie", "2/2",
    "Other Zombies you control have afflict 2."
  ]

private def afGrantSpell : CardDef :=
  fromOracle [
    "Curse of Affliction Test", "{B}", "Instant",
    "Target creature gains afflict 2 until end of turn."
  ]

private def afMassGrantSpell : CardDef :=
  fromOracle [
    "Mass Affliction Test", "{1}{B}", "Instant",
    "Creatures you control gain afflict 1 until end of turn."
  ]

private def afEquipment : CardDef :=
  fromOracle [
    "Blade of Affliction Test", "{2}", "Artifact — Equipment",
    "Equipped creature has afflict 2.",
    "Equip {1}"
  ]

private def afAura : CardDef :=
  fromOracle [
    "Aura of Affliction Test", "{1}{B}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has afflict 2."
  ]

private def afTokenMaker : CardDef :=
  fromOracle [
    "Raise Afflicted Test", "{1}{B}", "Sorcery",
    "Create a 2/2 black Zombie creature token with haste and afflict 2."
  ]

private def afMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Eternal Afflict Test", "{2}{B}", "Creature — Zombie Warrior", "2/2",
    "Max speed — Afflict 2"
  ]

private def afSolvedCase : CardDef :=
  fromOracle [
    "Case of the Afflicted Test", "{1}{B}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have afflict 1."
  ]

private def afInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Eternal Afflict Test", "{2}{B}", "Artifact Creature — Construct Zombie", "2/2",
    "{1}: Harness Harnessed Eternal Afflict Test.",
    "∞ — Afflict 2"
  ]

private def afBackupCard : CardDef :=
  fromOracle [
    "Afflict Instructor Test", "{3}{B}", "Creature — Zombie Warrior", "2/2",
    "Backup 1",
    "Afflict 2"
  ]

private def afPredicateBuff : CardDef :=
  fromOracle [
    "Afflict Banner Test", "{2}{B}", "Enchantment",
    "Creatures with afflict get +1/+1."
  ]

private def afPredicateDepMenace : CardDef :=
  fromOracle [
    "Afflict Discipline Test", "{2}{B}", "Enchantment",
    "Creatures with afflict have menace."
  ]

private def afWithoutCantBlock : CardDef :=
  fromOracle [
    "Afflict Arena Test", "{2}{B}", "Enchantment",
    "Creatures without afflict can't block."
  ]

private def afLoseAfflict2 : CardDef :=
  fromOracle [
    "Soothe Afflict Test", "{W}", "Instant",
    "Target creature loses afflict 2 until end of turn."
  ]

private def afLoseAllInstant : CardDef :=
  fromOracle [
    "Humble Afflict Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def afCantHaveAfflict1 : CardDef :=
  fromOracle [
    "Serene Decree Afflict Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have afflict 1."
  ]

private def afClone : CardDef :=
  fromOracle [
    "Afflict Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Afflict Clone Test enter as a copy of any creature on the battlefield."
  ]

private def afStifle : CardDef :=
  fromOracle [
    "Stifle Afflict Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def afMurder : CardDef :=
  fromOracle [
    "Destroy Afflict Target Test", "{1}{B}", "Instant",
    "Destroy target creature."
  ]

private def afDestroyPw : CardDef :=
  fromOracle [
    "Downfall Afflict Test", "{1}{B}", "Instant",
    "Destroy target planeswalker."
  ]

private def afBounce : CardDef :=
  fromOracle [
    "Unsummon Afflict Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def afBlink : CardDef :=
  fromOracle [
    "Blink Afflict Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def afPhaseOutSpell : CardDef :=
  fromOracle [
    "Phase Out Afflict Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def afStealInstant : CardDef :=
  fromOracle [
    "Steal Afflict Test", "{2}{U}", "Instant",
    "Gain control of target creature until end of turn."
  ]

private def afStealNonlandInstant : CardDef :=
  fromOracle [
    "Steal Nonland Afflict Test", "{2}{U}", "Instant",
    "Gain control of target nonland permanent an opponent controls."
  ]

private def afRemoveFromCombatSpell : CardDef :=
  fromOracle [
    "Withdraw Afflict Test", "{W}", "Instant",
    "Remove target attacking creature from combat."
  ]

private def afPreventDamageSpell : CardDef :=
  fromOracle [
    "Safe Passage Afflict Test", "{W}", "Instant",
    "Prevent all damage that would be dealt to you this turn."
  ]

private def afPlayerHexproof : CardDef :=
  fromOracle [
    "Hexproof Ward Afflict Test", "{W}", "Enchantment",
    "You have hexproof."
  ]

private def afYouCantLoseLife : CardDef :=
  fromOracle [
    "Cant Lose Life Afflict Test", "{2}", "Artifact",
    "You can't lose life."
  ]

private def afLifeCantChange : CardDef :=
  fromOracle [
    "Life Cant Change Afflict Test", "{2}", "Artifact",
    "Your life total can't change."
  ]

private def afDoubleLifeLossAura : CardDef :=
  fromOracle [
    "Wound Reflection Aura Afflict Test", "{2}{B}", "Enchantment — Aura",
    "Enchant player",
    "If enchanted player would lose life, they lose twice that much life instead."
  ]

private def afOppLoseLifeWatcher : CardDef :=
  fromOracle [
    "Exquisite Watcher Afflict Test", "{2}{B}", "Enchantment",
    "Whenever an opponent loses life, you gain 1 life."
  ]

private def afExtraCombat : CardDef :=
  fromOracle [
    "Second Assault Afflict Test", "{3}{R}", "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def afVehicle : CardDef :=
  fromOracle [
    "Afflict Chariot Test", "{3}", "Artifact — Vehicle", "2/2",
    "Afflict 2",
    "Crew 1"
  ]

private def afTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Afflict", "{2}{W}", "Legendary Planeswalker — Tamiyo", "5",
    "+1: You gain 1 life."
  ]

private def afZombieDoubler : CardDef :=
  fromOracle [
    "Eternal Resonance Afflict Test", "{3}{B}", "Enchantment",
    "If a triggered ability of a Zombie you control triggers, that ability triggers an additional time."
  ]

private def afAttackDoubler : CardDef :=
  fromOracle [
    "Attack Echo Afflict Test", "{2}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

-- 1a. Structural AST, keyword tags, expansion, TextChange identity, negative parse guards, and round-trips
#guard
  let tag : KeywordTag := .param (.counted .afflict)
  let astOk :=
    CountedKeyword.all.contains .afflict &&
    CountedKeyword.afflict.oracleName == "afflict" &&
    CountedKeyword.ofOracle? "afflict" == some .afflict &&
    CountedKeyword.afflict.isCumulative &&
    CountedKeyword.afflict.displayOffset == 15 &&
    (KeywordAbility.counted .afflict 2).displayOrder == 113 &&
    (KeywordAbility.counted .afflict 2).displayOrder < (KeywordAbility.foretell CostSpec.empty).displayOrder &&
    (KeywordAbility.counted .afflict 2).isCumulative &&
    (KeywordAbility.counted .afflict 0).matchesTag tag &&
    (KeywordAbility.counted .afflict 2).matchesTag tag &&
    !(KeywordAbility.counted .bushido 2).matchesTag tag &&
    !(KeywordAbility.counted .frenzy 2).matchesTag tag &&
    !(KeywordAbility.counted .poisonous 2).matchesTag tag &&
    KeywordTag.ofOracle? "afflict" == some tag &&
    tag.oracleName == "afflict" &&
    afEternal2.keywords == #[.counted .afflict 2] &&
    afRedEternal3.keywords == #[.counted .afflict 3] &&
    afHasteAfflict1.keywords == #[Keyword.haste, .counted .afflict 1] &&
    afZeroAfflict.keywords == #[.counted .afflict 0] &&
    afDoubleSame.keywords == #[.counted .afflict 1, .counted .afflict 1] &&
    afDoubleMixed.keywords == #[.counted .afflict 1, .counted .afflict 2]
  let exp := KeywordAbility.expand (.counted .afflict 3)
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
      tr.effect.body == .life (.lose .defendingPlayer (.const 3)))
  let tcOk :=
    HasTextChange.applyTextChanges
      #[.replaceColorWord .black .blue, .replaceCreatureType .zombie .elf]
      (KeywordAbility.counted .afflict 2) == .counted .afflict 2
  -- Negative parse guards: bare/word/negative/variable/extra-token Afflict must fail
  let negOk :=
    Parser.parseKeywordAbility "afflict" == none &&
    Parser.parseKeywordAbility "Afflict" == none &&
    Parser.parseKeywordAbility "afflict two" == none &&
    Parser.parseKeywordAbility "afflict -1" == none &&
    Parser.parseKeywordAbility "afflict X" == none &&
    Parser.parseKeywordAbility "afflict 1 2" == none &&
    (match parseOracleCard "Bad Afflict 1\n{1}{B}\nCreature — Zombie\n2/2\nAfflict" with
     | .ok c => c.modellingError?.isSome | .error _ => true) &&
    (match parseOracleCard "Bad Afflict 2\n{1}{B}\nCreature — Zombie\n2/2\nAfflict two" with
     | .ok c => c.modellingError?.isSome | .error _ => true) &&
    (match parseOracleCard "Bad Afflict 3\n{1}{B}\nCreature — Zombie\n2/2\nAfflict -1" with
     | .ok c => c.modellingError?.isSome | .error _ => true) &&
    (match parseOracleCard "Bad Afflict 4\n{1}{B}\nCreature — Zombie\n2/2\nAfflict X" with
     | .ok c => c.modellingError?.isSome | .error _ => true)
  let roundtripsOk :=
    [afEternal2, afRedEternal3, afHasteAfflict1, afZeroPower, afZeroAfflict,
     afDoubleSame, afDoubleMixed, afFirstStriker, afDoubleStriker, afTrampler,
     afLifelinker, afInfecter, afMyriadAfflict, afSneakAfflict, afMorphEternal,
     afGlobalLord, afTribalLord, afGrantSpell, afMassGrantSpell, afEquipment,
     afAura, afTokenMaker, afMaxSpeedCard, afSolvedCase, afInfinityCard,
     afBackupCard, afPredicateBuff, afPredicateDepMenace, afWithoutCantBlock,
     afLoseAfflict2, afCantHaveAfflict1, afVehicle].all afRoundtripOk &&
    afEternal2.renderFullOracle.contains "Afflict 2" &&
    (afDoubleSame.renderFullOracle.splitOn "Afflict 1").length == 3 &&
    afGlobalLord.renderFullOracle.contains "Creatures you control have afflict 1." &&
    afGrantSpell.renderFullOracle.contains "Target creature gains afflict 2 until end of turn." &&
    afPredicateBuff.renderFullOracle.contains "Creatures with afflict get +1/+1." &&
    afWithoutCantBlock.renderFullOracle.contains "Creature without afflict can't block." &&
    afLoseAfflict2.renderFullOracle.contains "Target creature loses afflict 2 until end of turn." &&
    afCantHaveAfflict1.renderFullOracle.contains "Creatures your opponents control can't have afflict 1."
  astOk && expandOk && tcOk && negOk && roundtripsOk

/-! ### 2. CR 702.130a: Core "Becomes Blocked" Semantics, Loss of Life & Timing -/

-- 2a. Blocked by 1 creature (priority on stack before life loss, resolves before combat damage),
-- blocked by 2 creatures (triggers ONLY ONCE per CR 509.3c), and lethal Afflict kill via
-- CR 704.5a SBA during Declare Blockers before combat damage is ever assigned/dealt
#guard
  -- (i) Blocked by 1 creature: triggers onto stack (life still 20 while on stack), resolves to 18 before combat damage
  let g1 := addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let atk1 := (namedPermanent g1 "Khenra Eternal Afflict Test").id
  let blk1 := (namedPermanent g1 "Stone Wall Afflict Test").id
  let g1Stack := afDeclareBlockersToStack (afAttackIntoBlockers g1 #[atk1]) #[(blk1, atk1)]
  let g1Res := Idle.settle g1Stack 20
  let g1Post := skipTo g1Res .postcombatMain 80
  let singleBlockOk :=
    g1Stack.step == .declareBlockers &&
    g1Stack.stack.size == 1 &&
    afLife g1Stack ⟨1⟩ == 20 &&
    g1Res.step == .declareBlockers &&
    g1Res.stack.isEmpty &&
    afLife g1Res ⟨1⟩ == 18 &&
    afLife g1Post ⟨1⟩ == 18 &&
    onBattlefield g1Post "Khenra Eternal Afflict Test" &&
    onBattlefield g1Post "Stone Wall Afflict Test"
  -- (ii) Blocked by 2 creatures: CR 509.3c triggers ONLY ONCE (life 20 -> 18, NOT 16!)
  let g2 := addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afVanilla22 ⟨1⟩ ⟨1⟩) afVanilla22B ⟨1⟩ ⟨1⟩
  let atk2 := (namedPermanent g2 "Khenra Eternal Afflict Test").id
  let blk2a := (namedPermanent g2 "Vanilla Bear Afflict Test").id
  let blk2b := (namedPermanent g2 "Vanilla Bear B Afflict Test").id
  let g2Stack := afDeclareBlockersToStack (afAttackIntoBlockers g2 #[atk2]) #[(blk2a, atk2), (blk2b, atk2)]
  let g2Res := Idle.settle g2Stack 20
  let multiBlockSingleTriggerOk :=
    g2Stack.stack.size == 1 &&
    afLife g2Res ⟨1⟩ == 18
  -- (iii) Lethal Afflict kill in Declare Blockers: defending player at 2 life blocks Afflict 2 ->
  -- drops to 0 life and loses via CR 704.5a SBA during Declare Blockers BEFORE combat damage!
  let gL0 := (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩).loseLife ⟨1⟩ 18
  let lAtk := (namedPermanent gL0 "Khenra Eternal Afflict Test").id
  let lBlk := (namedPermanent gL0 "Stone Wall Afflict Test").id
  let gLStack := afDeclareBlockersToStack (afAttackIntoBlockers gL0 #[lAtk]) #[(lBlk, lAtk)]
  let gLRes := Idle.settle gLStack 30
  let lethalInBlockersOk :=
    afLife gLStack ⟨1⟩ == 2 &&
    !gLStack.over &&
    gLRes.over &&
    gLRes.step == .declareBlockers &&
    gLRes.result == some (.won ⟨0⟩) &&
    afLife gLRes ⟨1⟩ == 0
  singleBlockOk && multiBlockSingleTriggerOk && lethalInBlockersOk

-- 2b. Non-trigger guards: unblocked attacker, blocking creature with Afflict (contrast with Bushido),
-- Sneak entering attacking after blockers are declared (CR 508.4 / 702.190), and non-attacking creature
#guard
  -- (i) Unblocked attacker with Afflict 2 -> no Afflict trigger, deals only 2 combat damage (20 -> 18)
  let gU0 := addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩
  let uAtk := (namedPermanent gU0 "Khenra Eternal Afflict Test").id
  let gUStack := afDeclareBlockersToStack (afAttackIntoBlockers gU0 #[uAtk]) #[]
  let gUPost := skipTo gUStack .postcombatMain 80
  let unblockedNoTrig :=
    gUStack.stack.isEmpty &&
    afLife gUStack ⟨1⟩ == 20 &&
    afLife gUPost ⟨1⟩ == 18
  -- (ii) Blocking creature with Afflict 2 does NOT trigger when blocking (contrast with Bushido!)
  let gDef0 := addPermanent (addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩) afEternal2 ⟨1⟩ ⟨1⟩
  let defAtk := (namedPermanent gDef0 "Vanilla Bear Afflict Test").id
  let defBlk := (namedPermanent gDef0 "Khenra Eternal Afflict Test").id
  let gDefStack := afDeclareBlockersToStack (afAttackIntoBlockers gDef0 #[defAtk]) #[(defBlk, defAtk)]
  let blockingNoTrig :=
    gDefStack.stack.isEmpty &&
    afLife gDefStack ⟨0⟩ == 20 &&
    afLife gDefStack ⟨1⟩ == 20
  -- (iii) Sneak + Afflict 2: enters attacking AFTER blockers are declared -> unblocked, does NOT trigger Afflict!
  let gSn0 := addToHand (afEveryColor (addPermanent afMain afVanilla11 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) afSneakAfflict ⟨0⟩
  let snInit := (namedPermanent gSn0 "Vanilla Footman Afflict Test").id
  let snCard := (handCardNamed gSn0 ⟨0⟩ "Ambush Eternal Afflict Test").id
  let gSnUnb := afEveryColor (afDeclareBlockersToStack (afAttackIntoBlockers gSn0 #[snInit]) #[]) ⟨0⟩ 4
  let gSnCast := Idle.settle (mustApply (mustApply gSnUnb ⟨0⟩ (.castWithSneak snCard snInit)) ⟨0⟩ .pay) 30
  let sneakNoTrig :=
    onBattlefield gSnCast "Ambush Eternal Afflict Test" &&
    gSnCast.stack.isEmpty &&
    afLife gSnCast ⟨1⟩ == 20
  -- (iv) Non-attacking Afflict creature sitting idle while another creature is blocked -> does NOT trigger!
  let gIdle0 := addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let iBear := (namedPermanent gIdle0 "Vanilla Bear Afflict Test").id
  let iWall := (namedPermanent gIdle0 "Stone Wall Afflict Test").id
  let gIdleStack := afDeclareBlockersToStack (afAttackIntoBlockers gIdle0 #[iBear]) #[(iWall, iBear)]
  let idleNoTrig := gIdleStack.stack.isEmpty && afLife gIdleStack ⟨1⟩ == 20
  unblockedNoTrig && blockingNoTrig && sneakNoTrig && idleNoTrig

-- 2c. Loss-of-life vs. damage & targeting distinctions (CR 119.3 / 119.8 / 120.3):
-- bypasses damage prevention & player hexproof, does NOT trigger Lifelink or deal Infect poison,
-- honors `"You can't lose life"` (CR 119.8) & `"Your life total can't change"`, doubles under
-- life-loss replacement, triggers opponent-life-loss watchers, and `Afflict 0` triggers without
-- emitting a life-loss event
#guard
  -- (i) Damage prevention (`Prevent all damage that would be dealt to you this turn`) does NOT prevent Afflict!
  let gDp0 := addToHand (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afPreventDamageSpell ⟨1⟩
  let dpAtk := (namedPermanent gDp0 "Khenra Eternal Afflict Test").id
  let dpBlk := (namedPermanent gDp0 "Stone Wall Afflict Test").id
  let dpFog := (handCardNamed gDp0 ⟨1⟩ "Safe Passage Afflict Test").id
  let gDpStack := afDeclareBlockersToStack (afAttackIntoBlockers gDp0 #[dpAtk]) #[(dpBlk, dpAtk)]
  let gDpP1 := afEveryColor (mustApply gDpStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gDpDone := Idle.settle (mustApply (mustApply gDpP1 ⟨1⟩ (.cast dpFog)) ⟨1⟩ .pay) 30
  let bypassesPreventionOk := afLife gDpDone ⟨1⟩ == 18
  -- (ii) Player with Hexproof still loses life (Afflict does not target!)
  let gHx0 := addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afPlayerHexproof ⟨1⟩ ⟨1⟩
  let hxAtk := (namedPermanent gHx0 "Khenra Eternal Afflict Test").id
  let hxBlk := (namedPermanent gHx0 "Stone Wall Afflict Test").id
  let gHxRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gHx0 #[hxAtk]) #[(hxBlk, hxAtk)]) 20
  let bypassesHexproofOk := afLife gHxRes ⟨1⟩ == 18
  -- (iii) Lifelink + Afflict 2: Afflict life loss is NOT damage, so controller stays at 20 during Declare Blockers!
  let gLl0 := addPermanent (addPermanent afMain afLifelinker ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let llAtk := (namedPermanent gLl0 "Sanguine Eternal Afflict Test").id
  let llBlk := (namedPermanent gLl0 "Stone Wall Afflict Test").id
  let gLlRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gLl0 #[llAtk]) #[(llBlk, llAtk)]) 20
  let notLifelinkOk :=
    gLlRes.step == .declareBlockers &&
    afLife gLlRes ⟨0⟩ == 20 &&
    afLife gLlRes ⟨1⟩ == 18
  -- (iv) Infect + Afflict 2: Afflict causes 2 life loss (NOT 2 poison counters!)
  let gIn0 := addPermanent (addPermanent afMain afInfecter ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let inAtk := (namedPermanent gIn0 "Blighted Eternal Afflict Test").id
  let inBlk := (namedPermanent gIn0 "Stone Wall Afflict Test").id
  let gInRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gIn0 #[inAtk]) #[(inBlk, inAtk)]) 20
  let notInfectOk :=
    afLife gInRes ⟨1⟩ == 18 &&
    afPoison gInRes ⟨1⟩ == 0
  -- (v) `"You can't lose life"` (CR 119.8) and `"Your life total can't change"` prevent Afflict life loss!
  let gCl0 := addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afYouCantLoseLife ⟨1⟩ ⟨1⟩
  let clAtk := (namedPermanent gCl0 "Khenra Eternal Afflict Test").id
  let clBlk := (namedPermanent gCl0 "Stone Wall Afflict Test").id
  let gClRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gCl0 #[clAtk]) #[(clBlk, clAtk)]) 20
  let gLc0 := addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afLifeCantChange ⟨1⟩ ⟨1⟩
  let lcAtk := (namedPermanent gLc0 "Khenra Eternal Afflict Test").id
  let lcBlk := (namedPermanent gLc0 "Stone Wall Afflict Test").id
  let gLcRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gLc0 #[lcAtk]) #[(lcBlk, lcAtk)]) 20
  let lifeLockOk := afLife gClRes ⟨1⟩ == 20 && afLife gLcRes ⟨1⟩ == 20
  -- (vi) Life-loss doubling replacement (`If enchanted player would lose life, they lose twice that much life instead`)
  -- doubles Afflict 2 into 4 life lost (20 -> 16)!
  let gDb0 := addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afDoubleLifeLossAura ⟨0⟩ ⟨0⟩
  let gDb1 := gDb0.attachAuraToPlayer (namedPermanent gDb0 "Wound Reflection Aura Afflict Test") ⟨1⟩
  let dbAtk := (namedPermanent gDb1 "Khenra Eternal Afflict Test").id
  let dbBlk := (namedPermanent gDb1 "Stone Wall Afflict Test").id
  let gDbRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gDb1 #[dbAtk]) #[(dbBlk, dbAtk)]) 20
  let lifeLossDoubleOk := afLife gDbRes ⟨1⟩ == 16
  -- (vii) Life-loss trigger watcher: Afflict 2 triggers `"Whenever an opponent loses life, you gain 1 life."` (P0: 20 -> 21),
  -- whereas `Afflict 0` still triggers onto the stack (size == 1) but emits NO life-loss event (P0 stays 20, P1 stays 20)!
  let gW0 := addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afOppLoseLifeWatcher ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let wAtk := (namedPermanent gW0 "Khenra Eternal Afflict Test").id
  let wBlk := (namedPermanent gW0 "Stone Wall Afflict Test").id
  let gWRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gW0 #[wAtk]) #[(wBlk, wAtk)]) 30
  let gZ0 := addPermanent (addPermanent (addPermanent afMain afZeroAfflict ⟨0⟩ ⟨0⟩) afOppLoseLifeWatcher ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let zAtk := (namedPermanent gZ0 "Merciful Eternal Afflict Test").id
  let zBlk := (namedPermanent gZ0 "Stone Wall Afflict Test").id
  let gZStack := afDeclareBlockersToStack (afAttackIntoBlockers gZ0 #[zAtk]) #[(zBlk, zAtk)]
  let gZRes := Idle.settle gZStack 30
  let watcherAndZeroOk :=
    afLife gWRes ⟨1⟩ == 18 &&
    afLife gWRes ⟨0⟩ == 21 &&
    gZStack.stack.size == 1 &&
    afLife gZRes ⟨1⟩ == 20 &&
    afLife gZRes ⟨0⟩ == 20
  bypassesPreventionOk && bypassesHexproofOk && notLifelinkOk && notInfectOk &&
    lifeLockOk && lifeLossDoubleOk && watcherAndZeroOk

-- 2d. Special combat paths: Planeswalker attacks (blocked -> PW controller loses N life while PW
-- stays in combat, whereas destroying PW while attacker stays in combat leaves no defending player
-- per CR 506.4c / 508.5 so Afflict does nothing; unblocked -> no trigger), Myriad entering attacking
-- before Declare Blockers (CR 509.3c), Trample + Afflict, First strike / Double strike, 0-power
-- blocked attacker, multiple combats, and crewed Vehicle
#guard
  -- (i) Attacking a planeswalker: blocked -> PW's controller (P1) loses 2 life while PW stays in combat;
  -- if PW is destroyed while the attacker remains in combat, CR 506.4c / 508.5 leave NO defending player
  -- so Afflict causes no life loss (P1 stays at 20); unblocked -> no Afflict trigger!
  let gPw0 := addToHand (addPermanent (addPermanent (FraRulingTests.enterPermanent afMain afTestPlaneswalker ⟨1⟩) afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afDestroyPw ⟨0⟩
  let pwAtk := (namedPermanent gPw0 "Khenra Eternal Afflict Test").id
  let pwId := (namedPermanent gPw0 "Test Walker Afflict").id
  let pwBlk := (namedPermanent gPw0 "Stone Wall Afflict Test").id
  let pwKill := (handCardNamed gPw0 ⟨0⟩ "Downfall Afflict Test").id
  let gPwUnbStack := afDeclareBlockersToStack (afAttackIntoBlockers gPw0 #[pwAtk] (pwId? := some pwId)) #[]
  let gPwBlkStack := afDeclareBlockersToStack (afAttackIntoBlockers gPw0 #[pwAtk] (pwId? := some pwId)) #[(pwBlk, pwAtk)]
  let gPwRes := Idle.settle gPwBlkStack 20
  -- Destroy the planeswalker while Afflict is on stack and attacker stays in combat ->
  -- CR 506.4c: attacker is no longer attacking anything -> CR 508.5: no defending player -> P1 stays at 20!
  let gPwBlkMana := afEveryColor gPwBlkStack ⟨0⟩ 4
  let gPwKilled := Idle.settle (mustApply (mustApply (mustApply gPwBlkMana ⟨0⟩ (.cast pwKill)) ⟨0⟩ (.target (.permanent pwId))) ⟨0⟩ .pay) 30
  let planeswalkerOk :=
    gPwUnbStack.stack.isEmpty &&
    gPwBlkStack.stack.size == 1 &&
    afLife gPwRes ⟨1⟩ == 18 &&
    !onBattlefield gPwKilled "Test Walker Afflict" &&
    afLife gPwKilled ⟨1⟩ == 20
  -- (ii) Myriad + Afflict 2 in 3-player FFA: token enters attacking during Declare Attackers;
  -- opp3A does not block original, opp3B blocks Myriad token -> ONLY opp3B loses 2 life (CR 509.3c)!
  let gMy0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := gMy0.activePlayer
  let opps3 := gMy0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let gMy1 := addPermanent (addPermanent gMy0 afMyriadAfflict ap3 ap3) afWall05 opp3B opp3B
  let myId := (namedPermanent gMy1 "Legion Eternal Afflict Test").id
  let myWallB := (namedPermanent gMy1 "Stone Wall Afflict Test").id
  let gMyAtk := mustApply (skipToPending gMy1 .declareAttackers 40) ap3 (.declareAttackers #[myId] (defender := some opp3A))
  let rec afResolveMyriad (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.step == .declareBlockers && g.pending == .declareBlockers then g
      else
        match g.pending with
        | .resolutionChoice p (.chooseBool ..) => afResolveMyriad (mustApply g p .accept) n
        | _ => afResolveMyriad (applyIdle g) n
  let gMyBlk1 := afResolveMyriad gMyAtk 40
  let myTok? := gMyBlk1.battlefield.find? fun o => o.id != myId && o.printed.isToken && o.status.attacking
  let myriadOk :=
    match myTok? with
    | none => false
    | some tok =>
      -- opp3A declares no blockers; opp3B blocks the Myriad token
      let gMyBlk2 :=
        if gMyBlk1.currentBlockersPlayer == opp3A then
          mustApply gMyBlk1 opp3A (.declareBlockers #[])
        else
          mustApply gMyBlk1 opp3B (.declareBlockers #[(myWallB, tok.id)])
      let gMyStack :=
        if gMyBlk2.pending == .declareBlockers then
          if gMyBlk2.currentBlockersPlayer == opp3B then
            afStackWaitingTriggers (mustApply gMyBlk2 opp3B (.declareBlockers #[(myWallB, tok.id)]))
          else
            afStackWaitingTriggers (mustApply gMyBlk2 opp3A (.declareBlockers #[]))
        else afStackWaitingTriggers gMyBlk2
      let gMyRes := Idle.settle gMyStack 30
      gMyStack.stack.size == 1 &&
      afLife gMyRes opp3A == 20 &&
      afLife gMyRes opp3B == 18
  -- (iii) Trample + Afflict 2: 4/4 blocked by 1/1 -> 2 life lost in Declare Blockers + 3 trample damage = 15 life!
  let gTr0 := addPermanent (addPermanent afMain afTrampler ⟨0⟩ ⟨0⟩) afVanilla11 ⟨1⟩ ⟨1⟩
  let trAtk := (namedPermanent gTr0 "Trampling Eternal Afflict Test").id
  let trBlk := (namedPermanent gTr0 "Vanilla Footman Afflict Test").id
  let gTrStack := afDeclareBlockersToStack (afAttackIntoBlockers gTr0 #[trAtk]) #[(trBlk, trAtk)]
  let gTrRes := Idle.settle gTrStack 20
  let gTrPost := skipTo gTrRes .postcombatMain 80
  let trampleOk :=
    afLife gTrRes ⟨1⟩ == 18 &&
    afLife gTrPost ⟨1⟩ == 15
  -- (iv) First strike & Double strike: Afflict resolves in Declare Blockers before First strike combat damage,
  -- and 0/3 with Afflict 2 still causes 2 life loss when blocked!
  let gFs0 := addPermanent (addPermanent afMain afFirstStriker ⟨0⟩ ⟨0⟩) afVanilla11 ⟨1⟩ ⟨1⟩
  let fsAtk := (namedPermanent gFs0 "Swift Eternal Afflict Test").id
  let fsBlk := (namedPermanent gFs0 "Vanilla Footman Afflict Test").id
  let gFsRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gFs0 #[fsAtk]) #[(fsBlk, fsAtk)]) 20
  let gFsPost := skipTo gFsRes .postcombatMain 80
  let gDs0 := addPermanent (addPermanent afMain afDoubleStriker ⟨0⟩ ⟨0⟩) afVanilla11 ⟨1⟩ ⟨1⟩
  let dsAtk := (namedPermanent gDs0 "Twin-Strike Eternal Afflict Test").id
  let dsBlk := (namedPermanent gDs0 "Vanilla Footman Afflict Test").id
  let gDsPost := skipTo (afDeclareBlockersToStack (afAttackIntoBlockers gDs0 #[dsAtk]) #[(dsBlk, dsAtk)]) .postcombatMain 100
  let gZp0 := addPermanent (addPermanent afMain afZeroPower ⟨0⟩ ⟨0⟩) afVanilla22 ⟨1⟩ ⟨1⟩
  let zpAtk := (namedPermanent gZp0 "Hollow Eternal Afflict Test").id
  let zpBlk := (namedPermanent gZp0 "Vanilla Bear Afflict Test").id
  let gZpRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gZp0 #[zpAtk]) #[(zpBlk, zpAtk)]) 20
  let combatTimingOk :=
    afLife gFsRes ⟨1⟩ == 18 &&
    !onBattlefield gFsPost "Vanilla Footman Afflict Test" &&
    afLife gFsPost ⟨1⟩ == 18 &&
    afLife gDsPost ⟨1⟩ == 18 &&
    afLife gZpRes ⟨1⟩ == 18
  -- (v) Multiple combats in one turn: blocked in combat 1 (-2 life) and blocked again in extra combat (-2 life -> 16)!
  let gEc0 := addToHand (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afExtraCombat ⟨0⟩
  let ecAtk := (namedPermanent gEc0 "Khenra Eternal Afflict Test").id
  let ecBlk := (namedPermanent gEc0 "Stone Wall Afflict Test").id
  let ecSp := (handCardNamed gEc0 ⟨0⟩ "Second Assault Afflict Test").id
  let gEcPost1 := afEveryColor (skipTo (afDeclareBlockersToStack (afAttackIntoBlockers gEc0 #[ecAtk]) #[(ecBlk, ecAtk)]) .postcombatMain 80) ⟨0⟩ 6
  let gEcCast := Idle.settle (mustApply (mustApply gEcPost1 ⟨0⟩ (.cast ecSp)) ⟨0⟩ .pay) 30
  let gEcPost2 := skipTo (afDeclareBlockersToStack (afAttackIntoBlockers gEcCast #[ecAtk]) #[(ecBlk, ecAtk)]) .postcombatMain 80
  let extraCombatOk := afLife gEcPost1 ⟨1⟩ == 18 && afLife gEcPost2 ⟨1⟩ == 16
  -- (vi) Crewed Vehicle with Afflict 2 triggers when blocked -> defending player loses 2 life!
  let gVh0 := addPermanent (addPermanent (addPermanent afMain afVehicle ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let vhId := (namedPermanent gVh0 "Afflict Chariot Test").id
  let vhPilot := (namedPermanent gVh0 "Vanilla Bear Afflict Test").id
  let vhBlk := (namedPermanent gVh0 "Stone Wall Afflict Test").id
  let gVhCrewed := Idle.settle (mustApply (mustApply gVh0 ⟨0⟩ (.activate vhId 0)) ⟨0⟩ (.choosePermanents #[vhPilot])) 20
  let gVhRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gVhCrewed #[vhId]) #[(vhBlk, vhId)]) 20
  let vehicleOk := afLife gVhRes ⟨1⟩ == 18
  planeswalkerOk && myriadOk && trampleOk && combatTimingOk && extraCombatOk && vehicleOk

/-! ### 3. Mid-Stack Resolution & CR 508.5 Defending-Player Preservation -/

-- 3a. Blocker destroyed, attacker loses all abilities (CR 113.7a), attacker destroyed,
-- bounced, or blinked (CR 400.7) while Afflict is on the stack -> defending player still loses 2 life!
#guard
  -- (i) Blocker destroyed while Afflict is on stack -> defending player still loses 2 life!
  let gBr0 := addToHand (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afVanilla22 ⟨1⟩ ⟨1⟩) afMurder ⟨0⟩
  let brAtk := (namedPermanent gBr0 "Khenra Eternal Afflict Test").id
  let brBlk := (namedPermanent gBr0 "Vanilla Bear Afflict Test").id
  let brSp := (handCardNamed gBr0 ⟨0⟩ "Destroy Afflict Target Test").id
  let gBrStack := afEveryColor (afDeclareBlockersToStack (afAttackIntoBlockers gBr0 #[brAtk]) #[(brBlk, brAtk)]) ⟨0⟩ 4
  let gBrDone := Idle.settle (mustApply (mustApply (mustApply gBrStack ⟨0⟩ (.cast brSp)) ⟨0⟩ (.target (.permanent brBlk))) ⟨0⟩ .pay) 30
  let blockerRemovedOk := !onBattlefield gBrDone "Vanilla Bear Afflict Test" && afLife gBrDone ⟨1⟩ == 18
  -- (ii) Attacker loses all abilities while Afflict is on stack (CR 113.7a) -> still loses 2 life!
  let gLa0 := addToHand (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afLoseAllInstant ⟨0⟩
  let laAtk := (namedPermanent gLa0 "Khenra Eternal Afflict Test").id
  let laBlk := (namedPermanent gLa0 "Stone Wall Afflict Test").id
  let laSp := (handCardNamed gLa0 ⟨0⟩ "Humble Afflict Test").id
  let gLaStack := afEveryColor (afDeclareBlockersToStack (afAttackIntoBlockers gLa0 #[laAtk]) #[(laBlk, laAtk)]) ⟨0⟩ 4
  let gLaDone := Idle.settle (mustApply (mustApply (mustApply gLaStack ⟨0⟩ (.cast laSp)) ⟨0⟩ (.target (.permanent laAtk))) ⟨0⟩ .pay) 30
  let loseAllAfterTrigOk := afLife gLaDone ⟨1⟩ == 18
  -- (iii) Attacker destroyed before Afflict resolves -> LKI defending player still loses 2 life!
  let gDk0 := addToHand (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afMurder ⟨1⟩
  let dkAtk := (namedPermanent gDk0 "Khenra Eternal Afflict Test").id
  let dkBlk := (namedPermanent gDk0 "Stone Wall Afflict Test").id
  let dkSp := (handCardNamed gDk0 ⟨1⟩ "Destroy Afflict Target Test").id
  let gDkStack := afDeclareBlockersToStack (afAttackIntoBlockers gDk0 #[dkAtk]) #[(dkBlk, dkAtk)]
  let gDkP1 := afEveryColor (mustApply gDkStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gDkDone := Idle.settle (mustApply (mustApply (mustApply gDkP1 ⟨1⟩ (.cast dkSp)) ⟨1⟩ (.target (.permanent dkAtk))) ⟨1⟩ .pay) 30
  let destroyedSourceOk := !onBattlefield gDkDone "Khenra Eternal Afflict Test" && afLife gDkDone ⟨1⟩ == 18
  -- (iv) Attacker bounced before Afflict resolves (CR 400.7) -> defending player still loses 2 life!
  let gBo0 := addToHand (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afBounce ⟨0⟩
  let boAtk := (namedPermanent gBo0 "Khenra Eternal Afflict Test").id
  let boBlk := (namedPermanent gBo0 "Stone Wall Afflict Test").id
  let boSp := (handCardNamed gBo0 ⟨0⟩ "Unsummon Afflict Test").id
  let gBoStack := afEveryColor (afDeclareBlockersToStack (afAttackIntoBlockers gBo0 #[boAtk]) #[(boBlk, boAtk)]) ⟨0⟩ 4
  let gBoDone := Idle.settle (mustApply (mustApply (mustApply gBoStack ⟨0⟩ (.cast boSp)) ⟨0⟩ (.target (.permanent boAtk))) ⟨0⟩ .pay) 30
  let bouncedSourceOk := !onBattlefield gBoDone "Khenra Eternal Afflict Test" && afLife gBoDone ⟨1⟩ == 18
  -- (v) Attacker blinked before Afflict resolves (CR 400.7) -> defending player still loses 2 life!
  let gBl0 := addToHand (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afBlink ⟨0⟩
  let blAtk := (namedPermanent gBl0 "Khenra Eternal Afflict Test").id
  let blBlk := (namedPermanent gBl0 "Stone Wall Afflict Test").id
  let blSp := (handCardNamed gBl0 ⟨0⟩ "Blink Afflict Test").id
  let gBlStack := afEveryColor (afDeclareBlockersToStack (afAttackIntoBlockers gBl0 #[blAtk]) #[(blBlk, blAtk)]) ⟨0⟩ 4
  let gBlDone := Idle.settle (mustApply (mustApply (mustApply gBlStack ⟨0⟩ (.cast blSp)) ⟨0⟩ (.target (.permanent blAtk))) ⟨0⟩ .pay) 30
  let blinkedSourceOk := (namedPermanent gBlDone "Khenra Eternal Afflict Test").id != blAtk && afLife gBlDone ⟨1⟩ == 18
  blockerRemovedOk && loseAllAfterTrigOk && destroyedSourceOk && bouncedSourceOk && blinkedSourceOk

-- 3b. CR 506.4c, CR 508.5 & CR 800.4a in 3-player FFA: P0 attacks opp3B with Afflict 2 AND opp3A with vanilla Bear.
-- opp3B blocks Afflict 2; opp3A leaves Bear unblocked. In response to Afflict 2:
-- (i) attacker removed from combat, (ii) attacker phased out (CR 702.26b), (iii) attacker stolen (by opp3A or opp3B)
-- -> opp3B STILL loses 2 life, opp3A stays at 20!
-- (iv) attacking opp3B's planeswalker:
--   (a) PW destroyed FIRST (CR 506.4c already ended that attack), THEN attacker removed from combat
--       -> CR 508.5 yields NO defending player -> opp3B stays at 20, opp3A stays at 20!
--   (b) attacker removed from combat while PW is STILL live -> CR 508.5 names PW's controller -> opp3B loses 2, opp3A stays at 20!
--   (c) attacker removed from combat FIRST while PW is live, THEN PW destroyed before Afflict resolves
--       -> CR 508.5 names PW's controller via LKI -> opp3B loses 2, opp3A stays at 20!
-- (v) opp3B concedes while Afflict 2 is on stack (CR 800.4a) -> no life loss, opp3A stays at 20!
#guard
  let g3Base := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3Base.activePlayer
  let opps3 := g3Base.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let setup3p (extraSpell : CardDef) (holder : PlayerId) : Game × ObjectId × ObjectId :=
    let g0 := addToHand
      (addPermanent (addPermanent (addPermanent g3Base afEternal2 ap3 ap3) afVanilla22 ap3 ap3) afWall05 opp3B opp3B)
      extraSpell holder
    let atkB := (namedPermanent g0 "Khenra Eternal Afflict Test").id
    let atkA := (namedPermanent g0 "Vanilla Bear Afflict Test").id
    let blkB := (namedPermanent g0 "Stone Wall Afflict Test").id
    let spId := (handCardNamed g0 holder extraSpell.name).id
    let gDecl := mustApply (skipToPending g0 .declareAttackers 40) ap3
      (.declareAttackers #[atkA, atkB] (each := #[some opp3A, some opp3B]))
    let gBlk1 := skipToPending gDecl .declareBlockers 40
    let gBlk2 := mustApply gBlk1 opp3A (.declareBlockers #[])
    let gStack := afEveryColor (afStackWaitingTriggers (mustApply gBlk2 opp3B (.declareBlockers #[(blkB, atkB)]))) holder 4
    (gStack, atkB, spId)
  -- (i) Removed from combat in response -> opp3B loses 2 (20 -> 18), opp3A stays 20!
  let (gRfcStack, rfcAtk, rfcSp) := setup3p afRemoveFromCombatSpell ap3
  let gRfcDone := Idle.settle (mustApply (mustApply (mustApply gRfcStack ap3 (.cast rfcSp)) ap3 (.target (.permanent rfcAtk))) ap3 .pay) 30
  let rfcOk :=
    !(gRfcDone.object! rfcAtk).status.attacking &&
    afLife gRfcDone opp3B == 18 &&
    afLife gRfcDone opp3A == 20
  -- (ii) Phased out in response (CR 702.26b) -> opp3B loses 2 (20 -> 18), opp3A stays 20!
  let (gPhStack, phAtk, phSp) := setup3p afPhaseOutSpell ap3
  let gPhDone := Idle.settle (mustApply (mustApply (mustApply gPhStack ap3 (.cast phSp)) ap3 (.target (.permanent phAtk))) ap3 .pay) 30
  let phaseOutOk :=
    (gPhDone.object! phAtk).status.phasedOut &&
    afLife gPhDone opp3B == 18 &&
    afLife gPhDone opp3A == 20
  -- (iii-a) Stolen by opp3A in response (control change removes from combat!) -> opp3B loses 2, opp3A stays 20!
  let (gStStack, stAtk, stSp) := setup3p afStealInstant opp3A
  let gStP1 := mustApply gStStack ap3 .pass
  let gStDone := Idle.settle (mustApply (mustApply (mustApply gStP1 opp3A (.cast stSp)) opp3A (.target (.permanent stAtk))) opp3A .pay) 30
  -- (iii-b) Stolen by opp3B (the defending player themselves!) in response -> opp3B STILL loses 2, opp3A stays 20!
  let (gStBStack, stBAtk, stBSp) := setup3p afStealInstant opp3B
  let gStBP2 := mustApply (mustApply gStBStack ap3 .pass) opp3A .pass
  let gStBDone := Idle.settle (mustApply (mustApply (mustApply gStBP2 opp3B (.cast stBSp)) opp3B (.target (.permanent stBAtk))) opp3B .pay) 30
  let stealOk :=
    gStDone.controlledBy (gStDone.object! stAtk) opp3A &&
    !(gStDone.object! stAtk).status.attacking &&
    afLife gStDone opp3B == 18 &&
    afLife gStDone opp3A == 20 &&
    gStBDone.controlledBy (gStBDone.object! stBAtk) opp3B &&
    !(gStBDone.object! stBAtk).status.attacking &&
    afLife gStBDone opp3B == 18 &&
    afLife gStBDone opp3A == 20
  -- (iv) Attacking opp3B's planeswalker in 3-player FFA:
  let gPw3Base := addToHand (addToHand
    (addPermanent (addPermanent (addPermanent (FraRulingTests.enterPermanent g3Base afTestPlaneswalker opp3B) afEternal2 ap3 ap3) afVanilla22 ap3 ap3) afWall05 opp3B opp3B)
    afDestroyPw ap3) afRemoveFromCombatSpell ap3
  let pw3Id := (namedPermanent gPw3Base "Test Walker Afflict").id
  let pw3AtkB := (namedPermanent gPw3Base "Khenra Eternal Afflict Test").id
  let pw3AtkA := (namedPermanent gPw3Base "Vanilla Bear Afflict Test").id
  let pw3BlkB := (namedPermanent gPw3Base "Stone Wall Afflict Test").id
  let pw3Kill := (handCardNamed gPw3Base ap3 "Downfall Afflict Test").id
  let pw3Rfc := (handCardNamed gPw3Base ap3 "Withdraw Afflict Test").id
  let gPw3Decl := mustApply (skipToPending gPw3Base .declareAttackers 40) ap3
    (.declareAttackers #[pw3AtkA, pw3AtkB] (each := #[some opp3A, none]) (planeswalkers := #[none, some pw3Id]))
  let gPw3Blk1 := skipToPending gPw3Decl .declareBlockers 40
  let gPw3Blk2 := mustApply gPw3Blk1 opp3A (.declareBlockers #[])
  let gPw3Stack := afEveryColor (afStackWaitingTriggers (mustApply gPw3Blk2 opp3B (.declareBlockers #[(pw3BlkB, pw3AtkB)]))) ap3 6
  -- (iv-a) Destroy PW FIRST (resolves!), THEN remove attacker from combat -> CR 506.4c already ended the attack
  -- before attacker removal, so CR 508.5 yields NO defending player (opp3B stays 20, opp3A stays 20)!
  let gPwFirstCast := mustApply (mustApply (mustApply gPw3Stack ap3 (.cast pw3Kill)) ap3 (.target (.permanent pw3Id))) ap3 .pay
  let gPwFirstKilled := mustApply (mustApply (mustApply gPwFirstCast ap3 .pass) opp3A .pass) opp3B .pass
  let gPwFirstRfc := mustApply (mustApply (mustApply gPwFirstKilled ap3 (.cast pw3Rfc)) ap3 (.target (.permanent pw3AtkB))) ap3 .pay
  let gPwFirstDone := Idle.settle gPwFirstRfc 40
  let pwDestroyedThenRfcOk :=
    !onBattlefield gPwFirstDone "Test Walker Afflict" &&
    !(gPwFirstDone.object! pw3AtkB).status.attacking &&
    afLife gPwFirstDone opp3B == 20 &&
    afLife gPwFirstDone opp3A == 20
  -- (iv-b) Remove attacker from combat while PW stays live -> CR 508.5 sentence 2 names PW's controller -> opp3B loses 2!
  let gRfcLiveDone := Idle.settle (mustApply (mustApply (mustApply gPw3Stack ap3 (.cast pw3Rfc)) ap3 (.target (.permanent pw3AtkB))) ap3 .pay) 40
  let rfcWhilePwLiveOk :=
    onBattlefield gRfcLiveDone "Test Walker Afflict" &&
    !(gRfcLiveDone.object! pw3AtkB).status.attacking &&
    afLife gRfcLiveDone opp3B == 18 &&
    afLife gRfcLiveDone opp3A == 20
  -- (iv-c) Remove attacker from combat FIRST (resolves while PW is live!), THEN destroy PW before Afflict resolves
  -- -> CR 508.5 sentence 2 names PW's controller (via LKI) -> opp3B loses 2, opp3A stays 20!
  let gRfcFirstCast := mustApply (mustApply (mustApply gPw3Stack ap3 (.cast pw3Rfc)) ap3 (.target (.permanent pw3AtkB))) ap3 .pay
  let gRfcFirstRemoved := mustApply (mustApply (mustApply gRfcFirstCast ap3 .pass) opp3A .pass) opp3B .pass
  let gRfcFirstKill := mustApply (mustApply (mustApply gRfcFirstRemoved ap3 (.cast pw3Kill)) ap3 (.target (.permanent pw3Id))) ap3 .pay
  let gRfcFirstDone := Idle.settle gRfcFirstKill 40
  let rfcThenPwDestroyedOk :=
    !onBattlefield gRfcFirstDone "Test Walker Afflict" &&
    !(gRfcFirstDone.object! pw3AtkB).status.attacking &&
    afLife gRfcFirstDone opp3B == 18 &&
    afLife gRfcFirstDone opp3A == 20
  -- (iv-d) Remove attacker from combat FIRST while PW is live, THEN active player steals PW (CR 508.5 sentence 2 +
  -- CR 608.2h): active player is now PW's controller (even though not an opponent!) and loses 2 life, both while PW
  -- stays on the battlefield and if PW is destroyed after that control change!
  let gStealPw0 := addToHand (afEveryColor gRfcFirstRemoved ap3 8) afStealNonlandInstant ap3
  let pw3Steal := (handCardNamed gStealPw0 ap3 "Steal Nonland Afflict Test").id
  let gStealPwCast := mustApply (mustApply (mustApply gStealPw0 ap3 (.cast pw3Steal)) ap3 (.target (.permanent pw3Id))) ap3 .pay
  let gStealPwLiveDone := Idle.settle gStealPwCast 40
  let gStealPwStolen := mustApply (mustApply (mustApply gStealPwCast ap3 .pass) opp3A .pass) opp3B .pass
  let gStealPwKillCast := mustApply (mustApply (mustApply gStealPwStolen ap3 (.cast pw3Kill)) ap3 (.target (.permanent pw3Id))) ap3 .pay
  let gStealPwKilledDone := Idle.settle gStealPwKillCast 40
  let rfcThenStealPwOk :=
    gStealPwLiveDone.controlledBy (gStealPwLiveDone.object! pw3Id) ap3 &&
    afLife gStealPwLiveDone ap3 == 18 &&
    afLife gStealPwLiveDone opp3B == 20 &&
    afLife gStealPwLiveDone opp3A == 20 &&
    !onBattlefield gStealPwKilledDone "Test Walker Afflict" &&
    afLife gStealPwKilledDone ap3 == 18 &&
    afLife gStealPwKilledDone opp3B == 20 &&
    afLife gStealPwKilledDone opp3A == 20
  -- (iv-e) CR 506.4c applies only to departures AFTER this attacker began attacking the planeswalker:
  -- if the planeswalker phased out and phased back in (or was removed from combat as an animated creature)
  -- in Beginning of Combat BEFORE attackers are declared, attacking it still resolves to its controller
  -- (both while the attacker stays in combat and if the attacker is subsequently removed from combat)!
  let gPreDep0 := addToHand
    (addPermanent (addPermanent (FraRulingTests.enterPermanent afMain afTestPlaneswalker ⟨1⟩) afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩)
    afRemoveFromCombatSpell ⟨0⟩
  let prePwId := (namedPermanent gPreDep0 "Test Walker Afflict").id
  let preAtkId := (namedPermanent gPreDep0 "Khenra Eternal Afflict Test").id
  let preBlkId := (namedPermanent gPreDep0 "Stone Wall Afflict Test").id
  let preRfcId := (handCardNamed gPreDep0 ⟨0⟩ "Withdraw Afflict Test").id
  let gPreBoc := skipTo gPreDep0 .beginningOfCombat 40
  let prePwSnap := gPreBoc.snapshot (gPreBoc.object! prePwId)
  let gPreEvents :=
    (gPreBoc.record (GameEvent.removedFromCombat gPreBoc.turnNumber prePwSnap (cause := .oneShotEffect none none none)))
      |>.record (GameEvent.phasedOut gPreBoc.turnNumber prePwSnap (cause := .turnBased .phaseInOut))
      |>.record (GameEvent.phasedIn gPreBoc.turnNumber prePwSnap (cause := .turnBased .phaseInOut))
  let gPreStack := afEveryColor
    (afDeclareBlockersToStack (afAttackIntoBlockers gPreEvents #[preAtkId] (pwId? := some prePwId)) #[(preBlkId, preAtkId)])
    ⟨0⟩ 4
  let gPreLiveRes := Idle.settle gPreStack 20
  let gPreRfcRes := Idle.settle
    (mustApply (mustApply (mustApply gPreStack ⟨0⟩ (.cast preRfcId)) ⟨0⟩ (.target (.permanent preAtkId))) ⟨0⟩ .pay) 30
  let preAttackDepartureIgnoredOk :=
    afLife gPreLiveRes ⟨1⟩ == 18 &&
    !(gPreRfcRes.object! preAtkId).status.attacking &&
    afLife gPreRfcRes ⟨1⟩ == 18
  -- (v) CR 800.4a: opp3B concedes while Afflict 2 is on stack -> resolves safely, opp3A stays at 20!
  let (gDepStack, _, _) := setup3p afBounce ap3
  let gDepConc := mustApply gDepStack opp3B .concede
  let gDepDone := Idle.settle gDepConc 30
  let departedDefOk :=
    !gDepDone.stillInGame opp3B &&
    gDepDone.stillInGame opp3A &&
    afLife gDepDone opp3A == 20
  rfcOk && phaseOutOk && stealOk && pwDestroyedThenRfcOk && rfcWhilePwLiveOk &&
    rfcThenPwDestroyedOk && rfcThenStealPwOk && preAttackDepartureIgnoredOk && departedDefOk

/-! ### 4. CR 702.130b: Cumulative Multiple Instances -/

#guard
  -- (i) Printed duplicate `Afflict 1, afflict 1` -> 2 independent triggers -> defending player loses 2 life (20 -> 18)
  let gDs0 := addPermanent (addPermanent afMain afDoubleSame ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let dsAtk := (namedPermanent gDs0 "Twin-Curse Eternal Afflict Test").id
  let dsBlk := (namedPermanent gDs0 "Stone Wall Afflict Test").id
  let gDsStack := afDeclareBlockersToStack (afAttackIntoBlockers gDs0 #[dsAtk]) #[(dsBlk, dsAtk)]
  let gDsRes := Idle.settle gDsStack 20
  let dupSameOk := gDsStack.stack.size == 2 && afLife gDsRes ⟨1⟩ == 18
  -- (ii) Printed mixed `Afflict 1, afflict 2` -> prompts CR 603.3b trigger ordering -> loses 3 life (20 -> 17)
  let gDm0 := addPermanent (addPermanent afMain afDoubleMixed ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let dmAtk := (namedPermanent gDm0 "Dread-Curse Eternal Afflict Test").id
  let dmBlk := (namedPermanent gDm0 "Stone Wall Afflict Test").id
  let gDmRaw := mustApply (afAttackIntoBlockers gDm0 #[dmAtk]) ⟨1⟩ (.declareBlockers #[(dmBlk, dmAtk)])
  let dmPromptedOrder := gDmRaw.pending == .chooseTriggerToStack ⟨0⟩ && gDmRaw.waitingTriggers.size == 2
  let gDmStack := afStackWaitingTriggers gDmRaw
  let gDmRes := Idle.settle gDmStack 20
  let dupMixedOk := dmPromptedOrder && gDmStack.stack.size == 2 && afLife gDmRes ⟨1⟩ == 17
  -- (iii) *Stifle* counters ONE trigger of `Afflict 1, afflict 2` -> defending player loses 1 or 2 life (NOT 3!)
  let gSt0 := addToHand (addPermanent (addPermanent afMain afDoubleMixed ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afStifle ⟨1⟩
  let stAtk := (namedPermanent gSt0 "Dread-Curse Eternal Afflict Test").id
  let stBlk := (namedPermanent gSt0 "Stone Wall Afflict Test").id
  let stCard := (handCardNamed gSt0 ⟨1⟩ "Stifle Afflict Test").id
  let gStStack := afDeclareBlockersToStack (afAttackIntoBlockers gSt0 #[stAtk]) #[(stBlk, stAtk)]
  let topTrigId := gStStack.stack.back!.objectId
  let gStP1 := afEveryColor (mustApply gStStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gStDone := Idle.settle (mustApply (mustApply (mustApply gStP1 ⟨1⟩ (.cast stCard)) ⟨1⟩ (.target (.card topTrigId))) ⟨1⟩ .pay) 30
  let stifleOneOk :=
    gStStack.stack.size == 2 &&
    (afLife gStDone ⟨1⟩ == 19 || afLife gStDone ⟨1⟩ == 18)
  -- (iv) Two global Afflict 1 lords + vanilla 2/2 -> 2 triggers -> defending player loses 2 life (20 -> 18)
  let gGl0 := addPermanent (addPermanent (addPermanent (addPermanent afMain afGlobalLord ⟨0⟩ ⟨0⟩) afGlobalLord ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let glBear := (namedPermanent gGl0 "Vanilla Bear Afflict Test").id
  let glBlk := (namedPermanent gGl0 "Stone Wall Afflict Test").id
  let gGlStack := afDeclareBlockersToStack (afAttackIntoBlockers gGl0 #[glBear]) #[(glBlk, glBear)]
  let gGlRes := Idle.settle gGlStack 20
  let doubleLordOk := gGlStack.stack.size == 2 && afLife gGlRes ⟨1⟩ == 18
  -- (v) Printed Afflict 2 + Global Lord (Afflict 1) + Equipment (Afflict 2) -> 3 triggers -> loses 5 life (20 -> 15)!
  let gTri0 := afEveryColor (addPermanent (addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afGlobalLord ⟨0⟩ ⟨0⟩) afEquipment ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let triAtk := (namedPermanent gTri0 "Khenra Eternal Afflict Test").id
  let triEq := (namedPermanent gTri0 "Blade of Affliction Test").id
  let triBlk := (namedPermanent gTri0 "Stone Wall Afflict Test").id
  let gTriEq := Idle.settle (mustApply (mustApply (mustApply gTri0 ⟨0⟩ (.activate triEq 0)) ⟨0⟩ (.target (.permanent triAtk))) ⟨0⟩ .pay) 20
  let gTriStack := afDeclareBlockersToStack (afAttackIntoBlockers gTriEq #[triAtk]) #[(triBlk, triAtk)]
  let gTriRes := Idle.settle gTriStack 30
  let tripleStackOk := gTriStack.stack.size == 3 && afLife gTriRes ⟨1⟩ == 15
  -- (vi) Double-cast temporary grant (`Curse of Affliction`: Afflict 2) on vanilla 2/2 -> 2 triggers -> loses 4 life (20 -> 16), then expires at cleanup!
  let gDc0 := addToHand (addToHand (afEveryColor (addPermanent (addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) afGrantSpell ⟨0⟩) afGrantSpell ⟨0⟩
  let dcBear := (namedPermanent gDc0 "Vanilla Bear Afflict Test").id
  let dcBlk := (namedPermanent gDc0 "Stone Wall Afflict Test").id
  let dcSp1 := (handCardNamed gDc0 ⟨0⟩ "Curse of Affliction Test").id
  let gDc1 := Idle.settle (mustApply (mustApply (mustApply gDc0 ⟨0⟩ (.cast dcSp1)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let dcSp2 := (handCardNamed gDc1 ⟨0⟩ "Curse of Affliction Test").id
  let gDc2 := Idle.settle (mustApply (mustApply (mustApply gDc1 ⟨0⟩ (.cast dcSp2)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let gDcStack := afDeclareBlockersToStack (afAttackIntoBlockers gDc2 #[dcBear]) #[(dcBlk, dcBear)]
  let gDcRes := Idle.settle gDcStack 20
  let gDcNext := afNextMainOf gDcRes ⟨1⟩
  let doubleTempOk :=
    gDcStack.stack.size == 2 &&
    afLife gDcRes ⟨1⟩ == 16 &&
    onBattlefield gDcNext "Vanilla Bear Afflict Test" &&
    gDcNext.effectiveKeywords (gDcNext.object! dcBear) == #[]
  dupSameOk && dupMixedOk && stifleOneOk && doubleLordOk && tripleStackOk && doubleTempOk

/-! ### 5. CR 613 Layers (1a, 3, 6), Face-Down (CR 708.2a), CR 603.2d Doubling, Multiplayer, 2HG & Replay -/

-- 5a. Layer 1a Copy (CR 707.2) and Layer 3 Text-Change immunity (CR 612.2)
#guard
  -- Clone copying Hasty Eternal (Haste, Afflict 1) copies Afflict 1 and triggers when blocked!
  let gCp0 := addPermanent (addPermanent (addToHand (afEveryColor afMain ⟨0⟩ 6) afClone ⟨0⟩) afHasteAfflict1 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let hrId := (namedPermanent gCp0 "Hasty Eternal Afflict Test").id
  let cpBlk := (namedPermanent gCp0 "Stone Wall Afflict Test").id
  let clCard := (handCardNamed gCp0 ⟨0⟩ "Afflict Clone Test").id
  let gCpPrompt := mustApply (mustApply (mustApply (mustApply gCp0 ⟨0⟩ (.cast clCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpEnt : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some hrId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gCpPrompt 20
    | _ => Idle.settle gCpPrompt 20
  let clonePerm? := gCpEnt.battlefield.find? fun o => o.id != hrId && gCpEnt.name o == "Hasty Eternal Afflict Test"
  let copyPrintedOk :=
    match clonePerm? with
    | none => false
    | some cl =>
      let gClStack := afDeclareBlockersToStack (afAttackIntoBlockers gCpEnt #[cl.id]) #[(cpBlk, cl.id)]
      let gClRes := Idle.settle gClStack 20
      gClStack.stack.size == 1 && afLife gClRes ⟨1⟩ == 19
  -- Clone copying a vanilla creature with a temporary Layer 6 Afflict 2 grant does NOT copy Afflict!
  let gT0 := addPermanent (addToHand (afEveryColor afMain ⟨0⟩ 6) afClone ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩
  let tSrc := (namedPermanent gT0 "Vanilla Bear Afflict Test").id
  let gT1 := gT0.createEffect
    (.layered (.objects #[tSrc]) (.abilities { keywords := #[.counted .afflict 2] } .none) .untilEndOfTurn)
  let tClCard := (handCardNamed gT1 ⟨0⟩ "Afflict Clone Test").id
  let gTPrompt := mustApply (mustApply (mustApply (mustApply gT1 ⟨0⟩ (.cast tClCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gTEnt : Game :=
    match gTPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some tSrc) with
      | some cid => Idle.settle (mustApply gTPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gTPrompt 20
    | _ => Idle.settle gTPrompt 20
  let tClone? := gTEnt.battlefield.find? fun o => o.id != tSrc && gTEnt.name o == "Vanilla Bear Afflict Test"
  let tempNotCopiedOk :=
    (gTEnt.effectiveKeywords (gTEnt.object! tSrc)).contains (.counted .afflict 2) &&
    match tClone? with
    | some cl => !(gTEnt.effectiveKeywords cl).contains (.counted .afflict 2)
    | none => false
  -- Layer 3 Text-Change immunity (CR 612.2): text changes leave Afflict intact and triggering!
  let gTc0 := addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let tcAtk := (namedPermanent gTc0 "Khenra Eternal Afflict Test").id
  let tcBlk := (namedPermanent gTc0 "Stone Wall Afflict Test").id
  let gTc1 := gTc0.createEffect (.layered (.objects #[tcAtk]) (.text (.replaceColorWord .black .blue)) .untilEndOfTurn)
    |>.createEffect (.layered (.objects #[tcAtk]) (.text (.replaceCreatureType .zombie .elf)) .untilEndOfTurn)
  let gTcStack := afDeclareBlockersToStack (afAttackIntoBlockers gTc1 #[tcAtk]) #[(tcBlk, tcAtk)]
  let gTcRes := Idle.settle gTcStack 20
  let textChangeOk := gTcStack.stack.size == 1 && afLife gTcRes ⟨1⟩ == 18
  copyPrintedOk && tempNotCopiedOk && textChangeOk

-- 5b. Layer 6 Grants: Tribal lord (`Other Zombies you control`), Aura, Emblem, Token with Afflict,
-- `Max speed —` (incl. CR 702.178b non-battlefield guard), `Solved —`, `∞ —`, and `Backup`
#guard
  -- Tribal lord (`Other Zombies you control have afflict 2`) grants to other Zombie, NOT itself and NOT Bear
  let gTr0 := addPermanent (addPermanent (addPermanent (addPermanent afMain afTribalLord ⟨0⟩ ⟨0⟩) afVanillaZombie ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let trLord := (namedPermanent gTr0 "Eternal Chieftain Afflict Test").id
  let trZomb := (namedPermanent gTr0 "Walking Corpse Afflict Test").id
  let trBear := (namedPermanent gTr0 "Vanilla Bear Afflict Test").id
  let trBlk := (namedPermanent gTr0 "Stone Wall Afflict Test").id
  let gTrZombRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gTr0 #[trZomb]) #[(trBlk, trZomb)]) 20
  let gTrLordStack := afDeclareBlockersToStack (afAttackIntoBlockers gTr0 #[trLord]) #[(trBlk, trLord)]
  let gTrBearStack := afDeclareBlockersToStack (afAttackIntoBlockers gTr0 #[trBear]) #[(trBlk, trBear)]
  let tribalOk :=
    afLife gTrZombRes ⟨1⟩ == 18 &&
    gTrLordStack.stack.isEmpty &&
    gTrBearStack.stack.isEmpty
  -- Aura grant
  let gAu0 := addPermanent (addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let auBear := namedPermanent gAu0 "Vanilla Bear Afflict Test"
  let auBlk := (namedPermanent gAu0 "Stone Wall Afflict Test").id
  let gAu1 := addAttachedAura gAu0 afAura auBear ⟨0⟩ ⟨0⟩
  let gAuRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gAu1 #[auBear.id]) #[(auBlk, auBear.id)]) 20
  let auraOk := afLife gAuRes ⟨1⟩ == 18
  -- Command-zone Emblem grant
  let embDef : CardDef := {
    name := "Afflict Emblem"
    types := #[]
    staticAbilities := afGlobalLord.staticAbilities
  }
  let gEmb0 := (addPermanent (addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩).createCommandObject ⟨0⟩ embDef
  let embBear := (namedPermanent gEmb0 "Vanilla Bear Afflict Test").id
  let embBlk := (namedPermanent gEmb0 "Stone Wall Afflict Test").id
  let gEmbRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gEmb0 #[embBear]) #[(embBlk, embBear)]) 20
  let emblemOk := afLife gEmbRes ⟨1⟩ == 19
  -- Token created with haste and Afflict 2 attacks immediately and causes 2 life loss when blocked!
  let gTk0 := addPermanent (addToHand (afEveryColor afMain ⟨0⟩ 4) afTokenMaker ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let tkSpell := (handCardNamed gTk0 ⟨0⟩ "Raise Afflicted Test").id
  let tkBlk := (namedPermanent gTk0 "Stone Wall Afflict Test").id
  let gTk1 := Idle.settle (mustApply (mustApply gTk0 ⟨0⟩ (.cast tkSpell)) ⟨0⟩ .pay) 20
  let tkObj? := gTk1.battlefield.find? fun o => o.printed.isToken && gTk1.controlledBy o ⟨0⟩ && gTk1.hasSubtype o .zombie
  let tokenOk :=
    match tkObj? with
    | none => false
    | some tk =>
      let gTkStack := afDeclareBlockersToStack (afAttackIntoBlockers gTk1 #[tk.id]) #[(tkBlk, tk.id)]
      let gTkRes := Idle.settle gTkStack 20
      gTkStack.stack.size == 1 && afLife gTkRes ⟨1⟩ == 18
  -- Max speed — Afflict 2: inactive at speed 3, active at speed 4 on battlefield, NEVER granted in hand (CR 702.178b)!
  let gMs0 := addPermanent (addToHand (addPermanent afMain afMaxSpeedCard ⟨0⟩ ⟨0⟩) afMaxSpeedCard ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let msId := (namedPermanent gMs0 "Speed Eternal Afflict Test").id
  let msBlk := (namedPermanent gMs0 "Stone Wall Afflict Test").id
  let msHandId := (handCardNamed gMs0 ⟨0⟩ "Speed Eternal Afflict Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let gMs3Stack := afDeclareBlockersToStack (afAttackIntoBlockers gMs3 #[msId]) #[(msBlk, msId)]
  let gMs4Res := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gMs4 #[msId]) #[(msBlk, msId)]) 20
  let maxSpeedOk :=
    gMs3Stack.stack.isEmpty &&
    afLife gMs4Res ⟨1⟩ == 18 &&
    (gMs4.effectiveKeywords (gMs4.object! msHandId)).isEmpty
  -- Solved — Creatures you control have afflict 1
  let gSol0 := addPermanent (addPermanent (addPermanent afMain afSolvedCase ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let solCase := (namedPermanent gSol0 "Case of the Afflicted Test").id
  let solBear := (namedPermanent gSol0 "Vanilla Bear Afflict Test").id
  let solBlk := (namedPermanent gSol0 "Stone Wall Afflict Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCase)
  let solvedOk :=
    (afDeclareBlockersToStack (afAttackIntoBlockers gSol0 #[solBear]) #[(solBlk, solBear)]).stack.isEmpty &&
    afLife (Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gSol1 #[solBear]) #[(solBlk, solBear)]) 20) ⟨1⟩ == 19
  -- ∞ — Afflict 2
  let gInf0 := addPermanent (addPermanent afMain afInfinityCard ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let infId := (namedPermanent gInf0 "Harnessed Eternal Afflict Test").id
  let infBlk := (namedPermanent gInf0 "Stone Wall Afflict Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (afDeclareBlockersToStack (afAttackIntoBlockers gInf0 #[infId]) #[(infBlk, infId)]).stack.isEmpty &&
    afLife (Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gInf1 #[infId]) #[(infBlk, infId)]) 20) ⟨1⟩ == 18
  -- Backup 1 + Afflict 2 transfers Afflict 2 onto another creature until EOT!
  let gBk0 := addPermanent (addPermanent (addToHand (afEveryColor afMain ⟨0⟩ 6) afBackupCard ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let bkBear := (namedPermanent gBk0 "Vanilla Bear Afflict Test").id
  let bkBlk := (namedPermanent gBk0 "Stone Wall Afflict Test").id
  let bkCard := (handCardNamed gBk0 ⟨0⟩ "Afflict Instructor Test").id
  let gBkEtb := mustApply (mustApply (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBear))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gBkResolved #[bkBear]) #[(bkBlk, bkBear)]) 20
  let backupOk :=
    gBkRes.power (gBkRes.object! bkBear) == 3 &&
    afLife gBkRes ⟨1⟩ == 18
  tribalOk && auraOk && emblemOk && tokenOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 5c. Layer 6 Removals, Timestamps (CR 613.7a), `cantHaveKeywords` (CR 101.2),
-- Dependencies (CR 613.8), and Keyword Predicates (battlefield & graveyard)
#guard
  -- Selective `loseKeywords` removes Afflict 2 while preserving Afflict 1 on `Afflict 1, afflict 2`!
  let gRem0 := addToHand (afEveryColor (addPermanent (addPermanent afMain afDoubleMixed ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) afLoseAfflict2 ⟨0⟩
  let remId := (namedPermanent gRem0 "Dread-Curse Eternal Afflict Test").id
  let remBlk := (namedPermanent gRem0 "Stone Wall Afflict Test").id
  let remSpell := (handCardNamed gRem0 ⟨0⟩ "Soothe Afflict Test").id
  let gRem1 := Idle.settle (mustApply (mustApply (mustApply gRem0 ⟨0⟩ (.cast remSpell)) ⟨0⟩ (.target (.permanent remId))) ⟨0⟩ .pay) 20
  let gRemStack := afDeclareBlockersToStack (afAttackIntoBlockers gRem1 #[remId]) #[(remBlk, remId)]
  let gRemRes := Idle.settle gRemStack 20
  let selectiveLoseOk := gRemStack.stack.size == 1 && afLife gRemRes ⟨1⟩ == 19
  -- `loseAllAbilities` BEFORE declare blockers prevents Afflict from triggering
  let gLa0 := addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let laId := (namedPermanent gLa0 "Khenra Eternal Afflict Test").id
  let laBlk := (namedPermanent gLa0 "Stone Wall Afflict Test").id
  let gLa1 := gLa0.createEffect (.layered (.objects #[laId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllBeforeOk := (afDeclareBlockersToStack (afAttackIntoBlockers gLa1 #[laId]) #[(laBlk, laId)]).stack.isEmpty
  -- CR 613.7a timestamps: loseAll then grant Afflict 1 -> triggers; grant Afflict 1 then loseAll -> does NOT trigger
  let gTsA0 := addPermanent (addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let tsAId := (namedPermanent gTsA0 "Vanilla Bear Afflict Test").id
  let tsABlk := (namedPermanent gTsA0 "Stone Wall Afflict Test").id
  let gTsA2 := (gTsA0.createEffect (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[.counted .afflict 1] } .none) .untilEndOfTurn)
  let tsLoseThenGrantOk := (afDeclareBlockersToStack (afAttackIntoBlockers gTsA2 #[tsAId]) #[(tsABlk, tsAId)]).stack.size == 1
  let gTsB2 := (gTsA0.createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[.counted .afflict 1] } .none) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)
  let tsGrantThenLoseOk := (afDeclareBlockersToStack (afAttackIntoBlockers gTsB2 #[tsAId]) #[(tsABlk, tsAId)]).stack.isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses opponent's Afflict 1 (printed & later-granted), keeps Afflict 2!
  let gCh0 := addPermanent (addPermanent (addPermanent afMain afDoubleMixed ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afCantHaveAfflict1 ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Dread-Curse Eternal Afflict Test").id
  let chBlk := (namedPermanent gCh0 "Stone Wall Afflict Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[.counted .afflict 1] } .none) .untilEndOfTurn)
  let gChStack := afDeclareBlockersToStack (afAttackIntoBlockers gCh1 #[chId]) #[(chBlk, chId)]
  let gChRes := Idle.settle gChStack 20
  let cantHaveOk := gChStack.stack.size == 1 && afLife gChRes ⟨1⟩ == 18
  -- CR 613.8 Layer 6 dependency: `"Creatures with afflict have menace."` + `"Creatures you control have afflict 1."`
  -- in BOTH timestamp orders!
  let gDep1 := addPermanent (addPermanent (addPermanent afMain afPredicateDepMenace ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afGlobalLord ⟨0⟩ ⟨0⟩
  let depBear1 := (namedPermanent gDep1 "Vanilla Bear Afflict Test").id
  let gDep2 := addPermanent (addPermanent (addPermanent afMain afGlobalLord ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afPredicateDepMenace ⟨0⟩ ⟨0⟩
  let depBear2 := (namedPermanent gDep2 "Vanilla Bear Afflict Test").id
  let depOk :=
    gDep1.hasMenace (gDep1.object! depBear1) &&
    gDep2.hasMenace (gDep2.object! depBear2)
  -- Keyword predicates: `"Creatures with afflict get +1/+1"` (includes Afflict 0!),
  -- `"Creatures without afflict can't block"`, and graveyard creature-with-afflict query!
  let gPr0 := insertObject
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent afMain afPredicateBuff ⟨0⟩ ⟨0⟩) afWithoutCantBlock ⟨0⟩ ⟨0⟩) afZeroAfflict ⟨0⟩ ⟨0⟩) afVanilla22 ⟨1⟩ ⟨1⟩) afEternal2 ⟨1⟩ ⟨1⟩)
    afHasteAfflict1 ⟨0⟩ (.graveyard ⟨0⟩)
  let prZ := (namedPermanent gPr0 "Merciful Eternal Afflict Test").id
  let prVan := (namedPermanent gPr0 "Vanilla Bear Afflict Test").id
  let prEtn := (namedPermanent gPr0 "Khenra Eternal Afflict Test").id
  let gPrBlk := afAttackIntoBlockers gPr0 #[prZ]
  let gyAfflictMatches :=
    EvalExpr.evalObjects gPr0 { controller := ⟨0⟩ }
      (.inZones .yourGraveyard (.all #[.hasType .creature, .hasKeyword (.param (.counted .afflict))]))
  let predOk :=
    gPr0.power (gPr0.object! prZ) == 3 && gPr0.toughness (gPr0.object! prZ) == 3 &&
    gPr0.power (gPr0.object! prEtn) == 3 && gPr0.toughness (gPr0.object! prEtn) == 3 &&
    gPr0.power (gPr0.object! prVan) == 2 &&
    !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prZ) &&
    gPrBlk.canBlock (gPrBlk.object! prEtn) (gPrBlk.object! prZ) &&
    afIsErr (gPrBlk.declareBlockers ⟨1⟩ #[(prVan, prZ)]) &&
    afIsOk (gPrBlk.declareBlockers ⟨1⟩ #[(prEtn, prZ)]) &&
    gyAfflictMatches.size == 1
  selectiveLoseOk && loseAllBeforeOk && tsLoseThenGrantOk && tsGrantThenLoseOk &&
    cantHaveOk && depOk && predOk

-- 5d. Face-down Morph masking (CR 708.2a): hidden while face down, works if turned face up before
-- blockers, does NOT retroactively trigger if turned face up after blockers, and Layer 6 grant works face down
#guard
  let gFd0 := afEveryColor (addPermanent (addPermanent afMain afMorphEternal ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let mId := (namedPermanent gFd0 "Masked Eternal Afflict Test").id
  let mBlk := (namedPermanent gFd0 "Stone Wall Afflict Test").id
  let gFd := setFaceDown gFd0 mId true
  -- (i) Face down when blocked -> no Afflict trigger, defending player stays at 20
  let gFdStack := afDeclareBlockersToStack (afAttackIntoBlockers gFd #[mId]) #[(mBlk, mId)]
  let faceDownNoTrig := gFdStack.stack.isEmpty && afLife gFdStack ⟨1⟩ == 20
  -- (ii) Turning face up AFTER blockers are declared (in declare-blockers priority) does NOT retroactively trigger Afflict!
  let gTurnedAfter := Idle.settle (mustApply (mustApply (afEveryColor gFdStack ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let afterBlockNoRetroOk :=
    !(gTurnedAfter.object! mId).status.faceDown &&
    gTurnedAfter.stack.isEmpty &&
    afLife gTurnedAfter ⟨1⟩ == 20
  -- (iii) Turning face up BEFORE blockers are declared -> Afflict 2 triggers -> defending player loses 2 life (20 -> 18)!
  let gTurnedBefore := Idle.settle (mustApply (mustApply gFd ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gBeforeStack := afDeclareBlockersToStack (afAttackIntoBlockers gTurnedBefore #[mId]) #[(mBlk, mId)]
  let gBeforeRes := Idle.settle gBeforeStack 20
  let beforeBlockTriggersOk :=
    gBeforeStack.stack.size == 1 &&
    afLife gBeforeRes ⟨1⟩ == 18
  -- (iv) Face-down Morph granted Afflict 2 in Layer 6 -> triggers while still face down -> defending player loses 2 life!
  let gFdGrant := gFd.createEffect
    (.layered (.objects #[mId]) (.abilities { keywords := #[.counted .afflict 2] } .none) .untilEndOfTurn)
  let gFdGrantStack := afDeclareBlockersToStack (afAttackIntoBlockers gFdGrant #[mId]) #[(mBlk, mId)]
  let gFdGrantRes := Idle.settle gFdGrantStack 20
  let faceDownGrantOk :=
    (gFdGrantRes.object! mId).status.faceDown &&
    gFdGrantStack.stack.size == 1 &&
    afLife gFdGrantRes ⟨1⟩ == 18
  faceDownNoTrig && afterBlockNoRetroOk && beforeBlockTriggersOk && faceDownGrantOk

-- 5e. CR 603.2d trigger doubling (Zombie doubler doubles Afflict; attack-trigger-only doubler does NOT per CR 509.3c),
-- 3-player FFA multiplayer, Two-Headed Giant joint blocking, shared team life, & team cantLoseLife
-- (CR 810.7 / 805.10b,d,e / 810.9a,h), and `Game.replayEvents` determinism
#guard
  -- (i) Zombie permanent trigger doubler DOUBLES Afflict 2 -> 2 triggers -> defending player loses 4 life (20 -> 16)
  let gZd0 := addPermanent (addPermanent (addPermanent afMain afZombieDoubler ⟨0⟩ ⟨0⟩) afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let zdAtk := (namedPermanent gZd0 "Khenra Eternal Afflict Test").id
  let zdBlk := (namedPermanent gZd0 "Stone Wall Afflict Test").id
  let gZdStack := afDeclareBlockersToStack (afAttackIntoBlockers gZd0 #[zdAtk]) #[(zdBlk, zdAtk)]
  let gZdRes := Idle.settle gZdStack 20
  let zombieDoublerOk := gZdStack.stack.size == 2 && afLife gZdRes ⟨1⟩ == 16
  -- (ii) Attack-trigger-only doubler does NOT double Afflict 2 (CR 509.3c) -> 1 trigger -> loses 2 life (20 -> 18)
  let gAd0 := addPermanent (addPermanent (addPermanent afMain afAttackDoubler ⟨0⟩ ⟨0⟩) afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let adAtk := (namedPermanent gAd0 "Khenra Eternal Afflict Test").id
  let adBlk := (namedPermanent gAd0 "Stone Wall Afflict Test").id
  let gAdStack := afDeclareBlockersToStack (afAttackIntoBlockers gAd0 #[adAtk]) #[(adBlk, adAtk)]
  let gAdRes := Idle.settle gAdStack 20
  let attackDoublerNoDoubleOk := gAdStack.stack.size == 1 && afLife gAdRes ⟨1⟩ == 18
  -- (iii) 3-player FFA: attack opp3A (Afflict 2, blocked) and opp3B (Afflict 3, blocked) ->
  -- opp3A loses 2 (20 -> 18) and opp3B loses 3 (20 -> 17); if opp3B doesn't block, opp3B stays at 20!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let g3p1 := addPermanent (addPermanent (addPermanent (addPermanent g3p0 afEternal2 ap3 ap3) afRedEternal3 ap3 ap3) afWall05 opp3A opp3A) afVanilla22 opp3B opp3B
  let a3 := (namedPermanent g3p1 "Khenra Eternal Afflict Test").id
  let b3 := (namedPermanent g3p1 "Neheb Eternal Afflict Test").id
  let blk3A := (namedPermanent g3p1 "Stone Wall Afflict Test").id
  let blk3B := (namedPermanent g3p1 "Vanilla Bear Afflict Test").id
  let g3pDecl := mustApply (skipToPending g3p1 .declareAttackers 40) ap3
    (.declareAttackers #[a3, b3] (each := #[some opp3A, some opp3B]))
  let g3pBlk1 := skipToPending g3pDecl .declareBlockers 40
  let g3pBothBlk2 := mustApply g3pBlk1 opp3A (.declareBlockers #[(blk3A, a3)])
  let g3pBothStack := afStackWaitingTriggers (mustApply g3pBothBlk2 opp3B (.declareBlockers #[(blk3B, b3)]))
  let g3pBothRes := Idle.settle g3pBothStack 30
  let g3pOneBlk2 := mustApply g3pBlk1 opp3A (.declareBlockers #[(blk3A, a3)])
  let g3pOneStack := afStackWaitingTriggers (mustApply g3pOneBlk2 opp3B (.declareBlockers #[]))
  let g3pOneRes := Idle.settle g3pOneStack 30
  let threePlayerOk :=
    g3pBothStack.stack.size == 2 &&
    afLife g3pBothRes opp3A == 18 &&
    afLife g3pBothRes opp3B == 17 &&
    g3pOneStack.stack.size == 1 &&
    afLife g3pOneRes opp3A == 18 &&
    afLife g3pOneRes opp3B == 20
  -- (iv) Two-Headed Giant (CR 810.7 / 805.10b,d,e / 810.9a,h):
  -- (a) Teammate `oppB` jointly blocks Afflict 3 attacker attacking `oppA` -> triggers once ->
  --     `oppA` loses 3 life -> shared team life drops 30 -> 27 ONCE (both `oppA` and `oppB` at 27, NOT 24)!
  -- (b) Unblocked against defending team -> no Afflict trigger!
  -- (c) Teammate `oppB` controls `"You can't lose life."` -> CR 810.9h prevents Afflict life loss across team (stays 30)!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let oppTeam := g2h0.livingPlayers.filter fun pl => pl.id != p0 && !g2h0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g2h1 := addPermanent (addPermanent g2h0 afRedEternal3 p0 p0) afWall05 oppB oppB
  let r2h := (namedPermanent g2h1 "Neheb Eternal Afflict Test").id
  let blkB2h := (namedPermanent g2h1 "Stone Wall Afflict Test").id
  let g2hBlk := afAttackIntoBlockers g2h1 #[r2h] (defender := oppA)
  let g2hBlockedStack := afDeclareBlockersToStack g2hBlk #[(blkB2h, r2h)]
  let g2hBlockedRes := Idle.settle g2hBlockedStack 20
  let g2hUnbStack := afDeclareBlockersToStack g2hBlk #[]
  let g2hLock := addPermanent g2h1 afYouCantLoseLife oppB oppB
  let g2hLockRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers g2hLock #[r2h] (defender := oppA)) #[(blkB2h, r2h)]) 20
  let g2hLethal := g2h1.loseLife oppA 27
  let g2hLethalRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers g2hLethal #[r2h] (defender := oppA)) #[(blkB2h, r2h)]) 30
  let twoHgOk :=
    g2hBlockedStack.stack.size == 1 &&
    afLife g2hBlockedRes oppA == 27 &&
    afLife g2hBlockedRes oppB == 27 &&
    g2hUnbStack.stack.isEmpty &&
    afLife g2hLockRes oppA == 30 &&
    afLife g2hLockRes oppB == 30 &&
    g2hLethalRes.over &&
    g2hLethalRes.step == .declareBlockers &&
    afLife g2hLethalRes oppA == 0 &&
    afLife g2hLethalRes oppB == 0
  -- (v) Deterministic `Game.replayEvents` replay matches live post-combat state!
  let gRp0 := addPermanent (addPermanent afMain afDoubleMixed ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let rpAtk := (namedPermanent gRp0 "Dread-Curse Eternal Afflict Test").id
  let rpBlk := (namedPermanent gRp0 "Stone Wall Afflict Test").id
  let gRpEnd := skipTo (afDeclareBlockersToStack (afAttackIntoBlockers gRp0 #[rpAtk]) #[(rpBlk, rpAtk)]) .postcombatMain 100
  let replayed := Game.replayEvents gRpEnd.events
  let replayOk :=
    replayed == gRpEnd &&
    afLife replayed ⟨1⟩ == 17
  zombieDoublerOk && attackDoublerNoDoubleOk && threePlayerOk && twoHgOk && replayOk

end Mtg.Engine.Tests
