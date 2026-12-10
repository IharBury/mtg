import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Poisonous (CR 702.70)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.70 (`702.70a–b`):
- Parser, AST, `CountedKeyword.poisonous`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `HasTextChange` identity,
  negative bare/invalid parse guards, and `renderFullOracle` structural `BEq CardDef`
  round-trips across standalone, inline, duplicate, static/tribal/temporary/mass grant,
  Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup,
  keyword-predicate (`with` / `without poisonous`), `loseKeywords`, and `cantHaveKeywords`
  Oracle forms
- CR 702.70a core combat-damage semantics: unblocked attacker triggers on combat damage to
  a player (using the stack with priority before poison counters are given, giving `N` poison
  counters independent of combat damage amount); blocked with 0 trample damage, 0-power
  unblocked attacker, attacking a planeswalker, noncombat damage to a player, fully prevented
  combat damage (Fog / protection from color / finite prevention), and combat damage redirected
  to a creature do NOT trigger; partial prevention leaving ≥ 1 combat damage and damage
  doublers still trigger for exact `N` poison counters; Trample excess damage (including
  simultaneous lethal combat death per CR 113.7a); First strike & Double strike (two separate
  triggers across first-strike and regular combat damage steps); `Poisonous 0` triggering onto
  the stack without placing counters or firing `putCounters` triggers
- CR 104.3d / 704.5c poison loss SBA & timing contrast with Toxic (CR 702.164) and Infect
  (CR 702.90): surviving at 9 poison while Poisonous 1 is on the stack (and Stifling it) vs.
  immediate SBA loss from Toxic 1; stacking Poisonous with Infect and with Toxic; `lifeTotalCantChange`,
  `damageReducesLifeToAtLeastOne`, `cantLoseGame`, `damageCantBePrevented` overriding player
  protection, *All Will Be One* (`putCounters` on players), and *Corrupted* (`≥ 3` poison)
- Mid-stack resolution & CR 113.7a / 400.7 / 702.26b edge cases: attacker destroyed, bounced,
  blinked, phased out, loses all abilities, or changes controller while trigger is on stack
  still resolves and gives `N` poison counters; crewed Vehicle with Poisonous; multiple
  combat phases in one turn
- CR 702.70b cumulative multiple instances: printed duplicate `Poisonous 1, poisonous 1`,
  mixed `Poisonous 1, poisonous 2`, *Virulent Sliver* stacking (`All Sliver creatures have
  poisonous 1` x2) + *Snake Cult Initiation* Aura grant, *Stifle* countering one trigger
  while the other resolves, and double-cast temporary grant with cleanup expiry (CR 514.2)
- CR 613 Layers 1a, 3, and 6: clones/copies (CR 707.2), Layer 3 text-change immunity
  (CR 612.2), Layer 6 grants (global & tribal statics, Equipment, Aura, Emblem, tokens,
  `Max speed —` incl. CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup),
  Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps,
  CR 101.2 `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, and `"with"`/`"without poisonous"`
  predicates
- Face-down Morph/Manifest masking (CR 708.2a: hidden face down, turning face up before
  vs. after combat damage is dealt, and Layer 6 grant while face down)
- CR 603.2d trigger doubling (permanent & combat-damage trigger doublers double Poisonous;
  noncombat-damage & attack-trigger-only doublers do not)
- Multiplayer 3-player FFA (separate damaged-player tracking and CR 800.4 departed-player
  guard), Two-Headed Giant CR 810.7 / 810.8d / 810.10 (15-poison team threshold across
  teammates), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def poMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def poEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def poRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def poPoison (g : Game) (p : PlayerId) : Nat :=
  (g.player p).poison

private def poLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def poStackWaitingTriggers (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack _ => go (applyIdle g) n
      | _ => g
  go g 16

/-- Advance from precombat main into declare blockers with `attackerIds` attacking `defender`
(or `pwId?` if attacking a planeswalker). -/
private def poAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let act : Action :=
    match pwId? with
    | some pwId => .declareAttackers attackerIds (planeswalkers := attackerIds.map (fun _ => some pwId))
    | none => .declareAttackers attackerIds (defender := some defender)
  let g2 := mustApply g1 p act
  skipToPending g2 .declareBlockers 40

/-- Advance from declare blockers (after blockers have been declared) into the next
`Step.combatDamage` right after combat damage is dealt and any resulting triggers are
stacked on the stack (without resolving the stack). -/
private def poAdvanceToCombatDamageStack (g : Game) : Game :=
  let rec go (g : Game) (enteredDmg : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else if enteredDmg && g.step == .combatDamage then
        match g.pending with
        | .chooseTriggerToStack _ => go (applyIdle g) true n
        | .assignCombatDamage _ _ => go (applyIdle g) true n
        | _ => g
      else if enteredDmg && g.step != .combatDamage then
        g
      else
        let g' := applyIdle g
        let entered' := enteredDmg || g'.step == .combatDamage
        go g' entered' n
  go g false 60

/-- Declare blockers and advance directly to the combat-damage step with triggers on the stack
(without resolving those triggers). -/
private def poBlockToCombatDamageStack (g : Game) (blocks : Array (ObjectId × ObjectId) := #[]) : Game :=
  let bp := g.currentBlockersPlayer
  let g1 := mustApply g bp (.declareBlockers blocks)
  poAdvanceToCombatDamageStack g1

/-- Attack with `attackerIds` (unblocked) and stop in `Step.combatDamage` right after combat
damage is dealt with triggers sitting on the stack. -/
private def poAttackUnblockedToDamageStack (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  poBlockToCombatDamageStack (poAttackIntoBlockers g attackerIds defender pwId?) #[]

/-- Advance from the first-strike combat damage step (after resolving its stack) into the
regular combat damage step with any regular-step triggers sitting on the stack. -/
private def poAdvanceToRegularDamageStack (g : Game) : Game :=
  let g1 := Idle.settle g 30
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else if g.step == .combatDamage && !g.pendingRegularCombatDamage then
        match g.pending with
        | .chooseTriggerToStack _ => go (applyIdle g) n
        | .assignCombatDamage _ _ => go (applyIdle g) n
        | _ => g
      else if g.step != .combatDamage then g
      else go (applyIdle g) n
  go g1 40

/-- Advance to the next `Step.precombatMain` of `p`. -/
private def poNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def poIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def poIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.70a–b) -/

private def poVirulentSliver : CardDef :=
  fromOracle [
    "Virulent Sliver Test", "{G}", "Creature — Sliver", "1/1",
    "All Sliver creatures have poisonous 1. (Whenever a Sliver deals combat damage to a player, that player gets a poison counter. A player with ten or more poison counters loses the game.)"
  ]

private def poSnakeCultInitiation : CardDef :=
  fromOracle [
    "Snake Cult Initiation Test", "{3}{B}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has poisonous 3. (Whenever it deals combat damage to a player, that player gets three poison counters. A player with ten or more poison counters loses the game.)"
  ]

private def poVenomousViper : CardDef :=
  fromOracle [
    "Venomous Viper Test", "{1}{G}", "Creature — Snake", "1/1",
    "Poisonous 2 (Whenever this creature deals combat damage to a player, that player gets two poison counters.)"
  ]

private def poBigVenomBeast : CardDef :=
  fromOracle [
    "Venomous Beast Test", "{3}{G}", "Creature — Beast", "5/5",
    "Poisonous 1"
  ]

private def poFlyingMosquito : CardDef :=
  fromOracle [
    "Swamp Mosquito Test", "{1}{B}", "Creature — Insect", "1/1",
    "Flying, poisonous 1"
  ]

private def poZeroPowerViper : CardDef :=
  fromOracle [
    "Toothless Viper Test", "{G}", "Creature — Snake", "0/2",
    "Poisonous 2"
  ]

private def poZeroPoisonous : CardDef :=
  fromOracle [
    "Harmless Snake Test", "{G}", "Creature — Snake", "2/2",
    "Poisonous 0"
  ]

private def poDoubleSame : CardDef :=
  fromOracle [
    "Twin-Fang Viper Test", "{2}{G}", "Creature — Snake", "2/2",
    "Poisonous 1, poisonous 1"
  ]

private def poDoubleMixed : CardDef :=
  fromOracle [
    "Elder Viper Test", "{3}{G}", "Creature — Snake", "2/2",
    "Poisonous 1, poisonous 2"
  ]

private def poTrampler : CardDef :=
  fromOracle [
    "Blight Charging Wurm Test", "{3}{G}", "Creature — Wurm", "4/2",
    "Trample, poisonous 2"
  ]

private def poFirstStriker : CardDef :=
  fromOracle [
    "Quickfang Viper Test", "{2}{G}", "Creature — Snake", "2/2",
    "First strike, poisonous 1"
  ]

private def poDoubleStriker : CardDef :=
  fromOracle [
    "Twin-Strike Viper Test", "{3}{G}{G}", "Creature — Snake", "2/2",
    "Double strike, poisonous 2"
  ]

private def poInfectAndPoisonous : CardDef :=
  fromOracle [
    "Phyrexian Viper Test", "{2}{G}", "Creature — Phyrexian Snake", "2/2",
    "Infect",
    "Poisonous 1"
  ]

private def poToxicAndPoisonous : CardDef :=
  fromOracle [
    "Skrelv Viper Test", "{2}{G}", "Creature — Phyrexian Snake", "2/2",
    "Toxic 1",
    "Poisonous 2"
  ]

private def poToxicOnly : CardDef :=
  fromOracle [
    "Pure Toxic Mite Test", "{1}{G}", "Creature — Phyrexian Mite", "2/2",
    "Toxic 1"
  ]

private def poPinger : CardDef :=
  fromOracle [
    "Spitting Cobra Test", "{2}{G}", "Creature — Snake", "1/1",
    "Poisonous 2",
    "{T}: Spitting Cobra Test deals 1 damage to any target."
  ]

private def poHasteViper : CardDef :=
  fromOracle [
    "Swift Viper Test", "{1}{R}{G}", "Creature — Snake", "2/2",
    "Haste",
    "Poisonous 1"
  ]

private def poMorphViper : CardDef :=
  fromOracle [
    "Masked Viper Test", "{2}{G}", "Creature — Snake", "2/2",
    "Poisonous 2",
    "Morph {1}{G}"
  ]

private def poVanilla11 : CardDef :=
  fromOracle [
    "Vanilla Footman 1/1 Test", "{W}", "Creature — Human Soldier", "1/1"
  ]

private def poVanilla22 : CardDef :=
  fromOracle [
    "Vanilla Bear 2/2 Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def poVanilla33 : CardDef :=
  fromOracle [
    "Vanilla Beast 3/3 Test", "{2}{G}", "Creature — Beast", "3/3"
  ]

private def poVanilla44 : CardDef :=
  fromOracle [
    "Vanilla Giant 4/4 Test", "{3}{G}", "Creature — Giant", "4/4"
  ]

private def poVanillaSliver : CardDef :=
  fromOracle [
    "Metallic Sliver Test", "{1}", "Artifact Creature — Sliver", "1/1"
  ]

private def poGlobalLord : CardDef :=
  fromOracle [
    "Venom Hive Test", "{2}{G}", "Enchantment",
    "Creatures you control have poisonous 1."
  ]

private def poTribalLord : CardDef :=
  fromOracle [
    "Snake Matriarch Test", "{2}{G}", "Creature — Snake", "2/2",
    "Other Snakes you control have poisonous 2."
  ]

private def poGrantSpell : CardDef :=
  fromOracle [
    "Coat in Venom Test", "{G}", "Instant",
    "Target creature gains poisonous 2 until end of turn."
  ]

private def poMassGrantSpell : CardDef :=
  fromOracle [
    "Swarm Venom Test", "{1}{G}", "Instant",
    "Creatures you control gain poisonous 1 until end of turn."
  ]

private def poEquipment : CardDef :=
  fromOracle [
    "Venomous Fang Blade Test", "{2}", "Artifact — Equipment",
    "Equipped creature has poisonous 2.",
    "Equip {1}"
  ]

private def poTokenMaker : CardDef :=
  fromOracle [
    "Summon Viper Test", "{1}{G}", "Sorcery",
    "Create a 1/1 green Snake creature token with poisonous 1."
  ]

private def poMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Viper Test", "{2}{G}", "Creature — Snake", "2/2",
    "Max speed — Poisonous 2"
  ]

private def poSolvedCase : CardDef :=
  fromOracle [
    "Case of the Venomous Fang Test", "{1}{G}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have poisonous 1."
  ]

private def poInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Viper Test", "{2}{G}", "Artifact Creature — Construct Snake", "2/2",
    "{1}: Harness Harnessed Viper Test.",
    "∞ — Poisonous 2"
  ]

private def poBackupCard : CardDef :=
  fromOracle [
    "Venom Instructor Test", "{3}{G}", "Creature — Human Druid", "2/2",
    "Backup 1",
    "Poisonous 2"
  ]

private def poPredicateBuff : CardDef :=
  fromOracle [
    "Venom Sanctuary Test", "{2}{G}", "Enchantment",
    "Creatures with poisonous get +1/+1."
  ]

private def poPredicateDepFlying : CardDef :=
  fromOracle [
    "Winged Venom Test", "{2}{G}", "Enchantment",
    "Creatures with poisonous have flying."
  ]

private def poWithoutCantBlock : CardDef :=
  fromOracle [
    "Venom Gate Test", "{2}{G}", "Enchantment",
    "Creatures without poisonous can't block."
  ]

private def poLosePoisonous2 : CardDef :=
  fromOracle [
    "Antivenom Test", "{W}", "Instant",
    "Target creature loses poisonous 2 until end of turn."
  ]

private def poLoseAllInstant : CardDef :=
  fromOracle [
    "Humble Viper Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def poCantHavePoisonous1 : CardDef :=
  fromOracle [
    "Purifying Ward Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have poisonous 1."
  ]

private def poClone : CardDef :=
  fromOracle [
    "Viper Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Viper Clone Test enter as a copy of any creature on the battlefield."
  ]

private def poStifle : CardDef :=
  fromOracle [
    "Stifle Poisonous Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def poMurder : CardDef :=
  fromOracle [
    "Destroy Viper Test", "{1}{B}", "Instant",
    "Destroy target creature."
  ]

private def poBounce : CardDef :=
  fromOracle [
    "Unsummon Viper Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def poBlink : CardDef :=
  fromOracle [
    "Blink Viper Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def poPhaseOutSpell : CardDef :=
  fromOracle [
    "Phase Out Viper Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def poStealInstant : CardDef :=
  fromOracle [
    "Steal Viper Test", "{2}{U}", "Instant",
    "Gain control of target creature until end of turn."
  ]

private def poFog : CardDef :=
  fromOracle [
    "Fog Poisonous Test", "{G}", "Instant",
    "Prevent all combat damage that would be dealt this turn."
  ]

private def poPreventTwo : CardDef := {
  name := "Partial Shield Test"
  manaCost := ManaCost.ofColor .white
  types := #[.instant]
  spellAbility := some {
    effect := {
      body := .installEffect (.applyReplacement .untilEndOfTurn
        (.preventDamageToPlayer .you (some (.const 2)))) } }
}

private def poDamageCantBePrevented : CardDef :=
  fromOracle [
    "Skullcrack Poisonous Test", "{1}{R}", "Instant",
    "Damage can't be prevented this turn."
  ]

private def poDamageDoubler : CardDef :=
  fromOracle [
    "Furnace Poisonous Test", "{1}{R}{R}", "Enchantment",
    "If a source would deal damage to a permanent or player, it deals double that damage to that permanent or player instead."
  ]

private def poPlatinumAngel : CardDef :=
  fromOracle [
    "Platinum Angel Test", "{7}", "Artifact Creature — Angel", "4/4",
    "Flying",
    "You can't lose the game and your opponents can't win the game."
  ]

private def poLifeCantChange : CardDef :=
  fromOracle [
    "Life Lock Test", "{2}{W}", "Instant",
    "Your life total can't change until end of turn."
  ]

private def poAngelsGrace : CardDef :=
  fromOracle [
    "Grace Floor Test", "{W}", "Instant",
    "Damage that would reduce your life total to less than 1 reduces it to 1 instead until end of turn."
  ]

private def poExtraCombat : CardDef :=
  fromOracle [
    "Relentless Venom Test", "{3}{R}", "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def poVehicle : CardDef :=
  fromOracle [
    "Venom Chariot Test", "{3}", "Artifact — Vehicle", "2/2",
    "Poisonous 2",
    "Crew 1"
  ]

private def poTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Poisonous", "{2}{W}", "Legendary Planeswalker — Tamiyo", "4",
    "+1: You gain 1 life."
  ]

private def poSliverDoubler : CardDef :=
  fromOracle [
    "Hive Echo Test", "{3}{G}", "Enchantment",
    "If a triggered ability of a Sliver you control triggers, that ability triggers an additional time."
  ]

private def poAttackDoubler : CardDef :=
  fromOracle [
    "Attack Echo Poisonous Test", "{2}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def poCombatDamageDoubler : CardDef := {
  name := "Combat Damage Echo Test"
  types := #[.enchantment]
  staticAbilities := #[
    .ruleModifying none (.trigger (.extraTrigger
      { zones := .battlefield, pred := .controlledBy .you } 1
      (some (.dealtDamage true false))))]
}

private def poNoncombatDamageDoubler : CardDef := {
  name := "Noncombat Damage Echo Test"
  types := #[.enchantment]
  staticAbilities := #[
    .ruleModifying none (.trigger (.extraTrigger
      { zones := .battlefield, pred := .controlledBy .you } 1
      (some (.dealtDamage false true))))]
}

private def poPlayerProtGreen : CardDef := {
  name := "Green Ward Test"
  types := #[.enchantment]
  staticAbilities := #[.ruleModifying none (.player (.protectionFrom .you (.color (.literal .green))))]
}

private def poRedirectSpell : CardDef :=
  fromOracle [
    "Redirect Poisonous Test", "{W}", "Instant",
    "Target creature you control gets +0/+1 until end of turn. Until end of turn, if damage would be dealt to you, it's dealt to that creature instead."
  ]

private def poAllWillBeOneWatcher : CardDef := {
  name := "Poison Counter Watcher Test"
  types := #[.enchantment]
  triggeredAbilities := #[{
    word := .whenever
    pattern := .putCounters (some .you) none .anyObject (includePlayers := true)
    effect := { body := .life (.gain .you (.const 1)) } }]
}

private def poCorruptedLord : CardDef := {
  name := "Corrupted Watcher Test"
  types := #[.enchantment]
  staticAbilities := #[StaticAbility.corruptedToxicLifelink]
}

-- 1a. Structural AST, keyword tags, expansion, TextChange identity, negative parse guards, and round-trips
#guard
  poVenomousViper.keywords == #[.counted .poisonous 2] &&
  poBigVenomBeast.keywords == #[.counted .poisonous 1] &&
  poFlyingMosquito.keywords == #[Keyword.flying, .counted .poisonous 1] &&
  poZeroPowerViper.keywords == #[.counted .poisonous 2] &&
  poZeroPoisonous.keywords == #[.counted .poisonous 0] &&
  poDoubleSame.keywords == #[.counted .poisonous 1, .counted .poisonous 1] &&
  poDoubleMixed.keywords == #[.counted .poisonous 1, .counted .poisonous 2] &&
  poInfectAndPoisonous.keywords == #[Keyword.infect, .counted .poisonous 1] &&
  poToxicAndPoisonous.keywords == #[.toxic 1, .counted .poisonous 2] &&
  (KeywordAbility.counted .poisonous 1).isCumulative &&
  (KeywordAbility.counted .poisonous 0).matchesTag (.param (.counted .poisonous)) &&
  (KeywordAbility.counted .poisonous 3).matchesTag (.param (.counted .poisonous)) &&
  !(KeywordAbility.counted .poisonous 1).matchesTag (.param .toxic) &&
  !(KeywordAbility.toxic 1).matchesTag (.param (.counted .poisonous)) &&
  KeywordTag.ofOracle? "poisonous" == some (.param (.counted .poisonous)) &&
  (KeywordTag.param (.counted .poisonous)).oracleName == "poisonous" &&
  CountedKeyword.ofOracle? "poisonous" == some .poisonous &&
  CountedKeyword.poisonous.oracleName == "poisonous" &&
  (KeywordAbility.counted .poisonous 1).displayOrder == 111 &&
  -- Pure CR 702.70a expansion check
  (let exp := KeywordAbility.expand (.counted .poisonous 3)
   exp.triggeredAbilities.size == 1 &&
   exp.staticAbilities.isEmpty &&
   exp.activatedAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   exp.triggeredAbilities[0]!.word == .whenever &&
   exp.triggeredAbilities[0]!.pattern ==
     .damageDealt (.sameAs .this) (.player .any) (combatOnly := true) &&
   exp.triggeredAbilities[0]!.grouping == .perPlayerInBatch &&
   exp.triggeredAbilities[0]!.effect.body ==
     .player (.giveCounters (.triggerPlayer .damagedPlayer) .poison (.const 3))) &&
  -- Layer 3 HasTextChange identity on `.counted .poisonous N` (CR 612.2)
  HasTextChange.applyTextChanges
    #[.replaceColorWord .green .blue, .replaceCreatureType .snake .goblin]
    (KeywordAbility.counted .poisonous 2) == .counted .poisonous 2 &&
  -- Negative parse guards: bare/word/negative/variable/extra-token Poisonous must fail
  Parser.parseKeywordAbility "poisonous" == none &&
  Parser.parseKeywordAbility "Poisonous" == none &&
  Parser.parseKeywordAbility "poisonous one" == none &&
  Parser.parseKeywordAbility "poisonous -1" == none &&
  Parser.parseKeywordAbility "poisonous X" == none &&
  Parser.parseKeywordAbility "poisonous 1 2" == none &&
  -- Structural `BEq CardDef` Oracle round-trips across every Poisonous surface
  [poVirulentSliver, poSnakeCultInitiation, poVenomousViper, poBigVenomBeast,
   poFlyingMosquito, poZeroPowerViper, poZeroPoisonous, poDoubleSame, poDoubleMixed,
   poTrampler, poFirstStriker, poDoubleStriker, poInfectAndPoisonous, poToxicAndPoisonous,
   poPinger, poHasteViper, poMorphViper, poGlobalLord, poTribalLord, poGrantSpell,
   poMassGrantSpell, poEquipment, poTokenMaker, poMaxSpeedCard, poSolvedCase,
   poInfinityCard, poBackupCard, poPredicateBuff, poPredicateDepFlying,
   poWithoutCantBlock, poLosePoisonous2, poCantHavePoisonous1, poVehicle].all poRoundtripOk

/-! ### 2. CR 702.70a: Core Combat Damage, Non-Trigger Guards, Trample & Strike Timing -/

-- 2a. Unblocked attacker triggers onto stack (priority before poison is given; amount is N, not damage),
-- blocked without trample does NOT trigger, 0-power does NOT trigger, planeswalker does NOT trigger,
-- noncombat damage does NOT trigger, and Poisonous 0 triggers onto stack without placing counters
#guard
  -- (i) 1/1 Poisonous 2 unblocked: combat damage deals 1 life loss, trigger sits on stack with 0 poison yet,
  -- resolving trigger gives 2 poison counters (not 1!)
  let g1 := addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩
  let v1 := (namedPermanent g1 "Venomous Viper Test").id
  let g1Stack := poAttackUnblockedToDamageStack g1 #[v1]
  let g1Res := Idle.settle g1Stack 20
  let basicTriggerOk :=
    g1Stack.step == .combatDamage &&
    g1Stack.stack.size == 1 &&
    poLife g1Stack ⟨1⟩ == 19 &&
    poPoison g1Stack ⟨1⟩ == 0 &&
    poPoison g1Res ⟨1⟩ == 2 &&
    poPoison g1Res ⟨0⟩ == 0
  -- (ii) 5/5 Poisonous 1 unblocked: deals 5 combat damage, gives exactly 1 poison counter (not 5!)
  let g2 := addPermanent poMain poBigVenomBeast ⟨0⟩ ⟨0⟩
  let b2 := (namedPermanent g2 "Venomous Beast Test").id
  let g2Res := Idle.settle (poAttackUnblockedToDamageStack g2 #[b2]) 20
  let fixedNOk := poLife g2Res ⟨1⟩ == 15 && poPoison g2Res ⟨1⟩ == 1
  -- (iii) Blocked creature without trample deals combat damage only to blocker -> NO Poisonous trigger
  let g3 := addPermanent (addPermanent poMain poBigVenomBeast ⟨0⟩ ⟨0⟩) poVanilla22 ⟨1⟩ ⟨1⟩
  let b3 := (namedPermanent g3 "Venomous Beast Test").id
  let blk3 := (namedPermanent g3 "Vanilla Bear 2/2 Test").id
  let g3Stack := poBlockToCombatDamageStack (poAttackIntoBlockers g3 #[b3]) #[(blk3, b3)]
  let blockedNoTrigOk := g3Stack.stack.isEmpty && poPoison g3Stack ⟨1⟩ == 0
  -- (iv) 0/2 Poisonous 2 unblocked deals 0 combat damage (CR 510.1a / 120.8) -> NO Poisonous trigger
  let g4 := addPermanent poMain poZeroPowerViper ⟨0⟩ ⟨0⟩
  let z4 := (namedPermanent g4 "Toothless Viper Test").id
  let g4Stack := poAttackUnblockedToDamageStack g4 #[z4]
  let zeroPowerNoTrigOk := g4Stack.stack.isEmpty && poPoison g4Stack ⟨1⟩ == 0
  -- (v) Attacking a planeswalker unblocked deals combat damage to planeswalker, NOT a player -> NO trigger
  let g5 := addPermanent (FraRulingTests.enterPermanent poMain poTestPlaneswalker ⟨1⟩) poVenomousViper ⟨0⟩ ⟨0⟩
  let v5 := (namedPermanent g5 "Venomous Viper Test").id
  let pw5 := (namedPermanent g5 "Test Walker Poisonous").id
  let g5Stack := poAttackUnblockedToDamageStack g5 #[v5] (pwId? := some pw5)
  let pwNoTrigOk :=
    g5Stack.stack.isEmpty &&
    poPoison g5Stack ⟨1⟩ == 0 &&
    (g5Stack.object! pw5).status.loyaltyCounters == 3
  -- (vi) Noncombat ping damage from a creature with Poisonous 2 to opponent -> NO Poisonous trigger
  let g6 := addPermanent poMain poPinger ⟨0⟩ ⟨0⟩
  let pingId := (namedPermanent g6 "Spitting Cobra Test").id
  let g6Res := Idle.settle (mustApply (mustApply g6 ⟨0⟩ (.activate pingId 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let noncombatNoTrigOk := poLife g6Res ⟨1⟩ == 19 && poPoison g6Res ⟨1⟩ == 0
  -- (vii) Poisonous 0 still triggers onto stack (priority window), resolves without adding counters
  -- and without firing `All Will Be One` (`putCounters` on players) trigger
  let g7 := addPermanent (addPermanent poMain poZeroPoisonous ⟨0⟩ ⟨0⟩) poAllWillBeOneWatcher ⟨0⟩ ⟨0⟩
  let z7 := (namedPermanent g7 "Harmless Snake Test").id
  let g7Stack := poAttackUnblockedToDamageStack g7 #[z7]
  let g7Res := Idle.settle g7Stack 20
  let poisonousZeroOk :=
    g7Stack.stack.size == 1 &&
    poPoison g7Res ⟨1⟩ == 0 &&
    poLife g7Res ⟨0⟩ == 20
  -- (viii) Two separate attackers with Poisonous hitting the same player simultaneously each trigger
  -- independently (CR 702.70a / 603.3b) -> 2 triggers -> 3 total poison counters!
  let g8 := addPermanent (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poBigVenomBeast ⟨0⟩ ⟨0⟩
  let v8 := (namedPermanent g8 "Venomous Viper Test").id
  let b8 := (namedPermanent g8 "Venomous Beast Test").id
  let g8Stack := poAttackUnblockedToDamageStack g8 #[v8, b8]
  let g8Res := Idle.settle g8Stack 20
  let twoAttackersOk :=
    g8Stack.stack.size == 2 &&
    poLife g8Stack ⟨1⟩ == 14 &&
    poPoison g8Stack ⟨1⟩ == 0 &&
    poPoison g8Res ⟨1⟩ == 3
  basicTriggerOk && fixedNOk && blockedNoTrigOk && zeroPowerNoTrigOk &&
    pwNoTrigOk && noncombatNoTrigOk && poisonousZeroOk && twoAttackersOk

-- 2b. Prevention (Fog / protection / partial prevention), damage doubling, Trample (incl. simultaneous
-- combat death per CR 113.7a), First strike, and Double strike
#guard
  -- (i) Fog prevents all combat damage -> NO Poisonous trigger
  let gFog0 := addToHand (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poFog ⟨1⟩
  let fogAtk := (namedPermanent gFog0 "Venomous Viper Test").id
  let fogCard := (handCardNamed gFog0 ⟨1⟩ "Fog Poisonous Test").id
  let gFogBlk := mustApply (poAttackIntoBlockers gFog0 #[fogAtk]) ⟨1⟩ (.declareBlockers #[])
  let gFogP1 := poEveryColor (mustApply gFogBlk ⟨0⟩ .pass) ⟨1⟩ 4
  let gFogCast := Idle.settle (mustApply (mustApply gFogP1 ⟨1⟩ (.cast fogCard)) ⟨1⟩ .pay) 20
  let gFogDmg := poAdvanceToCombatDamageStack gFogCast
  let fogNoTrigOk := gFogDmg.stack.isEmpty && poLife gFogDmg ⟨1⟩ == 20 && poPoison gFogDmg ⟨1⟩ == 0
  -- (ii) Partial prevention leaving ≥ 1 combat damage (5/5 Poisonous 1 with prevent 2 -> 3 damage dealt)
  -- STILL triggers for full N = 1 poison counter!
  let gPart0 := addToHand (addPermanent poMain poBigVenomBeast ⟨0⟩ ⟨0⟩) poPreventTwo ⟨1⟩
  let partAtk := (namedPermanent gPart0 "Venomous Beast Test").id
  let partCard := (handCardNamed gPart0 ⟨1⟩ "Partial Shield Test").id
  let gPartBlk := mustApply (poAttackIntoBlockers gPart0 #[partAtk]) ⟨1⟩ (.declareBlockers #[])
  let gPartP1 := poEveryColor (mustApply gPartBlk ⟨0⟩ .pass) ⟨1⟩ 4
  let gPartCast := Idle.settle (mustApply (mustApply gPartP1 ⟨1⟩ (.cast partCard)) ⟨1⟩ .pay) 20
  let gPartStack := poAdvanceToCombatDamageStack gPartCast
  let gPartRes := Idle.settle gPartStack 20
  let partialPrevOk :=
    gPartStack.stack.size == 1 &&
    poLife gPartRes ⟨1⟩ == 17 &&
    poPoison gPartRes ⟨1⟩ == 1
  -- (iii) Full finite prevention (1/1 Poisonous 2 with prevent 2 -> 0 combat damage dealt) -> NO trigger!
  let gFull0 := addToHand (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poPreventTwo ⟨1⟩
  let fullAtk := (namedPermanent gFull0 "Venomous Viper Test").id
  let fullCard := (handCardNamed gFull0 ⟨1⟩ "Partial Shield Test").id
  let gFullBlk := mustApply (poAttackIntoBlockers gFull0 #[fullAtk]) ⟨1⟩ (.declareBlockers #[])
  let gFullP1 := poEveryColor (mustApply gFullBlk ⟨0⟩ .pass) ⟨1⟩ 4
  let gFullCast := Idle.settle (mustApply (mustApply gFullP1 ⟨1⟩ (.cast fullCard)) ⟨1⟩ .pay) 20
  let gFullDmg := poAdvanceToCombatDamageStack gFullCast
  let fullPrevOk := gFullDmg.stack.isEmpty && poLife gFullDmg ⟨1⟩ == 20 && poPoison gFullDmg ⟨1⟩ == 0
  -- (iv) Damage doubler doubles combat damage (1 -> 2 life loss) but Poisonous 2 STILL gives 2 poison (not 4!)
  let gDbl0 := addPermanent (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poDamageDoubler ⟨0⟩ ⟨0⟩
  let dblAtk := (namedPermanent gDbl0 "Venomous Viper Test").id
  let gDblStack := poAttackUnblockedToDamageStack gDbl0 #[dblAtk]
  let gDblRes := Idle.settle gDblStack 20
  let dmgDoublerOk :=
    gDblStack.stack.size == 1 &&
    poLife gDblRes ⟨1⟩ == 18 &&
    poPoison gDblRes ⟨1⟩ == 2
  fogNoTrigOk && partialPrevOk && fullPrevOk && dmgDoublerOk

-- 2b-2. Trample (incl. simultaneous lethal death CR 113.7a) and combat damage redirection
#guard
  -- (v) Trample + Poisonous 2 (4/2) blocked by 2/2: assigns 2 to blocker & 2 excess to defender AND dies
  -- simultaneously to blocker's 2 damage -> Poisonous 2 STILL triggers and resolves (CR 113.7a)!
  let gTr0 := addPermanent (addPermanent poMain poTrampler ⟨0⟩ ⟨0⟩) poVanilla22 ⟨1⟩ ⟨1⟩
  let trAtk := (namedPermanent gTr0 "Blight Charging Wurm Test").id
  let trBlk := (namedPermanent gTr0 "Vanilla Bear 2/2 Test").id
  let gTrStack := poBlockToCombatDamageStack (poAttackIntoBlockers gTr0 #[trAtk]) #[(trBlk, trAtk)]
  let gTrRes := Idle.settle gTrStack 20
  let trampleAndDieOk :=
    !onBattlefield gTrStack "Blight Charging Wurm Test" &&
    gTrStack.stack.size == 1 &&
    poLife gTrRes ⟨1⟩ == 18 &&
    poPoison gTrRes ⟨1⟩ == 2
  -- (vi) Trample + Poisonous 2 (4/2) blocked by 4/4: 0 excess damage to player -> NO Poisonous trigger!
  let gTrNo0 := addPermanent (addPermanent poMain poTrampler ⟨0⟩ ⟨0⟩) poVanilla44 ⟨1⟩ ⟨1⟩
  let trNoAtk := (namedPermanent gTrNo0 "Blight Charging Wurm Test").id
  let trNoBlk := (namedPermanent gTrNo0 "Vanilla Giant 4/4 Test").id
  let gTrNoStack := poBlockToCombatDamageStack (poAttackIntoBlockers gTrNo0 #[trNoAtk]) #[(trNoBlk, trNoAtk)]
  let trampleZeroExcessOk := gTrNoStack.stack.isEmpty && poPoison gTrNoStack ⟨1⟩ == 0
  -- (viii) Combat damage redirected from defending player to a creature -> NO Poisonous trigger!
  let gRd0 := addToHand (addPermanent (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poVanilla33 ⟨1⟩ ⟨1⟩) poRedirectSpell ⟨1⟩
  let rdAtk := (namedPermanent gRd0 "Venomous Viper Test").id
  let rdHost := (namedPermanent gRd0 "Vanilla Beast 3/3 Test").id
  let rdCard := (handCardNamed gRd0 ⟨1⟩ "Redirect Poisonous Test").id
  let gRdBlk := mustApply (poAttackIntoBlockers gRd0 #[rdAtk]) ⟨1⟩ (.declareBlockers #[])
  let gRdCast := Idle.settle (mustApply (mustApply (mustApply (poEveryColor (mustApply gRdBlk ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast rdCard)) ⟨1⟩ (.target (.permanent rdHost))) ⟨1⟩ .pay) 20
  let gRdStack := poAdvanceToCombatDamageStack gRdCast
  let redirectNoTrigOk :=
    gRdStack.stack.isEmpty &&
    poLife gRdStack ⟨1⟩ == 20 &&
    poPoison gRdStack ⟨1⟩ == 0 &&
    (gRdStack.object! rdHost).status.damage == 1
  trampleAndDieOk && trampleZeroExcessOk && redirectNoTrigOk

-- 2b-3. First strike (kills early before regular damage) and Double strike (two separate triggers)
#guard
  -- (vii) First strike + Poisonous 1 triggers in first-strike damage step (before regular damage step!)
  -- and can kill an opponent at 9 poison before regular combat damage even happens!
  let gFs0 := (addPermanent (addPermanent poMain poFirstStriker ⟨0⟩ ⟨0⟩) poVanilla22 ⟨0⟩ ⟨0⟩).addPlayerCounters ⟨1⟩ .poison 9
  let fsAtk := (namedPermanent gFs0 "Quickfang Viper Test").id
  let fsBear := (namedPermanent gFs0 "Vanilla Bear 2/2 Test").id
  let gFsStack := poAttackUnblockedToDamageStack gFs0 #[fsAtk, fsBear]
  let gFsRes := Idle.settle gFsStack 20
  let firstStrikeKillsEarlyOk :=
    gFsStack.pendingRegularCombatDamage &&
    gFsStack.stack.size == 1 &&
    poLife gFsStack ⟨1⟩ == 18 &&
    poPoison gFsStack ⟨1⟩ == 9 &&
    gFsRes.over &&
    gFsRes.stillInGame ⟨0⟩ &&
    !gFsRes.stillInGame ⟨1⟩ &&
    poPoison gFsRes ⟨1⟩ == 10 &&
    poLife gFsRes ⟨1⟩ == 18
  -- (ix) Double strike + Poisonous 2 unblocked triggers TWICE: once in first-strike step (+2 poison),
  -- once in regular combat damage step (+2 more poison = 4 total across two separate triggers)!
  let gDs0 := addPermanent poMain poDoubleStriker ⟨0⟩ ⟨0⟩
  let dsAtk := (namedPermanent gDs0 "Twin-Strike Viper Test").id
  let gDsFirstStack := poAttackUnblockedToDamageStack gDs0 #[dsAtk]
  let gDsFirstRes := Idle.settle gDsFirstStack 20
  let gDsRegStack := poAdvanceToRegularDamageStack gDsFirstRes
  let gDsRegRes := Idle.settle gDsRegStack 20
  let doubleStrikeOk :=
    gDsFirstStack.pendingRegularCombatDamage &&
    gDsFirstStack.stack.size == 1 &&
    poPoison gDsFirstRes ⟨1⟩ == 2 &&
    !gDsRegStack.pendingRegularCombatDamage &&
    gDsRegStack.stack.size == 1 &&
    poPoison gDsRegRes ⟨1⟩ == 4 &&
    poLife gDsRegRes ⟨1⟩ == 16
  firstStrikeKillsEarlyOk && doubleStrikeOk

-- 2c. CR 104.3d / 704.5c SBA timing vs. Toxic & Infect, life locks, Platinum Angel,
-- player protection vs. unpreventable damage, All Will Be One, and Corrupted
#guard
  -- (i) Opponent at 9 poison hit by Poisonous 1: still alive with priority while trigger is on stack;
  -- Stifling saves them, letting it resolve kills them at 10 poison (CR 704.5c)!
  let g9p0 := (addToHand (addPermanent poMain poBigVenomBeast ⟨0⟩ ⟨0⟩) poStifle ⟨1⟩).addPlayerCounters ⟨1⟩ .poison 9
  let p9Atk := (namedPermanent g9p0 "Venomous Beast Test").id
  let p9Stifle := (handCardNamed g9p0 ⟨1⟩ "Stifle Poisonous Test").id
  let g9pStack := poAttackUnblockedToDamageStack g9p0 #[p9Atk]
  let topTrigId := g9pStack.stack.back!.objectId
  let g9pSaved := Idle.settle (mustApply (mustApply (mustApply (poEveryColor (mustApply g9pStack ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast p9Stifle)) ⟨1⟩ (.target (.card topTrigId))) ⟨1⟩ .pay) 30
  let g9pLethal := Idle.settle g9pStack 20
  let poisonPriorityVsLethalOk :=
    !g9pStack.over &&
    g9pStack.stack.size == 1 &&
    poPoison g9pStack ⟨1⟩ == 9 &&
    !g9pSaved.over && poPoison g9pSaved ⟨1⟩ == 9 &&
    g9pLethal.over && g9pLethal.stillInGame ⟨0⟩ && !g9pLethal.stillInGame ⟨1⟩ && poPoison g9pLethal ⟨1⟩ == 10
  -- (ii) Contrast with Toxic 1 at 9 poison: Toxic adds the 10th counter simultaneously with combat damage,
  -- killing opponent immediately via SBA before any priority window!
  let g9t0 := (addPermanent poMain poToxicOnly ⟨0⟩ ⟨0⟩).addPlayerCounters ⟨1⟩ .poison 9
  let t9Atk := (namedPermanent g9t0 "Pure Toxic Mite Test").id
  let g9tDmg := poAttackUnblockedToDamageStack g9t0 #[t9Atk]
  let toxicImmediateLossOk :=
    g9tDmg.over && g9tDmg.stillInGame ⟨0⟩ && !g9tDmg.stillInGame ⟨1⟩ && poPoison g9tDmg ⟨1⟩ == 10
  -- (iii) Infect + Poisonous 1 on 2/2: deals 2 combat damage as 2 poison immediately (no life loss),
  -- queues Poisonous 1 trigger, resolves for 3 total poison!
  let gInf0 := addPermanent poMain poInfectAndPoisonous ⟨0⟩ ⟨0⟩
  let infAtk := (namedPermanent gInf0 "Phyrexian Viper Test").id
  let gInfStack := poAttackUnblockedToDamageStack gInf0 #[infAtk]
  let gInfRes := Idle.settle gInfStack 20
  let infectPlusPoisonousOk :=
    gInfStack.stack.size == 1 &&
    poLife gInfStack ⟨1⟩ == 20 &&
    poPoison gInfStack ⟨1⟩ == 2 &&
    poLife gInfRes ⟨1⟩ == 20 &&
    poPoison gInfRes ⟨1⟩ == 3
  -- (iv) Toxic 1 + Poisonous 2 on 2/2: deals 2 life loss + 1 Toxic poison immediately,
  -- queues Poisonous 2 trigger, resolves for 3 total poison!
  let gTx0 := addPermanent poMain poToxicAndPoisonous ⟨0⟩ ⟨0⟩
  let txAtk := (namedPermanent gTx0 "Skrelv Viper Test").id
  let gTxStack := poAttackUnblockedToDamageStack gTx0 #[txAtk]
  let gTxRes := Idle.settle gTxStack 20
  let toxicPlusPoisonousOk :=
    gTxStack.stack.size == 1 &&
    poLife gTxStack ⟨1⟩ == 18 &&
    poPoison gTxStack ⟨1⟩ == 1 &&
    poPoison gTxRes ⟨1⟩ == 3
  -- (v) `lifeTotalCantChange` & `damageReducesLifeToAtLeastOne`: combat damage is STILL dealt,
  -- Poisonous STILL triggers and kills opponent at 10 poison!
  let gLock0 := (addToHand (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poLifeCantChange ⟨1⟩).addPlayerCounters ⟨1⟩ .poison 8
  let lkAtk := (namedPermanent gLock0 "Venomous Viper Test").id
  let lkCard := (handCardNamed gLock0 ⟨1⟩ "Life Lock Test").id
  let gLockBlk := mustApply (poAttackIntoBlockers gLock0 #[lkAtk]) ⟨1⟩ (.declareBlockers #[])
  let gLockCast := Idle.settle (mustApply (mustApply (poEveryColor (mustApply gLockBlk ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast lkCard)) ⟨1⟩ .pay) 20
  let gLockRes := Idle.settle (poAdvanceToCombatDamageStack gLockCast) 20
  let lifeLockStillPoisonsOk :=
    poLife gLockRes ⟨1⟩ == 20 && poPoison gLockRes ⟨1⟩ == 10 &&
    gLockRes.over && gLockRes.stillInGame ⟨0⟩ && !gLockRes.stillInGame ⟨1⟩
  let gGr0 := (addToHand (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poAngelsGrace ⟨1⟩).addPlayerCounters ⟨1⟩ .poison 8
  let grAtk := (namedPermanent gGr0 "Venomous Viper Test").id
  let grCard := (handCardNamed gGr0 ⟨1⟩ "Grace Floor Test").id
  let gGrBlk := mustApply (poAttackIntoBlockers gGr0 #[grAtk]) ⟨1⟩ (.declareBlockers #[])
  let gGrCast := Idle.settle (mustApply (mustApply (poEveryColor (mustApply gGrBlk ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast grCard)) ⟨1⟩ .pay) 20
  let gGrRes := Idle.settle (poAdvanceToCombatDamageStack gGrCast) 20
  let angelsGraceStillPoisonsOk :=
    poPoison gGrRes ⟨1⟩ == 10 && gGrRes.over && gGrRes.stillInGame ⟨0⟩ && !gGrRes.stillInGame ⟨1⟩
  -- (vi) Platinum Angel (`cantLoseGame`): opponent reaches 10 poison and stays alive while Angel is on
  -- battlefield, then loses as soon as Angel is destroyed!
  let gPa0 := (addToHand (poEveryColor (addPermanent (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poPlatinumAngel ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) poMurder ⟨0⟩).addPlayerCounters ⟨1⟩ .poison 8
  let paAtk := (namedPermanent gPa0 "Venomous Viper Test").id
  let paAng := (namedPermanent gPa0 "Platinum Angel Test").id
  let paKill := (handCardNamed gPa0 ⟨0⟩ "Destroy Viper Test").id
  let gPa1 := Idle.settle (poAttackUnblockedToDamageStack gPa0 #[paAtk]) 20
  let gPa2 := Idle.settle (mustApply (mustApply (mustApply (poEveryColor gPa1 ⟨0⟩ 4) ⟨0⟩ (.cast paKill)) ⟨0⟩ (.target (.permanent paAng))) ⟨0⟩ .pay) 30
  let platinumAngelOk :=
    !gPa1.over && poPoison gPa1 ⟨1⟩ == 10 &&
    gPa2.over && gPa2.stillInGame ⟨0⟩ && !gPa2.stillInGame ⟨1⟩
  -- (vii) Player protection from green prevents combat damage from green Viper (NO Poisonous trigger),
  -- unless `damage can't be prevented this turn` overrides it (combat damage IS dealt -> Poisonous triggers!)
  let gPr0 := addPermanent (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poPlayerProtGreen ⟨1⟩ ⟨1⟩
  let prAtk := (namedPermanent gPr0 "Venomous Viper Test").id
  let gPrNo := poAttackUnblockedToDamageStack gPr0 #[prAtk]
  let gPrUnp0 := addToHand (poEveryColor gPr0 ⟨0⟩ 4) poDamageCantBePrevented ⟨0⟩
  let unpCard := (handCardNamed gPrUnp0 ⟨0⟩ "Skullcrack Poisonous Test").id
  let gPrUnp1 := Idle.settle (mustApply (mustApply gPrUnp0 ⟨0⟩ (.cast unpCard)) ⟨0⟩ .pay) 20
  let gPrYes := Idle.settle (poAttackUnblockedToDamageStack gPrUnp1 #[prAtk]) 20
  let playerProtOk :=
    gPrNo.stack.isEmpty && poPoison gPrNo ⟨1⟩ == 0 &&
    poLife gPrYes ⟨1⟩ == 19 && poPoison gPrYes ⟨1⟩ == 2
  -- (viii) `All Will Be One` (`putCounters` on players) and `Corrupted` (`≥ 3` poison) react to Poisonous!
  let gSy0 := (addPermanent (addPermanent (addPermanent (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poToxicOnly ⟨0⟩ ⟨0⟩) poAllWillBeOneWatcher ⟨0⟩ ⟨0⟩) poCorruptedLord ⟨0⟩ ⟨0⟩).addPlayerCounters ⟨1⟩ .poison 1
  let syAtk := (namedPermanent gSy0 "Venomous Viper Test").id
  let syMite := (namedPermanent gSy0 "Pure Toxic Mite Test").id
  let gSyRes := Idle.settle (poAttackUnblockedToDamageStack gSy0 #[syAtk]) 20
  let poisonSynergiesOk :=
    !gSy0.hasLifelink (gSy0.object! syMite) &&
    poPoison gSyRes ⟨1⟩ == 3 &&
    poLife gSyRes ⟨0⟩ == 21 &&
    gSyRes.hasLifelink (gSyRes.object! syMite)
  poisonPriorityVsLethalOk && toxicImmediateLossOk && infectPlusPoisonousOk &&
    toxicPlusPoisonousOk && lifeLockStillPoisonsOk && angelsGraceStillPoisonsOk &&
    platinumAngelOk && playerProtOk && poisonSynergiesOk

/-! ### 3. Mid-Stack Edge Cases (CR 113.7a / 400.7 / 702.26b), Crewed Vehicles & Extra Combats -/

#guard
  -- (i) Attacker destroyed while Poisonous trigger is on stack -> trigger STILL gives 2 poison (CR 113.7a)!
  let gKill0 := addToHand (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poMurder ⟨1⟩
  let kAtk := (namedPermanent gKill0 "Venomous Viper Test").id
  let kSpell := (handCardNamed gKill0 ⟨1⟩ "Destroy Viper Test").id
  let gKillStack := poAttackUnblockedToDamageStack gKill0 #[kAtk]
  let gKillDone := Idle.settle (mustApply (mustApply (mustApply (poEveryColor (mustApply gKillStack ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast kSpell)) ⟨1⟩ (.target (.permanent kAtk))) ⟨1⟩ .pay) 30
  let destroyedOk := !onBattlefield gKillDone "Venomous Viper Test" && poPoison gKillDone ⟨1⟩ == 2
  -- (ii) Attacker bounced while trigger is on stack -> trigger STILL gives 2 poison!
  let gBo0 := addToHand (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poBounce ⟨1⟩
  let boAtk := (namedPermanent gBo0 "Venomous Viper Test").id
  let boSpell := (handCardNamed gBo0 ⟨1⟩ "Unsummon Viper Test").id
  let gBoStack := poAttackUnblockedToDamageStack gBo0 #[boAtk]
  let gBoDone := Idle.settle (mustApply (mustApply (mustApply (poEveryColor (mustApply gBoStack ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast boSpell)) ⟨1⟩ (.target (.permanent boAtk))) ⟨1⟩ .pay) 30
  let bouncedOk := !onBattlefield gBoDone "Venomous Viper Test" && poPoison gBoDone ⟨1⟩ == 2
  -- (iii) Attacker blinked while trigger is on stack (CR 400.7) -> trigger STILL gives 2 poison!
  let gBl0 := addToHand (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poBlink ⟨0⟩
  let blAtk := (namedPermanent gBl0 "Venomous Viper Test").id
  let blSpell := (handCardNamed gBl0 ⟨0⟩ "Blink Viper Test").id
  let gBlStack := poEveryColor (poAttackUnblockedToDamageStack gBl0 #[blAtk]) ⟨0⟩ 4
  let gBlDone := Idle.settle (mustApply (mustApply (mustApply gBlStack ⟨0⟩ (.cast blSpell)) ⟨0⟩ (.target (.permanent blAtk))) ⟨0⟩ .pay) 30
  let blinkedOk := (namedPermanent gBlDone "Venomous Viper Test").id != blAtk && poPoison gBlDone ⟨1⟩ == 2
  -- (iv) Attacker phased out while trigger is on stack (CR 702.26b) -> trigger STILL gives 2 poison!
  let gPh0 := addToHand (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poPhaseOutSpell ⟨1⟩
  let phAtk := (namedPermanent gPh0 "Venomous Viper Test").id
  let phSpell := (handCardNamed gPh0 ⟨1⟩ "Phase Out Viper Test").id
  let gPhStack := poAttackUnblockedToDamageStack gPh0 #[phAtk]
  let gPhDone := Idle.settle (mustApply (mustApply (mustApply (poEveryColor (mustApply gPhStack ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast phSpell)) ⟨1⟩ (.target (.permanent phAtk))) ⟨1⟩ .pay) 30
  let phasedOutOk := (gPhDone.object! phAtk).status.phasedOut && poPoison gPhDone ⟨1⟩ == 2
  -- (v) Attacker loses all abilities while trigger is on stack (CR 113.7a) -> trigger STILL gives 2 poison!
  let gLa0 := addToHand (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poLoseAllInstant ⟨1⟩
  let laAtk := (namedPermanent gLa0 "Venomous Viper Test").id
  let laSpell := (handCardNamed gLa0 ⟨1⟩ "Humble Viper Test").id
  let gLaStack := poAttackUnblockedToDamageStack gLa0 #[laAtk]
  let gLaDone := Idle.settle (mustApply (mustApply (mustApply (poEveryColor (mustApply gLaStack ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast laSpell)) ⟨1⟩ (.target (.permanent laAtk))) ⟨1⟩ .pay) 30
  let loseAllAfterTrigOk :=
    (gLaDone.effectiveKeywords (gLaDone.object! laAtk)).isEmpty && poPoison gLaDone ⟨1⟩ == 2
  -- (vi) Attacker changes controller while trigger is on stack -> trigger STILL poisons original damaged player!
  let gCc0 := addToHand (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poStealInstant ⟨1⟩
  let ccAtk := (namedPermanent gCc0 "Venomous Viper Test").id
  let ccSpell := (handCardNamed gCc0 ⟨1⟩ "Steal Viper Test").id
  let gCcStack := poAttackUnblockedToDamageStack gCc0 #[ccAtk]
  let gCcDone := Idle.settle (mustApply (mustApply (mustApply (poEveryColor (mustApply gCcStack ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast ccSpell)) ⟨1⟩ (.target (.permanent ccAtk))) ⟨1⟩ .pay) 30
  let ctrlChangeOk :=
    gCcDone.controlledBy (gCcDone.object! ccAtk) ⟨1⟩ &&
    poPoison gCcDone ⟨1⟩ == 2 && poPoison gCcDone ⟨0⟩ == 0
  -- (vii) Crewed Vehicle with Poisonous 2 triggers on combat damage to defending player!
  let gVh0 := addPermanent (addPermanent poMain poVehicle ⟨0⟩ ⟨0⟩) poVanilla22 ⟨0⟩ ⟨0⟩
  let vhId := (namedPermanent gVh0 "Venom Chariot Test").id
  let pilotId := (namedPermanent gVh0 "Vanilla Bear 2/2 Test").id
  let gVhCrewed := Idle.settle (mustApply (mustApply gVh0 ⟨0⟩ (.activate vhId 0)) ⟨0⟩ (.choosePermanents #[pilotId])) 20
  let gVhStack := poAttackUnblockedToDamageStack gVhCrewed #[vhId]
  let gVhRes := Idle.settle gVhStack 20
  let vehicleOk := gVhStack.stack.size == 1 && poPoison gVhRes ⟨1⟩ == 2
  -- (viii) Extra combat phase in the same turn triggers Poisonous again!
  let gEc0 := addToHand (addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩) poExtraCombat ⟨0⟩
  let ecAtk := (namedPermanent gEc0 "Venomous Viper Test").id
  let ecCard := (handCardNamed gEc0 ⟨0⟩ "Relentless Venom Test").id
  let gEcPost1 := poEveryColor (skipTo (poAttackUnblockedToDamageStack gEc0 #[ecAtk]) .postcombatMain 100) ⟨0⟩ 6
  let gEcCast := Idle.settle (mustApply (mustApply gEcPost1 ⟨0⟩ (.cast ecCard)) ⟨0⟩ .pay) 20
  let gEcPost2 := skipTo (poAttackUnblockedToDamageStack gEcCast #[ecAtk]) .postcombatMain 100
  let extraCombatOk := poPoison gEcPost1 ⟨1⟩ == 2 && poPoison gEcPost2 ⟨1⟩ == 4
  destroyedOk && bouncedOk && blinkedOk && phasedOutOk &&
    loseAllAfterTrigOk && ctrlChangeOk && vehicleOk && extraCombatOk

/-! ### 4. CR 702.70b: Cumulative Multiple Instances -/

#guard
  -- (i) Printed duplicate `Poisonous 1, poisonous 1` -> 2 independent triggers -> 2 poison counters
  let gDs0 := addPermanent poMain poDoubleSame ⟨0⟩ ⟨0⟩
  let dsId := (namedPermanent gDs0 "Twin-Fang Viper Test").id
  let gDsStack := poAttackUnblockedToDamageStack gDs0 #[dsId]
  let gDsRes := Idle.settle gDsStack 20
  let dupSameOk := gDsStack.stack.size == 2 && poPoison gDsRes ⟨1⟩ == 2
  -- (ii) Printed mixed `Poisonous 1, poisonous 2` -> prompts CR 603.3b trigger ordering (2 distinct triggers) -> 3 poison
  let gDm0 := addPermanent poMain poDoubleMixed ⟨0⟩ ⟨0⟩
  let dmId := (namedPermanent gDm0 "Elder Viper Test").id
  let gDmBlk := mustApply (poAttackIntoBlockers gDm0 #[dmId]) ⟨1⟩ (.declareBlockers #[])
  let gDmRaw :=
    let rec go (g : Game) : Nat → Game
      | 0 => g
      | n + 1 =>
        if g.step == .combatDamage then g
        else go (applyIdle g) n
    go gDmBlk 40
  let dmPromptedOrder := gDmRaw.pending == .chooseTriggerToStack ⟨0⟩ && gDmRaw.waitingTriggers.size == 2
  let gDmStack := poStackWaitingTriggers gDmRaw
  let gDmRes := Idle.settle gDmStack 20
  let dupMixedOk := dmPromptedOrder && gDmStack.stack.size == 2 && poPoison gDmRes ⟨1⟩ == 3
  -- (iii) Stifle counters ONE of the two triggers on `Poisonous 1, poisonous 2`: only the other resolves (1 or 2, NOT 3!)
  let gSt0 := addToHand (addPermanent poMain poDoubleMixed ⟨0⟩ ⟨0⟩) poStifle ⟨1⟩
  let stId := (namedPermanent gSt0 "Elder Viper Test").id
  let stCard := (handCardNamed gSt0 ⟨1⟩ "Stifle Poisonous Test").id
  let gStStack := poAttackUnblockedToDamageStack gSt0 #[stId]
  let topTrigId := gStStack.stack.back!.objectId
  let gStDone := Idle.settle (mustApply (mustApply (mustApply (poEveryColor (mustApply gStStack ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast stCard)) ⟨1⟩ (.target (.card topTrigId))) ⟨1⟩ .pay) 30
  let stifleOneOk :=
    gStStack.stack.size == 2 &&
    (poPoison gStDone ⟨1⟩ == 1 || poPoison gStDone ⟨1⟩ == 2)
  -- (iv) Two *Virulent Sliver*s (`All Sliver creatures have poisonous 1.` x2) + *Snake Cult Initiation*
  -- (`Enchanted creature has poisonous 3.`) on a Sliver -> 3 independent triggers -> 5 poison counters!
  let gSl0 := addPermanent (addPermanent (addPermanent poMain poVirulentSliver ⟨0⟩ ⟨0⟩) poVirulentSliver ⟨0⟩ ⟨0⟩) poVanillaSliver ⟨0⟩ ⟨0⟩
  let slHost := namedPermanent gSl0 "Metallic Sliver Test"
  let gSl1 := addAttachedAura gSl0 poSnakeCultInitiation slHost ⟨0⟩ ⟨0⟩
  let gSlStack := poAttackUnblockedToDamageStack gSl1 #[slHost.id]
  let gSlRes := Idle.settle gSlStack 30
  let sliverAndAuraStackOk := gSlStack.stack.size == 3 && poPoison gSlRes ⟨1⟩ == 5
  -- (v) Double-cast temporary grant (`Coat in Venom`: Poisonous 2) on vanilla 2/2 -> 2 triggers -> 4 poison,
  -- then expires at cleanup (CR 514.2)!
  let gDc0 := addToHand (addToHand (poEveryColor (addPermanent poMain poVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) poGrantSpell ⟨0⟩) poGrantSpell ⟨0⟩
  let dcBear := (namedPermanent gDc0 "Vanilla Bear 2/2 Test").id
  let dcSp1 := (handCardNamed gDc0 ⟨0⟩ "Coat in Venom Test").id
  let gDc1 := Idle.settle (mustApply (mustApply (mustApply gDc0 ⟨0⟩ (.cast dcSp1)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let dcSp2 := (handCardNamed gDc1 ⟨0⟩ "Coat in Venom Test").id
  let gDc2 := Idle.settle (mustApply (mustApply (mustApply gDc1 ⟨0⟩ (.cast dcSp2)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let gDcStack := poAttackUnblockedToDamageStack gDc2 #[dcBear]
  let gDcRes := Idle.settle gDcStack 20
  let gDcNext := poNextMainOf gDcRes ⟨1⟩
  let doubleTempOk :=
    gDcStack.stack.size == 2 &&
    poPoison gDcRes ⟨1⟩ == 4 &&
    (gDcNext.effectiveKeywords (gDcNext.object! dcBear)).isEmpty
  dupSameOk && dupMixedOk && stifleOneOk && sliverAndAuraStackOk && doubleTempOk

/-! ### 5. CR 613 Layers (1a, 3, 6), Face-Down (CR 708), CR 603.2d Doubling, Multiplayer, 2HG & Replay -/

-- 5a. Layer 1a Copy (CR 707.2) and Layer 3 Text-Change immunity (CR 612.2)
#guard
  -- Clone copying Swift Viper (Haste, Poisonous 1) copies Poisonous 1 and triggers on combat damage!
  let gCp0 := addPermanent (addToHand (poEveryColor poMain ⟨0⟩ 6) poClone ⟨0⟩) poHasteViper ⟨0⟩ ⟨0⟩
  let svId := (namedPermanent gCp0 "Swift Viper Test").id
  let clCard := (handCardNamed gCp0 ⟨0⟩ "Viper Clone Test").id
  let gCpPrompt := mustApply (mustApply (mustApply (mustApply gCp0 ⟨0⟩ (.cast clCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpEnt : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some svId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gCpPrompt 20
    | _ => Idle.settle gCpPrompt 20
  let clonePerm? := gCpEnt.battlefield.find? fun o => o.id != svId && gCpEnt.name o == "Swift Viper Test"
  let copyPrintedOk :=
    match clonePerm? with
    | none => false
    | some cl =>
      let gClStack := poAttackUnblockedToDamageStack gCpEnt #[cl.id]
      let gClRes := Idle.settle gClStack 20
      gClStack.stack.size == 1 && poPoison gClRes ⟨1⟩ == 1
  -- Clone copying a vanilla creature with temporary Layer 6 Poisonous 2 does NOT copy Poisonous!
  let gT0 := addPermanent (addToHand (poEveryColor poMain ⟨0⟩ 6) poClone ⟨0⟩) poVanilla22 ⟨0⟩ ⟨0⟩
  let tSrc := (namedPermanent gT0 "Vanilla Bear 2/2 Test").id
  let gT1 := gT0.createEffect
    (.layered (.objects #[tSrc]) (.abilities { keywords := #[.counted .poisonous 2] } .none) .untilEndOfTurn)
  let tClCard := (handCardNamed gT1 ⟨0⟩ "Viper Clone Test").id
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
    (gTEnt.effectiveKeywords (gTEnt.object! tSrc)).contains (.counted .poisonous 2) &&
    match tClone? with
    | some cl => !(gTEnt.effectiveKeywords cl).contains (.counted .poisonous 2)
    | none => false
  -- Layer 3 Text-Change immunity (CR 612.2): text changes leave Poisonous intact and triggering!
  let gTc0 := addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩
  let tcId := (namedPermanent gTc0 "Venomous Viper Test").id
  let gTc1 := gTc0.createEffect (.layered (.objects #[tcId]) (.text (.replaceColorWord .green .blue)) .untilEndOfTurn)
    |>.createEffect (.layered (.objects #[tcId]) (.text (.replaceCreatureType .snake .goblin)) .untilEndOfTurn)
  let gTcStack := poAttackUnblockedToDamageStack gTc1 #[tcId]
  let gTcRes := Idle.settle gTcStack 20
  let textChangeOk := gTcStack.stack.size == 1 && poPoison gTcRes ⟨1⟩ == 2
  copyPrintedOk && tempNotCopiedOk && textChangeOk

-- 5b. Layer 6 Grants: Tribal lord, Equipment, Aura, Emblem, Token with Poisonous,
-- `Max speed —` (incl. CR 702.178b non-battlefield guard), `Solved —`, `∞ —`, and `Backup`
#guard
  -- Tribal lord grants Poisonous 2 to other Snakes, NOT to itself and NOT to non-Snakes
  let gTr0 := addPermanent (addPermanent (addPermanent poMain poTribalLord ⟨0⟩ ⟨0⟩) poZeroPoisonous ⟨0⟩ ⟨0⟩) poVanilla22 ⟨0⟩ ⟨0⟩
  let trLord := (namedPermanent gTr0 "Snake Matriarch Test").id
  let trSnake := (namedPermanent gTr0 "Harmless Snake Test").id
  let trBear := (namedPermanent gTr0 "Vanilla Bear 2/2 Test").id
  let gTrSnakeRes := Idle.settle (poAttackUnblockedToDamageStack gTr0 #[trSnake]) 20
  let gTrLordStack := poAttackUnblockedToDamageStack gTr0 #[trLord]
  let gTrBearStack := poAttackUnblockedToDamageStack gTr0 #[trBear]
  let tribalOk :=
    poPoison gTrSnakeRes ⟨1⟩ == 2 &&
    gTrLordStack.stack.isEmpty &&
    gTrBearStack.stack.isEmpty
  -- Equipment grant
  let gEq0 := poEveryColor (addPermanent (addPermanent poMain poVanilla22 ⟨0⟩ ⟨0⟩) poEquipment ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let eqBear := (namedPermanent gEq0 "Vanilla Bear 2/2 Test").id
  let eqItem := (namedPermanent gEq0 "Venomous Fang Blade Test").id
  let gEq1 := Idle.settle (mustApply (mustApply (mustApply gEq0 ⟨0⟩ (.activate eqItem 0)) ⟨0⟩ (.target (.permanent eqBear))) ⟨0⟩ .pay) 20
  let gEqRes := Idle.settle (poAttackUnblockedToDamageStack gEq1 #[eqBear]) 20
  let equipmentOk := poPoison gEqRes ⟨1⟩ == 2
  -- Command-zone Emblem grant
  let embDef : CardDef := {
    name := "Poisonous Emblem"
    types := #[]
    staticAbilities := poGlobalLord.staticAbilities
  }
  let gEmb0 := (addPermanent poMain poVanilla22 ⟨0⟩ ⟨0⟩).createCommandObject ⟨0⟩ embDef
  let embBear := (namedPermanent gEmb0 "Vanilla Bear 2/2 Test").id
  let gEmbRes := Idle.settle (poAttackUnblockedToDamageStack gEmb0 #[embBear]) 20
  let emblemOk := poPoison gEmbRes ⟨1⟩ == 1
  -- Token created with Poisonous 1 triggers when dealing combat damage (on next turn after summoning sickness)!
  let gTk0 := addToHand (poEveryColor poMain ⟨0⟩ 4) poTokenMaker ⟨0⟩
  let tkSpell := (handCardNamed gTk0 ⟨0⟩ "Summon Viper Test").id
  let gTk1 := Idle.settle (mustApply (mustApply gTk0 ⟨0⟩ (.cast tkSpell)) ⟨0⟩ .pay) 20
  let tkObj? := gTk1.battlefield.find? fun o => o.printed.isToken && gTk1.controlledBy o ⟨0⟩ && gTk1.hasSubtype o .snake
  let tokenOk :=
    match tkObj? with
    | none => false
    | some tk =>
      let gTkNext := poNextMainOf gTk1 ⟨0⟩
      let gTkStack := poAttackUnblockedToDamageStack gTkNext #[tk.id]
      let gTkRes := Idle.settle gTkStack 20
      gTkStack.stack.size == 1 && poPoison gTkRes ⟨1⟩ == 1
  -- Max speed — Poisonous 2: inactive at speed 3, active at speed 4 on battlefield, NEVER granted in hand (CR 702.178b)!
  let gMs0 := addToHand (addPermanent poMain poMaxSpeedCard ⟨0⟩ ⟨0⟩) poMaxSpeedCard ⟨0⟩
  let msId := (namedPermanent gMs0 "Speed Viper Test").id
  let msHandId := (handCardNamed gMs0 ⟨0⟩ "Speed Viper Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let gMs3Stack := poAttackUnblockedToDamageStack gMs3 #[msId]
  let gMs4Res := Idle.settle (poAttackUnblockedToDamageStack gMs4 #[msId]) 20
  let maxSpeedOk :=
    gMs3Stack.stack.isEmpty &&
    poPoison gMs4Res ⟨1⟩ == 2 &&
    (gMs4.effectiveKeywords (gMs4.object! msHandId)).isEmpty
  -- Solved — Creatures you control have poisonous 1
  let gSol0 := addPermanent (addPermanent poMain poSolvedCase ⟨0⟩ ⟨0⟩) poVanilla22 ⟨0⟩ ⟨0⟩
  let solCase := (namedPermanent gSol0 "Case of the Venomous Fang Test").id
  let solBear := (namedPermanent gSol0 "Vanilla Bear 2/2 Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCase)
  let solvedOk :=
    (poAttackUnblockedToDamageStack gSol0 #[solBear]).stack.isEmpty &&
    poPoison (Idle.settle (poAttackUnblockedToDamageStack gSol1 #[solBear]) 20) ⟨1⟩ == 1
  -- ∞ — Poisonous 2
  let gInf0 := addPermanent poMain poInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Viper Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (poAttackUnblockedToDamageStack gInf0 #[infId]).stack.isEmpty &&
    poPoison (Idle.settle (poAttackUnblockedToDamageStack gInf1 #[infId]) 20) ⟨1⟩ == 2
  -- Backup 1 + Poisonous 2 transfers Poisonous 2 onto another creature until EOT!
  let gBk0 := addPermanent (addToHand (poEveryColor poMain ⟨0⟩ 6) poBackupCard ⟨0⟩) poVanilla22 ⟨0⟩ ⟨0⟩
  let bkBear := (namedPermanent gBk0 "Vanilla Bear 2/2 Test").id
  let bkCard := (handCardNamed gBk0 ⟨0⟩ "Venom Instructor Test").id
  let gBkEtb := mustApply (mustApply (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBear))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkRes := Idle.settle (poAttackUnblockedToDamageStack gBkResolved #[bkBear]) 20
  let backupOk := poLife gBkRes ⟨1⟩ == 17 && poPoison gBkRes ⟨1⟩ == 2
  tribalOk && equipmentOk && emblemOk && tokenOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 5c. Layer 6 Removals, Timestamps (CR 613.7a), `cantHaveKeywords` (CR 101.2),
-- Dependencies (CR 613.8), and Keyword Predicates (`with` / `without poisonous`)
#guard
  -- Selective `loseKeywords` removes Poisonous 2 while preserving Poisonous 1 on `Poisonous 1, poisonous 2`!
  let gRem0 := addToHand (poEveryColor (addPermanent poMain poDoubleMixed ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) poLosePoisonous2 ⟨0⟩
  let remId := (namedPermanent gRem0 "Elder Viper Test").id
  let remSpell := (handCardNamed gRem0 ⟨0⟩ "Antivenom Test").id
  let gRem1 := Idle.settle (mustApply (mustApply (mustApply gRem0 ⟨0⟩ (.cast remSpell)) ⟨0⟩ (.target (.permanent remId))) ⟨0⟩ .pay) 20
  let gRemStack := poAttackUnblockedToDamageStack gRem1 #[remId]
  let gRemRes := Idle.settle gRemStack 20
  let selectiveLoseOk := gRemStack.stack.size == 1 && poPoison gRemRes ⟨1⟩ == 1
  -- `loseAllAbilities` BEFORE combat damage prevents Poisonous from triggering
  let gLa0 := addPermanent poMain poVenomousViper ⟨0⟩ ⟨0⟩
  let laId := (namedPermanent gLa0 "Venomous Viper Test").id
  let gLa1 := gLa0.createEffect (.layered (.objects #[laId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllBeforeOk := (poAttackUnblockedToDamageStack gLa1 #[laId]).stack.isEmpty
  -- CR 613.7a timestamps: loseAll then grant Poisonous 1 -> triggers; grant Poisonous 1 then loseAll -> does NOT trigger
  let gTsA0 := addPermanent poMain poVanilla22 ⟨0⟩ ⟨0⟩
  let tsAId := (namedPermanent gTsA0 "Vanilla Bear 2/2 Test").id
  let gTsA2 := (gTsA0.createEffect (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[.counted .poisonous 1] } .none) .untilEndOfTurn)
  let tsLoseThenGrantOk := (poAttackUnblockedToDamageStack gTsA2 #[tsAId]).stack.size == 1
  let gTsB2 := (gTsA0.createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[.counted .poisonous 1] } .none) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)
  let tsGrantThenLoseOk := (poAttackUnblockedToDamageStack gTsB2 #[tsAId]).stack.isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses opponent's Poisonous 1 (printed & later-granted), keeps Poisonous 2!
  let gCh0 := addPermanent (addPermanent poMain poDoubleMixed ⟨0⟩ ⟨0⟩) poCantHavePoisonous1 ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Elder Viper Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[.counted .poisonous 1] } .none) .untilEndOfTurn)
  let gChStack := poAttackUnblockedToDamageStack gCh1 #[chId]
  let gChRes := Idle.settle gChStack 20
  let cantHaveOk := gChStack.stack.size == 1 && poPoison gChRes ⟨1⟩ == 2
  -- CR 613.8 Layer 6 dependency: `"Creatures with poisonous have flying."` + `"Creatures you control have poisonous 1."`
  -- in BOTH timestamp orders!
  let gDep1 := addPermanent (addPermanent (addPermanent poMain poPredicateDepFlying ⟨0⟩ ⟨0⟩) poVanilla22 ⟨0⟩ ⟨0⟩) poGlobalLord ⟨0⟩ ⟨0⟩
  let depBear1 := (namedPermanent gDep1 "Vanilla Bear 2/2 Test").id
  let gDep2 := addPermanent (addPermanent (addPermanent poMain poGlobalLord ⟨0⟩ ⟨0⟩) poVanilla22 ⟨0⟩ ⟨0⟩) poPredicateDepFlying ⟨0⟩ ⟨0⟩
  let depBear2 := (namedPermanent gDep2 "Vanilla Bear 2/2 Test").id
  let depOk := gDep1.hasFlying (gDep1.object! depBear1) && gDep2.hasFlying (gDep2.object! depBear2)
  -- Keyword predicates: `"Creatures with poisonous get +1/+1"` (includes Poisonous 0!) & `"Creatures without poisonous can't block"`
  let gPr0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent poMain poPredicateBuff ⟨0⟩ ⟨0⟩) poWithoutCantBlock ⟨0⟩ ⟨0⟩) poZeroPoisonous ⟨0⟩ ⟨0⟩) poVanilla22 ⟨1⟩ ⟨1⟩) poVenomousViper ⟨1⟩ ⟨1⟩
  let prZ := (namedPermanent gPr0 "Harmless Snake Test").id
  let prVan := (namedPermanent gPr0 "Vanilla Bear 2/2 Test").id
  let prVip := (namedPermanent gPr0 "Venomous Viper Test").id
  let gPrBlk := poAttackIntoBlockers gPr0 #[prZ]
  let predOk :=
    gPr0.power (gPr0.object! prZ) == 3 && gPr0.toughness (gPr0.object! prZ) == 3 &&
    gPr0.power (gPr0.object! prVip) == 2 && gPr0.toughness (gPr0.object! prVip) == 2 &&
    gPr0.power (gPr0.object! prVan) == 2 &&
    !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prZ) &&
    gPrBlk.canBlock (gPrBlk.object! prVip) (gPrBlk.object! prZ) &&
    poIsErr (gPrBlk.declareBlockers ⟨1⟩ #[(prVan, prZ)]) &&
    poIsOk (gPrBlk.declareBlockers ⟨1⟩ #[(prVip, prZ)])
  selectiveLoseOk && loseAllBeforeOk && tsLoseThenGrantOk && tsGrantThenLoseOk &&
    cantHaveOk && depOk && predOk

-- 5d. Face-down Morph masking (CR 708.2a): hidden while face down, works if turned face up before
-- combat damage, does NOT retroactively trigger if turned face up after combat damage, and Layer 6 grant works face down
#guard
  let gFd0 := poEveryColor (addPermanent poMain poMorphViper ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let mId := (namedPermanent gFd0 "Masked Viper Test").id
  let gFd := setFaceDown gFd0 mId true
  -- (i) Face down when dealing combat damage -> NO Poisonous trigger
  let gFdStack := poAttackUnblockedToDamageStack gFd #[mId]
  let faceDownNoTrig := gFdStack.stack.isEmpty && poLife gFdStack ⟨1⟩ == 18 && poPoison gFdStack ⟨1⟩ == 0
  -- (ii) Turning face up AFTER combat damage is dealt (in combat-damage priority) does NOT retroactively trigger Poisonous!
  let gTurnedAfter := Idle.settle (mustApply (mustApply (poEveryColor gFdStack ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let afterDmgNoRetroOk :=
    !(gTurnedAfter.object! mId).status.faceDown &&
    gTurnedAfter.stack.isEmpty &&
    poPoison gTurnedAfter ⟨1⟩ == 0
  -- (iii) Turning face up in declare-blockers BEFORE combat damage -> Poisonous 2 triggers -> 2 poison!
  let gBlkUnblocked := mustApply (poAttackIntoBlockers gFd #[mId]) ⟨1⟩ (.declareBlockers #[])
  let gTurnedBefore := Idle.settle (mustApply (mustApply (poEveryColor gBlkUnblocked ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gBeforeStack := poAdvanceToCombatDamageStack gTurnedBefore
  let gBeforeRes := Idle.settle gBeforeStack 20
  let beforeDmgTriggersOk :=
    gBeforeStack.stack.size == 1 &&
    !(gBeforeRes.object! mId).status.faceDown &&
    poPoison gBeforeRes ⟨1⟩ == 2
  -- (iv) Face-down Morph granted Poisonous 2 in Layer 6 -> triggers while still face down!
  let gFdGrant := gFd.createEffect
    (.layered (.objects #[mId]) (.abilities { keywords := #[.counted .poisonous 2] } .none) .untilEndOfTurn)
  let gFdGrantStack := poAttackUnblockedToDamageStack gFdGrant #[mId]
  let gFdGrantRes := Idle.settle gFdGrantStack 20
  let faceDownGrantOk :=
    (gFdGrantRes.object! mId).status.faceDown &&
    gFdGrantStack.stack.size == 1 &&
    poPoison gFdGrantRes ⟨1⟩ == 2
  faceDownNoTrig && afterDmgNoRetroOk && beforeDmgTriggersOk && faceDownGrantOk

-- 5e. CR 603.2d trigger doubling, 3-player FFA multiplayer (incl. CR 800.4),
-- Two-Headed Giant CR 810.7 / 810.8d / 810.10 (15-poison team loss), and `Game.replayEvents` determinism
#guard
  -- (i) Permanent trigger doubler (Sliver doubler) DOUBLES Virulent Sliver's Poisonous 1 -> 2 triggers -> 2 poison
  let gSd0 := addPermanent (addPermanent poMain poSliverDoubler ⟨0⟩ ⟨0⟩) poVirulentSliver ⟨0⟩ ⟨0⟩
  let sdSliv := (namedPermanent gSd0 "Virulent Sliver Test").id
  let gSdStack := poAttackUnblockedToDamageStack gSd0 #[sdSliv]
  let gSdRes := Idle.settle gSdStack 20
  let permDoublerOk := gSdStack.stack.size == 2 && poPoison gSdRes ⟨1⟩ == 2
  -- (ii) Combat-damage trigger doubler DOUBLES Poisonous 2 -> 2 triggers -> 4 poison
  let gCd0 := addPermanent (addPermanent poMain poCombatDamageDoubler ⟨0⟩ ⟨0⟩) poVenomousViper ⟨0⟩ ⟨0⟩
  let cdVip := (namedPermanent gCd0 "Venomous Viper Test").id
  let gCdStack := poAttackUnblockedToDamageStack gCd0 #[cdVip]
  let gCdRes := Idle.settle gCdStack 20
  let combatDmgDoublerOk := gCdStack.stack.size == 2 && poPoison gCdRes ⟨1⟩ == 4
  -- (iii) Noncombat-damage trigger doubler and attack-trigger-only doubler do NOT double Poisonous 2 -> 1 trigger -> 2 poison
  let gNc0 := addPermanent (addPermanent poMain poNoncombatDamageDoubler ⟨0⟩ ⟨0⟩) poVenomousViper ⟨0⟩ ⟨0⟩
  let ncVip := (namedPermanent gNc0 "Venomous Viper Test").id
  let gNcStack := poAttackUnblockedToDamageStack gNc0 #[ncVip]
  let gNcRes := Idle.settle gNcStack 20
  let gAd0 := addPermanent (addPermanent poMain poAttackDoubler ⟨0⟩ ⟨0⟩) poVenomousViper ⟨0⟩ ⟨0⟩
  let adVip := (namedPermanent gAd0 "Venomous Viper Test").id
  let gAdStack := poAttackUnblockedToDamageStack gAd0 #[adVip]
  let gAdRes := Idle.settle gAdStack 20
  let wrongDoublersNoDoubleOk :=
    gNcStack.stack.size == 1 && poPoison gNcRes ⟨1⟩ == 2 &&
    gAdStack.stack.size == 1 && poPoison gAdRes ⟨1⟩ == 2
  -- (iv) 3-player FFA: Creature A (Poisonous 2) attacks Player 1 AND Creature B (Poisonous 1) attacks Player 2
  -- in the same combat -> Player 1 gets 2 poison, Player 2 gets 1 poison, Player 0 gets 0!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingPlayers.filter (·.id != ap3)
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let g3p1 := addPermanent (addPermanent g3p0 poVenomousViper ap3 ap3) poBigVenomBeast ap3 ap3
  let vip3 := (namedPermanent g3p1 "Venomous Viper Test").id
  let bst3 := (namedPermanent g3p1 "Venomous Beast Test").id
  let g3pAtk := skipToPending g3p1 .declareAttackers 40
  let g3pDecl := mustApply g3pAtk ap3
    (.declareAttackers #[vip3, bst3] (each := #[some opp3A, some opp3B]))
  let g3pDmg := poAdvanceToCombatDamageStack (skipToPending g3pDecl .declareBlockers 40)
  let g3pRes := Idle.settle g3pDmg 30
  let threePlayerOk :=
    poPoison g3pRes ap3 == 0 &&
    poPoison g3pRes opp3A == 2 &&
    poPoison g3pRes opp3B == 1
  -- (iv-b) 3-player FFA CR 800.4 departed-player guard: Player 1 takes lethal combat damage (0 life) and
  -- loses via SBA while Player 2 takes non-lethal combat damage -> Player 1's Poisonous trigger does nothing
  -- cleanly, Player 2 still gets 2 poison counters!
  let g3d0 := (addPermanent (addPermanent g3p0 poBigVenomBeast ap3 ap3) poVenomousViper ap3 ap3)
    |>.setLifeTotal opp3A 3
  let bst3d := (namedPermanent g3d0 "Venomous Beast Test").id
  let vip3d := (namedPermanent g3d0 "Venomous Viper Test").id
  let g3dAtk := skipToPending g3d0 .declareAttackers 40
  let g3dDecl := mustApply g3dAtk ap3
    (.declareAttackers #[bst3d, vip3d] (each := #[some opp3A, some opp3B]))
  let g3dDmg := poAdvanceToCombatDamageStack (skipToPending g3dDecl .declareBlockers 40)
  let g3dRes := Idle.settle g3dDmg 30
  let threePlayerDepartedOk :=
    !g3dRes.over &&
    !g3dRes.stillInGame opp3A &&
    poPoison g3dRes opp3A == 0 &&
    g3dRes.stillInGame opp3B &&
    poPoison g3dRes opp3B == 2
  -- (v) Two-Headed Giant (CR 810.7 / 810.8d / 810.10): 15-poison shared team loss threshold!
  -- At 8 poison on oppA + 2 via Poisonous on oppB (= 10 team poison), Team 1 stays alive!
  -- At 8 poison on oppA + 5 on oppB + 2 via Poisonous on oppB (= 15 combined team poison), Team 1 loses!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let oppTeam := g2h0.livingPlayers.filter fun pl => pl.id != p0 && !g2h0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g2hTen0 := (addPermanent g2h0 poVenomousViper p0 p0).addPlayerCounters oppA .poison 8
  let v2hTen := (namedPermanent g2hTen0 "Venomous Viper Test").id
  let g2hTenRes := Idle.settle (poAttackUnblockedToDamageStack g2hTen0 #[v2hTen] (defender := oppB)) 30
  let g2hFif0 := ((addPermanent g2h0 poVenomousViper p0 p0).addPlayerCounters oppA .poison 8).addPlayerCounters oppB .poison 5
  let v2hFif := (namedPermanent g2hFif0 "Venomous Viper Test").id
  let g2hFifRes := Idle.settle (poAttackUnblockedToDamageStack g2hFif0 #[v2hFif] (defender := oppB)) 30
  let twoHgOk :=
    !g2hTenRes.over &&
    poPoison g2hTenRes oppA == 8 &&
    poPoison g2hTenRes oppB == 2 &&
    g2hTenRes.teamPoison oppA == 10 &&
    g2hFifRes.over &&
    !g2hFifRes.stillInGame oppA &&
    !g2hFifRes.stillInGame oppB &&
    g2hFifRes.teamPoison oppA == 15
  -- (vi) Deterministic `Game.replayEvents` replay matches live post-combat state!
  let gRp0 := addPermanent poMain poDoubleMixed ⟨0⟩ ⟨0⟩
  let rpId := (namedPermanent gRp0 "Elder Viper Test").id
  let gRp1 := skipTo (poAttackUnblockedToDamageStack gRp0 #[rpId]) .postcombatMain 100
  let replayed := gRp0.replayEvents (gRp1.events.extract gRp0.events.size gRp1.events.size)
  let replayOk :=
    onBattlefield replayed "Elder Viper Test" &&
    poLife replayed ⟨1⟩ == 18 &&
    poPoison replayed ⟨1⟩ == 3 &&
    poPoison replayed ⟨0⟩ == 0
  permDoublerOk && combatDmgDoublerOk && wrongDoublersNoDoubleOk &&
    threePlayerOk && threePlayerDepartedOk && twoHgOk && replayOk

end Mtg.Engine.Tests
