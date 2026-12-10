import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Ingest (CR 702.115)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.115 (`702.115a–b`):
- Parser, AST, `MechanicKeyword.ingest`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.hasIngest`, `KeywordAbility.expand`, `KeywordAbility.displayOrder`,
  `HasTextChange` identity, negative invalid/parameterized parse guards, and
  `renderFullOracle` structural `BEq CardDef` round-trips across standalone, inline,
  duplicate, static/tribal/temporary/mass grant, Equipment/Aura, token, mechanic-label
  (`Max speed —`, `Solved —`, `∞ —`), Backup, keyword-predicate (`with` / `without ingest`),
  `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.115a core combat-damage semantics: unblocked attacker triggers on combat damage
  to a player (using the stack with priority before the top card is exiled, exiling
  specifically the top card face up per CR 406.3 with CR 400.7 new object identity,
  independent of combat damage amount); empty library resolves safely without causing a
  CR 704.5b loss; blocked with 0 trample damage, 0-power unblocked attacker, attacking a
  planeswalker, noncombat damage to a player, fully prevented combat damage (Fog /
  protection from color / finite prevention), and combat damage redirected to a creature
  do NOT trigger; partial prevention leaving ≥ 1 combat damage and damage doublers still
  trigger to exile exactly 1 card; Trample excess damage (including simultaneous lethal
  combat death per CR 113.7a); First strike & Double strike (two separate triggers across
  first-strike and regular combat damage steps); Infect (CR 120.3d / 702.90b), Lifelink,
  Devoid (colorless Eldrazi bypassing color protection), Toxic, and Poisonous interactions;
  `lifeTotalCantChange`, `damageReducesLifeToAtLeastOne`, and `damageCantBePrevented`
  overriding player protection; library-to-exile triggers reacting to Ingest; and top-card
  evaluation at resolution time after intervening draws
- Mid-stack resolution & CR 113.7a / 400.7 / 702.26b edge cases: attacker destroyed,
  bounced, blinked, phased out, loses all abilities, or changes controller while trigger
  is on stack still resolves and exiles the top card of the damaged player's library;
  crewed Vehicle with Ingest; multiple combat phases in one turn
- CR 702.115b cumulative multiple instances: printed duplicate `Ingest, ingest`, two
  tribal lords (`All Eldrazi creatures have ingest` x2) + Aura grant, *Stifle* countering
  one trigger while the other resolves, double-cast temporary grant with cleanup expiry
  (CR 514.2), and 1-card library hit by double Ingest
- CR 613 Layers 1a, 3, and 6: clones/copies (CR 707.2), Layer 3 text-change immunity
  (CR 612.2), Layer 6 grants (global & tribal statics, Equipment, Aura, Emblem, tokens,
  `Max speed —` incl. CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup),
  Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps,
  CR 101.2 `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, and `"with"`/`"without ingest"`
  predicates (battlefield & graveyard)
- Face-down Morph/Manifest masking (CR 708.2a: hidden face down, turning face up before
  vs. after combat damage is dealt, and Layer 6 grant while face down)
- CR 603.2d trigger doubling (permanent & combat-damage trigger doublers double Ingest;
  noncombat-damage & attack-trigger-only doublers do not)
- Multiplayer 3-player FFA (separate damaged-player tracking and CR 800.4 departed-player
  guard), Two-Headed Giant (CR 810.5 unshared libraries and CR 805.10b / 805.10e via CR 810.7:
  exiling only the announced defending head's library, leaving their teammate's library
  untouched), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def inMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def inEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def inRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def inLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

private def inPoison (g : Game) (p : PlayerId) : Nat :=
  (g.player p).poison

private def inLibSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).library.size

private def inLibTopName (g : Game) (p : PlayerId) : String :=
  ((g.player p).library.back?.map (fun id => (g.object! id).name)).getD ""

private def inExileOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.objects.filter (fun o => o.zone == .exile && o.owner == p)

private def inExileNamesOf (g : Game) (p : PlayerId) : Array String :=
  (inExileOf g p).map (·.name)

/-- Replace `p`'s library with `cards` (ordered bottom-to-top, so `cards.back?` is the top card). -/
private def inSetLibrary (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
  cards.foldl (fun acc c => addToLibraryTop acc c p) (emptyLibrary g p)

/-- Advance from precombat main into declare blockers with `attackerIds` attacking `defender`
(or `pwId?` if attacking a planeswalker). -/
private def inAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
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
private def inAdvanceToCombatDamageStack (g : Game) : Game :=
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
private def inBlockToCombatDamageStack (g : Game) (blocks : Array (ObjectId × ObjectId) := #[]) : Game :=
  let bp := g.currentBlockersPlayer
  let g1 := mustApply g bp (.declareBlockers blocks)
  inAdvanceToCombatDamageStack g1

/-- Attack with `attackerIds` (unblocked) and stop in `Step.combatDamage` right after combat
damage is dealt with triggers sitting on the stack. -/
private def inAttackUnblockedToDamageStack (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  inBlockToCombatDamageStack (inAttackIntoBlockers g attackerIds defender pwId?) #[]

/-- Advance from the first-strike combat damage step (after resolving its stack) into the
regular combat damage step with any regular-step triggers sitting on the stack. -/
private def inAdvanceToRegularDamageStack (g : Game) : Game :=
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
private def inNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def inIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def inIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.115a–b) -/

private def inLibCardA : CardDef :=
  fromOracle ["Alpha Relic Test", "{1}", "Artifact"]

private def inLibCardB : CardDef :=
  fromOracle ["Beta Relic Test", "{2}", "Artifact"]

private def inLibCardC : CardDef :=
  fromOracle ["Gamma Relic Test", "{3}", "Artifact"]

private def inLibCardD : CardDef :=
  fromOracle ["Delta Relic Test", "{4}", "Artifact"]

private def inMistIntruder : CardDef :=
  fromOracle [
    "Mist Intruder Test", "{1}{U}", "Creature — Eldrazi Drone", "1/2",
    "Devoid (This card has no color.)",
    "Flying",
    "Ingest (Whenever this creature deals combat damage to a player, that player exiles the top card of their library.)"
  ]

private def inBenthicInfiltrator : CardDef :=
  fromOracle [
    "Benthic Infiltrator Test", "{2}{U}", "Creature — Eldrazi Drone", "1/4",
    "Devoid (This card has no color.)",
    "Ingest (Whenever this creature deals combat damage to a player, that player exiles the top card of their library.)",
    "Benthic Infiltrator Test can't be blocked."
  ]

private def inCullingDrone : CardDef :=
  fromOracle [
    "Culling Drone Test", "{1}{B}", "Creature — Eldrazi Drone", "2/2",
    "Devoid",
    "Ingest"
  ]

private def inBigIngestBeast : CardDef :=
  fromOracle [
    "Ruin Crusher Test", "{4}{U}", "Creature — Eldrazi", "5/5",
    "Ingest"
  ]

private def inColoredBlueIngest : CardDef :=
  fromOracle [
    "Blue Voidstalker Test", "{1}{U}", "Creature — Drake", "1/2",
    "Flying, ingest"
  ]

private def inZeroPowerDrone : CardDef :=
  fromOracle [
    "Harmless Drone Test", "{U}", "Creature — Eldrazi Drone", "0/2",
    "Ingest"
  ]

private def inDoubleIngest : CardDef :=
  fromOracle [
    "Twin-Maw Drone Test", "{2}{U}", "Creature — Eldrazi Drone", "2/2",
    "Ingest, ingest"
  ]

private def inTrampler : CardDef :=
  fromOracle [
    "Void Charger Test", "{3}{G}", "Creature — Eldrazi", "4/2",
    "Trample, ingest"
  ]

private def inFirstStriker : CardDef :=
  fromOracle [
    "Quickblade Drone Test", "{2}{R}", "Creature — Eldrazi Drone", "2/2",
    "First strike, ingest"
  ]

private def inDoubleStriker : CardDef :=
  fromOracle [
    "Twin-Strike Drone Test", "{3}{R}{R}", "Creature — Eldrazi Drone", "2/2",
    "Double strike, ingest"
  ]

private def inInfectAndIngest : CardDef :=
  fromOracle [
    "Blighted Drone Test", "{2}{B}", "Creature — Phyrexian Eldrazi", "2/2",
    "Infect",
    "Ingest"
  ]

private def inToxicAndIngest : CardDef :=
  fromOracle [
    "Toxic Drone Test", "{2}{G}", "Creature — Eldrazi Drone", "2/2",
    "Toxic 1",
    "Ingest"
  ]

private def inPoisonousAndIngest : CardDef :=
  fromOracle [
    "Venomous Drone Test", "{2}{G}", "Creature — Eldrazi Drone", "2/2",
    "Poisonous 1",
    "Ingest"
  ]

private def inLifelinkAndIngest : CardDef :=
  fromOracle [
    "Siphon Drone Test", "{2}{B}", "Creature — Eldrazi Drone", "2/2",
    "Lifelink, ingest"
  ]

private def inPinger : CardDef :=
  fromOracle [
    "Spitting Drone Test", "{2}{R}", "Creature — Eldrazi Drone", "1/1",
    "Ingest",
    "{T}: Spitting Drone Test deals 1 damage to any target."
  ]

private def inHasteDrone : CardDef :=
  fromOracle [
    "Swift Drone Test", "{1}{R}{U}", "Creature — Eldrazi Drone", "2/2",
    "Haste",
    "Ingest"
  ]

private def inMorphDrone : CardDef :=
  fromOracle [
    "Masked Drone Test", "{2}{U}", "Creature — Eldrazi Drone", "2/2",
    "Ingest",
    "Morph {1}{U}"
  ]

private def inVanilla22 : CardDef :=
  fromOracle [
    "Vanilla Bear Ingest Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def inVanilla44 : CardDef :=
  fromOracle [
    "Vanilla Giant Ingest Test", "{3}{G}", "Creature — Giant", "4/4"
  ]

private def inVanillaEldrazi : CardDef :=
  fromOracle [
    "Eldrazi Spawn Bear Test", "{2}", "Creature — Eldrazi", "2/2"
  ]

private def inGlobalLord : CardDef :=
  fromOracle [
    "Void Nexus Test", "{2}{U}", "Enchantment",
    "Creatures you control have ingest."
  ]

private def inAllEldraziLord : CardDef :=
  fromOracle [
    "Eldrazi Herald Test", "{2}{U}", "Creature — Eldrazi", "1/1",
    "All Eldrazi creatures have ingest."
  ]

private def inOtherEldraziLord : CardDef :=
  fromOracle [
    "Eldrazi Matriarch Test", "{2}{U}", "Creature — Eldrazi", "2/2",
    "Other Eldrazi you control have ingest."
  ]

private def inGrantSpell : CardDef :=
  fromOracle [
    "Touch of the Void Test", "{U}", "Instant",
    "Target creature gains ingest until end of turn."
  ]

private def inMassGrantSpell : CardDef :=
  fromOracle [
    "Swarm of the Void Test", "{1}{U}", "Instant",
    "Creatures you control gain ingest until end of turn."
  ]

private def inEquipment : CardDef :=
  fromOracle [
    "Voidblade Test", "{2}", "Artifact — Equipment",
    "Equipped creature has ingest.",
    "Equip {1}"
  ]

private def inAura : CardDef :=
  fromOracle [
    "Eldrazi Embrace Test", "{1}{U}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has ingest."
  ]

private def inTokenMaker : CardDef :=
  fromOracle [
    "Summon Drone Test", "{1}{U}", "Sorcery",
    "Create a 1/1 blue Eldrazi creature token with ingest."
  ]

private def inMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Drone Test", "{2}{U}", "Creature — Eldrazi Drone", "2/2",
    "Max speed — Ingest"
  ]

private def inSolvedCase : CardDef :=
  fromOracle [
    "Case of the Void Maw Test", "{1}{U}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have ingest."
  ]

private def inInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Drone Test", "{2}{U}", "Artifact Creature — Construct Eldrazi", "2/2",
    "{1}: Harness Harnessed Drone Test.",
    "∞ — Ingest"
  ]

private def inBackupCard : CardDef :=
  fromOracle [
    "Void Instructor Test", "{3}{U}", "Creature — Eldrazi", "2/2",
    "Backup 1",
    "Ingest"
  ]

private def inPredicateBuff : CardDef :=
  fromOracle [
    "Void Sanctuary Test", "{2}{U}", "Enchantment",
    "Creatures with ingest get +1/+1."
  ]

private def inPredicateDepFlying : CardDef :=
  fromOracle [
    "Winged Void Test", "{2}{U}", "Enchantment",
    "Creatures with ingest have flying."
  ]

private def inWithoutCantBlock : CardDef :=
  fromOracle [
    "Void Gate Test", "{2}{U}", "Enchantment",
    "Creatures without ingest can't block."
  ]

private def inLoseIngest : CardDef :=
  fromOracle [
    "Soothe the Void Test", "{W}", "Instant",
    "Target creature loses ingest until end of turn."
  ]

private def inLoseAllInstant : CardDef :=
  fromOracle [
    "Humble Drone Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def inCantHaveIngest : CardDef :=
  fromOracle [
    "Void Seal Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have ingest."
  ]

private def inClone : CardDef :=
  fromOracle [
    "Drone Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Drone Clone Test enter as a copy of any creature on the battlefield."
  ]

private def inStifle : CardDef :=
  fromOracle [
    "Stifle Ingest Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def inDrawInstant : CardDef :=
  fromOracle [
    "Quick Draw Ingest Test", "{U}", "Instant",
    "Draw a card."
  ]

private def inMurder : CardDef :=
  fromOracle [
    "Destroy Drone Test", "{1}{B}", "Instant",
    "Destroy target creature."
  ]

private def inBounce : CardDef :=
  fromOracle [
    "Unsummon Drone Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def inBlink : CardDef :=
  fromOracle [
    "Blink Drone Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def inPhaseOutSpell : CardDef :=
  fromOracle [
    "Phase Out Drone Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def inStealInstant : CardDef :=
  fromOracle [
    "Steal Drone Test", "{2}{U}", "Instant",
    "Gain control of target creature until end of turn."
  ]

private def inFog : CardDef :=
  fromOracle [
    "Fog Ingest Test", "{G}", "Instant",
    "Prevent all combat damage that would be dealt this turn."
  ]

private def inPreventTwo : CardDef := {
  name := "Partial Shield Ingest Test"
  manaCost := ManaCost.ofColor .white
  types := #[.instant]
  spellAbility := some {
    effect := {
      body := .installEffect (.applyReplacement .untilEndOfTurn
        (.preventDamageToPlayer .you (some (.const 2)))) } }
}

private def inDamageCantBePrevented : CardDef :=
  fromOracle [
    "Skullcrack Ingest Test", "{1}{R}", "Instant",
    "Damage can't be prevented this turn."
  ]

private def inDamageDoubler : CardDef :=
  fromOracle [
    "Furnace Ingest Test", "{1}{R}{R}", "Enchantment",
    "If a source would deal damage to a permanent or player, it deals double that damage to that permanent or player instead."
  ]

private def inLifeCantChange : CardDef :=
  fromOracle [
    "Life Lock Ingest Test", "{2}{W}", "Instant",
    "Your life total can't change until end of turn."
  ]

private def inAngelsGrace : CardDef :=
  fromOracle [
    "Grace Floor Ingest Test", "{W}", "Instant",
    "Damage that would reduce your life total to less than 1 reduces it to 1 instead until end of turn."
  ]

private def inExtraCombat : CardDef :=
  fromOracle [
    "Relentless Void Test", "{3}{R}", "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def inVehicle : CardDef :=
  fromOracle [
    "Void Skiff Test", "{3}", "Artifact — Vehicle", "2/2",
    "Ingest",
    "Crew 1"
  ]

private def inTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Ingest", "{2}{W}", "Legendary Planeswalker — Tamiyo", "4",
    "+1: You gain 1 life."
  ]

private def inEldraziDoubler : CardDef :=
  fromOracle [
    "Void Echo Test", "{3}{U}", "Enchantment",
    "If a triggered ability of an Eldrazi you control triggers, that ability triggers an additional time."
  ]

private def inAttackDoubler : CardDef :=
  fromOracle [
    "Attack Echo Ingest Test", "{2}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def inCombatDamageDoubler : CardDef := {
  name := "Combat Damage Echo Ingest Test"
  types := #[.enchantment]
  staticAbilities := #[
    .ruleModifying none (.trigger (.extraTrigger
      { zones := .battlefield, pred := .controlledBy .you } 1
      (some (.dealtDamage true false))))]
}

private def inNoncombatDamageDoubler : CardDef := {
  name := "Noncombat Damage Echo Ingest Test"
  types := #[.enchantment]
  staticAbilities := #[
    .ruleModifying none (.trigger (.extraTrigger
      { zones := .battlefield, pred := .controlledBy .you } 1
      (some (.dealtDamage false true))))]
}

private def inPlayerProtBlue : CardDef := {
  name := "Blue Ward Ingest Test"
  types := #[.enchantment]
  staticAbilities := #[.ruleModifying none (.player (.protectionFrom .you (.color (.literal .blue))))]
}

private def inRedirectSpell : CardDef :=
  fromOracle [
    "Redirect Ingest Test", "{W}", "Instant",
    "Target creature you control gets +0/+1 until end of turn. Until end of turn, if damage would be dealt to you, it's dealt to that creature instead."
  ]

private def inYourLibExileWatcher : CardDef :=
  fromOracle [
    "Own Library Exile Watcher Test", "{1}{W}", "Enchantment",
    "Whenever one or more cards are put into exile from your library, you gain 1 life."
  ]

private def inOppLibExileWatcher : CardDef :=
  fromOracle [
    "Opp Library Exile Watcher Test", "{1}{U}", "Enchantment",
    "Whenever a spell or ability you control causes one or more cards to be exiled from an opponent's library, you gain 1 life."
  ]

-- 1a. Structural AST, keyword tags, expansion, TextChange identity, negative parse guards, and round-trips
#guard
  inMistIntruder.keywords == #[Keyword.devoid, Keyword.flying, Keyword.ingest] &&
  inBenthicInfiltrator.keywords == #[Keyword.devoid, Keyword.ingest] &&
  inCullingDrone.keywords == #[Keyword.devoid, Keyword.ingest] &&
  inBigIngestBeast.keywords == #[Keyword.ingest] &&
  inColoredBlueIngest.keywords == #[Keyword.flying, Keyword.ingest] &&
  inZeroPowerDrone.keywords == #[Keyword.ingest] &&
  inDoubleIngest.keywords == #[Keyword.ingest, Keyword.ingest] &&
  inInfectAndIngest.keywords == #[Keyword.infect, Keyword.ingest] &&
  inToxicAndIngest.keywords == #[.toxic 1, Keyword.ingest] &&
  inPoisonousAndIngest.keywords == #[.counted .poisonous 1, Keyword.ingest] &&
  inLifelinkAndIngest.keywords == #[Keyword.lifelink, Keyword.ingest] &&
  KeywordAbility.hasIngest inCullingDrone.keywords &&
  !KeywordAbility.hasIngest inVanilla22.keywords &&
  SimpleKeyword.ofName? "ingest" == some (.mechanic .ingest) &&
  SimpleKeyword.ofName? "INGEST" == some (.mechanic .ingest) &&
  KeywordAbility.ofSimpleName? "Ingest" == some Keyword.ingest &&
  MechanicKeyword.ofName? "ingest" == some .ingest &&
  MechanicKeyword.ingest.oracleName == "ingest" &&
  KeywordTag.ofOracle? "ingest" == some (.simple (.mechanic .ingest)) &&
  (KeywordTag.simple (.mechanic .ingest)).oracleName == "ingest" &&
  Keyword.ingest.isCumulative &&
  (inCullingDrone.withKeyword Keyword.ingest).keywords == #[Keyword.devoid, Keyword.ingest, Keyword.ingest] &&
  Keyword.ingest.matchesTag (.simple (.mechanic .ingest)) &&
  !Keyword.ingest.matchesTag (.simple .flying) &&
  Keyword.ingest.displayOrder == 59 &&
  Keyword.ingest.displayOrder < (KeywordAbility.ward (CostSpec.ofGeneric 1)).displayOrder &&
  -- Pure CR 702.115a expansion check
  (let exp := KeywordAbility.expand Keyword.ingest
   exp.triggeredAbilities.size == 1 &&
   exp.staticAbilities.isEmpty &&
   exp.activatedAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   exp.triggeredAbilities[0]!.word == .whenever &&
   exp.triggeredAbilities[0]!.pattern ==
     .damageDealt (.sameAs .this) (.player .any) (combatOnly := true) &&
   exp.triggeredAbilities[0]!.grouping == .perPlayerInBatch &&
   exp.triggeredAbilities[0]!.effect.body ==
     .moveZone (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) .exile .exile {}) &&
  -- Layer 3 HasTextChange identity on `Keyword.ingest` (CR 612.2)
  HasTextChange.applyTextChanges
    #[.replaceColorWord .blue .red, .replaceCreatureType .eldrazi .goblin]
    Keyword.ingest == Keyword.ingest &&
  -- Negative parse guards: parameter-free Ingest must not parse numeric/variable/misspelled forms
  Parser.parseKeywordAbility "ingest 1" == none &&
  Parser.parseKeywordAbility "ingest X" == none &&
  Parser.parseKeywordAbility "ingest -1" == none &&
  Parser.parseKeywordAbility "ingests" == none &&
  -- Structural `BEq CardDef` Oracle round-trips across every Ingest surface
  [inMistIntruder, inBenthicInfiltrator, inCullingDrone, inBigIngestBeast,
   inColoredBlueIngest, inZeroPowerDrone, inDoubleIngest, inTrampler, inFirstStriker,
   inDoubleStriker, inInfectAndIngest, inToxicAndIngest, inPoisonousAndIngest,
   inLifelinkAndIngest, inPinger, inHasteDrone, inMorphDrone, inGlobalLord,
   inAllEldraziLord, inOtherEldraziLord, inGrantSpell, inMassGrantSpell,
   inEquipment, inAura, inTokenMaker, inMaxSpeedCard, inSolvedCase,
   inInfinityCard, inBackupCard, inPredicateBuff, inPredicateDepFlying,
   inWithoutCantBlock, inLoseIngest, inCantHaveIngest, inVehicle].all inRoundtripOk

/-! ### 2. CR 702.115a: Core Combat Damage, Exile Semantics, Empty Library, Non-Trigger Guards, Trample & Strike Timing -/

-- 2a. Unblocked attacker triggers onto stack (priority before exile, top card specifically,
-- face up per CR 406.3, CR 400.7 new object identity, fixed 1 card independent of damage),
-- empty library resolves safely without CR 704.5b loss, non-triggers (blocked, 0 power,
-- planeswalker, noncombat), and two simultaneous Ingest attackers
#guard
  -- (i) 1/2 Mist Intruder unblocked vs library [Alpha (bottom), Beta, Gamma (top)]:
  -- combat damage deals 1 life loss, trigger sits on stack with 0 cards exiled yet,
  -- resolving exiles Gamma face up into Zone.exile (new ObjectId per CR 400.7) leaving Beta on top!
  let g1 := inSetLibrary (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let m1 := (namedPermanent g1 "Mist Intruder Test").id
  let topIdBefore := (g1.player ⟨1⟩).library.back!
  let g1Stack := inAttackUnblockedToDamageStack g1 #[m1]
  let g1Res := Idle.settle g1Stack 20
  let exiled1 := inExileOf g1Res ⟨1⟩
  let basicTriggerOk :=
    g1Stack.step == .combatDamage &&
    g1Stack.stack.size == 1 &&
    inLife g1Stack ⟨1⟩ == 19 &&
    inLibSize g1Stack ⟨1⟩ == 3 &&
    (inExileOf g1Stack ⟨1⟩).isEmpty &&
    inLibSize g1Res ⟨1⟩ == 2 &&
    inLibTopName g1Res ⟨1⟩ == "Beta Relic Test" &&
    exiled1.size == 1 &&
    exiled1[0]!.name == "Gamma Relic Test" &&
    exiled1[0]!.owner == ⟨1⟩ &&
    !exiled1[0]!.status.faceDown &&
    exiled1[0]!.id != topIdBefore &&
    (inExileOf g1Res ⟨0⟩).isEmpty
  -- (ii) 5/5 Ingest beast unblocked: deals 5 combat damage, exiles ONLY 1 card (not 5!)
  let g2 := inSetLibrary (addPermanent inMain inBigIngestBeast ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let b2 := (namedPermanent g2 "Ruin Crusher Test").id
  let g2Res := Idle.settle (inAttackUnblockedToDamageStack g2 #[b2]) 20
  let fixedOneOk :=
    inLife g2Res ⟨1⟩ == 15 &&
    inLibSize g2Res ⟨1⟩ == 2 &&
    inExileNamesOf g2Res ⟨1⟩ == #["Gamma Relic Test"]
  -- (iii) Empty library (Gatherer ruling / CR 704.5b): Ingest triggers onto stack, resolves doing
  -- nothing, and damaged player does NOT lose the game!
  let gEmpty := emptyLibrary (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) ⟨1⟩
  let mEmpty := (namedPermanent gEmpty "Mist Intruder Test").id
  let gEmptyStack := inAttackUnblockedToDamageStack gEmpty #[mEmpty]
  let gEmptyRes := Idle.settle gEmptyStack 20
  let emptyLibraryOk :=
    gEmptyStack.stack.size == 1 &&
    !gEmptyRes.over &&
    gEmptyRes.stillInGame ⟨1⟩ &&
    inLibSize gEmptyRes ⟨1⟩ == 0 &&
    (inExileOf gEmptyRes ⟨1⟩).isEmpty
  -- (iv) Blocked without trample deals combat damage only to blocker -> NO Ingest trigger;
  -- Benthic Infiltrator (`can't be blocked`) cannot be blocked and triggers Ingest!
  let g3 := inSetLibrary (addPermanent (addPermanent inMain inBigIngestBeast ⟨0⟩ ⟨0⟩) inVanilla22 ⟨1⟩ ⟨1⟩) ⟨1⟩ #[inLibCardA]
  let b3 := (namedPermanent g3 "Ruin Crusher Test").id
  let blk3 := (namedPermanent g3 "Vanilla Bear Ingest Test").id
  let g3Stack := inBlockToCombatDamageStack (inAttackIntoBlockers g3 #[b3]) #[(blk3, b3)]
  let gBi0 := inSetLibrary (addPermanent (addPermanent inMain inBenthicInfiltrator ⟨0⟩ ⟨0⟩) inVanilla22 ⟨1⟩ ⟨1⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let biAtk := (namedPermanent gBi0 "Benthic Infiltrator Test").id
  let biBlk := (namedPermanent gBi0 "Vanilla Bear Ingest Test").id
  let gBiBlk := inAttackIntoBlockers gBi0 #[biAtk]
  let gBiRes := Idle.settle (inBlockToCombatDamageStack gBiBlk #[]) 20
  let blockedNoTrigOk :=
    g3Stack.stack.isEmpty && inLibSize g3Stack ⟨1⟩ == 1 && (inExileOf g3Stack ⟨1⟩).isEmpty &&
    inIsErr (gBiBlk.declareBlockers ⟨1⟩ #[(biBlk, biAtk)]) &&
    inExileNamesOf gBiRes ⟨1⟩ == #["Beta Relic Test"]
  -- (v) 0/2 Ingest drone unblocked deals 0 combat damage (CR 510.1a / 120.8) -> NO Ingest trigger
  let g4 := inSetLibrary (addPermanent inMain inZeroPowerDrone ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA]
  let z4 := (namedPermanent g4 "Harmless Drone Test").id
  let g4Stack := inAttackUnblockedToDamageStack g4 #[z4]
  let zeroPowerNoTrigOk := g4Stack.stack.isEmpty && inLibSize g4Stack ⟨1⟩ == 1
  -- (vi) Attacking a planeswalker unblocked deals combat damage to planeswalker, NOT a player -> NO trigger
  let g5 := inSetLibrary (addPermanent (FraRulingTests.enterPermanent inMain inTestPlaneswalker ⟨1⟩) inMistIntruder ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA]
  let m5 := (namedPermanent g5 "Mist Intruder Test").id
  let pw5 := (namedPermanent g5 "Test Walker Ingest").id
  let g5Stack := inAttackUnblockedToDamageStack g5 #[m5] (pwId? := some pw5)
  let pwNoTrigOk :=
    g5Stack.stack.isEmpty &&
    inLibSize g5Stack ⟨1⟩ == 1 &&
    (g5Stack.object! pw5).status.loyaltyCounters == 3
  -- (vii) Noncombat ping damage from a creature with Ingest to opponent -> NO Ingest trigger
  let g6 := inSetLibrary (addPermanent inMain inPinger ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA]
  let pingId := (namedPermanent g6 "Spitting Drone Test").id
  let g6Res := Idle.settle (mustApply (mustApply g6 ⟨0⟩ (.activate pingId 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let noncombatNoTrigOk := inLife g6Res ⟨1⟩ == 19 && inLibSize g6Res ⟨1⟩ == 1 && (inExileOf g6Res ⟨1⟩).isEmpty
  -- (viii) Two separate attackers with Ingest hitting the same player simultaneously each trigger
  -- independently (CR 702.115a / 603.3b) -> 2 triggers -> exiles Gamma then Beta!
  let g8 := inSetLibrary (addPermanent (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inCullingDrone ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let m8 := (namedPermanent g8 "Mist Intruder Test").id
  let c8 := (namedPermanent g8 "Culling Drone Test").id
  let g8Stack := inAttackUnblockedToDamageStack g8 #[m8, c8]
  let g8Res := Idle.settle g8Stack 20
  let twoAttackersOk :=
    g8Stack.stack.size == 2 &&
    inLife g8Stack ⟨1⟩ == 17 &&
    (inExileOf g8Stack ⟨1⟩).isEmpty &&
    inLibSize g8Res ⟨1⟩ == 1 &&
    inLibTopName g8Res ⟨1⟩ == "Alpha Relic Test" &&
    inExileNamesOf g8Res ⟨1⟩ == #["Gamma Relic Test", "Beta Relic Test"]
  basicTriggerOk && fixedOneOk && emptyLibraryOk && blockedNoTrigOk &&
    zeroPowerNoTrigOk && pwNoTrigOk && noncombatNoTrigOk && twoAttackersOk

-- 2b. Prevention (Fog / partial / full finite), damage doubler, redirection to creature,
-- Trample (incl. simultaneous combat death per CR 113.7a), First strike, and Double strike
#guard
  -- (i) Fog prevents all combat damage -> NO Ingest trigger
  let gFog0 := inSetLibrary (addToHand (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inFog ⟨1⟩) ⟨1⟩ #[inLibCardA]
  let fogAtk := (namedPermanent gFog0 "Mist Intruder Test").id
  let fogCard := (handCardNamed gFog0 ⟨1⟩ "Fog Ingest Test").id
  let gFogBlk := mustApply (inAttackIntoBlockers gFog0 #[fogAtk]) ⟨1⟩ (.declareBlockers #[])
  let gFogP1 := inEveryColor (mustApply gFogBlk ⟨0⟩ .pass) ⟨1⟩ 4
  let gFogCast := Idle.settle (mustApply (mustApply gFogP1 ⟨1⟩ (.cast fogCard)) ⟨1⟩ .pay) 20
  let gFogDmg := inAdvanceToCombatDamageStack gFogCast
  let fogNoTrigOk := gFogDmg.stack.isEmpty && inLife gFogDmg ⟨1⟩ == 20 && inLibSize gFogDmg ⟨1⟩ == 1
  -- (ii) Partial prevention leaving ≥ 1 combat damage (5/5 with prevent 2 -> 3 dealt) -> STILL triggers!
  let gPart0 := inSetLibrary (addToHand (addPermanent inMain inBigIngestBeast ⟨0⟩ ⟨0⟩) inPreventTwo ⟨1⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let partAtk := (namedPermanent gPart0 "Ruin Crusher Test").id
  let partCard := (handCardNamed gPart0 ⟨1⟩ "Partial Shield Ingest Test").id
  let gPartBlk := mustApply (inAttackIntoBlockers gPart0 #[partAtk]) ⟨1⟩ (.declareBlockers #[])
  let gPartP1 := inEveryColor (mustApply gPartBlk ⟨0⟩ .pass) ⟨1⟩ 4
  let gPartCast := Idle.settle (mustApply (mustApply gPartP1 ⟨1⟩ (.cast partCard)) ⟨1⟩ .pay) 20
  let gPartStack := inAdvanceToCombatDamageStack gPartCast
  let gPartRes := Idle.settle gPartStack 20
  let partialPrevOk :=
    gPartStack.stack.size == 1 &&
    inLife gPartRes ⟨1⟩ == 17 &&
    inExileNamesOf gPartRes ⟨1⟩ == #["Beta Relic Test"]
  -- (iii) Full finite prevention (1/2 with prevent 2 -> 0 dealt) -> NO trigger!
  let gFull0 := inSetLibrary (addToHand (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inPreventTwo ⟨1⟩) ⟨1⟩ #[inLibCardA]
  let fullAtk := (namedPermanent gFull0 "Mist Intruder Test").id
  let fullCard := (handCardNamed gFull0 ⟨1⟩ "Partial Shield Ingest Test").id
  let gFullBlk := mustApply (inAttackIntoBlockers gFull0 #[fullAtk]) ⟨1⟩ (.declareBlockers #[])
  let gFullP1 := inEveryColor (mustApply gFullBlk ⟨0⟩ .pass) ⟨1⟩ 4
  let gFullCast := Idle.settle (mustApply (mustApply gFullP1 ⟨1⟩ (.cast fullCard)) ⟨1⟩ .pay) 20
  let gFullDmg := inAdvanceToCombatDamageStack gFullCast
  let fullPrevOk := gFullDmg.stack.isEmpty && inLife gFullDmg ⟨1⟩ == 20 && inLibSize gFullDmg ⟨1⟩ == 1
  -- (iv) Damage doubler (doubles 1 -> 2 combat damage) -> STILL exiles only 1 card!
  let gDbl0 := inSetLibrary (addPermanent (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inDamageDoubler ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let dblAtk := (namedPermanent gDbl0 "Mist Intruder Test").id
  let gDblStack := inAttackUnblockedToDamageStack gDbl0 #[dblAtk]
  let gDblRes := Idle.settle gDblStack 20
  let dmgDoublerOk :=
    gDblStack.stack.size == 1 &&
    inLife gDblRes ⟨1⟩ == 18 &&
    inExileNamesOf gDblRes ⟨1⟩ == #["Beta Relic Test"]
  -- (v) Combat damage redirected to a creature -> NO player dealt combat damage -> NO Ingest trigger!
  let gRed0 := inSetLibrary (addToHand (addPermanent (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inVanilla22 ⟨1⟩ ⟨1⟩) inRedirectSpell ⟨1⟩) ⟨1⟩ #[inLibCardA]
  let redAtk := (namedPermanent gRed0 "Mist Intruder Test").id
  let redBear := (namedPermanent gRed0 "Vanilla Bear Ingest Test").id
  let redCard := (handCardNamed gRed0 ⟨1⟩ "Redirect Ingest Test").id
  let gRedBlk := mustApply (inAttackIntoBlockers gRed0 #[redAtk]) ⟨1⟩ (.declareBlockers #[])
  let gRedP1 := inEveryColor (mustApply gRedBlk ⟨0⟩ .pass) ⟨1⟩ 4
  let gRedCast := Idle.settle (mustApply (mustApply (mustApply gRedP1 ⟨1⟩ (.cast redCard)) ⟨1⟩ (.target (.permanent redBear))) ⟨1⟩ .pay) 20
  let gRedDmg := inAdvanceToCombatDamageStack gRedCast
  let redirectNoTrigOk :=
    gRedDmg.stack.isEmpty &&
    inLife gRedDmg ⟨1⟩ == 20 &&
    inLibSize gRedDmg ⟨1⟩ == 1
  -- (vi) Trample 4/2 blocked by 2/2: deals 2 excess combat damage to player AND dies simultaneously
  -- to blocker's 2 damage -> Ingest STILL triggers and resolves (CR 113.7a)!
  -- Trample 4/2 blocked by 4/4: 0 excess damage -> NO Ingest trigger!
  let gTr1 := inSetLibrary (addPermanent (addPermanent inMain inTrampler ⟨0⟩ ⟨0⟩) inVanilla22 ⟨1⟩ ⟨1⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let trAtk1 := (namedPermanent gTr1 "Void Charger Test").id
  let trBlk1 := (namedPermanent gTr1 "Vanilla Bear Ingest Test").id
  let gTr1Stack := inBlockToCombatDamageStack (inAttackIntoBlockers gTr1 #[trAtk1]) #[(trBlk1, trAtk1)]
  let gTr1Res := Idle.settle gTr1Stack 20
  let gTr2 := inSetLibrary (addPermanent (addPermanent inMain inTrampler ⟨0⟩ ⟨0⟩) inVanilla44 ⟨1⟩ ⟨1⟩) ⟨1⟩ #[inLibCardA]
  let trAtk2 := (namedPermanent gTr2 "Void Charger Test").id
  let trBlk2 := (namedPermanent gTr2 "Vanilla Giant Ingest Test").id
  let gTr2Stack := inBlockToCombatDamageStack (inAttackIntoBlockers gTr2 #[trAtk2]) #[(trBlk2, trAtk2)]
  let trampleOk :=
    !onBattlefield gTr1Stack "Void Charger Test" &&
    gTr1Stack.stack.size == 1 &&
    inLife gTr1Res ⟨1⟩ == 18 &&
    inExileNamesOf gTr1Res ⟨1⟩ == #["Beta Relic Test"] &&
    gTr2Stack.stack.isEmpty &&
    inLibSize gTr2Stack ⟨1⟩ == 1
  -- (vii) First strike triggers once in first-strike step; Double strike triggers TWICE (exiling
  -- Gamma in first-strike step and Beta in regular combat-damage step)!
  let gFs0 := inSetLibrary (addPermanent inMain inFirstStriker ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let fsId := (namedPermanent gFs0 "Quickblade Drone Test").id
  let gFsFirst := inAttackUnblockedToDamageStack gFs0 #[fsId]
  let gFsReg := inAdvanceToRegularDamageStack gFsFirst
  let gDs0 := inSetLibrary (addPermanent inMain inDoubleStriker ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let dsId := (namedPermanent gDs0 "Twin-Strike Drone Test").id
  let gDsFirst := inAttackUnblockedToDamageStack gDs0 #[dsId]
  let gDsFirstRes := Idle.settle gDsFirst 20
  let gDsReg := inAdvanceToRegularDamageStack gDsFirst
  let gDsRegRes := Idle.settle gDsReg 20
  let strikeTimingOk :=
    gFsFirst.stack.size == 1 &&
    gFsReg.stack.isEmpty &&
    inExileNamesOf gFsReg ⟨1⟩ == #["Gamma Relic Test"] &&
    gDsFirst.stack.size == 1 &&
    inExileNamesOf gDsFirstRes ⟨1⟩ == #["Gamma Relic Test"] &&
    gDsReg.stack.size == 1 &&
    inExileNamesOf gDsRegRes ⟨1⟩ == #["Gamma Relic Test", "Beta Relic Test"] &&
    inLibTopName gDsRegRes ⟨1⟩ == "Alpha Relic Test"
  fogNoTrigOk && partialPrevOk && fullPrevOk && dmgDoublerOk &&
    redirectNoTrigOk && trampleOk && strikeTimingOk

-- 2c. Infect / Toxic / Poisonous / Lifelink / Devoid-vs-color-protection / life-lock /
-- library-to-exile triggers / resolution-time top-card evaluation
#guard
  -- (i) Infect + Ingest (CR 120.3d / 702.90b): 2/2 Infect + Ingest deals 2 combat damage as 2 poison
  -- counters AND triggers Ingest to exile top card!
  let gInf0 := inSetLibrary (addPermanent inMain inInfectAndIngest ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let infAtk := (namedPermanent gInf0 "Blighted Drone Test").id
  let gInfStack := inAttackUnblockedToDamageStack gInf0 #[infAtk]
  let gInfRes := Idle.settle gInfStack 20
  let infectAndIngestOk :=
    gInfStack.stack.size == 1 &&
    inLife gInfRes ⟨1⟩ == 20 &&
    inPoison gInfRes ⟨1⟩ == 2 &&
    inExileNamesOf gInfRes ⟨1⟩ == #["Beta Relic Test"]
  -- (ii) Toxic 1 + Ingest, Poisonous 1 + Ingest, and Lifelink + Ingest all stack cleanly!
  let gTx0 := inSetLibrary (addPermanent inMain inToxicAndIngest ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let txAtk := (namedPermanent gTx0 "Toxic Drone Test").id
  let gTxRes := Idle.settle (inAttackUnblockedToDamageStack gTx0 #[txAtk]) 20
  let gPo0 := inSetLibrary (addPermanent inMain inPoisonousAndIngest ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let poAtk := (namedPermanent gPo0 "Venomous Drone Test").id
  let gPoStack := inAttackUnblockedToDamageStack gPo0 #[poAtk]
  let gPoRes := Idle.settle gPoStack 20
  let gLl0 := inSetLibrary (addPermanent inMain inLifelinkAndIngest ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let llAtk := (namedPermanent gLl0 "Siphon Drone Test").id
  let gLlRes := Idle.settle (inAttackUnblockedToDamageStack gLl0 #[llAtk]) 20
  let keywordCombosOk :=
    inPoison gTxRes ⟨1⟩ == 1 && inExileNamesOf gTxRes ⟨1⟩ == #["Beta Relic Test"] &&
    gPoStack.stack.size == 2 && inPoison gPoRes ⟨1⟩ == 1 &&
    inExileNamesOf gPoRes ⟨1⟩ == #["Beta Relic Test"] &&
    inLife gLlRes ⟨0⟩ == 22 && inLife gLlRes ⟨1⟩ == 18 &&
    inExileNamesOf gLlRes ⟨1⟩ == #["Beta Relic Test"]
  -- (iii) Devoid + Ingest (colorless despite {1}{U} cost) bypasses player protection from blue,
  -- whereas colored blue Ingest is prevented unless `Damage can't be prevented this turn` overrides it!
  let gDv0 := inSetLibrary (addPermanent (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inPlayerProtBlue ⟨1⟩ ⟨1⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let dvAtk := (namedPermanent gDv0 "Mist Intruder Test").id
  let gDvRes := Idle.settle (inAttackUnblockedToDamageStack gDv0 #[dvAtk]) 20
  let gBl0 := inSetLibrary (addPermanent (addPermanent inMain inColoredBlueIngest ⟨0⟩ ⟨0⟩) inPlayerProtBlue ⟨1⟩ ⟨1⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let blAtk := (namedPermanent gBl0 "Blue Voidstalker Test").id
  let gBlNo := inAttackUnblockedToDamageStack gBl0 #[blAtk]
  let gBlUnp0 := addToHand (inEveryColor gBl0 ⟨0⟩ 4) inDamageCantBePrevented ⟨0⟩
  let unpCard := (handCardNamed gBlUnp0 ⟨0⟩ "Skullcrack Ingest Test").id
  let gBlUnp1 := Idle.settle (mustApply (mustApply gBlUnp0 ⟨0⟩ (.cast unpCard)) ⟨0⟩ .pay) 20
  let gBlYes := Idle.settle (inAttackUnblockedToDamageStack gBlUnp1 #[blAtk]) 20
  let devoidAndProtOk :=
    inLife gDvRes ⟨1⟩ == 19 &&
    inExileNamesOf gDvRes ⟨1⟩ == #["Beta Relic Test"] &&
    gBlNo.stack.isEmpty && inLibSize gBlNo ⟨1⟩ == 2 &&
    inLife gBlYes ⟨1⟩ == 19 && inExileNamesOf gBlYes ⟨1⟩ == #["Beta Relic Test"]
  -- (iv) `lifeTotalCantChange` & `damageReducesLifeToAtLeastOne`: combat damage is STILL dealt -> Ingest triggers!
  let gLlck0 := inSetLibrary (addToHand (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inLifeCantChange ⟨1⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let llckAtk := (namedPermanent gLlck0 "Mist Intruder Test").id
  let llckCard := (handCardNamed gLlck0 ⟨1⟩ "Life Lock Ingest Test").id
  let gLlckBlk := mustApply (inAttackIntoBlockers gLlck0 #[llckAtk]) ⟨1⟩ (.declareBlockers #[])
  let gLlckCast := Idle.settle (mustApply (mustApply (inEveryColor (mustApply gLlckBlk ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast llckCard)) ⟨1⟩ .pay) 20
  let gLlckRes := Idle.settle (inAdvanceToCombatDamageStack gLlckCast) 20
  let gAg0 := inSetLibrary (addToHand (addPermanent (inMain.setLifeTotal ⟨1⟩ 1) inMistIntruder ⟨0⟩ ⟨0⟩) inAngelsGrace ⟨1⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let agAtk := (namedPermanent gAg0 "Mist Intruder Test").id
  let agCard := (handCardNamed gAg0 ⟨1⟩ "Grace Floor Ingest Test").id
  let gAgBlk := mustApply (inAttackIntoBlockers gAg0 #[agAtk]) ⟨1⟩ (.declareBlockers #[])
  let gAgCast := Idle.settle (mustApply (mustApply (inEveryColor (mustApply gAgBlk ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast agCard)) ⟨1⟩ .pay) 20
  let gAgRes := Idle.settle (inAdvanceToCombatDamageStack gAgCast) 20
  let lifeLockOk :=
    inLife gLlckRes ⟨1⟩ == 20 && inExileNamesOf gLlckRes ⟨1⟩ == #["Beta Relic Test"] &&
    inLife gAgRes ⟨1⟩ == 1 && inExileNamesOf gAgRes ⟨1⟩ == #["Beta Relic Test"]
  -- (v) Library-to-exile triggers react to Ingest (both defender's own-library watcher and
  -- attacker's caused-by-spell-or-ability watcher), and neither fires when library is empty!
  let gWa0 := inSetLibrary
    (addPermanent (addPermanent (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inOppLibExileWatcher ⟨0⟩ ⟨0⟩) inYourLibExileWatcher ⟨1⟩ ⟨1⟩)
    ⟨1⟩ #[inLibCardA, inLibCardB]
  let waAtk := (namedPermanent gWa0 "Mist Intruder Test").id
  let gWaRes := Idle.settle (inAttackUnblockedToDamageStack gWa0 #[waAtk]) 30
  let gWaEmpty := emptyLibrary gWa0 ⟨1⟩
  let gWaEmptyRes := Idle.settle (inAttackUnblockedToDamageStack gWaEmpty #[waAtk]) 30
  let exileWatchersOk :=
    inExileNamesOf gWaRes ⟨1⟩ == #["Beta Relic Test"] &&
    inLife gWaRes ⟨0⟩ == 21 &&
    inLife gWaRes ⟨1⟩ == 20 &&  -- 20 - 1 combat + 1 watcher = 20
    inLife gWaEmptyRes ⟨0⟩ == 20 &&
    inLife gWaEmptyRes ⟨1⟩ == 19
  -- (vi) Top card evaluated at resolution time: defender draws Gamma in response to Ingest trigger ->
  -- Ingest resolves and exiles the NEW top card (Beta), leaving Alpha on top!
  let gDr0 := inSetLibrary (addToHand (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inDrawInstant ⟨1⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let drAtk := (namedPermanent gDr0 "Mist Intruder Test").id
  let drCard := (handCardNamed gDr0 ⟨1⟩ "Quick Draw Ingest Test").id
  let gDrStack := inAttackUnblockedToDamageStack gDr0 #[drAtk]
  let gDrDone := Idle.settle (mustApply (mustApply (inEveryColor (mustApply gDrStack ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast drCard)) ⟨1⟩ .pay) 30
  let resTimeTopOk :=
    (gDrDone.handObjects ⟨1⟩).any (·.name == "Gamma Relic Test") &&
    inExileNamesOf gDrDone ⟨1⟩ == #["Beta Relic Test"] &&
    inLibTopName gDrDone ⟨1⟩ == "Alpha Relic Test"
  infectAndIngestOk && keywordCombosOk && devoidAndProtOk &&
    lifeLockOk && exileWatchersOk && resTimeTopOk

/-! ### 3. Mid-Stack Edge Cases (CR 113.7a / 400.7 / 702.26b), Crewed Vehicles & Extra Combats -/

#guard
  -- (i) Attacker destroyed while Ingest trigger is on stack -> trigger STILL exiles top card (CR 113.7a)!
  let gKill0 := inSetLibrary (addToHand (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inMurder ⟨1⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let kAtk := (namedPermanent gKill0 "Mist Intruder Test").id
  let kSpell := (handCardNamed gKill0 ⟨1⟩ "Destroy Drone Test").id
  let gKillStack := inAttackUnblockedToDamageStack gKill0 #[kAtk]
  let gKillDone := Idle.settle (mustApply (mustApply (mustApply (inEveryColor (mustApply gKillStack ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast kSpell)) ⟨1⟩ (.target (.permanent kAtk))) ⟨1⟩ .pay) 30
  let destroyedOk := !onBattlefield gKillDone "Mist Intruder Test" && inExileNamesOf gKillDone ⟨1⟩ == #["Beta Relic Test"]
  -- (ii) Attacker bounced while trigger is on stack -> trigger STILL exiles top card!
  let gBo0 := inSetLibrary (addToHand (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inBounce ⟨1⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let boAtk := (namedPermanent gBo0 "Mist Intruder Test").id
  let boSpell := (handCardNamed gBo0 ⟨1⟩ "Unsummon Drone Test").id
  let gBoStack := inAttackUnblockedToDamageStack gBo0 #[boAtk]
  let gBoDone := Idle.settle (mustApply (mustApply (mustApply (inEveryColor (mustApply gBoStack ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast boSpell)) ⟨1⟩ (.target (.permanent boAtk))) ⟨1⟩ .pay) 30
  let bouncedOk := !onBattlefield gBoDone "Mist Intruder Test" && inExileNamesOf gBoDone ⟨1⟩ == #["Beta Relic Test"]
  -- (iii) Attacker blinked while trigger is on stack (CR 400.7) -> trigger STILL exiles top card!
  let gBl0 := inSetLibrary (addToHand (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inBlink ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let blAtk := (namedPermanent gBl0 "Mist Intruder Test").id
  let blSpell := (handCardNamed gBl0 ⟨0⟩ "Blink Drone Test").id
  let gBlStack := inEveryColor (inAttackUnblockedToDamageStack gBl0 #[blAtk]) ⟨0⟩ 4
  let gBlDone := Idle.settle (mustApply (mustApply (mustApply gBlStack ⟨0⟩ (.cast blSpell)) ⟨0⟩ (.target (.permanent blAtk))) ⟨0⟩ .pay) 30
  let blinkedOk := (namedPermanent gBlDone "Mist Intruder Test").id != blAtk && inExileNamesOf gBlDone ⟨1⟩ == #["Beta Relic Test"]
  -- (iv) Attacker phased out while trigger is on stack (CR 702.26b) -> trigger STILL exiles top card!
  let gPh0 := inSetLibrary (addToHand (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inPhaseOutSpell ⟨1⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let phAtk := (namedPermanent gPh0 "Mist Intruder Test").id
  let phSpell := (handCardNamed gPh0 ⟨1⟩ "Phase Out Drone Test").id
  let gPhStack := inAttackUnblockedToDamageStack gPh0 #[phAtk]
  let gPhDone := Idle.settle (mustApply (mustApply (mustApply (inEveryColor (mustApply gPhStack ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast phSpell)) ⟨1⟩ (.target (.permanent phAtk))) ⟨1⟩ .pay) 30
  let phasedOutOk := (gPhDone.object! phAtk).status.phasedOut && inExileNamesOf gPhDone ⟨1⟩ == #["Beta Relic Test"]
  -- (v) Attacker loses all abilities while trigger is on stack (CR 113.7a) -> trigger STILL exiles top card!
  let gLa0 := inSetLibrary (addToHand (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inLoseAllInstant ⟨1⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let laAtk := (namedPermanent gLa0 "Mist Intruder Test").id
  let laSpell := (handCardNamed gLa0 ⟨1⟩ "Humble Drone Test").id
  let gLaStack := inAttackUnblockedToDamageStack gLa0 #[laAtk]
  let gLaDone := Idle.settle (mustApply (mustApply (mustApply (inEveryColor (mustApply gLaStack ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast laSpell)) ⟨1⟩ (.target (.permanent laAtk))) ⟨1⟩ .pay) 30
  let loseAllAfterTrigOk :=
    (gLaDone.effectiveKeywords (gLaDone.object! laAtk)).isEmpty &&
    inExileNamesOf gLaDone ⟨1⟩ == #["Beta Relic Test"]
  -- (vi) Attacker changes controller while trigger is on stack -> STILL exiles original damaged player's library!
  let gCc0 := inSetLibrary (addToHand (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inStealInstant ⟨1⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let ccAtk := (namedPermanent gCc0 "Mist Intruder Test").id
  let ccSpell := (handCardNamed gCc0 ⟨1⟩ "Steal Drone Test").id
  let gCcStack := inAttackUnblockedToDamageStack gCc0 #[ccAtk]
  let gCcDone := Idle.settle (mustApply (mustApply (mustApply (inEveryColor (mustApply gCcStack ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast ccSpell)) ⟨1⟩ (.target (.permanent ccAtk))) ⟨1⟩ .pay) 30
  let ctrlChangeOk :=
    gCcDone.controlledBy (gCcDone.object! ccAtk) ⟨1⟩ &&
    inExileNamesOf gCcDone ⟨1⟩ == #["Beta Relic Test"] &&
    (inExileOf gCcDone ⟨0⟩).isEmpty
  -- (vii) Crewed Vehicle with Ingest triggers on combat damage to defending player!
  let gVh0 := inSetLibrary (addPermanent (addPermanent inMain inVehicle ⟨0⟩ ⟨0⟩) inVanilla22 ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let vhId := (namedPermanent gVh0 "Void Skiff Test").id
  let pilotId := (namedPermanent gVh0 "Vanilla Bear Ingest Test").id
  let gVhCrewed := Idle.settle (mustApply (mustApply gVh0 ⟨0⟩ (.activate vhId 0)) ⟨0⟩ (.choosePermanents #[pilotId])) 20
  let gVhStack := inAttackUnblockedToDamageStack gVhCrewed #[vhId]
  let gVhRes := Idle.settle gVhStack 20
  let vehicleOk := gVhStack.stack.size == 1 && inExileNamesOf gVhRes ⟨1⟩ == #["Beta Relic Test"]
  -- (viii) Extra combat phase in the same turn triggers Ingest again (exiling a second card)!
  let gEc0 := inSetLibrary (addToHand (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) inExtraCombat ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let ecAtk := (namedPermanent gEc0 "Mist Intruder Test").id
  let ecCard := (handCardNamed gEc0 ⟨0⟩ "Relentless Void Test").id
  let gEcPost1 := inEveryColor (skipTo (inAttackUnblockedToDamageStack gEc0 #[ecAtk]) .postcombatMain 100) ⟨0⟩ 6
  let gEcCast := Idle.settle (mustApply (mustApply gEcPost1 ⟨0⟩ (.cast ecCard)) ⟨0⟩ .pay) 20
  let gEcPost2 := skipTo (inAttackUnblockedToDamageStack gEcCast #[ecAtk]) .postcombatMain 100
  let extraCombatOk :=
    inExileNamesOf gEcPost1 ⟨1⟩ == #["Gamma Relic Test"] &&
    inExileNamesOf gEcPost2 ⟨1⟩ == #["Gamma Relic Test", "Beta Relic Test"]
  destroyedOk && bouncedOk && blinkedOk && phasedOutOk &&
    loseAllAfterTrigOk && ctrlChangeOk && vehicleOk && extraCombatOk

/-! ### 4. CR 702.115b: Cumulative Multiple Instances -/

#guard
  -- (i) Printed duplicate `Ingest, ingest` -> 2 independent triggers -> exiles Gamma then Beta!
  let gDs0 := inSetLibrary (addPermanent inMain inDoubleIngest ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let dsId := (namedPermanent gDs0 "Twin-Maw Drone Test").id
  let gDsStack := inAttackUnblockedToDamageStack gDs0 #[dsId]
  let gDsRes := Idle.settle gDsStack 20
  let dupSameOk :=
    gDsStack.stack.size == 2 &&
    inExileNamesOf gDsRes ⟨1⟩ == #["Gamma Relic Test", "Beta Relic Test"] &&
    inLibTopName gDsRes ⟨1⟩ == "Alpha Relic Test"
  -- (ii) Stifle counters ONE of the two triggers on `Ingest, ingest`: only 1 card exiled!
  let gSt0 := inSetLibrary (addToHand (addPermanent inMain inDoubleIngest ⟨0⟩ ⟨0⟩) inStifle ⟨1⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let stId := (namedPermanent gSt0 "Twin-Maw Drone Test").id
  let stCard := (handCardNamed gSt0 ⟨1⟩ "Stifle Ingest Test").id
  let gStStack := inAttackUnblockedToDamageStack gSt0 #[stId]
  let topTrigId := gStStack.stack.back!.objectId
  let gStDone := Idle.settle (mustApply (mustApply (mustApply (inEveryColor (mustApply gStStack ⟨0⟩ .pass) ⟨1⟩ 4) ⟨1⟩ (.cast stCard)) ⟨1⟩ (.target (.card topTrigId))) ⟨1⟩ .pay) 30
  let stifleOneOk :=
    gStStack.stack.size == 2 &&
    inExileNamesOf gStDone ⟨1⟩ == #["Gamma Relic Test"] &&
    inLibSize gStDone ⟨1⟩ == 2
  -- (iii) Two Eldrazi Herald lords (`All Eldrazi creatures have ingest` x2) + Eldrazi Embrace Aura
  -- on an Eldrazi -> 3 independent triggers -> exiles Delta, Gamma, Beta!
  let gEl0 := inSetLibrary (addPermanent (addPermanent (addPermanent inMain inAllEldraziLord ⟨0⟩ ⟨0⟩) inAllEldraziLord ⟨0⟩ ⟨0⟩) inVanillaEldrazi ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC, inLibCardD]
  let elHost := namedPermanent gEl0 "Eldrazi Spawn Bear Test"
  let gEl1 := addAttachedAura gEl0 inAura elHost ⟨0⟩ ⟨0⟩
  let gElStack := inAttackUnblockedToDamageStack gEl1 #[elHost.id]
  let gElRes := Idle.settle gElStack 30
  let lordsAndAuraOk :=
    gElStack.stack.size == 3 &&
    inExileNamesOf gElRes ⟨1⟩ == #["Delta Relic Test", "Gamma Relic Test", "Beta Relic Test"] &&
    inLibTopName gElRes ⟨1⟩ == "Alpha Relic Test"
  -- (iv) Double-cast temporary grant (`Touch of the Void`) on vanilla 2/2 -> 2 triggers -> exiles 2 cards,
  -- then expires cleanly at cleanup (CR 514.2)!
  let gDc0 := inSetLibrary (addToHand (addToHand (inEveryColor (addPermanent inMain inVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) inGrantSpell ⟨0⟩) inGrantSpell ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let dcBear := (namedPermanent gDc0 "Vanilla Bear Ingest Test").id
  let dcSp1 := (handCardNamed gDc0 ⟨0⟩ "Touch of the Void Test").id
  let gDc1 := Idle.settle (mustApply (mustApply (mustApply gDc0 ⟨0⟩ (.cast dcSp1)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let dcSp2 := (handCardNamed gDc1 ⟨0⟩ "Touch of the Void Test").id
  let gDc2 := Idle.settle (mustApply (mustApply (mustApply gDc1 ⟨0⟩ (.cast dcSp2)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let gDcStack := inAttackUnblockedToDamageStack gDc2 #[dcBear]
  let gDcRes := Idle.settle gDcStack 20
  let gDcNext := inNextMainOf gDcRes ⟨1⟩
  let doubleTempOk :=
    gDcStack.stack.size == 2 &&
    inExileNamesOf gDcRes ⟨1⟩ == #["Gamma Relic Test", "Beta Relic Test"] &&
    (gDcNext.effectiveKeywords (gDcNext.object! dcBear)).isEmpty
  -- (v) 1-card library hit by double `Ingest, ingest`: 1st trigger exiles that sole card,
  -- 2nd trigger resolves safely on empty library without causing loss!
  let gOne0 := inSetLibrary (addPermanent inMain inDoubleIngest ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA]
  let oneId := (namedPermanent gOne0 "Twin-Maw Drone Test").id
  let gOneStack := inAttackUnblockedToDamageStack gOne0 #[oneId]
  let gOneRes := Idle.settle gOneStack 20
  let oneCardDoubleOk :=
    gOneStack.stack.size == 2 &&
    !gOneRes.over &&
    gOneRes.stillInGame ⟨1⟩ &&
    inLibSize gOneRes ⟨1⟩ == 0 &&
    inExileNamesOf gOneRes ⟨1⟩ == #["Alpha Relic Test"]
  dupSameOk && stifleOneOk && lordsAndAuraOk && doubleTempOk && oneCardDoubleOk

/-! ### 5. CR 613 Layers (1a, 3, 6), Face-Down (CR 708), CR 603.2d Doubling, Multiplayer, 2HG & Replay -/

-- 5a. Layer 1a Copy (CR 707.2) and Layer 3 Text-Change immunity (CR 612.2)
#guard
  -- Clone copying Swift Drone (Haste, Ingest) copies Ingest and triggers on combat damage!
  let gCp0 := inSetLibrary (addPermanent (addToHand (inEveryColor inMain ⟨0⟩ 6) inClone ⟨0⟩) inHasteDrone ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let sdId := (namedPermanent gCp0 "Swift Drone Test").id
  let clCard := (handCardNamed gCp0 ⟨0⟩ "Drone Clone Test").id
  let gCpPrompt := mustApply (mustApply (mustApply (mustApply gCp0 ⟨0⟩ (.cast clCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpEnt : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some sdId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gCpPrompt 20
    | _ => Idle.settle gCpPrompt 20
  let clonePerm? := gCpEnt.battlefield.find? fun o => o.id != sdId && gCpEnt.name o == "Swift Drone Test"
  let copyPrintedOk :=
    match clonePerm? with
    | none => false
    | some cl =>
      let gClStack := inAttackUnblockedToDamageStack gCpEnt #[cl.id]
      let gClRes := Idle.settle gClStack 20
      gClStack.stack.size == 1 && inExileNamesOf gClRes ⟨1⟩ == #["Beta Relic Test"]
  -- Clone copying a vanilla creature with temporary Layer 6 Ingest does NOT copy Ingest!
  let gT0 := addPermanent (addToHand (inEveryColor inMain ⟨0⟩ 6) inClone ⟨0⟩) inVanilla22 ⟨0⟩ ⟨0⟩
  let tSrc := (namedPermanent gT0 "Vanilla Bear Ingest Test").id
  let gT1 := gT0.createEffect
    (.layered (.objects #[tSrc]) (.abilities { keywords := #[Keyword.ingest] } .none) .untilEndOfTurn)
  let tClCard := (handCardNamed gT1 ⟨0⟩ "Drone Clone Test").id
  let gTPrompt := mustApply (mustApply (mustApply (mustApply gT1 ⟨0⟩ (.cast tClCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gTEnt : Game :=
    match gTPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some tSrc) with
      | some cid => Idle.settle (mustApply gTPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gTPrompt 20
    | _ => Idle.settle gTPrompt 20
  let tClone? := gTEnt.battlefield.find? fun o => o.id != tSrc && gTEnt.name o == "Vanilla Bear Ingest Test"
  let tempNotCopiedOk :=
    (gTEnt.effectiveKeywords (gTEnt.object! tSrc)).contains Keyword.ingest &&
    match tClone? with
    | some cl => !(gTEnt.effectiveKeywords cl).contains Keyword.ingest
    | none => false
  -- Layer 3 Text-Change immunity (CR 612.2): text changes leave Ingest intact and triggering!
  let gTc0 := inSetLibrary (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let tcId := (namedPermanent gTc0 "Mist Intruder Test").id
  let gTc1 := gTc0.createEffect (.layered (.objects #[tcId]) (.text (.replaceColorWord .blue .red)) .untilEndOfTurn)
    |>.createEffect (.layered (.objects #[tcId]) (.text (.replaceCreatureType .eldrazi .goblin)) .untilEndOfTurn)
  let gTcStack := inAttackUnblockedToDamageStack gTc1 #[tcId]
  let gTcRes := Idle.settle gTcStack 20
  let textChangeOk := gTcStack.stack.size == 1 && inExileNamesOf gTcRes ⟨1⟩ == #["Beta Relic Test"]
  copyPrintedOk && tempNotCopiedOk && textChangeOk

-- 5b. Layer 6 Grants: Tribal lord, Equipment, Aura, Emblem, Token with Ingest,
-- `Max speed —` (incl. CR 702.178b non-battlefield guard), `Solved —`, `∞ —`, and `Backup`
#guard
  -- Tribal lord grants Ingest to other Eldrazi, NOT to itself and NOT to non-Eldrazi
  let gTr0 := inSetLibrary (addPermanent (addPermanent (addPermanent inMain inOtherEldraziLord ⟨0⟩ ⟨0⟩) inVanillaEldrazi ⟨0⟩ ⟨0⟩) inVanilla22 ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let trLord := (namedPermanent gTr0 "Eldrazi Matriarch Test").id
  let trEld := (namedPermanent gTr0 "Eldrazi Spawn Bear Test").id
  let trBear := (namedPermanent gTr0 "Vanilla Bear Ingest Test").id
  let gTrEldRes := Idle.settle (inAttackUnblockedToDamageStack gTr0 #[trEld]) 20
  let gTrLordStack := inAttackUnblockedToDamageStack gTr0 #[trLord]
  let gTrBearStack := inAttackUnblockedToDamageStack gTr0 #[trBear]
  let tribalOk :=
    inExileNamesOf gTrEldRes ⟨1⟩ == #["Beta Relic Test"] &&
    gTrLordStack.stack.isEmpty &&
    gTrBearStack.stack.isEmpty
  -- Equipment grant
  let gEq0 := inSetLibrary (inEveryColor (addPermanent (addPermanent inMain inVanilla22 ⟨0⟩ ⟨0⟩) inEquipment ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) ⟨1⟩ #[inLibCardA, inLibCardB]
  let eqBear := (namedPermanent gEq0 "Vanilla Bear Ingest Test").id
  let eqItem := (namedPermanent gEq0 "Voidblade Test").id
  let gEq1 := Idle.settle (mustApply (mustApply (mustApply gEq0 ⟨0⟩ (.activate eqItem 0)) ⟨0⟩ (.target (.permanent eqBear))) ⟨0⟩ .pay) 20
  let gEqRes := Idle.settle (inAttackUnblockedToDamageStack gEq1 #[eqBear]) 20
  let equipmentOk := inExileNamesOf gEqRes ⟨1⟩ == #["Beta Relic Test"]
  -- Command-zone Emblem grant
  let embDef : CardDef := {
    name := "Ingest Emblem"
    types := #[]
    staticAbilities := inGlobalLord.staticAbilities
  }
  let gEmb0 := inSetLibrary ((addPermanent inMain inVanilla22 ⟨0⟩ ⟨0⟩).createCommandObject ⟨0⟩ embDef) ⟨1⟩ #[inLibCardA, inLibCardB]
  let embBear := (namedPermanent gEmb0 "Vanilla Bear Ingest Test").id
  let gEmbRes := Idle.settle (inAttackUnblockedToDamageStack gEmb0 #[embBear]) 20
  let emblemOk := inExileNamesOf gEmbRes ⟨1⟩ == #["Beta Relic Test"]
  -- Token created with Ingest triggers when dealing combat damage (on next turn after summoning sickness)!
  let gTk0 := inSetLibrary (addToHand (inEveryColor inMain ⟨0⟩ 4) inTokenMaker ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let tkSpell := (handCardNamed gTk0 ⟨0⟩ "Summon Drone Test").id
  let gTk1 := Idle.settle (mustApply (mustApply gTk0 ⟨0⟩ (.cast tkSpell)) ⟨0⟩ .pay) 20
  let tkObj? := gTk1.battlefield.find? fun o => o.printed.isToken && gTk1.controlledBy o ⟨0⟩ && gTk1.hasSubtype o .eldrazi
  let tokenOk :=
    match tkObj? with
    | none => false
    | some tk =>
      let gTkNext := inNextMainOf gTk1 ⟨0⟩
      let topBeforeAtk := inLibTopName gTkNext ⟨1⟩
      let gTkStack := inAttackUnblockedToDamageStack gTkNext #[tk.id]
      let gTkRes := Idle.settle gTkStack 20
      gTkStack.stack.size == 1 && inExileNamesOf gTkRes ⟨1⟩ == #[topBeforeAtk]
  -- Max speed — Ingest: inactive at speed 3, active at speed 4 on battlefield, NEVER granted in hand (CR 702.178b)!
  let gMs0 := inSetLibrary (addToHand (addPermanent inMain inMaxSpeedCard ⟨0⟩ ⟨0⟩) inMaxSpeedCard ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let msId := (namedPermanent gMs0 "Speed Drone Test").id
  let msHandId := (handCardNamed gMs0 ⟨0⟩ "Speed Drone Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let gMs3Stack := inAttackUnblockedToDamageStack gMs3 #[msId]
  let gMs4Res := Idle.settle (inAttackUnblockedToDamageStack gMs4 #[msId]) 20
  let maxSpeedOk :=
    gMs3Stack.stack.isEmpty &&
    inExileNamesOf gMs4Res ⟨1⟩ == #["Beta Relic Test"] &&
    (gMs4.effectiveKeywords (gMs4.object! msHandId)).isEmpty
  -- Solved — Creatures you control have ingest
  let gSol0 := inSetLibrary (addPermanent (addPermanent inMain inSolvedCase ⟨0⟩ ⟨0⟩) inVanilla22 ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let solCase := (namedPermanent gSol0 "Case of the Void Maw Test").id
  let solBear := (namedPermanent gSol0 "Vanilla Bear Ingest Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCase)
  let solvedOk :=
    (inAttackUnblockedToDamageStack gSol0 #[solBear]).stack.isEmpty &&
    inExileNamesOf (Idle.settle (inAttackUnblockedToDamageStack gSol1 #[solBear]) 20) ⟨1⟩ == #["Beta Relic Test"]
  -- ∞ — Ingest
  let gInf0 := inSetLibrary (addPermanent inMain inInfinityCard ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let infId := (namedPermanent gInf0 "Harnessed Drone Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (inAttackUnblockedToDamageStack gInf0 #[infId]).stack.isEmpty &&
    inExileNamesOf (Idle.settle (inAttackUnblockedToDamageStack gInf1 #[infId]) 20) ⟨1⟩ == #["Beta Relic Test"]
  -- Backup 1 + Ingest transfers Ingest onto another creature until EOT!
  let gBk0 := inSetLibrary (addPermanent (addToHand (inEveryColor inMain ⟨0⟩ 6) inBackupCard ⟨0⟩) inVanilla22 ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let bkBear := (namedPermanent gBk0 "Vanilla Bear Ingest Test").id
  let bkCard := (handCardNamed gBk0 ⟨0⟩ "Void Instructor Test").id
  let gBkEtb := mustApply (mustApply (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBear))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkRes := Idle.settle (inAttackUnblockedToDamageStack gBkResolved #[bkBear]) 20
  let backupOk := inLife gBkRes ⟨1⟩ == 17 && inExileNamesOf gBkRes ⟨1⟩ == #["Beta Relic Test"]
  tribalOk && equipmentOk && emblemOk && tokenOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 5c. Layer 6 Removals, Timestamps (CR 613.7a), `cantHaveKeywords` (CR 101.2),
-- Dependencies (CR 613.8), and Keyword Predicates (`with` / `without ingest`, battlefield & graveyard)
#guard
  -- Selective `loseKeywords` removes Ingest while preserving Flying on `Flying, ingest`!
  let gRem0 := inSetLibrary (addToHand (inEveryColor (addPermanent inMain inColoredBlueIngest ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) inLoseIngest ⟨0⟩) ⟨1⟩ #[inLibCardA]
  let remId := (namedPermanent gRem0 "Blue Voidstalker Test").id
  let remSpell := (handCardNamed gRem0 ⟨0⟩ "Soothe the Void Test").id
  let gRem1 := Idle.settle (mustApply (mustApply (mustApply gRem0 ⟨0⟩ (.cast remSpell)) ⟨0⟩ (.target (.permanent remId))) ⟨0⟩ .pay) 20
  let gRemStack := inAttackUnblockedToDamageStack gRem1 #[remId]
  let selectiveLoseOk :=
    gRem1.hasFlying (gRem1.object! remId) &&
    !(gRem1.effectiveKeywords (gRem1.object! remId)).contains Keyword.ingest &&
    gRemStack.stack.isEmpty &&
    inLibSize gRemStack ⟨1⟩ == 1
  -- `loseAllAbilities` BEFORE combat damage prevents Ingest from triggering
  let gLa0 := inSetLibrary (addPermanent inMain inMistIntruder ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA]
  let laId := (namedPermanent gLa0 "Mist Intruder Test").id
  let gLa1 := gLa0.createEffect (.layered (.objects #[laId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllBeforeOk := (inAttackUnblockedToDamageStack gLa1 #[laId]).stack.isEmpty
  -- CR 613.7a timestamps: loseAll then grant Ingest -> triggers; grant Ingest then loseAll -> does NOT trigger
  let gTsA0 := inSetLibrary (addPermanent inMain inVanilla22 ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB]
  let tsAId := (namedPermanent gTsA0 "Vanilla Bear Ingest Test").id
  let gTsA2 := (gTsA0.createEffect (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[Keyword.ingest] } .none) .untilEndOfTurn)
  let tsLoseThenGrantOk :=
    (inAttackUnblockedToDamageStack gTsA2 #[tsAId]).stack.size == 1 &&
    inExileNamesOf (Idle.settle (inAttackUnblockedToDamageStack gTsA2 #[tsAId]) 20) ⟨1⟩ == #["Beta Relic Test"]
  let gTsB2 := (gTsA0.createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[Keyword.ingest] } .none) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)
  let tsGrantThenLoseOk := (inAttackUnblockedToDamageStack gTsB2 #[tsAId]).stack.isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses opponent's printed AND later-granted Ingest!
  let gCh0 := inSetLibrary (addPermanent (addPermanent inMain inDoubleIngest ⟨0⟩ ⟨0⟩) inCantHaveIngest ⟨1⟩ ⟨1⟩) ⟨1⟩ #[inLibCardA]
  let chId := (namedPermanent gCh0 "Twin-Maw Drone Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[Keyword.ingest] } .none) .untilEndOfTurn)
  let gChStack := inAttackUnblockedToDamageStack gCh1 #[chId]
  let cantHaveOk :=
    !(gCh1.effectiveKeywords (gCh1.object! chId)).contains Keyword.ingest &&
    gChStack.stack.isEmpty &&
    inLibSize gChStack ⟨1⟩ == 1
  -- CR 613.8 Layer 6 dependency: `"Creatures with ingest have flying."` + `"Creatures you control have ingest."`
  -- in BOTH timestamp orders!
  let gDep1 := addPermanent (addPermanent (addPermanent inMain inPredicateDepFlying ⟨0⟩ ⟨0⟩) inVanilla22 ⟨0⟩ ⟨0⟩) inGlobalLord ⟨0⟩ ⟨0⟩
  let depBear1 := (namedPermanent gDep1 "Vanilla Bear Ingest Test").id
  let gDep2 := addPermanent (addPermanent (addPermanent inMain inGlobalLord ⟨0⟩ ⟨0⟩) inVanilla22 ⟨0⟩ ⟨0⟩) inPredicateDepFlying ⟨0⟩ ⟨0⟩
  let depBear2 := (namedPermanent gDep2 "Vanilla Bear Ingest Test").id
  let depOk := gDep1.hasFlying (gDep1.object! depBear1) && gDep2.hasFlying (gDep2.object! depBear2)
  -- Keyword predicates: `"Creatures with ingest get +1/+1"`, `"Creatures without ingest can't block"`,
  -- and graveyard creature-with-ingest query!
  let gPr0 := insertObject
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent inMain inPredicateBuff ⟨0⟩ ⟨0⟩) inWithoutCantBlock ⟨0⟩ ⟨0⟩) inCullingDrone ⟨0⟩ ⟨0⟩) inVanilla22 ⟨1⟩ ⟨1⟩) inCullingDrone ⟨1⟩ ⟨1⟩)
    inMistIntruder ⟨0⟩ (.graveyard ⟨0⟩)
  let prAtk := (gPr0.battlefield.find? fun o => gPr0.name o == "Culling Drone Test" && gPr0.controlledBy o ⟨0⟩).get!.id
  let prVan := (namedPermanent gPr0 "Vanilla Bear Ingest Test").id
  let prBlk := (gPr0.battlefield.find? fun o => gPr0.name o == "Culling Drone Test" && gPr0.controlledBy o ⟨1⟩).get!.id
  let gPrBlk := inAttackIntoBlockers gPr0 #[prAtk]
  let gyIngestMatches :=
    EvalExpr.evalObjects gPr0 { controller := ⟨0⟩ }
      (.inZones .yourGraveyard (.all #[.hasType .creature, .hasKeyword (.simple (.mechanic .ingest))]))
  let predOk :=
    gPr0.power (gPr0.object! prAtk) == 3 && gPr0.toughness (gPr0.object! prAtk) == 3 &&
    gPr0.power (gPr0.object! prVan) == 2 &&
    !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prAtk) &&
    gPrBlk.canBlock (gPrBlk.object! prBlk) (gPrBlk.object! prAtk) &&
    inIsErr (gPrBlk.declareBlockers ⟨1⟩ #[(prVan, prAtk)]) &&
    inIsOk (gPrBlk.declareBlockers ⟨1⟩ #[(prBlk, prAtk)]) &&
    gyIngestMatches.size == 1
  selectiveLoseOk && loseAllBeforeOk && tsLoseThenGrantOk && tsGrantThenLoseOk &&
    cantHaveOk && depOk && predOk

-- 5d. Face-down Morph masking (CR 708.2a): hidden while face down, works if turned face up before
-- combat damage, does NOT retroactively trigger if turned face up after combat damage, and Layer 6 grant works face down
#guard
  let gFd0 := inSetLibrary (inEveryColor (addPermanent inMain inMorphDrone ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) ⟨1⟩ #[inLibCardA, inLibCardB]
  let mId := (namedPermanent gFd0 "Masked Drone Test").id
  let gFd := setFaceDown gFd0 mId true
  -- (i) Face down when dealing combat damage -> NO Ingest trigger
  let gFdStack := inAttackUnblockedToDamageStack gFd #[mId]
  let faceDownNoTrig := gFdStack.stack.isEmpty && inLife gFdStack ⟨1⟩ == 18 && inLibSize gFdStack ⟨1⟩ == 2
  -- (ii) Turning face up AFTER combat damage is dealt (in combat-damage priority) does NOT retroactively trigger Ingest!
  let gTurnedAfter := Idle.settle (mustApply (mustApply (inEveryColor gFdStack ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let afterDmgNoRetroOk :=
    !(gTurnedAfter.object! mId).status.faceDown &&
    gTurnedAfter.stack.isEmpty &&
    inLibSize gTurnedAfter ⟨1⟩ == 2
  -- (iii) Turning face up in declare-blockers BEFORE combat damage -> Ingest triggers -> exiles Beta!
  let gBlkUnblocked := mustApply (inAttackIntoBlockers gFd #[mId]) ⟨1⟩ (.declareBlockers #[])
  let gTurnedBefore := Idle.settle (mustApply (mustApply (inEveryColor gBlkUnblocked ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gBeforeStack := inAdvanceToCombatDamageStack gTurnedBefore
  let gBeforeRes := Idle.settle gBeforeStack 20
  let beforeDmgTriggersOk :=
    gBeforeStack.stack.size == 1 &&
    !(gBeforeRes.object! mId).status.faceDown &&
    inExileNamesOf gBeforeRes ⟨1⟩ == #["Beta Relic Test"]
  -- (iv) Face-down Morph granted Ingest in Layer 6 -> triggers while still face down!
  let gFdGrant := gFd.createEffect
    (.layered (.objects #[mId]) (.abilities { keywords := #[Keyword.ingest] } .none) .untilEndOfTurn)
  let gFdGrantStack := inAttackUnblockedToDamageStack gFdGrant #[mId]
  let gFdGrantRes := Idle.settle gFdGrantStack 20
  let faceDownGrantOk :=
    (gFdGrantRes.object! mId).status.faceDown &&
    gFdGrantStack.stack.size == 1 &&
    inExileNamesOf gFdGrantRes ⟨1⟩ == #["Beta Relic Test"]
  faceDownNoTrig && afterDmgNoRetroOk && beforeDmgTriggersOk && faceDownGrantOk

-- 5e. CR 603.2d trigger doubling, 3-player FFA multiplayer (incl. CR 800.4),
-- Two-Headed Giant (CR 810.5; CR 805.10b / 805.10e via CR 810.7: damaging the announced head
-- exiles ONLY that head's library), and `Game.replayEvents` determinism
#guard
  -- (i) Permanent trigger doubler (Eldrazi doubler) DOUBLES Mist Intruder's Ingest -> 2 triggers -> 2 cards exiled
  let gSd0 := inSetLibrary (addPermanent (addPermanent inMain inEldraziDoubler ⟨0⟩ ⟨0⟩) inMistIntruder ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let sdDr := (namedPermanent gSd0 "Mist Intruder Test").id
  let gSdStack := inAttackUnblockedToDamageStack gSd0 #[sdDr]
  let gSdRes := Idle.settle gSdStack 20
  let permDoublerOk :=
    gSdStack.stack.size == 2 &&
    inExileNamesOf gSdRes ⟨1⟩ == #["Gamma Relic Test", "Beta Relic Test"]
  -- (ii) Combat-damage trigger doubler DOUBLES Ingest -> 2 triggers -> 2 cards exiled
  let gCd0 := inSetLibrary (addPermanent (addPermanent inMain inCombatDamageDoubler ⟨0⟩ ⟨0⟩) inMistIntruder ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let cdDr := (namedPermanent gCd0 "Mist Intruder Test").id
  let gCdStack := inAttackUnblockedToDamageStack gCd0 #[cdDr]
  let gCdRes := Idle.settle gCdStack 20
  let combatDmgDoublerOk :=
    gCdStack.stack.size == 2 &&
    inExileNamesOf gCdRes ⟨1⟩ == #["Gamma Relic Test", "Beta Relic Test"]
  -- (iii) Noncombat-damage trigger doubler and attack-trigger-only doubler do NOT double Ingest -> 1 card exiled
  let gNc0 := inSetLibrary (addPermanent (addPermanent inMain inNoncombatDamageDoubler ⟨0⟩ ⟨0⟩) inMistIntruder ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let ncDr := (namedPermanent gNc0 "Mist Intruder Test").id
  let gNcStack := inAttackUnblockedToDamageStack gNc0 #[ncDr]
  let gNcRes := Idle.settle gNcStack 20
  let gAd0 := inSetLibrary (addPermanent (addPermanent inMain inAttackDoubler ⟨0⟩ ⟨0⟩) inMistIntruder ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let adDr := (namedPermanent gAd0 "Mist Intruder Test").id
  let gAdStack := inAttackUnblockedToDamageStack gAd0 #[adDr]
  let gAdRes := Idle.settle gAdStack 20
  let wrongDoublersNoDoubleOk :=
    gNcStack.stack.size == 1 && inExileNamesOf gNcRes ⟨1⟩ == #["Gamma Relic Test"] &&
    gAdStack.stack.size == 1 && inExileNamesOf gAdRes ⟨1⟩ == #["Gamma Relic Test"]
  -- (iv-a) 3-player FFA: Mist Intruder attacks Player 1 and Culling Drone attacks Player 2 simultaneously ->
  -- Player 1 exiles their own top card and Player 2 exiles their own top card!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let g3p1 := inSetLibrary (inSetLibrary (addPermanent (addPermanent g3p0 inMistIntruder ap3 ap3) inCullingDrone ap3 ap3) opp3A #[inLibCardA, inLibCardB]) opp3B #[inLibCardC, inLibCardD]
  let m3 := (namedPermanent g3p1 "Mist Intruder Test").id
  let c3 := (namedPermanent g3p1 "Culling Drone Test").id
  let g3pAtk := skipToPending g3p1 .declareAttackers 40
  let g3pDecl := mustApply g3pAtk ap3
    (.declareAttackers #[m3, c3] (each := #[some opp3A, some opp3B]))
  let g3pDmg := inAdvanceToCombatDamageStack (skipToPending g3pDecl .declareBlockers 40)
  let g3pRes := Idle.settle g3pDmg 30
  let threePlayerOk :=
    (inExileOf g3pRes ap3).isEmpty &&
    inExileNamesOf g3pRes opp3A == #["Beta Relic Test"] &&
    inExileNamesOf g3pRes opp3B == #["Delta Relic Test"]
  -- (iv-b) 3-player FFA CR 800.4 departed-player guard: Player 1 takes lethal combat damage (0 life) and
  -- leaves the game via SBA while Player 2 takes non-lethal combat damage -> Player 1's Ingest trigger
  -- resolves cleanly with nothing to exile, Player 2 still exiles their top card!
  let g3d0 := (inSetLibrary (inSetLibrary (addPermanent (addPermanent g3p0 inBigIngestBeast ap3 ap3) inMistIntruder ap3 ap3) opp3A #[inLibCardA, inLibCardB]) opp3B #[inLibCardC, inLibCardD])
    |>.setLifeTotal opp3A 3
  let bst3d := (namedPermanent g3d0 "Ruin Crusher Test").id
  let m3d := (namedPermanent g3d0 "Mist Intruder Test").id
  let g3dAtk := skipToPending g3d0 .declareAttackers 40
  let g3dDecl := mustApply g3dAtk ap3
    (.declareAttackers #[bst3d, m3d] (each := #[some opp3A, some opp3B]))
  let g3dDmg := inAdvanceToCombatDamageStack (skipToPending g3dDecl .declareBlockers 40)
  let g3dRes := Idle.settle g3dDmg 30
  let threePlayerDepartedOk :=
    !g3dRes.over &&
    !g3dRes.stillInGame opp3A &&
    (inExileOf g3dRes opp3A).isEmpty &&
    g3dRes.stillInGame opp3B &&
    inExileNamesOf g3dRes opp3B == #["Delta Relic Test"]
  -- (v) Two-Headed Giant (CR 810.5; CR 805.10b / 805.10e via CR 810.7): attacking announced defending
  -- head `oppB` deals combat damage to `oppB`, so ONLY `oppB` exiles the top card of their unshared
  -- library; teammate `oppA`'s library is untouched!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let oppTeam := g2h0.livingPlayers.filter fun pl => pl.id != p0 && !g2h0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g2h1 := inSetLibrary (inSetLibrary (addPermanent g2h0 inMistIntruder p0 p0) oppA #[inLibCardA, inLibCardB]) oppB #[inLibCardC, inLibCardD]
  let m2h := (namedPermanent g2h1 "Mist Intruder Test").id
  let g2hRes := Idle.settle (inAttackUnblockedToDamageStack g2h1 #[m2h] (defender := oppB)) 30
  let twoHgOk :=
    inLibSize g2hRes oppA == 2 &&
    (inExileOf g2hRes oppA).isEmpty &&
    inLibSize g2hRes oppB == 1 &&
    inExileNamesOf g2hRes oppB == #["Delta Relic Test"]
  -- (vi) `Game.replayEvents` determinism on an Ingest combat sequence
  let gRep0 := inSetLibrary (addPermanent inMain inDoubleIngest ⟨0⟩ ⟨0⟩) ⟨1⟩ #[inLibCardA, inLibCardB, inLibCardC]
  let repId := (namedPermanent gRep0 "Twin-Maw Drone Test").id
  let gRepEnd := Idle.settle (inAttackUnblockedToDamageStack gRep0 #[repId]) 30
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    inExileNamesOf replayed ⟨1⟩ == #["Gamma Relic Test", "Beta Relic Test"] &&
    inLibTopName replayed ⟨1⟩ == "Alpha Relic Test"
  permDoublerOk && combatDmgDoublerOk && wrongDoublersNoDoubleOk &&
    threePlayerOk && threePlayerDepartedOk && twoHgOk && replayOk

end Mtg.Engine.Tests
